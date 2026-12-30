# SPDX-License-Identifier: Apache-2.0
"""Find a [linearization](../../docs/tooling/model-checking.md#checking-overlapping-calls) of one bounded history."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import model_check
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes
from toolchain.protocol_json import decode_object

if TYPE_CHECKING:
    from toolchain.parser import Json

MAX_CALLS = 64
MAX_CONFIGURATIONS = 100_000


@dataclass(frozen=True)
class _Call:
    client: str
    start: int
    end: int | None
    action: model_check._Action
    result: dict[str, Json] | None
    work: int

    def precedes(self, other: _Call) -> bool:
        return ((self.end is not None and self.end <= other.start)
                or (self.client == other.client and self.start < other.start))


def _calls(model: model_check._Model, rows: list[object]) -> list[_Call]:
    actions = {action.name: action for action in model.actions}
    calls: list[_Call] = []
    for index, row in enumerate(rows):
        if not isinstance(row, dict) or row.keys() != {"client", "start", "end", "action", "result"}:
            raise ValueError(f"expected client, start, end, action and result at call {index}")
        client, start, end = row["client"], row["start"], row["end"]
        if (not isinstance(client, str) or not client.strip() or len(client) > 128
                or type(start) is not int or not 0 <= start < 2**63
                or (end is not None and (type(end) is not int or not start < end < 2**63))
                or any(call.client == client and call.start == start for call in calls)):
            raise ValueError(f"invalid client or ambiguous interval at call {index}")
        name, result = row["action"], row["result"]
        if not isinstance(name, str) or name not in actions:
            raise ValueError(f"unknown action at call {index}")
        if result is not None:
            if end is None or not isinstance(result, dict) or not result:
                raise ValueError(f"expected a completed call with a nonempty result at call {index}")
            for key, value in result.items():
                field = model.fields.get(key)
                if (field is None or (field.type_name == "bool" and type(value) is not bool)
                        or (field.type_name == "u8" and (type(value) is not int or not 0 <= value <= 255))):
                    raise ValueError(f"invalid result field {key!r} at call {index}")
        action = actions[name]
        calls.append(_Call(client, start, end, action, cast("dict[str, Json] | None", result), action.work))
    return calls


def linearize(source: bytes, tree: Json, machine: str, raw: bytes) -> dict[str, Json]:
    """Check real-time and program order, with optional effects for indeterminate calls."""
    document = decode_object(raw, max_bytes=model_check.MAX_TRACE_BYTES)
    digest = sha256_bytes(source)
    rows = document.get("calls")
    if (document.keys() != {"machine", "source_sha256", "calls"} or document["source_sha256"] != digest
            or document["machine"] != machine or not isinstance(rows, list) or not rows):
        raise ValueError("expected a nonempty call history bound to this source and machine")
    report: dict[str, Json] = {
        "scope": "recorded-call-history", "source_sha256": digest, "machine": machine,
        "history_sha256": sha256_bytes(raw), "calls": len(rows),
    }
    if len(rows) > MAX_CALLS:
        return {**report, "status": "incomplete", "reason": "call-limit"}

    compiler = model_check._Compiler(source)
    model = compiler.compile(compiler.declaration(tree, digest, machine))
    calls = _calls(model, rows)
    required = sum(1 << i for i, call in enumerate(calls) if call.result is not None)
    before = [sum(1 << j for j, prior in enumerate(calls) if prior.precedes(call)) for call in calls]
    seen: set[tuple[int, int]] = set()
    path: list[tuple[int, int]] = []
    conflict: dict[str, Json] = {}
    deepest = -1
    cost = model.property_work
    work = cost

    def search(state: int, remaining: int) -> str:
        nonlocal work, deepest
        if not remaining & required:
            return "history-checked"
        if (state, remaining) in seen:
            return "mismatch"
        if len(seen) >= MAX_CONFIGURATIONS:
            return "configuration-limit"
        seen.add((state, remaining))
        for index, call in enumerate(calls):
            bit = 1 << index
            predecessors = remaining & before[index]
            if not remaining & bit or predecessors & required:
                continue
            work += call.work + cost + len(call.result or {})
            if work > model_check.MAX_WORK:
                return "work-limit"
            successor = call.action.successor(state)
            failure: dict[str, Json] | None
            if successor is None:
                failure = {"reason": "disabled-action"}
            else:
                failure = model.violation(state, successor)
                if failure is None and call.result is not None and any(
                        model.fields[key].read(successor) != value for key, value in call.result.items()):
                    failure = {"reason": "result", "expected": model.unpack(successor), "observed": call.result}
                if failure is None:
                    # Every earlier optional call still present must be omitted in this branch.
                    # Branches taking those calls first cover their possible effects.
                    path.append((index, successor))
                    verdict = search(successor, remaining & ~(bit | predecessors))
                    if verdict != "mismatch":
                        return verdict
                    path.pop()
                    continue
            if len(path) > deepest:
                deepest = len(path)
                conflict.clear()
                conflict.update({"prefix": [i for i, _ in path], "call": index, "action": call.action.name, **failure})
        return "mismatch"

    if work > model_check.MAX_WORK:
        return {**report, "status": "incomplete", "reason": "work-limit"}
    if (broken := model.violation(model.initial, model.initial)) is not None:
        return {**report, "status": "counterexample", "index": 0, **broken}
    status = search(model.initial, (1 << len(calls)) - 1)
    report.update(configurations=len(seen), work=work)
    if status == "mismatch":
        return {**report, "status": status, "reason": "no-linearization", "example_conflict": conflict}
    if status != "history-checked":
        return {**report, "status": "incomplete", "reason": status}

    # Publish a full sequential recording only if the ordinary trace checker accepts it.
    step_size = model.step_size
    size = step_size * (len(path) + 1) + sum(len(calls[i].action.name) for i, _ in path)
    if size > model_check.MAX_TRACE_BYTES:
        return {**report, "status": "incomplete", "reason": "trace-limit"}
    trace: list[Json] = [{"action": None, "state": model.unpack(model.initial)}]
    trace.extend({"action": calls[i].action.name, "state": model.unpack(state)} for i, state in path)
    recording: dict[str, Json] = {"machine": machine, "source_sha256": digest, "trace": trace}
    witness = canonical_bytes(recording)
    if len(witness) > model_check.MAX_TRACE_BYTES:
        return {**report, "status": "incomplete", "reason": "trace-limit"}
    if model_check.replay(source, tree, machine, witness)["status"] != "prefix-checked":
        raise RuntimeError("linearization failed sequential replay")
    selected = {i for i, _ in path}
    return {**report, "status": status, "order": [i for i, _ in path],
            "omitted": [i for i in range(len(calls)) if i not in selected], "recording": recording}
