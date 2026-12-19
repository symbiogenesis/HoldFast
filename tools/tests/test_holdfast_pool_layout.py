# SPDX-License-Identifier: Apache-2.0
"""Replay [bounded pool accounting](../../docs/language/first-release.md#bounded-pool-accounting) in C11."""

import subprocess
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_pool_quiescence import _nested_and_cross_pool_traces, _restore_traces
from tests.test_holdfast_pool_quiescence import _traces as _quiescence_traces
from toolchain.bounded_pool import BoundedPoolChecker, PoolOpSpec, PoolTraceSpec, PoolVerdict

_FIXTURE = TOOLS / "tests/fixtures/pool_layout.c"
_TRACES = (
    "ZeroCSharpRestoreHazard", "OwnedCopySurvivesOverwrite", "CapacityExhaustion",
    "CrossPoolBorrowRefused", "QuarantineAndReuse",
    "DrainAndReuse", "OneOutstanding", "OneReference", "CheckpointAlias", "ForgedEpoch",
    "WrongGeneration", "NoBacking", "StaleClose", "ExtraClose", "LateBorrow", "LateReference",
    "UnmatchedDrop", "ReaderWrite", "PinnedWrite", "QuiescentWrite",
    "MixedEpochRestore", "LateRestoreReader", "StaleCheckpointWrite",
    "NestedCheckpointRestore", "NestedInnerReaderBlocksInnerRestore", "NestedOuterRefBlocksOuterRestore",
    "CrossPoolMutationRefused", "MultiEpochGenerationMonotonic",
)
_KINDS = frozenset({
    "alloc", "write", "borrow_reader", "end_reader", "release", "reclaim", "add_surviving_ref",
    "drop_surviving_ref", "checkpoint", "restore_checkpoint", "copy_to_owned", "overwrite_scratch",
})


def _operation(step: PoolOpSpec) -> str:
    ensure(step.kind in _KINDS and len(step.data) <= 8, f"unsupported native pool step: {step}")
    owner = step.handle.pool_id if step.handle else step.pool_id
    index = step.handle.idx if step.handle else step.slot_idx or 0
    generation = step.handle.gen if step.handle else step.ref_gen or 0
    epoch = step.checkpoint if step.kind == "restore_checkpoint" else step.ref_epoch
    data = ", ".join(map(str, step.data)) or "0"
    return (f"{{{step.kind}, {step.pool_id}, {owner}, {index}, {generation}, "
            f"{epoch or 0}, {len(step.data)}, {{{data}}}}}")


def _scenario(spec: PoolTraceSpec) -> str:
    slots = backing = 0
    heads: list[str] = []
    views: list[str] = []
    for j, manifest in enumerate(spec.manifests):
        width = manifest.slot_bytes
        if width is None:
            raise AssertionError(f"missing native width for {spec.name}")
        heads.append(f"{{{manifest.pool_id}, {manifest.capacity}, 0, 0}}")
        views.append(f"{{&heads[{j}], slots + {slots}, refs + {slots}, bytes + {backing}, {width}}}")
        slots += manifest.capacity
        backing += manifest.capacity * width
    operations = ",\n".join(_operation(op) for op in spec.steps)
    return f"""
    {{
        Header heads[] = {{{", ".join(heads)}}};
        Slot slots[{slots}] = {{0}};
        Ref refs[{slots}] = {{0}};
        Byte bytes[{backing} + {spec.owned_capacity_bytes}] = {{0}};
        Pool pools[] = {{{", ".join(views)}}};
        Copy owned = {{bytes + {backing}, {spec.owned_capacity_bytes}, 0}};
        const Op ops[] = {{{operations}}};
        size_t metadata = sizeof heads + sizeof slots + sizeof refs;
        size_t reserved = metadata + sizeof bytes;
        printf("layout %zu %zu %zu %zu %zu %zu %zu\\n",
               sizeof(Header), sizeof(Slot), sizeof(Ref), metadata,
               sizeof bytes - owned.capacity, owned.capacity, reserved);
        if (reserved > {spec.memory_budget_bytes}) {{
            puts("ErrManifestViolation");
        }} else {{
            replay(pools, sizeof pools / sizeof *pools, owned, ops, sizeof ops / sizeof *ops);
        }}
    }}
"""


def _snapshot(verdict: PoolVerdict) -> str:
    memory = verdict.memory
    if memory is None:
        raise AssertionError(f"missing pool accounting for {verdict.name}: {verdict.errors}")
    fields: list[object] = [verdict.refusal_reason or "OK", len(verdict.owned_bytes), *verdict.owned_bytes]
    for pool in verdict.final_pools:
        refs = cast("list[dict[str, int]]", pool["refs"])
        fields.extend((pool["pool_id"], pool["capacity"], pool["epoch"], len(refs)))
        for slot in cast("list[dict[str, object]]", pool["slots"]):
            data = cast("list[int]", slot["bytes"])
            state = ("free", "live", "quarantined").index(str(slot["state"]))
            fields.extend((state, slot["gen"], len(data), slot["readers"], slot["epoch"], *data))
        for ref in refs:
            fields.extend((ref["pool_id"], ref["idx"], ref["gen"], ref["epoch"]))
    for usage in (memory.final_bytes, memory.peak_bytes):
        fields.extend((usage.live_payload, usage.pool_payload, usage.occupied_backing, usage.quarantined_backing))
    return " ".join(map(str, fields))


def _replay() -> None:
    checker = BoundedPoolChecker()
    traces = (
        *checker.builtin_qualification_specs(),
        *_quiescence_traces(),
        *_restore_traces(),
        *_nested_and_cross_pool_traces(),
    )
    by_name = {spec.name: spec for spec in traces}
    ensure(len(by_name) == len(traces), "duplicate pool trace")
    missing = set(_TRACES) - by_name.keys()
    ensure(not missing, f"missing pool traces: {missing}")
    expected: list[tuple[str, str]] = []
    cases_c: list[str] = []
    for name in _TRACES:
        spec = by_name[name]
        verdict = checker.verify_trace(spec)
        memory = verdict.memory
        if memory is None or not verdict.matches(spec):
            raise AssertionError(f"invalid pool trace {name}: {verdict.errors}")
        layout = (f"layout 32 40 32 {memory.metadata_bytes} {memory.pool_backing_bytes} "
                  f"{memory.owned_capacity_bytes} {memory.reservation_bytes}")
        cases_c.append(_scenario(spec))
        expected.append((name, layout))
        for i, step in enumerate(spec.steps, start=1):
            result = checker.verify_trace(replace(spec, steps=spec.steps[:i]))
            expected.append((f"{name}.{step.label}", _snapshot(result)))
            if not result.accepted:
                break
        short = replace(spec, memory_budget_bytes=memory.reservation_bytes - 1)
        ensure(checker.verify_trace(short).refusal_reason == "ErrManifestViolation", f"budget accepted: {name}")
        cases_c.append(_scenario(short))
        expected.extend(((name, layout), (name, "ErrManifestViolation")))

    source = _FIXTURE.read_text(encoding="utf-8") + "\nint main(void) {\n" + "".join(cases_c) + "return 0;\n}\n"
    with TemporaryDirectory() as directory:
        src = Path(directory) / "pools.c"
        exe = Path(directory) / "pools"

        def compare(program: str, optimization: str) -> None:
            src.write_text(program, encoding="utf-8")
            subprocess.run(["cc", "-std=c11", optimization, "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
                           check=True, timeout=30)
            actual = subprocess.run([str(exe)], capture_output=True, text=True, check=True, timeout=10)
            for (label, wanted), got in zip(expected, actual.stdout.splitlines(), strict=True):
                ensure(got == wanted, f"{label} {optimization}: expected {wanted!r}, observed {got!r}")

        for flag in ("-O0", "-O2"):
            compare(source, flag)
        for site, wrong, label in (
            ("Word pool, index, generation, epoch;", "Word pool, index, generation; _Alignas(16) Word epoch;",
             "ZeroCSharpRestoreHazard"),
            ("owned->data, payload", "owned->data, payload + 1", "OwnedCopySurvivesOverwrite.copy_into_owned_backing"),
            ("memcpy(owned->data, payload, s->length);", "owned->data = payload;",
             "OwnedCopySurvivesOverwrite.overwrite_scratch_sentinel"),
            ("p.refs[i].epoch >= op.epoch", "p.refs[i].epoch > op.epoch", "ZeroCSharpRestoreHazard.restore_hazard"),
            ("s.state != Free", "s.state == Live", "QuarantineAndReuse.retire"),
            ("slot->generation + 1", "slot->generation", "OwnedCopySurvivesOverwrite.reclaim_to_checkpoint"),
            ("--h->references;", "h->references = 0;", "DrainAndReuse.drop"),
            ("--s->readers;", "s->readers = 0;", "DrainAndReuse.close"),
            ("s->epoch != op.epoch", "s->epoch < op.epoch", "ForgedEpoch.retain"),
            ("if (s->readers || pinned(p, index))", "if (pinned(p, index))", "ReaderWrite.write"),
            ("if (s->readers || pinned(p, index))", "if (s->readers)", "PinnedWrite.write"),
            ("s->state == Live && s->epoch >= op.epoch) recycle(s);",
             "s->state == Live) recycle(s);", "MixedEpochRestore.restore"),
            ("s->epoch >= op.epoch && s->readers)", "s->epoch >= op.epoch && s->readers > 1)",
             "LateRestoreReader.restore"),
            ("if (op.owner != h->id) return \"ErrCrossPool\";",
             "if (0 && op.owner != h->id) return \"ErrCrossPool\";",
             "CrossPoolBorrowRefused.borrow_via_pool_b"),
            ("++h->epoch;", "h->epoch = 1;", "NestedCheckpointRestore.cp2"),
        ):
            ensure(source.count(site) == 1, f"lost pool mutation site: {site}")
            with raises(AssertionError) as rejected:
                compare(source.replace(site, wrong), "-O2")
            ensure(str(rejected.exception).startswith(label + " "), str(rejected.exception))


def cases() -> list[Case]:
    return [Case("fixed C11 pool storage, mixed epochs, short budgets and mutation controls", _replay, lane="guest")]
