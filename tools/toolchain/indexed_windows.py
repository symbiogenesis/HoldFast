# SPDX-License-Identifier: Apache-2.0
"""Check the [paired-window contract](../../docs/language/indexed-windows.md)."""

import json
import subprocess
from dataclasses import asdict, dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from toolchain import graded_source, opaque_loan_trial, packages, parser, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

EXTENT = 8


@dataclass(frozen=True)
class Window:
    start: int
    width: int
    index_uses: int

    def covers(self, offset: int) -> bool:
        return self.start <= offset < self.start + self.width


type Pair = tuple[Window, Window]


@dataclass(frozen=True)
class Plan:
    consumes: tuple[int, int]
    writable: tuple[tuple[int, ...], ...]
    interface: str


def infer(pair: Pair, order: tuple[int, int]) -> Plan:
    """Consume one handle per read. The only input besides public facts is read order."""
    if sorted(order) != [0, 1]:
        raise ValueError("each handle must be consumed exactly once")
    left, right = pair
    for view in pair:
        if view.start < 0 or view.width <= 0 or view.start + view.width > EXTENT or view.index_uses < 1:
            raise ValueError("invalid window or missing type dependency")
    if left.start + left.width >= right.start:
        raise ValueError("expected ordered windows with a writable gap")
    stages = tuple(
        tuple(i for i in range(EXTENT) if not any(pair[h].covers(i) for h in order[step:]))
        for step in range(3)
    )
    return Plan(order, stages, json_digest([asdict(view) for view in pair]))


def check_write(pair: Pair, plan: Plan, step: int, offset: int) -> None:
    if plan != infer(pair, plan.consumes):
        raise ValueError("stale or forged restoration evidence")
    if not 0 <= step < len(plan.writable) or offset not in plan.writable[step]:
        raise ValueError(f"write to owner[{offset}] refused after {step} reads")


def _index(root: Path, provider: Path, checked: packages.CheckedElaboration, name: str) -> int:
    report = graded_source.check(root, provider, name)
    n, data = cast("list[dict[str, object]]", report["binders"])
    uses, = cast("list[dict[str, object]]", report["result_type_uses"])
    count = uses["uses"]
    if (report["source_sha256"] != checked.source_sha256 or not isinstance(count, int)
            or uses != {"name": "n", "span": n["span"], "uses": count}
            or data["annotation_type_uses"] != [uses]
            or (n["computation"], n["type"], data["computation"], data["type"]) != (0, 2 * count, 1, 0)):
        raise ValueError(f"{name} lost its erased index or exact vector use")
    return count


def _project(root: Path, provider: Path, checked: packages.CheckedElaboration) -> Pair:
    """Recover literal slices. The kernel checks the roots, field order, aliases and read-only conversion."""
    declarations = json.loads(checked.syntax)["ast"]["declarations"]
    select, = (d for d in declarations if d["name"]["text"] == "Select")
    statements = select["body"]["statements"]
    origin, = (entry for entry in checked.borrow_origins if entry.callable == "Select")
    path, = origin.paths
    if path.observed_inputs != ("samples",) or path.span != tuple(statements[-1]["span"]):
        raise ValueError("unexpected return site or owner")

    def window(statement: object, index: str) -> Window:
        match statement:
            case {"kind": "let", "value": {"callee": {"name": {"text": "ReadOnly"}, "value": {
                "callee": {"name": {"text": "Slice"}}, "arguments": [
                    {"value": {"kind": "nat", "suffix": "usize", "value": str(start)}},
                    {"value": {"kind": "nat", "suffix": "usize", "value": str(width)}},
                ],
            }}}}:
                return Window(int(start), int(width), _index(root, provider, checked, index))
            case _:
                raise ValueError("expected a read-only literal slice")

    return window(statements[0], "FirstIndex"), window(statements[-2], "SecondIndex")


def _binding(outputs: dict[str, packages.CheckedElaboration], pair: Pair) -> tuple[bytes, list[str]]:
    lines = [
        "Require Import HoldFastPreludeV1.",
        "From Corelib Require Import Init.Datatypes Init.Nat Init.Logic.",
        "From Stdlib Require Import List.",
        "Require Import loan_restoration_interface.",
        "Import LoanRestorationInterface ListNotations.",
    ]
    names: dict[str, str] = {}
    for output in outputs.values():
        unit = output.proof_unit
        if unit is None:
            raise ValueError("expected linked window proofs")
        lines.append(f"Require {unit.name}.")
        for symbol in solver_ledger.math_exports(output.gallina):
            names[symbol.rsplit("_d", 1)[1].split("_", 1)[1]] = f"{unit.name}.{unit.module}.{symbol}"
    refs: list[str] = []

    def equation(name: str, statement: str) -> None:
        lines.append(f"Lemma {name} : {statement}.\nProof. intros. reflexivity. Qed.")
        refs.append(name)

    lines.extend([
        "Local Definition B := holdfast_int 0.",
        "Local Definition idx n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).",
        "Local Definition window s i n := holdfast_Span_ReadOnly B (holdfast_Span_Slice B s (idx i) (idx n)).",
        "Local Definition width s := holdfast_int_to_nat 4 (holdfast_Span_Length B s).",
    ])
    select = names["Select"]
    ctor = names["Windows_ctor"]
    fields = ("First", "Second")
    views = " ".join(f"(window s {v.start} {v.width})" for v in pair)
    equation("selected_ranges", f"forall s, {select} s = {ctor} {views}")
    lines.extend([
        "Local Definition blocks start len i := andb (Nat.leb start i) (Nat.ltb i (start + len)).",
        "Local Definition route_at : route := {| close_prerequisites := fun _ => [];",
        f"  access_blockers := fun i => (if blocks {pair[0].start} {pair[0].width} i then [0] else []) ++",
        f"    (if blocks {pair[1].start} {pair[1].width} i then [1] else []) |}}.",
        "Local Definition writable_after prefix := filter (fun i =>",
        "  check_script (summarize (one_route route_at)) [0;1] []",
        "    (map Close prefix ++ [AccessOwner i])) (seq 0 8).",
    ])
    for order in ((0, 1), (1, 0)):
        for step, writable in enumerate(infer(pair, order).writable):
            closed = ";".join(map(str, order[:step]))
            offsets = ";".join(map(str, writable))
            equation(f"writes_{order[0]}_{step}", f"writable_after [{closed}] = [{offsets}]")
    for field, view in zip(fields, pair, strict=True):
        shape = "n" if field == "First" else ("n + n" if view.index_uses == 2 else "n + 2")
        equation(f"shape_{field}", f"forall n (v : holdfast_Vec nat ({shape})), "
                 f"{names[field + 'Index']} n v = v")
        span = f"({names['Windows_' + field]} ({select} s))"
        equation(f"extent_{field}", f"forall s, width {span} = {view.width}")
        equation(f"shared_{field}", f"forall s, holdfast_Span_CanWrite B {span} = false")
        equation(f"index_{field}", f"forall s (v : holdfast_Vec nat (width {span})), "
                 f"{names[field + 'Index']} 2 v = v")
    right = pair[1].start
    lines.extend([
        "Local Definition value n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).",
        "Local Definition blank := holdfast_Span_AllocZeroed B (idx 0) (idx 8).",
        "Local Definition write s i n := holdfast_Span_Write B s (idx i) (value n).",
        f"Local Definition initial := write (write blank 0 1) {right} {right + 1}.",
    ])
    for client, first, last in (("Consume", "0 20", "4 21"), ("Reverse", "4 21", "0 20")):
        equation(f"read_{client}", f"{names[client]} initial = value {1 ^ (right + 1)}")
        equation(f"post_{client}", f"{names[client + '_post_owner']} initial = "
                 f"write (write (write initial 2 19) {first}) {last}")
    lines.append(f"Local Opaque {select} {names['FirstIndex']} {names['SecondIndex']}.")
    for field, client, view in zip(fields, ("Left", "Right"), pair, strict=True):
        equation(f"forward_{field}", f"forall v : holdfast_Vec nat {view.width}, "
                 f"{names[client]} v = {names[field + 'Index']} 2 v")
    a, b = (f"({names['Windows_' + field]} ({select} s))" for field in fields)
    equation("observe_opaque", f"""forall s, {names['Observe']} s =
        if holdfast_and (holdfast_and
          (holdfast_and (holdfast_Span_CanRead B {a})
            (holdfast_int_gt 4 (holdfast_Span_Length B {a}) (idx 0)))
          (holdfast_Span_CanRead B {b}))
          (holdfast_int_gt 4 (holdfast_Span_Length B {b}) (idx 0))
        then holdfast_int_xor 0 (holdfast_Span_Read B {a} (idx 0)) (holdfast_Span_Read B {b} (idx 0))
        else holdfast_mk_int 0 (holdfast_nat_to_bits 8 0)""")
    return ("\n".join(lines) + "\n").encode(), refs


def _verify(root: Path, outputs: dict[str, packages.CheckedElaboration], pair: Pair) -> dict[str, object]:
    binding, refs = _binding(outputs, pair)
    units = [(name, source.encode()) for name, source in packages.proof_sources(outputs).items()]
    law = root / "tools/rocq/loan_restoration_interface.v"
    units.append((law.name, law.read_bytes()))
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [*units, ("WindowsBinding.v", binding)], audit_imports=("WindowsBinding",), theorem_refs=refs,
        module_name="WindowsBinding", audit_filename="AuditWindows.v", prefix="holdfast-windows-",
    )
    return {"binding_sha256": sha256_bytes(binding), "theorems": refs, "axioms": axioms}


def _build(root: Path, compiled: parser.Build, directory: Path, source: str, client: str | None = None) -> tuple[
    bytes, Path, dict[str, packages.CheckedElaboration],
]:
    provider, _ = opaque_loan_trial._write_trial_package(
        root, directory, "provider", "v1", "Windows.Provider", source, {}, compiled,
    )
    if client is None:
        fixtures = root / "tools/tests/fixtures"
        client = (fixtures / "window-client.hf").read_text(encoding="utf-8")
        consumers = (fixtures / "window-consume.hf").read_text(encoding="utf-8")
        client += "\npublic byte Consume" + consumers.split("public byte Consume")[1]
    _, lock = opaque_loan_trial._write_trial_package(
        root, directory, "client", "v1", "Windows.Client",
        client,
        {"provider": "v1"}, compiled,
    )
    contents, _, outputs = packages.checked_modules(
        root, directory, lock, observe_borrow_origins=True, linked_proofs=True, compiled=compiled,
    )
    return contents, provider, outputs


def _test_plan(pair: Pair, plan: Plan, right: int) -> dict[str, object]:
    """Compare with a byte-set oracle derived from the frozen task, including the two boundaries."""
    owned = (set(range(2)), set(range(right, right + 4)))
    decisions = []
    for step in range(3):
        allowed = set(range(8)).difference(*(owned[h] for h in plan.consumes[step:]))
        for offset in range(-1, 9):
            try:
                check_write(pair, plan, step, offset)
            except ValueError as error:
                if "write to owner" not in str(error):
                    raise
                accepted = False
            else:
                accepted = True
            if accepted != (offset in allowed):
                raise ValueError(f"oracle mismatch at {step=} {offset=}")
            decisions.append(accepted)
    return {"plan": asdict(plan), "accepted": sum(decisions), "refused": decisions.count(False)}


def _probe(root: Path, directory: Path, pair: Pair, right: int) -> dict[str, object]:
    """Build the same caller against each public route and a wrong-offset provider."""
    fixture = root / "tools/tests/fixtures/window_probe.c"
    flags = ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-pedantic"]
    caller = directory / "caller.o"
    provider = directory / "provider.o"
    binary = directory / "probe"
    subprocess.run([*flags, f"-DRIGHT={right}", "-c", str(fixture), "-o", str(caller)], check=True, timeout=30)

    def execute(start: int) -> list[list[int]]:
        subprocess.run([*flags, "-DPROVIDER", f"-DLEFT={pair[0].start}", f"-DRIGHT={start}",
                        "-c", str(fixture), "-o", str(provider)], check=True, timeout=30)
        subprocess.run(["cc", str(caller), str(provider), "-o", str(binary)], check=True, timeout=30)
        result = subprocess.run([str(binary)], capture_output=True, text=True, check=True, timeout=5)
        return [list(map(int, line.split())) for line in result.stdout.splitlines()]

    layout, *observed = execute(pair[1].start)
    provider_identity = sha256_bytes(provider.read_bytes())
    expected = list(range(1, 9))
    sample = expected[0] ^ expected[right]
    expected[0], expected[2], expected[right] = 20, 19, 21
    if observed != [[sample, *expected]] * 2 or layout != [16]:
        raise ValueError("C11 window replay changed bytes or descriptor layout")
    if execute(2)[1:] == observed:
        raise ValueError("gap alias escaped the C11 oracle")
    return {"descriptor_bytes": layout[0], "observations": observed, "gap_alias_detected": True,
            "provider_object_sha256": provider_identity, "caller_object_sha256": sha256_bytes(caller.read_bytes())}


def _case(root: Path, compiled: parser.Build, directory: Path, source: str, right: int) -> tuple[
    Pair, dict[str, object],
]:
    lock, provider, outputs = _build(root, compiled, directory, source)
    pair = _project(root, provider, outputs["Windows.Provider"])
    if [(v.start, v.width) for v in pair] != [(0, 2), (right, 4)]:
        raise ValueError("windows differ from the frozen client")
    evidence = _verify(root, outputs, pair)
    plans = [_test_plan(pair, infer(pair, order), right) for order in ((0, 1), (1, 0))]
    return pair, {
        "lock_sha256": sha256_bytes(lock),
        "sources": {name: unit.source_sha256 for name, unit in outputs.items()},
        "public_windows": [asdict(view) for view in pair],
        "kernel": evidence, "orders": plans, "native": _probe(root, directory, pair, right),
    }


def _compare(
    root: Path, compiled: parser.Build, directory: Path, original: str, right: int,
) -> dict[str, dict[str, object]]:
    baseline = original.replace("Slice(3usize", f"Slice({right}usize")
    alias = baseline.replace("let b = samples.Slice", "let source = samples.ReadOnly();\n    let b = source.Slice")
    witness = baseline.replace("(n + n)", "(n + 2)")
    reports: dict[str, dict[str, object]] = {}
    pairs: dict[str, Pair] = {}
    for label, source in (("original", baseline), ("alias", alias), ("index", witness)):
        pairs[label], reports[label] = _case(root, compiled, directory / label, source, right)
    if len({r["lock_sha256"] for r in reports.values()}) != 3:
        raise ValueError("changed packages must have distinct locks")
    if any(r["native"] != reports["original"]["native"] for r in reports.values()):
        raise ValueError("erased evidence changed the host probe")
    base, changed = pairs["original"], pairs["index"]
    if base != pairs["alias"] or base[1].index_uses != 2 or changed[1].index_uses != 1:
        raise ValueError("alias and type edits must be distinguishable in the public summary")
    for order in ((0, 1), (1, 0)):
        old = infer(base, order)
        check_write(pairs["alias"], old, 0, 2)
        try:
            check_write(changed, old, 0, 2)
        except ValueError as error:
            if "stale" not in str(error):
                raise
        else:
            raise ValueError("index change reused stale proof")
        check_write(changed, infer(changed, order), 0, 2)
    return reports


def replay(root: Path) -> dict[str, object]:
    original = (root / "tools/tests/fixtures/window-provider.hf").read_text(encoding="utf-8")
    with TemporaryDirectory(prefix="holdfast-windows-") as tmp, parser.cached_build(root) as compiled:
        return {label: _compare(root, compiled, Path(tmp) / label, original, right)
                for label, right in (("development", 3), ("boundary", 4))}
