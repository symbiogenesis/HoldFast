# SPDX-License-Identifier: Apache-2.0
"""Project [paired loan routes](../../docs/language/loan-analysis.md#opaque-loan-interfaces)
from checked package syntax and replay them against the linked Gallina exports.
"""

from __future__ import annotations

import json
import subprocess
from collections.abc import Mapping
from dataclasses import asdict, dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from toolchain import loan_disclosure, packages, rocq_cache, solver_ledger
from toolchain.hashing import file_sha256, sha256_bytes

HANDLES = ("First", "Second")
FORMALS = {"Choose": 2, "Nest": 2, "Cross": 4, "Group": 4, "Forward": 2}
type Modules = Mapping[str, packages.CheckedElaboration]


@dataclass(frozen=True)
class RouteCase:
    flags: tuple[bool, ...]
    span: tuple[int, int]
    roots: tuple[int, int]
    child: int | None
    tag: int


type Paths = dict[str, tuple[RouteCase, ...]]


def _arm(statements: list[object], flags: dict[str, bool]) -> list[object]:
    while statements:
        match statements[0]:
            case {"kind": "if", "condition": {"kind": "name", "name": {"text": str(key)}},
                  "then": {"statements": list(body)}, "else": None} if key in flags:
                if flags[key]:
                    return cast("list[object]", body)
                statements = statements[1:]
            case _:
                return statements
    raise ValueError("missing paired return")


def _argument(arg: object) -> str:
    match arg:
        case {"label": None, "value": {"kind": "unary", "operator": {"text": "in"},
                                       "value": {"kind": "name", "name": {"text": str(name)}}}}:
            return name
        case _:
            raise ValueError("expected an unlabelled shared view argument")


def _path(statements: list[object], owners: list[str], flags: dict[str, bool]) -> RouteCase:
    arm = _arm(statements, flags)
    child = parent = None
    match arm:
        case [{"kind": "let", "name": {"text": str(local)}, "value": {
            "kind": "call", "callee": {"kind": "member", "name": {"text": "Slice"},
                                       "value": {"kind": "name", "name": {"text": str(root)}}},
            "arguments": [{"label": None, "value": {"kind": "nat", "value": "0", "suffix": "usize"}},
                          {"label": None, "value": {"kind": "nat", "value": "1", "suffix": "usize"}}],
        }}, ret] if root in owners and local not in owners:
            child, parent = local, root
        case [ret]:
            pass
        case _:
            raise ValueError("unsupported paired return prefix")
    match ret:
        case {"kind": "return", "span": [int(start), int(end)], "value": {
            "kind": "call", "callee": {"name": {"text": "Pair"}},
            "arguments": [first, second, {"label": None, "value": {"kind": "bool", "value": bool(tag)}}],
        }}:
            names = [_argument(first), _argument(second)]
            dependent = None
            if child is not None and parent is not None:
                if child not in names or parent not in names:
                    raise ValueError("a nested handle must return its own parent")
                dependent = names.index(child)
                names[dependent] = parent
            roots = owners.index(names[0]), owners.index(names[1])
            return RouteCase(tuple(flags.values()), (start, end), roots, dependent, int(tag))
        case _:
            raise ValueError("expected a pair of shared views and a literal outcome")


def project(outputs: Modules) -> Paths:
    """Enumerate every Boolean valuation and reconcile every terminal with the loan checker."""
    paths: Paths = {}
    for module in ("LoanTrial.Pairs", "LoanTrial.Relay"):
        checked = outputs[module]
        for decl in json.loads(checked.syntax)["ast"]["declarations"]:
            if decl["kind"] != "function":
                continue
            name = decl["name"]["text"]
            if name not in FORMALS or name in paths:
                raise ValueError("unexpected paired producer")
            n = FORMALS[name]
            params = decl["parameters"]
            owners = [p["name"]["text"] for p in params[:n]]
            switches = [p["name"]["text"] for p in params[n:]]
            if (len(switches) != (2 if name == "Choose" else 1)
                    or any(p["type"].get("modifier") != "in" for p in params[:n])
                    or any(p["type"]["name"]["text"] != "bool" for p in params[n:])):
                raise ValueError("expected shared inputs followed by independent Boolean choices")
            paths[name] = tuple(
                _path(decl["body"]["statements"], owners, dict(zip(switches, bits, strict=True)))
                for bits in product((False, True), repeat=len(switches))
            )
            observed = {(p.span, p.observed_inputs) for f in checked.borrow_origins if f.callable == name
                        for p in f.paths}
            derived = {(p.span, tuple(sorted({owners[i] for i in p.roots}))) for p in paths[name]}
            if derived != observed:
                raise ValueError(f"{name} routes disagree with checked return spans or backings")
    if paths.keys() != FORMALS.keys():
        raise ValueError("incomplete paired producer inventory")
    return paths


def read_sites(observer: packages.CheckedElaboration) -> dict[str, tuple[int, int]]:
    """Count the successful Sample path's actual source reads. The fallback does no reads."""
    declarations = json.loads(observer.syntax)["ast"]["declarations"]
    sample, = (d for d in declarations
               if d["kind"] == "function" and d["name"]["text"] == "Sample")
    if _index_count(declarations) != len(HANDLES):
        raise ValueError("unexpected number of source reads in observer")
    match sample["body"]["statements"]:
        case [{"kind": "if", "else": None, "then": {"statements": [{"kind": "return", "value": {
                "kind": "binary", "operator": {"text": "^"}, "left": left, "right": right}}]}},
              {"kind": "return", "value": {"kind": "nat", "value": "0", "suffix": "u8"}}]:
            sites = {}
            for operand in (left, right):
                match operand:
                    case {"kind": "index", "span": [int(start), int(end)],
                          "index": {"kind": "nat", "suffix": "usize", "value": "0"},
                          "value": {"kind": "member", "name": {"text": str(field)},
                                    "value": {"kind": "name", "name": {"text": "p"}}}}:
                        sites[field] = (start, end)
                    case _:
                        pass
            if tuple(sites) == HANDLES:
                return sites
        case _:
            pass
    raise ValueError("expected one byte read per handle on the successful Sample path")


def _index_count(node: object) -> int:
    if isinstance(node, list):
        return sum(_index_count(item) for item in node)
    if isinstance(node, dict):
        return int(node.get("kind") == "index") + sum(_index_count(value) for value in node.values())
    return 0


def _binding(outputs: Modules, paths: Paths) -> tuple[bytes, list[str]]:
    lines = ["Require Import HoldFastPreludeV1.", "From Corelib Require Import Init.Datatypes Init.Logic."]
    symbols: dict[str, str] = {}
    for output in outputs.values():
        unit = output.proof_unit
        if unit is None:
            raise ValueError("missing paired loan proof unit")
        lines.append(f"Require {unit.name}.")
        for symbol in solver_ledger.math_exports(output.gallina):
            suffix = symbol.rsplit("_d", 1)[1].split("_", 1)[1]
            symbols[suffix] = f"{unit.name}.{unit.module}.{symbol}"
    lines.extend([
        "Local Definition idx n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).",
        "Local Definition sub s := holdfast_Span_Slice (holdfast_int 0) s (idx 0) (idx 1).",
    ])
    refs: list[str] = []

    def equation(name: str, statement: str) -> None:
        lines.append(f"Lemma {name} : {statement}.\nProof. intros. reflexivity. Qed.")
        refs.append(name)

    for fn, cases in paths.items():
        params = "abcd"[:FORMALS[fn]]
        args = " ".join(params)
        for i, case in enumerate(cases):
            flags = " ".join(str(b).lower() for b in case.flags)
            views = [params[root] for root in case.roots]
            if case.child is not None:
                views[case.child] = f"(sub {views[case.child]})"
            equation(f"route_{fn}_{i}", f"forall {args}, {symbols[fn]} {args} {flags} = "
                     f"{symbols['Pair_ctor']} {views[0]} {views[1]} {str(bool(case.tag)).lower()}")
    sample = symbols["Sample"]
    equation("reads_Sample", f"""forall a b t, {sample} ({symbols['Pair_ctor']} a b t) =
        if holdfast_and (holdfast_and
          (holdfast_and (holdfast_Span_CanRead (holdfast_int 0) a)
            (holdfast_int_lt 4 (idx 0) (holdfast_Span_Length (holdfast_int 0) a)))
          (holdfast_Span_CanRead (holdfast_int 0) b))
          (holdfast_int_lt 4 (idx 0) (holdfast_Span_Length (holdfast_int 0) b))
        then holdfast_int_xor 0 (holdfast_Span_Read (holdfast_int 0) a (idx 0))
          (holdfast_Span_Read (holdfast_int 0) b (idx 0))
        else holdfast_mk_int 0 (holdfast_nat_to_bits 8 0)""")
    # Keep all imported callable bodies and the sampler opaque while checking the client's wiring.
    lines.append("Local Opaque " + " ".join([sample, *(symbols[name] for name in FORMALS)]) + ".")
    for client, provider, args in (
        ("Crossed", "Cross", "x x y y"), ("Grouped", "Group", "x x y y"), ("Nested", "Nest", "x y"),
    ):
        equation(f"calls_{client}", f"forall x y b, {symbols[client]} x y b = {sample} ({symbols[provider]} {args} b)")
    equation("calls_Chosen", f"forall x y b e, {symbols['Chosen']} x y b e = {sample} ({symbols['Choose']} x y b e)")
    equation("calls_Chained", f"forall x y b e f, {symbols['Chained']} x y b e f = "
             f"let p := {symbols['Choose']} x y b e in "
             f"{sample} ({symbols['Forward']} ({symbols['Pair_First']} p) ({symbols['Pair_Second']} p) f)")
    return ("\n".join(lines) + "\n").encode(), refs


def replay(outputs: Modules, paths: Paths, *, replay_rocq: bool) -> dict[str, object]:
    binding, refs = _binding(outputs, paths)
    report: dict[str, object] = {
        "routes": {name: [asdict(row) for row in rows] for name, rows in paths.items()},
        "modules": {name: out.source_sha256 for name, out in outputs.items()},
        "binding_sha256": sha256_bytes(binding), "equations": refs,
        "replayed": replay_rocq, "zero_axioms": None, "reported_axioms": None,
    }
    if replay_rocq:
        units = [(name, source.encode()) for name, source in packages.proof_sources(outputs).items()]
        axioms, compile_ns, check_ns = rocq_cache.verify_gallina_units(
            [*units, ("PairBinding.v", binding)], audit_imports=("PairBinding",), theorem_refs=refs,
            module_name="PairBinding", audit_filename="AuditPairs.v", prefix="holdfast-pairs-",
        )
        report.update(zero_axioms=not axioms, reported_axioms=axioms, compile_ns=compile_ns, check_ns=check_ns)
    return report


def cleanup(paths: Paths) -> loan_disclosure.Disclosure:
    """Check the tags actually returned by Nest against the minimum alphabet."""
    edges: dict[str, loan_disclosure.Route] = {}
    tags = {}
    for index, path in enumerate(paths["Nest"]):
        if path.child is None:
            raise ValueError("missing dependency on the returned parent")
        key = f"nest_{index}"
        edges[key] = ((HANDLES[path.child], HANDLES[1 - path.child]),)
        tags[key] = path.tag
    minimum = loan_disclosure.synthesize(HANDLES, edges)
    # A tag is a public table index. Check the producer's choice even if synthesis could fix it.
    disclosure = loan_disclosure.Disclosure(tags, (HANDLES, HANDLES[::-1]), minimum.obstructions)
    loan_disclosure.replay(HANDLES, edges, disclosure)
    return disclosure


def _workload(paths: Paths) -> list[tuple[int, ...]]:
    """Instantiate the observer's two actual buffers, retaining every private choice."""
    rows = []
    for fn in ("Nest", "Choose", "Cross", "Group"):
        for path in paths[fn]:
            source = (0, 1) if FORMALS[fn] == 2 else (0, 0, 1, 1)
            rows.append((source[path.roots[0]], source[path.roots[1]],
                         2 if path.child is None else path.child, path.tag))
    for first, second in product(paths["Choose"], paths["Forward"]):
        if first.child is not None or second.child is not None:
            raise ValueError("forwarding a dependent pair requires a new restoration proof")
        rows.append((first.roots[second.roots[0]], first.roots[second.roots[1]], 2, second.tag))
    return rows


def _initializer(rows: list[tuple[int, ...]]) -> str:
    return "{" + ",".join("{" + ",".join(map(str, row)) + "}" for row in rows) + "}"


def native_probe(root: Path, base: Paths, changed: Paths, disclosure: loan_disclosure.Disclosure) -> dict[str, object]:
    """Run separately compiled C11 schedule dispatch for both locked workloads."""
    fixture = root / "tools/tests/fixtures/loan-pair-abi.c"
    orders = [tuple(HANDLES.index(h) for h in row) for row in disclosure.schedules]
    baseline = _workload(base)
    candidate = _workload(changed)
    if len(baseline) != len(candidate):
        raise ValueError("paired workloads differ in size")
    with TemporaryDirectory(prefix="holdfast-pair-abi-") as tmp:
        directory = Path(tmp)
        common = ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-pedantic", "-c", str(fixture)]
        caller = directory / "caller.o"
        subprocess.run([*common, f"-DPAIR_COUNT={len(baseline)}", f"-DPAIR_ORDERS={_initializer(orders)}",
                        "-o", str(caller)], check=True, timeout=30)

        def execute(rows: list[tuple[int, ...]]) -> subprocess.CompletedProcess[str]:
            provider = directory / "provider.o"
            binary = directory / "probe"
            subprocess.run([*common, f"-DPAIR_ROUTES={_initializer(rows)}", "-o", str(provider)],
                           check=True, timeout=30)
            subprocess.run(["cc", str(caller), str(provider), "-o", str(binary)], check=True, timeout=30)
            return subprocess.run([str(binary)], capture_output=True, text=True, check=False, timeout=5)

        layouts = []
        for rows in (baseline, candidate):
            result = execute(rows)
            result.check_returncode()
            layout, *traces = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
            expected = [(tag, 2 - a - b, a + b, 0 if a == b else 11 ^ 41) for a, b, _, tag in rows]
            if traces != expected:
                raise ValueError("paired C11 dispatch changed source read counts or sample")
            layouts.append(layout)
        if layouts[0] != layouts[1] or layouts[0] != (40, 8, 16, 32, 4):
            raise ValueError(f"unexpected fixed paired descriptor ABI: {layouts}")
        corrupted = baseline.copy()
        corrupted[0] = (*baseline[0][:3], 1 - baseline[0][3])
        if execute(corrupted).returncode != 4:
            raise ValueError("wrong public tag did not expose parent-first cleanup")
        size, alignment, slot, offset, dispatch = layouts[0]
        return {
            "endpoint": "separately-compiled-c11-route-replay", "source_sha256": file_sha256(fixture),
            "caller_sha256": file_sha256(caller), "rows_per_lock": len(baseline),
            "descriptor_bytes": size, "alignment": alignment, "handle_bytes": slot,
            "tag_offset": offset, "dispatch_bytes": dispatch, "wrong_tag_refused": True,
        }
