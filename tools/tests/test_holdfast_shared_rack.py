# SPDX-License-Identifier: Apache-2.0
"""Check [stable local aliases](../../docs/language/core-design.md#borrow-analysis-promotion)."""

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import loans, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate import elaborate

FIXTURES = TOOLS / "tests/fixtures"
DRIVER = """
int main(void) {
    for (int first = 0; first < 256; ++first)
    for (int second = 0; second < 256; ++second)
    for (int next = 0; next < 256; ++next)
    for (int stop = 0; stop <= 1; ++stop) {
        struct holdfast_StablePair original = {first, second};
        struct holdfast_StablePair pair = original;
        struct holdfast_Reading got;
        int current = stop ? first : next;
        Update(&got, &pair, next, stop);
        if (got.Before != first || got.Current != current || got.Frame != second ||
            pair.First != current || pair.Second != second) return 1;
        pair = original;
        Reuse(&got, &pair, next, stop);
        if (got.Before != first || got.Current != current || got.Frame != second ||
            pair.First != 222 || pair.Second != second) return 2;
    }
    return 0;
}
"""


def _paths(ast: object, name: str) -> list[tuple[loans.Event, ...]]:
    lowered = loans.lower_function(ast, name)
    events = {node.name: node.event for node in lowered.graph.nodes}
    paths = loans.analyze(lowered.owners, lowered.graph).paths
    ensure(all(not path.issues for path in paths), f"unexpected loan issue in {name}")
    return [tuple(events[node] for node in path.nodes if not isinstance(events[node], loans.Nop)) for path in paths]


def _check_source_paths(ast: object) -> str:
    pair = loans.Place("pair")
    first = loans.Place("pair", ("First",))
    second = loans.Place("pair", ("Second",))
    observe = loans.Access(first, via="observer")
    frame = loans.Access(second, via="observer")
    prefix = (
        loans.Borrow(loans.Loan("observer", "pair", pair, "shared_mut")),
        loans.Borrow(loans.Loan("writer", "observer", pair, "shared_mut")),
        observe, loans.Bind("initial", ("observer",)),
        frame, loans.Bind("frame", ("observer",)), loans.Access(loans.Place("stop")),
    )
    write = (
        loans.Access(loans.Place("next")), loans.Access(first, "write", "writer"),
        frame, loans.Use("frame"), observe, loans.Access(loans.Place("next")),
    )
    # The CFG conservatively includes the source loan in captures. The emitted
    # constructor proof checks all three results are scalar copies on each exit.
    suffix = (loans.Use("initial"), observe, loans.Use("frame"),
              loans.Return("Reading", ("initial", "observer", "frame")))
    paths = _paths(ast, "Update")
    ensure(paths == [prefix + suffix, prefix + write + suffix],
           "shared capture, reads, write or return changed")
    ensure(_paths(ast, "Reuse") == [(
        loans.Borrow(loans.Loan("_arg_1", "pair", pair, "exclusive", scoped=True)),
        loans.Access(loans.Place("next")), loans.Access(loans.Place("stop")),
        loans.Access(pair, "write", "_arg_1"), loans.Drop("_arg_1"),
        loans.Access(first, "write"), loans.Access(loans.Place("seen")), loans.Return(),
    )], "caller reuse must follow restoration of the scoped argument")

    # Interpret the two resolved loan identities and field partitions in the
    # [loan kernel](../rocq/loan_semantics.v). Scalar copies are checked separately.
    ops: dict[loans.Event, str] = {
        prefix[0]: "OpBorrow 1 1 None (PRoot 1) LSharedMut",
        prefix[1]: "OpBorrow 2 2 (Some 1) (PRoot 1) LSharedMut",
        observe: "OpRead (PField (PRoot 1) 1) (Some 1)",
        frame: "OpRead (PField (PRoot 1) 2) (Some 1)",
        loans.Access(first, "write", "writer"): "OpStableWrite (PField (PRoot 1) 1) (Some 2) next",
        suffix[-1]: "OpEndLoan 2; OpEndLoan 1",
    }
    traces = ["; ".join(ops[event] for event in path if event in ops) for path in paths]
    return f"""
Theorem checked_rack_paths : forall next,
  update_ops next true = [{traces[0]}] /\\
  update_ops next false = [{traces[1]}].
Proof. intros. split; reflexivity. Qed.
"""


def _proof(gallina: str, paths: str) -> None:
    proof = (FIXTURES / "shared-rack.v").read_text(encoding="utf-8") + paths
    for unit in (gallina, proof):
        solver_ledger.check_kernel_profile(unit)
        ensure(not solver_ledger.ledger(unit), "the rack requires solver-free proof")
    refs = ["HoldFast_SharedRack." + name for name in solver_ledger.math_exports(gallina)]
    ensure(sum("holdfast_assert_" in name for name in refs) == 2, "both field assertions are required")
    refs.extend(["SharedRackProof.checked_rack_exits", "SharedRackProof.checked_rack_conflicts",
                 "SharedRackProof.checked_rack_paths"])
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("Rack.v", gallina.encode()), ("loan_semantics.v", (TOOLS / "rocq/loan_semantics.v").read_bytes()),
         ("SharedRackProof.v", proof.encode())],
        audit_imports=["Rack", "SharedRackProof"], theorem_refs=refs, module_name="SharedRack",
    )
    ensure(not axioms, f"unexpected assumptions {axioms}")


def _qualify() -> None:
    src = (FIXTURES / "shared-rack.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        ast = parser.parse_source(compiled, src, surface=True)
        checked = elaborate(src, ast)
        lowered = sync_lowering.lower_module(src, ast, checked=checked)
        paths = _check_source_paths(ast)
        for mutant, message in (
            (src.replace(b"shared ref observer;", b"ref observer;"), "exclusive-from-shared"),
            (src.replace(b"observer.First == next", b"observer.First == initial"), "assertion could not be established"),
            (src + b"""
public in<'a> byte Leak<region 'a>(ref<'a> StablePair pair) {
    var localPair = pair;
    let held = shared ref localPair;
    return in held.First;
}
""", "local-loan-escape"),
        ):
            tree = parser.parse_source(compiled, mutant, surface=True)
            with raises(HoldFastError) as failure:
                elaborate(mutant, tree)
            ensure(message in failure.exception.message, f"wrong refusal {failure.exception.message}")

        for mutant, message in (
            (src.replace(b"let writer", b"var writer"), "fixed named record binding"),
            (src.replace(b"writer.First = next;", b"pair.First = next;"), "borrowed root"),
            (src.replace(b"writer.First = next;", b"writer = StablePair(next, frame);"), "scalar field access"),
            (src + b"""
public in<'a> byte Escape<region 'a>(ref<'a> StablePair pair) {
    let held = shared ref pair;
    return in held.First;
}
""", "borrowed results"),
        ):
            tree = parser.parse_source(compiled, mutant, surface=True)
            control = elaborate(mutant, tree)
            with raises(ValueError) as unsupported:
                sync_lowering.lower_module(mutant, tree, checked=control)
            ensure(message in str(unsupported.exception), f"wrong unsupported form {unsupported.exception}")
        with raises(ValueError) as stale:
            sync_lowering.lower_module(src + b"\n", ast, checked=checked)
        ensure("different source" in str(stale.exception), "reused stale alias check")

    sync_lowering.verify_lowered_c(lowered, DRIVER)
    for original, replacement in (
        ("writer->First = next;", "writer->Second = next;"),
        (".Current = observer->First;", ".Current = initial;"),
    ):
        faulty = replace(lowered, c_source=lowered.c_source.replace(original, replacement))
        with raises(RuntimeError) as rejected:
            sync_lowering.verify_lowered_c(faulty, DRIVER)
        ensure("execution exited 1" in str(rejected.exception), "fault must reach the runtime oracle")
    _proof(checked.gallina, paths)


def cases() -> list[Case]:
    return [Case("stable local shared aliases restore on both returns", _qualify, lane="toolchain")]
