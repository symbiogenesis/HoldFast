# SPDX-License-Identifier: Apache-2.0
"""Compare concise syntax with its explicit semantic controls."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, loans, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration

_VERDICTS = b"""module OutputVerdicts;
private Unit Init(out Result<u32, ArithmeticError> first, out Result<u32, ArithmeticError> second)
{
    first = u32.CheckedAdd(1u32, 2u32);
    second = u32.CheckedAdd(1u32, u32.Max);
}
public bool Examine()
{
    Init(out let left, out let right);
    let valid = left is not Err(_);
    if (right is not Err(_)) { return false; }
    return valid;
}
"""


def _replay(checked: CheckedElaboration, batch: rocq_cache.BatchChecker, required: str) -> None:
    module = elaborate.gallina_module_name(checked.module)
    names = solver_ledger.math_exports(checked.gallina)
    ensure(any(name.endswith(required) for name in names), f"missing {required} in {names}")
    rocq_cache.replay_gallina(
        checked.module, checked.gallina, "".join(f"Print Assumptions {module}.{name}.\n" for name in names),
        expected_reports=len(names), audit_module=module, batch=batch,
    )


def _verdicts() -> None:
    batch = rocq_cache.BatchChecker()
    graphs: list[loans.Graph] = []
    terms: list[str] = []
    programs: list[sync_lowering.LoweredModule] = []
    with parser.cached_build(TOOLS.parent) as compiled:
        for binding in (b"let", b"var"):
            source = _VERDICTS.replace(b"out let", b"out " + binding)
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree)
            terms.append(checked.gallina.replace(checked.source_sha256, ""))
            programs.append(sync_lowering.lower_module(source, tree, checked=checked))
            lowered = loans.lower_function(tree, "Examine")
            graphs.append(lowered.graph)
            events = [node.event for node in lowered.graph.nodes]
            for output in ("left", "right"):
                place = loans.Place(output)
                handles = [e.loan.name for e in events if isinstance(e, loans.Borrow) and e.loan.place == place
                           and e.loan.mode == "exclusive" and e.loan.scoped]
                ensure(len(handles) == 1, f"expected one scoped initialization loan for {output}: {events}")
                write, close, read = (loans.Access(place, "write", handles[0]), loans.Drop(handles[0]), loans.Access(place))
                ensure(events.index(write) < events.index(close) < events.index(read), f"output order: {events}")

            second = b"if (right is not Err(_)) { return false; }"
            for invalid, reason in (
                (source.replace(second, b""), "unexamined Result 'right'"),
                (source.replace(second, b"if (valid) { " + second + b" }"), "unexamined Result 'right'"),
                (source.replace(second, b"if (valid) { return valid; } " + second), "unexamined Result 'right'"),
                (source.replace(second, b"assert right is Err(_);"), "unexamined Result 'right'"),
                (source.replace(b"second = u32.CheckedAdd(1u32, u32.Max);", b"return;"), "before 'out' parameter 'second'"),
                (source.replace(b"right);", b"left);"), "'left' is already bound"),
                (source.replace(b"second)\n", b"second, bool condition)\n").replace(
                    b"right);", b"right, left is Ok(_));"), "unknown or forward name 'left'"),
                (source.replace(b"return valid;", b"Init(out left, out right); return valid;"),
                 "immutable binding 'left'" if binding == b"let" else "unexamined Result 'left'"),
                (source.replace(second, b"Init(out (left), out right); " + second),
                 "immutable binding 'left'" if binding == b"let" else "unexamined Result 'right'"),
            ):
                parsed = parser.parse_source(compiled, invalid, surface=True)
                with raises(HoldFastError, msg=f"accepted {invalid!r}") as failure:
                    elaborate.elaborate(invalid, parsed)
                ensure(reason in failure.exception.message, str(failure.exception))
            _replay(checked, batch, "_Examine")
    ensure(graphs[0] == graphs[1] and terms[0] == terms[1], "immutable output changed loan graph or checked term")
    ensure(programs[0].c_source == programs[1].c_source, "immutable output changed C code")
    sync_lowering.verify_lowered_c(programs[0], "int main(void) { return Examine() ? 0 : 1; }")
    batch.verify_all()


def _aggregate_verdicts() -> None:
    source = b"""module OutputRecord;
public record Pair(Result<u32, ArithmeticError> First, Result<u32, ArithmeticError> Second);
private Unit Init(out Pair pair) {
    pair = Pair(u32.CheckedAdd(1u32, 2u32), u32.CheckedAdd(1u32, u32.Max));
}
public bool Examine()
{
    Init(out let pair);
    let valid = pair.First is Ok(_);
    let failed = pair.Second is Err(_);
    return valid && failed;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        bad = source.replace(b"pair.Second is Err(_)", b"pair.First is Ok(_)")
        with raises(HoldFastError) as failure:
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
        ensure("unexamined Result 'pair.Second'" in failure.exception.message, str(failure.exception))


def cases() -> list[Case]:
    return [
        Case("inline output locals preserve verdict duties", _verdicts, lane="toolchain"),
        Case("inline output records preserve each field verdict", _aggregate_verdicts, lane="toolchain"),
    ]
