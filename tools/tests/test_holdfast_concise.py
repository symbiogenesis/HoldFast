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


_RUNTIME = b"""module ConciseRuntime;
public union State { Ready; Idle; Failed; }
public record Counts(u32 Low, u32 High) invariant Ordered: Low <= High;
public record Pair(Counts First, Counts Second);
public record Mark(byte Value, usize Slot, Span<byte> Log)
    invariant Log.CanRead && Log.CanWrite && Log.Length >= 3usize && Slot < Log.Length;
public interface IDispose { Unit Dispose(ref This token); }
public impl Mark : IDispose {
    public Unit Dispose(ref Mark token) {
        var dst = token.Log;
        dst[token.Slot] = token.Value;
        dst[2usize] = token.Value;
        return ();
    }
}
public Unit Restore(ref u32 scratch)
    ~> writes(scratch)
    ensures unchanged(scratch)
{
    let saved = scratch;
    scratch = 0u32;
    scratch = saved;
}
private u32 Score(State state) ~> none => match (state) {
    Ready or Idle => 2u32,
    Failed => 3u32,
};
private bool Usable(State state) ~> none => state is not Failed;
private u32 Add(u32 left, u32 right) ~> none => left.WrappingAdd(right);
public bool Cases()
    ensures result
    => Usable(Ready) && Usable(Idle) && !Usable(Failed) &&
        Score(Ready) == 2u32 && Score(Idle) == 2u32 && Score(Failed) == 3u32;
public u32 Observe(Span<byte> log, bool stop, bool ready)
    requires log.CanRead && log.CanWrite && log.Length >= 3usize
{
    let pair = Pair(Counts(1u32, 2u32), Counts(5u32, 6u32));
    let next = pair with { First.Low = 3u32, First.High = 4u32, Second.High = 7u32 };
    let choice = if (stop) Failed else if (ready) Ready else Idle;
    using (let outer = Mark(0xA1u8, 0usize, log)) {
        using (let inner = Mark(0xB2u8, 1usize, log)) {
            if (!Usable(choice)) { return Score(choice); }
        }
        let total = Add(Add(next.First.Low, next.First.High), Add(next.Second.Low, next.Second.High));
        return Add(total, Score(choice));
    }
}
"""

_EXPANDED = _RUNTIME.replace(
    b"unchanged(scratch)", b"scratch == old(scratch)",
).replace(b"Ready or Idle => 2u32", b"Ready => 2u32, Idle => 2u32").replace(
    b"state is not Failed", b"!(state is Failed)",
).replace(
    b"First.Low = 3u32, First.High = 4u32, Second.High = 7u32",
    b"First = pair.First with { Low = 3u32, High = 4u32 }, Second = pair.Second with { High = 7u32 }",
).replace(
    b"using (let outer = Mark(0xA1u8, 0usize, log)) {", b"{ using let outer = Mark(0xA1u8, 0usize, log);",
).replace(
    b"using (let inner = Mark(0xB2u8, 1usize, log)) {", b"{ using let inner = Mark(0xB2u8, 1usize, log);",
)

_DRIVER = r"""
int main(void) {
    unsigned int scratch = 123u;
    Restore(&scratch);
    if (scratch != 123u || !Cases()) return 1;
    for (int stop = 0; stop <= 1; ++stop) {
        for (int ready = 0; ready <= 1; ++ready) {
            unsigned char backing[4] = { 0, 0, 0, 0x34 };
            struct holdfast_span_byte log = {0UL, 0UL, 3UL, 1, 1, 1};
            unsigned int score = Observe(backing, &log, stop, ready);
            if (score != (stop ? 3u : 21u)) return 2;
            if (backing[0] != 0xA1 || backing[1] != 0xB2 || backing[2] != 0xA1 || backing[3] != 0x34) return 3;
        }
    }
    return 0;
}
"""


def _runtime() -> None:
    batch = rocq_cache.BatchChecker()
    traces: list[dict[str, tuple[loans.Event, ...]]] = []
    with parser.cached_build(TOOLS.parent) as compiled:
        for source in (_RUNTIME, _EXPANDED):
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree)
            graph = loans.lower_function(tree, "Observe")
            events = {node.name: node.event for node in graph.graph.nodes}
            report = loans.analyze(graph.owners, graph.graph)
            exits: dict[str, tuple[loans.Event, ...]] = {}
            for path in report.paths:
                ensure(not path.issues and not path.open_invariants, str(path))
                trace = tuple(events[name] for name in path.nodes if not isinstance(events[name], loans.Nop))
                prefix: tuple[loans.Access, ...] = (loans.Access(loans.Place("pair")),)
                if source == _EXPANDED:
                    prefix += tuple(loans.Access(loans.Place("pair", (field,))) for field in ("First", "Second"))
                ensure(trace[:len(prefix)] == prefix, f"wrong record receiver evaluation: {trace}")
                exits[path.outcome] = trace[len(prefix):]
            ensure(len(report.paths) == 2 and set(exits) == {"Score", "Add"}, str(report.paths))
            traces.append(exits)
            lowered = sync_lowering.lower_module(source, tree, checked=checked)
            sync_lowering.verify_lowered_c(lowered, _DRIVER)
            _replay(checked, batch, "_Restore_ensures_0")
            for old, new, reason in (
                (b"writes(scratch)", b"reads(scratch)", "mutates parameter 'scratch'"),
                (b"scratch = saved;", b"", "assertion could not be established"),
                (b"Low = 3u32", b"Low = 8u32", "Ordered"),
                (b"return Score(choice);", b"return inner;", "cannot return resource 'inner'"),
                (b"return Add(total", b"let expired = inner.Value; return Add(total", "unknown or forward name 'inner'"),
            ):
                invalid = source.replace(old, new)
                parsed = parser.parse_source(compiled, invalid, surface=True)
                with raises(HoldFastError) as failure:
                    elaborate.elaborate(invalid, parsed)
                ensure(reason in str(failure.exception), str(failure.exception))
    ensure(traces[0] == traces[1], f"cleanup or accesses changed after reconstruction: {traces}")
    batch.verify_all()


def cases() -> list[Case]:
    return [
        Case("inline output locals preserve verdict duties", _verdicts, lane="toolchain"),
        Case("inline output records preserve each field verdict", _aggregate_verdicts, lane="toolchain"),
        Case("concise runtime forms agree under C and kernel replay", _runtime, lane="toolchain"),
    ]
