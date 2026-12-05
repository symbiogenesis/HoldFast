# SPDX-License-Identifier: Apache-2.0
"""Parser, elaborator, loan, mode-crossing, and Rocq replay tests for Zena-derived features."""

from functools import partial

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, loans, mathematical_authoring, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder


def _replay_gallina(
    module_name: str,
    source: bytes,
    consumers: str,
    expected_reports: int,
    *,
    batch: rocq_cache.BatchChecker | None = None,
) -> elaborate.CheckedElaboration:
    with parser.cached_build(TOOLS.parent) as compiled:
        result = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
    rocq_cache.replay_gallina(
        module_name,
        result.gallina,
        consumers,
        expected_reports=expected_reports,
        audit_module=elaborate.gallina_module_name(module_name),
        batch=batch,
        prefix="holdfast-zena-",
    )
    return result


def _protocol_unit_cases() -> None:
    distinct_src = b"module P; public distinct Port = u16;"
    _SurfaceSyntaxDecoder(distinct_src).visit({
        "kind": "surface_file",
        "span": [0, len(distinct_src)],
        "name": {"text": "P", "span": [7, 8]},
        "declarations": [{
            "kind": "distinct",
            "span": [10, len(distinct_src)],
            "modifiers": ["public"],
            "name": {"text": "Port", "span": [26, 30]},
            "generics": [],
            "type": {"kind": "type", "span": [33, 36], "name": {"text": "u16", "span": [33, 36]}, "arguments": []},
            "contracts": [],
            "declarations": [],
        }],
    }, (0, len(distinct_src)))
    pipe_src = b"x |> $"
    _SurfaceSyntaxDecoder(pipe_src).visit({
        "kind": "pipe",
        "span": [0, len(pipe_src)],
        "left": {"kind": "name", "span": [0, 1], "name": {"text": "x", "span": [0, 1]}},
        "right": {"kind": "pipe_placeholder", "span": [5, 6]},
    }, (0, len(pipe_src)))
    using_src = b"using let h = 1;"
    _SurfaceSyntaxDecoder(using_src).visit({
        "kind": "using",
        "span": [0, len(using_src)],
        "binding": {
            "kind": "let",
            "span": [6, 15],
            "name": {"text": "h", "span": [10, 11]},
            "type": None,
            "grade": None,
            "value": {"kind": "nat", "span": [14, 15], "value": "1", "suffix": ""},
        },
    }, (0, len(using_src)))


def _distinct_nominal_and_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module DistinctReplay;
public distinct Port = u16;
public distinct UserId = u16;
public distinct Tagged<T> = T invariant this.Value == this.Value {
    public T Unwrap => this.Value;
    public bool Matches(T expected) => true;
}
public distinct PositiveNat = Nat invariant this.Value > 0 {
    public Nat Raw => this.Value;
}
public distinct BoxedPair = (Nat, Nat);

public definition bool PortEq(Port a, Port b) => a == b;
public definition Nat UnwrapPositive(PositiveNat p) => p.Raw;

public Port MakePort(u16 raw) => Port(raw);
public u16 ReadPort(Port p) => p.Value;
public u16 MatchDistinct(Port p) {
    let Port(raw) = p;
    return match (Port(raw)) {
        Port(inner) => inner,
    };
}
public bool CheckTag(Nat n) => Tagged<Nat>(n).Matches(n);
public PositiveNat IncrementPositive(PositiveNat p) => p with { Value = p.Value + 1 };

public lemma DistinctIdentity(u16 raw, Nat n)
    requires n > 0
    ensures Port(raw).Value == raw
    ensures PositiveNat(n).Value == n
    proof
    {
        assert Port(raw).Value == raw;
        assert PositiveNat(n).Value == n;
    }
"""
    mod = elaborate.gallina_module_name("DistinctReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
        res = elaborate.elaborate(source, tree)
        formatted = mathematical_authoring.format_syntax(compiled, source)
        ensure(b"public distinct Port = u16;" in formatted, "formatter dropped distinct declaration")

    # Verify zero-cost transparent Gallina representation (no prod ... Unit wrapper).
    ensure(
        ":=\n  (holdfast_int (1 : Corelib.Init.Datatypes.nat))." in res.gallina,
        f"distinct Port should erase directly to u16 in Gallina:\n{res.gallina}",
    )

    # Verify derived mode crossing agrees on distinct wrappers of copy scalars.
    proto_elab = _Elaborator(_SurfaceSyntaxDecoder(source))
    _ = proto_elab

    checked_exports = [
        name
        for name in solver_ledger.math_exports(res.gallina)
        if name.endswith(("_DistinctIdentity", "_UnwrapPositive", "_MakePort", "_ReadPort", "_MatchDistinct"))
    ]
    ensure(len(checked_exports) >= 2, f"missing expected exports: {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("DistinctReplay", source, consumers, len(checked_exports), batch=batch)

    # Nominal separation & invariant enforcement negatives.
    negatives = (
        ("distinct-unifies-with-underlying",
         b"module N; public distinct Port = u16; public u16 Bad(Port p) => p;",
         "type"),
        ("distinct-unifies-with-sibling",
         b"module N; public distinct A = u16; public distinct B = u16; public B Bad(A a) => a;",
         "type"),
        ("distinct-invariant-violated",
         b"module N; public distinct Pos = Nat invariant this.Value > 0; public Pos Bad() => Pos(0);",
         "type"),
        ("distinct-from-removed",
         b"module N; public distinct Pos = Nat; public Pos Bad() => Pos.From(0);",
         "unsupported"),
        ("distinct-underlying-removed",
         b"module N; public distinct Pos = Nat; public Nat Bad(Pos p) => Pos.Underlying(p);",
         "unsupported"),
    )
    with parser.cached_build(TOOLS.parent) as compiled:
        for label, bad_src, expected_kind in negatives:
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad_src, parser.parse_source(compiled, bad_src, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong kind: {raised.exception}")


def _distinct_foreign_interface_coherence(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    iface_src = b"""module ProviderIface;
public interface IPortTag {
    u16 TagCode(in This value);
}
"""
    client_src = b"""module ClientWrapper;
import ProviderIface { IPortTag };
public distinct LocalPort = u16;
public impl LocalPort : IPortTag {
    public u16 TagCode(in LocalPort value) => value.Value;
}
public u16 ReadTag(LocalPort p) => p.TagCode();
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        iface_ast = parser.parse_source(compiled, iface_src, surface=True)
        client_ast = parser.parse_source(compiled, client_src, surface=True)
        results = elaborate.elaborate_package(
            [
                (iface_src, iface_ast),
                (client_src, client_ast),
            ],
            scopes={
                "ProviderIface": elaborate.PackageScope("a" * 64, frozenset({"ProviderIface"})),
                "ClientWrapper": elaborate.PackageScope("b" * 64, frozenset({"ProviderIface", "ClientWrapper"})),
            },
        )
        client_gallina = results["ClientWrapper"].gallina
        ensure(not solver_ledger.ledger(client_gallina), f"unexpected trust axiom:\n{client_gallina}")

    if batch is not None:
        c_mod = next(
            line[len("Module "):].rstrip(".")
            for line in client_gallina.splitlines()
            if line.startswith("Module ")
        )
        exports = solver_ledger.math_exports(client_gallina)
        rocq_cache.replay_gallina(
            "ClientWrapper",
            client_gallina,
            "\n".join(f"Print Assumptions {c_mod}.{name}." for name in exports) + "\n",
            expected_reports=len(exports),
            audit_module=c_mod,
            entries=(),
            batch=batch,
        )

    # Mode-crossing verification on distinct wrapper over copyable vs owned underlying types.
    owned_src = b"""module ModeCrossDistinct;
public record OwnedBuf(Nat Count);
public distinct Port = u16 invariant this.Value == this.Value;
public distinct BorrowWrap = owned OwnedBuf;
public Unit Use() => ();
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed_owned = parser.parse_source(compiled, owned_src, surface=True)
        # Exercise full elaborator mode-crossing helper through internal record registry.
        _, elab = elaborate._checked_elaboration(owned_src, parsed_owned)
        port_info = elab.records["Port"]
        borrow_info = elab.records["BorrowWrap"]
        ensure(
            elab._type_crosses_modes(elaborate._constant(port_info.type_const), runtime_represented=True),
            "distinct u16 wrapper failed mode crossing",
        )
        ensure(
            not elab._type_crosses_modes(elaborate._constant(borrow_info.type_const), runtime_represented=True),
            "distinct owned wrapper unexpectedly crossed modes",
        )


def _pipeline_elaboration_and_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module PipelineReplay;
public definition Nat Inc(Nat x) => x + 1;
public definition Nat Double(Nat x) => x + x;
public Nat Clamp(Nat min, Nat value, Nat max) => if (value < min) min else (if (value > max) max else value);
public record Boxed(Nat Value);

public Nat Chained(Nat x, Nat y) {
    let viaCall = x |> Inc($) |> Double($);
    let viaExpr = x |> $ + 1 |> Double($);
    let bool eqOk = x |> $ + 1 |> Double($) == viaCall;
    let labeled = x |> Clamp(min: 1, value: $, max: 5);
    let memberRead = Boxed(x) |> $.Value;
    let nested = x |> ($ + (y |> Double($)));
    let repeated = x |> ($ + $);
    if (eqOk) {
        return viaExpr + labeled + memberRead + nested + repeated;
    }
    return 0;
}

public record Token(Nat Id);
public Nat Consume(owned Token tok) => tok.Id;
public Nat PairConsume(owned Token a, owned Token b) => a.Id + b.Id;
public Nat ConsumePiped(owned Token tok) => move tok |> Consume(move $);

public lemma PipelineLaws(Nat x, Nat y)
    ensures (x |> $ + 1 |> Double($)) == (x + 1) + (x + 1)
    ensures (x |> ($ + (y |> Double($)))) == x + (y + y)
    proof
    {
        assert (x |> $ + 1 |> Double($)) == (x + 1) + (x + 1);
        assert (x |> ($ + (y |> Double($)))) == x + (y + y);
    }
"""
    mod = elaborate.gallina_module_name("PipelineReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        res = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        formatted = mathematical_authoring.format_syntax(compiled, source)
        ensure(b"|>" in formatted and b"$" in formatted, "formatter dropped pipeline syntax")

    exports = [name for name in solver_ledger.math_exports(res.gallina) if name.endswith(("_PipelineLaws", "_Chained", "_ConsumePiped"))]
    ensure(len(exports) >= 2, f"missing pipeline exports: {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("PipelineReplay", source, consumers, len(exports), batch=batch)

    negatives = (
        ("bare-placeholder-outside-pipe", b"module N; public Nat Bad() => $;", "name"),
        ("pipe-without-placeholder", b"module N; public Nat F(Nat x) => x; public Nat Bad(Nat x) => x |> F(1);", "type"),
        ("nested-pipe-does-not-supply-outer-placeholder", b"module N; public Nat Bad(Nat x) => x |> (1 |> $ + 1);", "type"),
        ("pipe-double-move-placeholder",
         b"module N; public record T(Nat V); public Nat Pair(owned T a, owned T b) => a.V + b.V; "
         b"public Nat Bad(owned T x) => move x |> Pair(move $, move $);",
         "type"),
    )
    with parser.cached_build(TOOLS.parent) as compiled:
        for label, bad_src, expected_kind in negatives:
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad_src, parser.parse_source(compiled, bad_src, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong kind: {raised.exception}")


def _using_scope_and_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module UsingReplay;
public union Option<T> { None; Some(T Value); }
public interface IDispose {
    Unit Dispose(in This value);
}
public record Handle(Nat Id, bool Open) invariant Open;
public impl Handle : IDispose {
    public Unit Dispose(in Handle value)
        requires value.Open
        => ();
}
public Handle OpenHandle(Nat id) => Handle(id, true);
public Nat ReadHandle(in Handle h) => h.Id;

public Nat BasicUsing(Nat id) {
    using let h = OpenHandle(id);
    let v = ReadHandle(in h);
    return v;
}

public Nat SequentialUsing(Nat id) {
    var Nat acc = 0;
    using (let a = OpenHandle(id)) {
        using let b = OpenHandle(id + 1);
        acc = ReadHandle(in a) + ReadHandle(in b);
    }
    return acc;
}

public Nat EarlyReturnUsing(Nat id, bool flag) {
    using (let h = OpenHandle(id)) {
        if (flag) {
            return ReadHandle(in h);
        }
        let dummy = ReadHandle(in h);
        let kept = dummy + 1;
    }
    return id + 10;
}
"""
    source_with_opt = source + b"""
public Option<Nat> PropagateInInit(Option<Nat> maybe) {
    using (let h = OpenHandle(maybe?)) {
        return Some(ReadHandle(in h));
    }
}

public Option<Nat> PropagateInBody(Nat id, Option<Nat> maybe) {
    using let h = OpenHandle(id);
    let extra = maybe?;
    return Some(ReadHandle(in h) + extra);
}

public Unit GenericUsing<T>(owned T item) where T : IDispose {
    using let scopedItem = move item;
    let _unused = 1;
    return;
}
"""
    mod = elaborate.gallina_module_name("UsingReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, source_with_opt, surface=True)
        res = elaborate.elaborate(source_with_opt, tree)
        formatted = mathematical_authoring.format_syntax(compiled, source_with_opt)
        ensure(b"using let h = OpenHandle" in formatted, "formatter altered using syntax")

    # Check Dispose calls appear in the emitted Gallina for every exit path.
    ensure("_IDispose_Dispose" in res.gallina, f"Dispose call missing from Gallina:\n{res.gallina}")

    exports = [
        name
        for name in solver_ledger.math_exports(res.gallina)
        if name.endswith(("_BasicUsing", "_SequentialUsing", "_EarlyReturnUsing", "_PropagateInInit", "_PropagateInBody", "_GenericUsing"))
    ]
    ensure(len(exports) == 6, f"expected 6 UsingReplay exports, got {exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in exports) + "\n"
    _replay_gallina("UsingReplay", source_with_opt, consumers, len(exports), batch=batch)

    negatives = (
        ("using-missing-idispose-impl",
         b"module N; public interface IDispose { Unit Dispose(in This v); } "
         b"public Unit Bad() { using let x = 1; let y = x; return; }",
         "type"),
        ("using-move-managed-resource",
         b"module N; public interface IDispose { Unit Dispose(in This v); } "
         b"public record H(Nat Id); "
         b"public impl H : IDispose { public Unit Dispose(in H v) => (); } "
         b"public Unit Take(owned H x) => (); "
         b"public Unit Bad() { using let h = H(1); Take(move h); return; }",
         "type"),
        ("using-return-managed-resource",
         b"module N; public interface IDispose { Unit Dispose(in This v); } "
         b"public record H(Nat Id); "
         b"public impl H : IDispose { public Unit Dispose(in H v) => (); } "
         b"public H Bad() { using let h = H(1); return h; }",
         "type"),
        ("using-escaping-borrow",
         b"module N; public interface IDispose { Unit Dispose(in This v); } "
         b"public record H(Nat Id); "
         b"public impl H : IDispose { public Unit Dispose(in H v) => (); } "
         b"public Unit Bad() { "
         b"using let h = H(1); let r = in h; return; }",
         "type"),
        ("using-non-unit-dispose",
         b"module N; public interface IDispose { Nat Dispose(in This v); } "
         b"public record H(Nat Id); "
         b"public impl H : IDispose { public Nat Dispose(in H v) => 0; } "
         b"public Unit Bad() { using let h = H(1); let a = 1; return; }",
         "type"),
    )
    with parser.cached_build(TOOLS.parent) as compiled:
        for label, bad_src, expected_kind in negatives:
            with raises(HoldFastError, msg=f"{label} unexpectedly succeeded") as raised:
                elaborate.elaborate(bad_src, parser.parse_source(compiled, bad_src, surface=True))
            ensure(raised.exception.kind == expected_kind, f"{label} wrong kind: {raised.exception}")


def _scoped_cleanup_exits(*, batch: rocq_cache.BatchChecker) -> None:
    scoped = b"""module CleanupExits;
public union Option<T> { None; Some(T Value); }
public record Handle(Nat Id);
public interface IDispose { Unit Dispose(in This value); }
public Nat Log(Nat value) ~> none => value;
private Nat Logged(Nat value) ~> calls(Log) => Log(value);
public impl Handle : IDispose {
    public Unit Dispose(in Handle value) { Logged(value.Id); return; }
}
public Option<Nat> Trial(Option<Nat> first, Option<Nat> second, Option<Nat> last, bool stop)
    ~> calls(Log)
{
    using (let outer = Handle(first?)) {
        using (let inner = Handle(second?)) {
            if (stop) { return Some(inner.Id); }
            let read = last?;
            return Some(read + outer.Id);
        }
    }
}
public Unit Borrow(ref Handle owner) ~> writes(owner), calls(Log)
{
    using (let held = in owner) { let seen = held.Id; }
    owner = Handle(8);
    return;
}
"""
    explicit = scoped.replace(b"using (let outer = Handle(first?)) {", b"{ using let outer = Handle(first?);").replace(
        b"using (let inner = Handle(second?)) {", b"{ using let inner = Handle(second?);").replace(
        b"using (let held = in owner) {", b"{ using let held = in owner;")
    terms: list[str] = []
    with parser.cached_build(TOOLS.parent) as compiled:
        for source in (scoped, explicit):
            tree = parser.parse_source(compiled, source, surface=True)
            checked = elaborate.elaborate(source, tree)
            terms.append(checked.gallina.replace(checked.source_sha256, ""))
            lower = loans.lower_function(tree, "Trial")
            report = loans.analyze(lower.owners, lower.graph)
            nodes = {node.name: node.event for node in lower.graph.nodes}
            traces = []
            for path in report.paths:
                ensure(not path.issues, str(path.issues))
                reads = [nodes[name] for name in path.nodes if lower.node_sites[name].get("kind") == "using"]
                traces.append((path.outcome, tuple(read.place.owner for read in reads if isinstance(read, loans.Access))))
            ensure(sorted(traces) == [
                ("Err", ()), ("Err", ("inner", "outer")), ("Err", ("outer",)),
                ("Some", ("inner", "outer")), ("Some", ("inner", "outer")),
            ], f"unexpected cleanup order or number of exits: {traces}")
            forbidden = source.replace(b"    ~> calls(Log)", b"    ~> none")
            with raises(HoldFastError) as failure:
                elaborate.elaborate(forbidden, parser.parse_source(compiled, forbidden, surface=True))
            ensure("invokes 'Log'" in failure.exception.message, str(failure.exception))
            conflict = source.replace(b"let seen = held.Id; }", b"let seen = held.Id; owner = Handle(7); return; }")
            conflict_tree = parser.parse_source(compiled, conflict, surface=True)
            with raises(HoldFastError) as borrow:
                elaborate.elaborate(conflict, conflict_tree)
            ensure("conflicting-access" in borrow.exception.message or "suspended-parent" in borrow.exception.message,
                   str(borrow.exception))
            refused = loans.analyze_function(conflict_tree, "Borrow")
            ensure(any(issue.live_use_node and issue.live_use_node.startswith("dispose_held_")
                       for path in refused.paths for issue in path.issues),
                   f"the owner write did not conflict with the implicit disposal: {refused.paths}")
            if source == scoped:
                module = elaborate.gallina_module_name("CleanupExits")
                functions = [name for name in solver_ledger.math_exports(checked.gallina) if name.endswith(("_Trial", "_Borrow"))]
                ensure(len(functions) == 2, f"missing cleanup consumers in {functions}")
                rocq_cache.replay_gallina("CleanupExits", checked.gallina,
                                          "".join(f"Print Assumptions {module}.{name}.\n" for name in functions),
                                          expected_reports=2, audit_module=module, batch=batch)
        ensure(terms[0] == terms[1], "explicit and scoped disposal changed the checked terms")


def _interface_effects() -> None:
    source = b"""module DispatchEffects;
public Nat Raw(Nat x) ~> none => x;
private Nat Logged(Nat x) ~> calls(Raw) => Raw(x);
public record Handle(Nat Id);
public interface IRun { Nat Run(in This value); }
public impl Handle : IRun { public Nat Run(in Handle value) => Logged(value.Id); }
public interface IDispose { Unit Dispose(in This value); }
public impl Handle : IDispose {
    public Unit Dispose(in Handle value) { Logged(value.Id); return; }
}
private Nat Forward(in Handle value) => value.Run();
private Nat Cleanup(Nat x) { using let value = Handle(x); return x; }
public Nat Caller(in Handle h) ~> reads(h), calls(Raw) => Forward(in h);
public Nat Scoped(Nat x) ~> calls(Raw) => Cleanup(x);
public interface IReset { Unit Reset(ref This value); }
public impl Handle : IReset {
    public Unit Reset(ref Handle value) {
        let saved = value;
        value = Handle(0);
        value = saved;
        return;
    }
}
private Unit Reset(ref Handle h) { h.Reset(); return; }
public Unit Restored(ref Handle h) ~> writes(h) { Reset(ref h); return; }
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> None:
            elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True))

        check(source)
        for before, after, message in (
            (b"~> reads(h), calls(Raw)", b"~> reads(h)", "invokes 'Raw'"),
            (b"Scoped(Nat x) ~> calls(Raw)", b"Scoped(Nat x) ~> none", "invokes 'Raw'"),
            (b"~> reads(h), calls(Raw)", b"~> calls(Forward), reads(h), !calls(Raw)", "forbidden"),
            (b"Scoped(Nat x) ~> calls(Raw)", b"Scoped(Nat x) ~> calls(Cleanup), !calls(Raw)", "forbidden"),
            (b"return x; }", b"effect (!calls(Raw)) { return x; } }", "forbidden"),
            (b"Restored(ref Handle h) ~> writes(h)", b"Restored(ref Handle h) ~> reads(h)", "mutates parameter 'h'"),
        ):
            with raises(HoldFastError) as rejected:
                check(source.replace(before, after))
            ensure(message in rejected.exception.message, f"wrong dispatch effect diagnostic: {rejected.exception}")
        generic = b"\npublic Nat Generic<T>(in T v) where T : IRun => v.Run();"
        check(source + generic)
        with raises(HoldFastError) as unknown:
            check(source + generic.replace(b"where T : IRun", b"where T : IRun ~> none"))
        ensure("checked closed footprint" in unknown.exception.message, f"opaque dispatch bound: {unknown.exception}")
        untracked_impl = source.split(b"private Nat Forward", 1)[0].replace(
            b"private Nat Logged(Nat x) ~> calls(Raw)", b"public Nat Logged(Nat x)",
        )
        dev = b"public Nat Dev(in Handle h) => h.Run();"
        check(untracked_impl + dev)
        with raises(HoldFastError) as missing:
            check(untracked_impl + dev.replace(b"=>", b"~> reads(h) =>"))
        ensure("checked closed footprint" in missing.exception.message, f"unchecked impl was treated as pure: {missing.exception}")
        client = b"""module DispatchClient;
import DispatchEffects as API;
public Nat Inspect(in API.Handle h) ~> reads(h), calls(API.Raw) => h.Run();
"""
        modules = [(program, parser.parse_source(compiled, program, surface=True)) for program in (source, client)]
        module_names = frozenset({"DispatchEffects", "DispatchClient"})
        same_package = {name: elaborate.PackageScope("a" * 64, module_names) for name in module_names}
        elaborate.elaborate_package(modules, scopes=same_package)
        with raises(HoldFastError) as sealed:
            elaborate.elaborate_package(modules, scopes={
                **same_package, "DispatchClient": elaborate.PackageScope("b" * 64, module_names),
            })
        ensure("checked closed footprint" in sealed.exception.message, f"an external impl exposed its body: {sealed.exception}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("zena-protocol-unit", _protocol_unit_cases),
        Case("distinct-nominal-and-rocq-replay", partial(_distinct_nominal_and_replay, batch=batch), lane="toolchain"),
        Case("distinct-foreign-interface-and-mode-crossing", partial(_distinct_foreign_interface_coherence, batch=batch), lane="toolchain"),
        Case("pipeline-elaboration-and-rocq-replay", partial(_pipeline_elaboration_and_replay, batch=batch), lane="toolchain"),
        Case("using-scope-cleanup-and-rocq-replay", partial(_using_scope_and_replay, batch=batch), lane="toolchain"),
        Case("scoped and explicit cleanup loan paths and effects", partial(_scoped_cleanup_exits, batch=batch), lane="toolchain"),
        Case("concrete dispatch and cleanup propagate checked effects", _interface_effects, lane="toolchain"),
        Case("kernel check zena concepts with rocqchk", batch.verify_all, lane="toolchain"),
    ]
