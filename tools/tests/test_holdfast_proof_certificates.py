# SPDX-License-Identifier: Apache-2.0
"""Host and Rocq kernel replay tests for versioned e-graphs and order certificates."""

from functools import partial
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, proof_certificates, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_holes import AssertionGoalError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import _BOOL, _NAT, _apps, _Binding, _constant, _Term, _term
from toolchain.proof_certificates import (
    MAX_FINITE_CASE_COMBINATIONS,
    MAX_POLY_DEGREE,
    MAX_POLY_VARS,
    FiniteDomainCaseProver,
    FixedWidthIntOrderProver,
    NatPolynomialEqualityProver,
    PropositionalPrechecker,
    VersionedEGraph,
)


def _versioned_egraph_unit_cases() -> None:
    proto = _SurfaceSyntaxDecoder(b"module M;")
    elab = _Elaborator(proto)
    eg = VersionedEGraph(elab)
    a, b, c, d, e, g = (_constant(name) for name in ("a", "b", "c", "d", "e", "g"))
    f = _constant("f")
    # 5-step transitivity chain: a == b == c == d == e == g
    p_ab = _constant("p_ab")
    p_bc = _constant("p_bc")
    p_cd = _constant("p_cd")
    p_de = _constant("p_de")
    p_eg = _constant("p_eg")
    elab.constants["f"] = elaborate._Binding(f, elab.pi(_NAT, elab.pi(_NAT, _NAT)))
    for sym in (a, b, c, d, e, g):
        elab.constants[str(sym.value)] = elaborate._Binding(sym, _NAT)
    elab.constants["p_ab"] = elaborate._Binding(p_ab, _apps(_constant("Eq"), _NAT, a, b))
    elab.constants["p_bc"] = elaborate._Binding(p_bc, _apps(_constant("Eq"), _NAT, b, c))
    elab.constants["p_cd"] = elaborate._Binding(p_cd, _apps(_constant("Eq"), _NAT, c, d))
    elab.constants["p_de"] = elaborate._Binding(p_de, _apps(_constant("Eq"), _NAT, d, e))
    elab.constants["p_eg"] = elaborate._Binding(p_eg, _apps(_constant("Eq"), _NAT, e, g))

    ensure(eg.assert_equality(_NAT, a, b, p_ab), "failed to assert a == b")
    ensure(eg.assert_equality(_NAT, b, c, p_bc), "failed to assert b == c")
    ensure(eg.assert_equality(_NAT, c, d, p_cd), "failed to assert c == d")
    ensure(eg.assert_equality(_NAT, d, e, p_de), "failed to assert d == e")
    ensure(eg.assert_equality(_NAT, e, g, p_eg), "failed to assert e == g")
    proof_ag = eg.explain(_NAT, a, g)
    if proof_ag is None:
        raise AssertionError("5-step transitivity chain failed to reconstruct")
    ensure(elab.convertible(elab.infer(proof_ag), _apps(_constant("Eq"), _NAT, a, g)),
           "reconstructed 5-step proof has wrong type")

    # Push/pop version isolation: branch equality must not leak after pop_version().
    x, y = _constant("x"), _constant("y")
    elab.constants["x"] = elaborate._Binding(x, _NAT)
    elab.constants["y"] = elaborate._Binding(y, _NAT)
    p_xy = _constant("p_xy")
    elab.constants["p_xy"] = elaborate._Binding(p_xy, _apps(_constant("Eq"), _NAT, x, y))

    depth = eg.push_version()
    ensure(depth == 1, "expected version depth 1")
    ensure(eg.assert_equality(_NAT, x, y, p_xy), "failed to assert x == y in child version")
    ensure(eg.equivalent(_apps(f, a, x), _apps(f, g, y)),
           "multi-arg congruence failed inside child version")
    congr_proof = eg.explain(_NAT, _apps(f, a, x), _apps(f, g, y))
    if congr_proof is None:
        raise AssertionError("multi-arg congruence proof reconstruction failed")
    ensure(elab.convertible(elab.infer(congr_proof), _apps(_constant("Eq"), _NAT, _apps(f, a, x), _apps(f, g, y))),
           "reconstructed congruence proof has wrong type")
    eg.pop_version()

    ensure(not eg.equivalent(x, y), "child-version equality leaked across pop_version")
    ensure(not eg.equivalent(_apps(f, a, x), _apps(f, g, y)),
           "child-version congruence leaked across pop_version")
    ensure(eg.equivalent(a, g), "parent-version equality lost after pop_version")

    # Budget exhaustion check
    eg_small = VersionedEGraph(elab)
    eg_small.merge_count = 512
    ensure(not eg_small.assert_equality(_NAT, a, b, p_ab),
           "merge budget exhaustion was not refused")


def _replay_gallina(module_name: str, gallina: str, consumers: str, expected_reports: int, *,
                    batch: rocq_cache.BatchChecker | None = None) -> None:
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, f"proof certificates introduced solver-trust axioms:\n{gallina}")
    rocq_cache.replay_gallina(
        module_name,
        gallina,
        consumers,
        expected_reports=expected_reports,
        audit_module=elaborate.gallina_module_name(module_name),
        entries=entries,
        batch=batch,
        prefix="holdfast-cert-",
    )


def _egraph_congruence_and_branch_isolation(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module EGraphReplay;
public definition Nat StepF(Nat x) => x + 1;
public definition Nat Combine(Nat x, Nat y) => x + y;

public lemma LongChainAndMultiArg(Nat a, Nat b, Nat c, Nat d, Nat e, Nat g, Nat p, Nat q)
    requires a == b
    requires b == c
    requires c == d
    requires d == e
    requires e == g
    requires p == q
    ensures Combine(a, p) == Combine(g, q)
    proof
    {
        assert Combine(a, p) == Combine(g, q);
    }

public lemma NestedCongruence(Nat a, Nat b, Nat c, Nat d)
    requires a == b
    requires b == c
    requires StepF(c) == d
    ensures StepF(StepF(a)) == StepF(d)
    proof
    {
        assert StepF(StepF(a)) == StepF(d);
    }

public lemma Separate<T>(Fn(Nat) -> Nat observe, Nat i, Nat j, T fresh, T prior)
    requires observe(i) == 2
    requires 3 == observe(j)
    ensures (if (i == j) fresh else prior) == prior
    proof {}

public Nat ScopedBranch(Nat a, Nat b, Nat x, Nat y)
{
    if (a == b && x == y) {
        assert Combine(a, x) == Combine(b, y);
        return 1;
    } else {
        return 0;
    }
}
"""
    mod = elaborate.gallina_module_name("EGraphReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name or name.endswith(("_LongChainAndMultiArg", "_NestedCongruence", "_Separate"))
    ]
    ensure(len(checked_exports) == 4, f"expected 4 EGraph exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("EGraphReplay", gallina, consumers, 4, batch=batch)

    # Negative control: equality in `if` branch must not leak into `else` branch.
    leaked = source.replace(b"return 0;", b"assert Combine(a, x) == Combine(b, y);\n        return 0;")
    with parser.cached_build(TOOLS.parent) as compiled:
        with raises(HoldFastError, msg="branch equality leaked into else branch") as raised:
            elaborate.elaborate(leaked, parser.parse_source(compiled, leaked, surface=True))
        ensure(raised.exception.kind == "type", f"unexpected error kind: {raised.exception}")
        for bad in (
            source.replace(b"3 == observe(j)", b"2 == observe(j)"),
            source.replace(b"3 == observe(j)", b"3 == observe(j + 1)"),
            source.replace(b"fresh else prior", b"prior else fresh"),
        ):
            with raises(HoldFastError, msg="unjustified literal conflict") as refusal:
                elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))
            ensure(refusal.exception.kind == "type", str(refusal.exception))


def _weighted_nat_difference_logic(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module NatDiffReplay;
public Nat ChainedOffsets(Nat a, Nat b, Nat c)
{
    if (a + 2 <= b) {
        if (b + 1 <= c) {
            assert a + 3 <= c;
            assert a + 1 <= c;
        }
    }
    return c;
}

public Nat StrictToWeighted(Nat a, Nat b, Nat c)
{
    if (a < b && b < c) {
        assert a + 2 <= c;
        assert a + 1 < c;
    }
    return a;
}

public Nat ContradictoryNatBranch(Nat a, Nat b, Nat x)
{
    if (a + 2 <= b) {
        if (b <= a) {
            assert x == 0;
        }
    }
    return x;
}
"""
    mod = elaborate.gallina_module_name("NatDiffReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    assert_exports = [name for name in solver_ledger.math_exports(gallina) if "_assert_" in name]
    ensure(len(assert_exports) == 5, f"expected 5 Nat difference witnesses, got {assert_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in assert_exports) + "\n"
    _replay_gallina("NatDiffReplay", gallina, consumers, 5, batch=batch)

    for bad_old, bad_new in (
        (b"assert a + 3 <= c;", b"assert a + 4 <= c;"),
        (b"assert a + 1 < c;", b"assert a + 2 < c;"),
        (b"if (b <= a)", b"if (a <= b)"),
    ):
        bad = source.replace(bad_old, bad_new)
        with (
            parser.cached_build(TOOLS.parent) as compiled,
            raises(HoldFastError, msg=f"invalid Nat difference assertion accepted: {bad_new!r}"),
        ):
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))


def _nat_affine_capacity_certificates(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module NatAffineCapacity;
public Nat FillEnd(Nat offset, Nat count, Nat offsetLimit, Nat countLimit, Nat capacity) {
    if (countLimit < count) {
        return count;
    } else {
        if (offset < offsetLimit) {
            if (offsetLimit + countLimit <= capacity) {
                assert offset + count < capacity;
            }
        }
    }
    return count;
}

public Nat TwoFills(Nat used, Nat count, Nat limit, Nat capacity) {
    if (count < limit) {
        if (used + limit + limit <= capacity) {
            assert used + count + count + 1 < capacity;
        }
    }
    return used;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        with patch.object(proof_certificates, "MAX_NAT_AFFINE_PAIRS", 0), raises(AssertionGoalError) as exhausted:
            check(source)
        pending = exhausted.exception
        ensure(pending.kind == "limit" and pending.goal.status == "unresolved"
               and "0 pair combinations: offset + count < capacity" in pending.message,
               f"wrong pending affine assertion on exhaustion: {pending}")
        for original, replacement, assertion in (
            (b"assert offset + count < capacity;", b"assert offset + count + 1 < capacity;",
             b"assert offset + count + 1 < capacity;"),
            (b"    return used;", b"    assert used + count + count + 1 < capacity;\n    return used;",
             b"assert used + count + count + 1 < capacity;"),
        ):
            neighbor = source.replace(original, replacement)
            with raises(HoldFastError, msg=f"invalid Nat affine assertion accepted: {replacement!r}") as failure:
                check(neighbor)
            line = neighbor[:neighbor.rindex(assertion)].count(b"\n") + 1
            ensure(failure.exception.line == line and assertion[7:-1].decode() in failure.exception.message,
                   f"wrong affine assertion refusal: {failure.exception}")

    module = elaborate.gallina_module_name("NatAffineCapacity")
    consumers = []
    tampered = None
    for label, assertion, statement in (
        ("fill_end", b"assert offset + count < capacity;",
         "forall offset count offsetLimit countLimit capacity, Nat.ltb countLimit count = false -> "
         "Nat.ltb offset offsetLimit = true -> Nat.leb (offsetLimit + countLimit) capacity = true -> "
         "Nat.ltb (offset + count) capacity = true"),
        ("two_fills", b"assert used + count + count + 1 < capacity;",
         "forall used count limit capacity, Nat.ltb count limit = true -> "
         "Nat.leb (used + limit + limit) capacity = true -> Nat.ltb (used + count + count + 1) capacity = true"),
    ):
        start = source.index(assertion)
        end = start + len(assertion)
        [name] = [item for item in solver_ledger.math_exports(gallina)
                  if item.startswith(f"holdfast_assert_{start}_{end}_")]
        definition_start = gallina.index(f"Definition {name} :")
        definition_end = gallina.index(".\n", definition_start)
        definition = gallina[definition_start:definition_end]
        ensure("holdfast_affine_contra" in definition, f"the {label} witness did not use an affine certificate")
        if label == "two_fills":
            correct_scale = "holdfast_affine_scale (2 : Corelib.Init.Datatypes.nat)"
            wrong_scale = "holdfast_affine_scale (1 : Corelib.Init.Datatypes.nat)"
            ensure(correct_scale in definition, "the two-fills witness did not use weight two")
            changed_body = definition.replace(correct_scale, wrong_scale, 1)
            tampered = gallina[:definition_start] + changed_body + gallina[definition_end:]
        consumers.append(f"Example {label} : {statement} := {module}.{name}.\nPrint Assumptions {label}.\n")
    _replay_gallina("NatAffineCapacity", gallina, "".join(consumers), len(consumers), batch=batch)
    if tampered is None:
        raise AssertionError("missing affine certificate corruption control")
    with raises(AssertionError) as rejected:
        _replay_gallina("NatAffineCapacityTampered", tampered, "", 0, batch=batch)
    message = str(rejected.exception)
    ensure("rocq c failed:" in message and "expected to have type" in message,
           f"wrong Rocq refusal for the corrupt affine certificate: {message}")


def _natural_arithmetic(*, batch: rocq_cache.BatchChecker) -> None:
    source = (TOOLS.parent / "examples/arithmetic.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        for old, new in (
            (b"requires columns <= maxColumns", b"requires maxColumns <= columns"),
            (b"requires column < width", b"requires column <= width"),
            (b"requires width != 0", b"requires width >= 0"),
            (b"assert offset % width < width;", b"assert offset % width + 1 < width;"),
            (b"assert offset / width < rows;", b"assert offset / width + 1 < rows;"),
            (b"assert used + (capacity - used)", b"assert used + 1 + (capacity - used)"),
            (b"requires left + right == total", b"requires left + right >= total"),
            (b"requires capacity <= items", b""),
        ):
            ensure(old in source, f"missing arithmetic mutation: {old!r}")
            with raises(HoldFastError) as failure:
                check(source.replace(old, new))
            ensure(failure.exception.kind == "type", f"unexpected refusal for {new!r}: {failure.exception}")
        with patch.object(proof_certificates, "MAX_NAT_AFFINE_PAIRS", 0), raises(AssertionGoalError) as exhausted:
            check(source)
        ensure(exhausted.exception.kind == "limit" and "rows * columns" in exhausted.exception.message,
               f"lost the arithmetic goal on exhaustion: {exhausted.exception}")

    module = elaborate.gallina_module_name("Arithmetic")
    exports = solver_ledger.math_exports(gallina)
    ensure(len(exports) == 12, f"unexpected arithmetic exports: {exports}")
    consumers = "".join(f"Print Assumptions {module}.{name}.\n" for name in exports)
    for suffix, statement in (
        ("Offset_ensures_0", "forall r c rows w, Nat.ltb r rows = true -> Nat.ltb c w = true -> "
         "Nat.ltb (r * w + c) (rows * w) = true"),
        ("RecoverCoordinates", "forall r c w, holdfast_ne_nat w 0 = true -> Nat.ltb c w = true -> "
         "Nat.div (r * w + c) w = r"),
        ("RecoverCoordinates_ensures_1", "forall r c w, holdfast_ne_nat w 0 = true -> Nat.ltb c w = true -> "
         "Nat.modulo (r * w + c) w = c"),
    ):
        [name] = [item for item in exports if item.endswith("_" + suffix)]
        consumers += f"Example check_{suffix} : {statement} := {module}.{name}.\n"
    _replay_gallina("Arithmetic", gallina, f"Import {module}.\n" + consumers, len(exports), batch=batch)

    # Substitute zero for a symbolic scale without altering the theorem or its reflected identity.
    start = gallina.index("@holdfast_affine_scale holdfast_v") + len("@holdfast_affine_scale ")
    tampered = gallina[:start] + "(0 : nat)" + gallina[gallina.index(" ", start):]
    with raises(AssertionError) as rejected:
        _replay_gallina("BadProduct", tampered, "", 0, batch=batch)
    ensure("rocq c failed:" in str(rejected.exception) and "expected" in str(rejected.exception),
           f"wrong refusal for corrupt multiplication: {rejected.exception}")


def _arithmetic_scope(*, batch: rocq_cache.BatchChecker) -> None:
    provider = b"""module Bounds;
public theorem StrictScale(Nat a, Nat b, Nat width)
    requires a < b
    requires width != 0
    ensures a * width < b * width
proof { assert a * width < b * width; }
"""
    client = b"""module UseBounds;
import Bounds;
public theorem Specialize(Nat a, Nat b, Nat width)
    requires a < b
    requires width != 0
    ensures a * width < b * width
proof by Bounds.StrictScale(a, b, width);
"""
    scoped = b"""module Scope;
public Nat UseBranch(Nat a, Nat b, Nat width, Nat total) {
    if (a + b == total && a <= b) {
        assert a * width * 2 <= width * total;
    }
    if (a < b && width != 0) {
        assert b * width != a * width;
        assert a * width != b * width;
    }
    return total;
}
public lemma Witness(Nat a, Nat b)
    requires a < b
    ensures exists (Nat n) => a + a < n
proof by witness(b * 2);
public lemma UseBound(Nat a, Nat b, Nat k, type[Eq<bool>(a <= b, true)] h, type[Eq<Nat>(a, a)] other)
    ensures a * k <= b * k
proof by h;
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def parse(program: bytes) -> object:
            return parser.parse_source(compiled, program, surface=True)

        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parse(program)).gallina

        imported = elaborate.elaborate_package([(src, parse(src)) for src in (provider, client)])["UseBounds"].gallina
        ensure(imported.count("Module HoldFastAffine.") == 1, "missing or repeated imported arithmetic support")
        branches = check(scoped)
        for bad in (
            provider.replace(b"requires width != 0", b""),
            scoped.replace(b"return total;", b"assert a * width * 2 <= width * total; return total;"),
            scoped.replace(b"&& width != 0", b""),
            scoped.replace(b"witness(b * 2)", b"witness(a * 2)"),
            scoped.replace(b"proof by h;", b"proof by other;"),
        ):
            with raises(HoldFastError) as failure:
                check(bad)
            ensure(failure.exception.kind == "type", f"wrong scoped arithmetic refusal: {failure.exception}")

    for name, gallina in (("UseBounds", imported), ("Scope", branches)):
        module = "HoldFastPackage_" + name.encode("ascii").hex() if name == "UseBounds" else elaborate.gallina_module_name(name)
        names = solver_ledger.math_exports(gallina)
        consumers = "".join(f"Print Assumptions {module}.{item}.\n" for item in names)
        rocq_cache.replay_gallina(name, gallina, consumers, expected_reports=len(names), audit_module=module, batch=batch)


def _modular_limits() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module ModLimits;"))
    prover = proof_certificates.NatModularProver(elab)
    # (x^2 - y^2) / (x + y) needs both positive and negative witness terms.
    delta: proof_certificates._Poly = {(0, 0): 1, (1, 1): -1}
    divisor: proof_certificates._Poly = {(0,): 1, (1,): 1}
    ensure(prover._divide(delta.copy(), divisor) == {(0,): 1, (1,): -1}, "lost a signed factor")
    ensure(prover._divide(delta.copy(), {(): 2}) is None, "fractional quotient accepted")
    ensure(prover._divide(delta.copy(), {}) is None, "zero polynomial divisor accepted")
    with patch.object(proof_certificates, "MAX_POLY_TERMS", 1):
        ensure(prover._divide(delta.copy(), divisor) is None, "polynomial budget bypassed")
    x, y, d = (elab.fresh(_NAT) for _ in range(3))
    shared = d
    for _ in range(20):
        shared = _apps(_constant("+"), shared, shared)
    with patch.object(NatPolynomialEqualityProver, "_reflect", side_effect=AssertionError("expanded shared divisor")):
        ensure(prover._balance(x, y, shared) is None, "divisor budget bypassed")
    with patch.object(proof_certificates, "MAX_MODULAR_NODES", 1):
        lhs = _apps(_constant("%"), _apps(_constant("+"), x, _apps(_constant("*"), y, d)), d)
        rhs = _apps(_constant("%"), x, d)
        ensure(prover.prove(lhs, rhs, ()) is None, "modular traversal budget bypassed")


def _modular_congruence(*, batch: rocq_cache.BatchChecker) -> None:
    source = (TOOLS.parent / "examples/number_theory.hf").read_bytes()
    scoped = b"""module ModScope;
public lemma Divisible(Nat x, Nat k, Nat d)
    requires 0 < d
    requires 0 == x % d
    ensures 0 == (x * k) % d
proof { assert 0 == (x * k) % d; }
public Nat UseResidue(Nat a, Nat b, Nat d)
    requires d != 0
{
    if (a % d == b % d) {
        assert (a + a) % d == (2 * b) % d;
    }
    return a;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        local = check(scoped)
        for program, old, new in (
            (source, b"requires size != 0", b"requires size >= 0"),
            (source, b"size * turns", b"size * turns + 1"),
            (source, b"rows * width", b"rows * width + 1"),
            (source, b"requires a % modulus == b % modulus", b"requires a % 2 == b % 2"),
            (source, b"factor % modulus", b"factor % 2"),
            (source, b"% 4 == 1", b"% 4 == 5"),
            (source, b"(a * a) %", b"(a * a + 1) %"),
            (scoped, b"requires 0 == x % d", b"requires 0 == x % 2"),
            (scoped, b"return a;", b"assert (a + a) % d == (2 * b) % d; return a;"),
        ):
            ensure(old in program, f"missing modular mutation: {old!r}")
            changed = program.replace(old, new)
            with raises(HoldFastError) as failure:
                check(changed)
            error = failure.exception
            line = changed.splitlines()[error.line - 1]
            if old == b"requires size != 0":
                ensure(error.kind == "type" and b"% size" in line, f"wrong divisor refusal: {error}")
            else:
                site = b"ensures " if program == source else b"assert "
                ensure(site in line and error.kind in {"type", "limit"}, f"wrong refusal for {new!r}: {error}")

    for name, text in (("NumberTheory", gallina), ("ModScope", local)):
        module = elaborate.gallina_module_name(name)
        exports = solver_ledger.math_exports(text)
        consumers = "".join(f"Print Assumptions {module}.{item}.\n" for item in exports)
        if name == "NumberTheory":
            ensure(len(exports) == 7, f"unexpected number theory exports: {exports}")
            [squares] = [item for item in exports if item.endswith("_Squares")]
            consumers += (
                f"Import {module}.\nExample check_squares : forall a b, holdfast_ne_nat (a + b) 0 = true -> "
                f"Nat.modulo (a * a) (a + b) = Nat.modulo (b * b) (a + b) := {module}.{squares}.\n"
            )
        _replay_gallina(name, text, consumers, len(exports), batch=batch)

    # Change the left multiplier without changing the reflected polynomial identity.
    start = gallina.index("(0 : Corelib.Init.Datatypes.nat)", gallina.index("@HoldFastAffine.mod_balance ")) + 1
    tampered = gallina[:start] + "1" + gallina[start + 1:]
    with raises(AssertionError) as rejected:
        _replay_gallina("BadBalance", tampered, "", 0, batch=batch)
    ensure("rocq c failed:" in str(rejected.exception) and "expected" in str(rejected.exception),
           f"wrong refusal for corrupt modular proof: {rejected.exception}")


def _int_order_shared_guard() -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b"module Guard;"))
    x, y = elab.fresh(_constant("u16")), elab.fresh(_constant("u16"))
    for _ in range(12):
        x = _apps(_constant("int_add_u16"), x, x)
    guard = _apps(_constant("int_lt_u16"), x, y)
    fact = _Binding(_constant("h"), _apps(_constant("Eq"), _BOOL, guard, _term("bool", value=1)))
    # A lone comparison has no possible cycle start. Sorting its shared operands expands them as trees.
    with patch.object(_Term, "__repr__", side_effect=AssertionError("expanded irrelevant order nodes")):
        proof = FixedWidthIntOrderProver(elab).find_contradiction(_NAT, {}, (fact,))
    ensure(proof is None, "a consistent unsigned guard gave a contradiction")


def _fixed_int_order_certificates(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module IntOrderReplay;
public usize UsizeGuards(usize a, usize b, usize c)
{
    if (a <= b) {
        if (b < c) {
            assert a < c;
            assert a <= c;
        }
    }
    if (b < a) {
        return b;
    } else {
        assert a <= b;
        return a;
    }
}

public i32 SignedGuards(i32 x, i32 y, i32 z)
{
    if (x < y && y <= z) {
        assert x < z;
    }
    return x;
}

public usize ContradictoryUsizeBranch(usize a, usize b, usize z)
{
    if (a < b) {
        if (b <= a) {
            assert z == 0usize;
        }
    }
    return z;
}
"""
    mod = elaborate.gallina_module_name("IntOrderReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    assert_exports = [name for name in solver_ledger.math_exports(gallina) if "_assert_" in name]
    ensure(len(assert_exports) == 5, f"expected 5 integer order witnesses, got {assert_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in assert_exports) + "\n"
    _replay_gallina("IntOrderReplay", gallina, consumers, 5, batch=batch)

    for bad_old, bad_new in (
        (b"assert a <= b;", b"assert a < b;"),
        (b"assert x < z;", b"assert z < x;"),
        (b"if (b <= a)", b"if (a <= b)"),
    ):
        bad = source.replace(bad_old, bad_new)
        with (
            parser.cached_build(TOOLS.parent) as compiled,
            raises(HoldFastError, msg=f"invalid fixed-int assertion accepted: {bad_new!r}"),
        ):
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))


def _slotted_egraph_unit_cases() -> None:
    proto = _SurfaceSyntaxDecoder(b"module SlottedUnit;")
    elab = _Elaborator(proto)
    eg = VersionedEGraph(elab)
    a, b, c, d = (_constant(name) for name in ("a", "b", "c", "d"))
    f = _constant("f")
    ho_apply = _constant("ho_apply")
    fn_ty = elab.pi(_NAT, _NAT)
    elab.constants["f"] = elaborate._Binding(f, elab.pi(_NAT, fn_ty))
    elab.constants["ho_apply"] = elaborate._Binding(ho_apply, elab.pi(fn_ty, fn_ty))
    for sym in (a, b, c, d):
        elab.constants[str(sym.value)] = elaborate._Binding(sym, _NAT)
    p_ab = _constant("p_ab")
    p_cd = _constant("p_cd")
    elab.constants["p_ab"] = elaborate._Binding(p_ab, _apps(_constant("Eq"), _NAT, a, b))
    elab.constants["p_cd"] = elaborate._Binding(p_cd, _apps(_constant("Eq"), _NAT, c, d))

    # Distinct binder variable IDs with structurally identical bodies: alpha-equivalence.
    x = elab.fresh(_NAT)
    y = elab.fresh(_NAT)
    u = elab.fresh(_NAT)
    v = elab.fresh(_NAT)
    lam_alpha_1 = _term("lam", _NAT, _apps(f, x, _term("nat", value=1)), value=x.value)
    lam_alpha_2 = _term("lam", _NAT, _apps(f, y, _term("nat", value=1)), value=y.value)
    ensure(eg.equivalent(lam_alpha_1, lam_alpha_2), "alpha-equivalent lambdas did not merge in slotted e-graph")
    alpha_proof = eg.explain(fn_ty, lam_alpha_1, lam_alpha_2)
    if alpha_proof is None:
        raise AssertionError("alpha-equivalence proof synthesis failed")
    ensure(
        elab.convertible(elab.infer(alpha_proof), _apps(_constant("Eq"), fn_ty, lam_alpha_1, lam_alpha_2)),
        "alpha-equivalence proof has wrong type",
    )

    # Binder-crossing congruence without funext, isolated inside a push_version/pop_version scope.
    lam_a = _term("lam", _NAT, _apps(f, x, a), value=x.value)
    lam_b = _term("lam", _NAT, _apps(f, y, b), value=y.value)
    ensure(not eg.equivalent(lam_a, lam_b), "unrelated hole lambdas merged prematurely")

    nested_a = _term("lam", _NAT, _term("lam", _NAT, _apps(f, _apps(f, x, y), a), value=y.value), value=x.value)
    nested_b = _term("lam", _NAT, _term("lam", _NAT, _apps(f, _apps(f, u, v), b), value=v.value), value=u.value)
    nested_ty = elab.pi(_NAT, fn_ty)

    depth = eg.push_version()
    ensure(depth == 1, f"expected depth 1, got {depth}")
    ensure(eg.assert_equality(_NAT, a, b, p_ab), "failed to assert a == b in slotted child version")
    ensure(eg.assert_equality(_NAT, c, d, p_cd), "failed to assert c == d in slotted child version")

    ensure(eg.equivalent(lam_a, lam_b), "binder-crossing congruence failed under slotted lambdas")
    lam_proof = eg.explain(fn_ty, lam_a, lam_b)
    if lam_proof is None:
        raise AssertionError("binder-crossing lambda congruence failed to synthesize proof")
    ensure(
        elab.convertible(elab.infer(lam_proof), _apps(_constant("Eq"), fn_ty, lam_a, lam_b)),
        "binder-crossing lambda congruence proof has wrong type",
    )

    ensure(eg.equivalent(nested_a, nested_b), "nested slotted binder congruence failed")
    nested_proof = eg.explain(nested_ty, nested_a, nested_b)
    if nested_proof is None:
        raise AssertionError("nested slotted binder proof failed")
    ensure(
        elab.convertible(elab.infer(nested_proof), _apps(_constant("Eq"), nested_ty, nested_a, nested_b)),
        "nested slotted binder proof has wrong type",
    )

    outer_l = _apps(ho_apply, lam_a, c)
    outer_r = _apps(ho_apply, lam_b, d)
    ensure(eg.equivalent(outer_l, outer_r), "higher-order congruence with slotted lambda arg failed")
    outer_proof = eg.explain(_NAT, outer_l, outer_r)
    if outer_proof is None:
        raise AssertionError("higher-order slotted congruence proof synthesis failed")
    ensure(
        elab.convertible(elab.infer(outer_proof), _apps(_constant("Eq"), _NAT, outer_l, outer_r)),
        "higher-order slotted congruence proof has wrong type",
    )

    # Capture control: keep (fun x => f x x) distinct from (fun y => f y x).
    lam_diag = _term("lam", _NAT, _apps(f, x, x), value=x.value)
    lam_free = _term("lam", _NAT, _apps(f, y, x), value=y.value)
    ensure(not eg.equivalent(lam_diag, lam_free), "slotted e-graph conflated bound slot with free variable")

    eg.pop_version()
    ensure(not eg.equivalent(lam_a, lam_b), "slotted lambda congruence leaked across pop_version")
    ensure(eg.equivalent(lam_alpha_1, lam_alpha_2), "alpha-equivalence lost after pop_version")


def _slotted_egraph_and_int_congruence(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module SlottedIntReplay;
public definition Nat Combine(Nat x, Nat y) => x + y;
public definition Nat ApplyNat(Fn(Nat x) -> Nat f, Nat z) => f(z);
public definition usize MixUsize(usize x, usize y) => x;
public definition bool FlipBool(bool b) => !b;

public lemma HigherOrderLambdaCongr(Nat a, Nat b, Nat c, Nat d)
    requires a == b
    requires c == d
    ensures ApplyNat(Fn(Nat x) -> Nat => Combine(x, a), c)
         == ApplyNat(Fn(Nat y) -> Nat => Combine(y, b), d)
    proof
    {
        assert ApplyNat(Fn(Nat x) -> Nat => Combine(x, a), c)
            == ApplyNat(Fn(Nat y) -> Nat => Combine(y, b), d);
    }

public usize ScopedIntAndBoolCongr(usize a, usize b, usize c, usize p, usize q, bool f1, bool f2, bool f3)
{
    if (a == b && b == c && p == q) {
        assert MixUsize(a, p) == MixUsize(c, q);
    } else {
        return a;
    }
    if (f1 == f2 && f2 == f3) {
        assert FlipBool(f1) == FlipBool(f3);
        return a;
    } else {
        return b;
    }
}
"""
    mod = elaborate.gallina_module_name("SlottedIntReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name or name.endswith("_HigherOrderLambdaCongr")
    ]
    ensure(len(checked_exports) == 3, f"expected 3 slotted/int e-graph exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("SlottedIntReplay", gallina, consumers, 3, batch=batch)

    leaked = source.replace(b"return a;\n    } else {\n        return b;", b"return a;\n    } else {\n        assert FlipBool(f1) == FlipBool(f3);\n        return b;")
    with (
        parser.cached_build(TOOLS.parent) as compiled,
        raises(HoldFastError, msg="bool branch equality leaked into else branch"),
    ):
        elaborate.elaborate(leaked, parser.parse_source(compiled, leaked, surface=True))


def _assert_by_slotted_egraph_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module AssertBySlottedReplay;
public definition Nat Combine(Nat x, Nat y) => x + y;
public definition u32 Bump(u32 x) => x;

public lemma BridgeNat(Nat x, Nat y)
    requires x == y
    ensures x == y
    proof
    {
        assert x == y;
    }

public lemma BridgeU32(u32 a, u32 b)
    requires a == b
    ensures a == b
    proof
    {
        assert a == b;
    }

public lemma ByLambdaCongrAndTrans(Nat a, Nat b, Nat c)
    requires a == b
    requires b == c
    ensures (Fn(Nat x) -> Nat => Combine(x, a)) == (Fn(Nat y) -> Nat => Combine(y, c))
    proof
    {
        assert (Fn(Nat x) -> Nat => Combine(x, a)) == (Fn(Nat y) -> Nat => Combine(y, c))
            by BridgeNat(b, c);
    }

public lemma ByU32LiftAndCongr(u32 x, u32 y, u32 z)
    requires x == y
    requires y == z
    ensures Bump(x) == Bump(z)
    proof
    {
        assert Bump(x) == Bump(z) by BridgeU32(y, z);
    }

public u32 FnAssertByEGraph(u32 x, u32 y, u32 z)
{
    if (x == y && y == z) {
        assert Bump(x) == Bump(z) by BridgeU32(y, z);
        return x;
    } else {
        return z;
    }
}
"""
    mod = elaborate.gallina_module_name("AssertBySlottedReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if name.endswith(("_ByLambdaCongrAndTrans", "_ByU32LiftAndCongr")) or "_assert_" in name
    ]
    ensure(len(checked_exports) >= 3, f"expected >= 3 assert-by egraph exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("AssertBySlottedReplay", gallina, consumers, len(checked_exports), batch=batch)


def _mizar_unit_limits() -> None:
    proto = _SurfaceSyntaxDecoder(b"module MizarLimits;")
    elab = _Elaborator(proto)
    poly = NatPolynomialEqualityProver(elab)

    # Exceeding MAX_POLY_VARS must fail closed cleanly (return None).
    many_l = _term("nat", value=0)
    many_r = _term("nat", value=0)
    for idx in range(MAX_POLY_VARS + 2):
        sym = _constant(f"v_{idx}")
        elab.constants[f"v_{idx}"] = elaborate._Binding(sym, _NAT)
        many_l = _apps(_constant("+"), many_l, sym)
        many_r = _apps(_constant("+"), sym, many_r)
    ensure(poly.prove_equal(many_l, many_r) is None, "NatPolynomialEqualityProver accepted expression past MAX_POLY_VARS")

    # Exceeding MAX_POLY_DEGREE must fail closed cleanly (return None).
    x = _constant("v_0")
    high_deg = x
    for _ in range(MAX_POLY_DEGREE + 1):
        high_deg = _apps(_constant("*"), high_deg, x)
    ensure(poly.prove_equal(high_deg, high_deg) is not None, "identical high-degree reflexive check should use Refl")
    ensure(
        poly.prove_equal(_apps(_constant("+"), high_deg, _term("nat", value=0)), high_deg) is None,
        "NatPolynomialEqualityProver accepted polynomial past MAX_POLY_DEGREE",
    )

    # PropositionalPrechecker tableau refuses tautologies above MAX_PRECHECKER_ATOMS (5).
    pre = PropositionalPrechecker(elab)
    atoms = [_constant(f"b_{i}") for i in range(6)]
    for i, atom in enumerate(atoms):
        elab.constants[f"b_{i}"] = elaborate._Binding(atom, _BOOL)
    big_taut = _apps(_constant("||"), atoms[0], _apps(_constant("!"), atoms[0]))
    for atom in atoms[1:]:
        big_taut = _apps(_constant("||"), big_taut, _apps(_constant("||"), atom, _apps(_constant("!"), atom)))
    big_goal = _apps(_constant("Eq"), _BOOL, big_taut, _term("bool", value=1))
    ensure(pre.prove(big_goal, ()) is None, "PropositionalPrechecker tableau accepted > 5 atoms")

    # Unit propagation still works with > 5 distinct atoms when forward-chaining suffices.
    facts: list[_Binding] = []
    p0 = _constant("p_0")
    elab.constants["p_0"] = elaborate._Binding(p0, _BOOL)
    facts.append(_Binding(p0, _apps(_constant("Eq"), _BOOL, atoms[0], _term("bool", value=1))))
    for i in range(5):
        imp_term = _apps(_constant("==>"), atoms[i], atoms[i + 1])
        h_name = f"imp_{i}"
        elab.constants[h_name] = elaborate._Binding(
            _constant(h_name), _apps(_constant("Eq"), _BOOL, imp_term, _term("bool", value=1)),
        )
        facts.append(_Binding(_constant(h_name), elab.constants[h_name].type))
    target_goal = _apps(_constant("Eq"), _BOOL, atoms[5], _term("bool", value=1))
    prop_proof = pre.prove(target_goal, tuple(facts))
    ensure(prop_proof is not None, "PropositionalPrechecker unit propagation failed on 6-atom chain")


def _mizar_equalizer_nat_poly_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module MizarNatPolyReplay;
public definition Nat StepF(Nat x) => x + 1;

public lemma PolyIdentities(Nat a, Nat b, Nat c)
    ensures (a + b) * (c + 1) + 0 == c * b + a * c + b + a
    proof
    {
        assert a + b == b + a;
        assert (a + b) * (c + 1) + 0 == c * b + a * c + b + a;
        assert (a + b) * (a + b) == a * a + 2 * a * b + b * b;
        assert Succ(a + b) == b + 1 + a;
    }

public lemma PolyModEGraph(Nat a, Nat b, Nat c)
    requires a == b
    ensures StepF((a + c) * 2) == StepF(2 * c + b + b)
    proof
    {
        assert StepF((a + c) * 2) == StepF(2 * c + b + b);
    }

public Nat InlinePolyBranch(Nat a, Nat b, Nat c)
{
    if (a == b) {
        assert StepF((a + c) * 2) == StepF(2 * c + b + b);
        return 1;
    } else {
        return 0;
    }
}
"""
    mod = elaborate.gallina_module_name("MizarNatPolyReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name or name.endswith(("_PolyIdentities", "_PolyModEGraph"))
    ]
    ensure(len(checked_exports) == 3, f"expected 3 Nat poly equalizer exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("MizarNatPolyReplay", gallina, consumers, 3, batch=batch)

    for bad_old, bad_new in (
        (b"assert a + b == b + a;", b"assert a + b == a + c;"),
        (b"assert (a + b) * (a + b) == a * a + 2 * a * b + b * b;", b"assert (a + b) * c == a * c + b;"),
        (b"return 0;", b"assert StepF((a + c) * 2) == StepF(2 * c + b + b);\n        return 0;"),
    ):
        bad = source.replace(bad_old, bad_new)
        with (
            parser.cached_build(TOOLS.parent) as compiled,
            raises(HoldFastError, msg=f"invalid Nat polynomial assertion accepted: {bad_new!r}"),
        ):
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))


def _mizar_equalizer_properties_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module MizarPropertiesReplay;
public definition bool FlipBool(bool b) => !b;
public definition usize MixUsize(usize x, usize y) => x & y;

public lemma BoolAndIntProperties(bool b, bool c, u32 x, u32 y, u32 z, usize u, usize v, usize w, usize k)
    requires x <= 100u32
    requires y <= 100u32
    requires z <= 100u32
    ensures MixUsize(u & v, w | k) == MixUsize(v & u, k | w)
    proof
    {
        assert !(!b) == b;
        assert FlipBool(!(!b)) == FlipBool(b);
        assert ~(~x) == x;
        assert (b && b) == b;
        assert (c || c) == c;
        assert (x & x) == x;
        assert (y | y) == y;
        assert ((x + y) + z) == (z + (x + y));
        assert ((x ^ y) ^ z) == (z ^ (y ^ x));
        assert (x ^ x) == 0u32;
        assert (x ^ 0u32) == x;
        assert (x + 0u32) == x;
        assert (x & 0u32) == 0u32;
        assert (x | 0u32) == x;
        assert (b && true) == b;
        assert (b || false) == b;
        assert MixUsize(u & v, w | k) == MixUsize(v & u, k | w);
    }
"""
    mod = elaborate.gallina_module_name("MizarPropertiesReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name or name.endswith("_BoolAndIntProperties")
    ]
    ensure(len(checked_exports) == 1, f"expected 1 equalizer property export, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("MizarPropertiesReplay", gallina, consumers, 1, batch=batch)

    for bad_old, bad_new in (
        (b"assert (x ^ x) == 0u32;", b"assert (x ^ y) == 0u32;"),
        (b"assert (x + 0u32) == x;", b"assert (x + 1u32) == x;"),
        (b"assert !(!b) == b;", b"assert !b == b;"),
    ):
        bad = source.replace(bad_old, bad_new)
        with (
            parser.cached_build(TOOLS.parent) as compiled,
            raises(HoldFastError, msg=f"invalid property/reduction assertion accepted: {bad_new!r}"),
        ):
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))


def _mizar_prechecker_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module MizarPrecheckerReplay;
public lemma NaturalDeductionRules(bool p, bool q, bool r)
    requires p == true ==> q == true
    requires (q ==> r) == true
    requires p == true
    ensures r == true
    proof
    {
        assert q;
        assert r;
        assert p || r;
    }

public lemma ModusTollensAndSyllogism(bool p, bool q, bool s)
    requires p == true ==> q == true
    requires (p || s) == true
    requires !q == true
    ensures s == true
    proof
    {
        assert !p;
        assert s;
    }

public lemma TautologiesAndDeMorgan(bool p, bool q)
    ensures !(p && q) == (!p || !q)
    proof
    {
        assert p || !p;
        assert !(p && !p);
        assert (p ==> q) ==> (!q ==> !p);
        assert !(p && q) == (!p || !q);
    }

public Nat ContradictionBranches(bool p, Nat a, Nat b, Nat c, Nat x)
{
    if (p && !p) {
        assert x == 0;
        return 0;
    }
    if (a == b) {
        if (a != b) {
            assert x == 0;
            return 0;
        }
    }
    if (a == b && b == c) {
        if (a != c) {
            assert x == 0;
            return 0;
        }
    }
    return x;
}
"""
    mod = elaborate.gallina_module_name("MizarPrecheckerReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name
        or name.endswith(("_NaturalDeductionRules", "_ModusTollensAndSyllogism", "_TautologiesAndDeMorgan"))
    ]
    ensure(len(checked_exports) == 6, f"expected 6 prechecker exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("MizarPrecheckerReplay", gallina, consumers, 6, batch=batch)

    for bad_old, bad_new in (
        (b"requires p == true ==> q == true\n    requires (q ==> r) == true\n    requires p == true\n    ensures r == true",
         b"requires p == true ==> q == true\n    requires q == true\n    ensures p == true"),
        (b"assert !p;\n        assert s;", b"assert p;"),
        (b"if (a != b) {", b"if (a != c) {"),
    ):
        bad = source.replace(bad_old, bad_new)
        with (
            parser.cached_build(TOOLS.parent) as compiled,
            raises(HoldFastError, msg=f"invalid prechecker assertion accepted: {bad_new!r}"),
        ):
            elaborate.elaborate(bad, parser.parse_source(compiled, bad, surface=True))


def _mizar_multi_by_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module MizarMultiByReplay;
public definition Nat Combine(Nat x, Nat y) => x + y;

public lemma BridgeNat(Nat x, Nat y)
    requires x == y
    ensures x == y
    proof
    {
        assert x == y;
    }

public lemma StepImp(bool a, bool b)
    requires a == true ==> b == true
    ensures a == true ==> b == true
    proof
    {
        assert b;
    }

public lemma FactTrue(bool a)
    requires a == true
    ensures a == true
    proof
    {
        assert a;
    }

public lemma MultiFactByEq(Nat a, Nat b, Nat c, Nat x, Nat z)
    requires a == b
    requires b == c
    requires x == z
    ensures Combine(a, x) == Combine(c, z)
    proof
    {
        assert Combine(a, x) == Combine(c, z) by (BridgeNat(a, b), BridgeNat(b, c), BridgeNat(x, z));
    }

public lemma MultiFactByProp(bool p, bool q, bool r)
    requires p == true ==> q == true
    requires q == true ==> r == true
    requires p == true
    ensures r == true
    proof
    {
        assert r by (StepImp(p, q), StepImp(q, r), FactTrue(p));
    }
"""
    mod = elaborate.gallina_module_name("MizarMultiByReplay")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
    checked_exports = [
        name
        for name in solver_ledger.math_exports(gallina)
        if "_assert_" in name or name.endswith(("_MultiFactByEq", "_MultiFactByProp"))
    ]
    ensure(len(checked_exports) == 2, f"expected 2 multi-by exports, got {checked_exports}")
    consumers = "\n".join(f"Print Assumptions {mod}.{name}." for name in checked_exports) + "\n"
    _replay_gallina("MizarMultiByReplay", gallina, consumers, 2, batch=batch)

    bad_unlinked = source.replace(
        b"public lemma MultiFactByEq(Nat a, Nat b, Nat c, Nat x, Nat z)",
        b"public lemma MultiFactByEq(Nat a, Nat b, Nat c, Nat x, Nat z, Nat w)",
    ).replace(
        b"ensures Combine(a, x) == Combine(c, z)",
        b"ensures Combine(a, x) == Combine(c, w)",
    ).replace(
        b"assert Combine(a, x) == Combine(c, z)",
        b"assert Combine(a, x) == Combine(c, w)",
    )
    with (
        parser.cached_build(TOOLS.parent) as compiled,
        raises(HoldFastError, msg="insufficient multi-fact by tuple was accepted"),
    ):
        elaborate.elaborate(bad_unlinked, parser.parse_source(compiled, bad_unlinked, surface=True))

    bad_nonprop = source.replace(
        b"by (BridgeNat(a, b), BridgeNat(b, c), BridgeNat(x, z));",
        b"by (BridgeNat(a, b), 42);",
    )
    with (
        parser.cached_build(TOOLS.parent) as compiled,
        raises(HoldFastError, msg="non-proposition in multi-fact by tuple was accepted") as raised,
    ):
        elaborate.elaborate(bad_nonprop, parser.parse_source(compiled, bad_nonprop, surface=True))
    ensure(raised.exception.kind == "type", f"unexpected error kind: {raised.exception}")


def _affine_sum_shape() -> None:
    def depth(proof: _Term) -> int:
        head, args = _Elaborator.spine(proof)
        if head != _constant("holdfast_affine_add"):
            leaves.append(proof)
            return 0
        return 1 + max(depth(args[-2]), depth(args[-1]))

    zero = _term("nat", value=0)
    inputs = []
    for size in range(1, proof_certificates._MAX_AFFINE_INPUTS + 1):
        inputs.append(proof_certificates._AffineInput(zero, zero, zero, zero, _constant(f"p{size}")))
        result = proof_certificates.NatAffineProver._combine_balanced(inputs)
        leaves: list[_Term] = []
        ensure(depth(result.proof) == (size - 1).bit_length(), f"unbalanced sum of {size} premises")
        ensure(leaves == [item.proof for item in inputs], f"lost or repeated premise at size {size}")


def _nat_affine_div_cut_certificates(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module NatAffineDivCut;
public Nat ParityContra(Nat i, Nat n) {
    if (2 * i <= 2 * n + 1) {
        if (2 * n + 1 <= 2 * i) {
            assert i + 1 <= n;
        }
    }
    return i;
}

public Nat DivRound(Nat k, Nat i, Nat n) {
    if (2 * i <= 2 * n + 1) {
        if (2 * k <= 2 * i + 1) {
            assert k <= n;
        }
    }
    return k;
}

public Nat Align8(Nat c, Nat a, Nat b) {
    if (8 * a <= 8 * b + 7) {
        if (8 * c <= 8 * a + 7) {
            assert c <= b;
        }
    }
    return c;
}

public Nat BalancedSum(Nat a, Nat b, Nat c, Nat d, Nat e, Nat f) {
    if (a <= b) {
        if (c <= d) {
            if (e <= f) {
                assert a + c + e <= b + d + f;
            }
        }
    }
    return a;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        # The rational pass spends four pairs on ParityContra. The integer
        # proof needs additional pairs from the same assertion budget.
        with patch.object(proof_certificates, "MAX_NAT_AFFINE_PAIRS", 4), raises(AssertionGoalError) as exhausted:
            check(source)
        pending = exhausted.exception
        ensure(pending.kind == "limit" and pending.goal.status == "unresolved"
               and "4 pair combinations: i + 1 <= n" in pending.message,
               f"integer cuts exceeded the shared affine search budget: {pending}")
        bad = b"""module NatAffineDivCutBad;
public Nat TooLoose(Nat i, Nat n) {
    if (2 * i <= 2 * n + 2) {
        assert i <= n;
    }
    return i;
}
"""
        with raises(HoldFastError, msg="2 * i <= 2 * n + 2 must not prove i <= n"):
            check(bad)
        # No row admits a rounding cut. Retrying would spend the two
        # combinations a second time and mask this failure as exhaustion.
        with patch.object(proof_certificates, "MAX_NAT_AFFINE_PAIRS", 2), raises(AssertionGoalError) as loose:
            check(bad)
        ensure(loose.exception.kind == "type", f"redundant affine retry: {loose.exception}")

    module = elaborate.gallina_module_name("NatAffineDivCut")
    consumers = []
    tampered = None
    for label, assertion, statement in (
        ("parity_contra", b"assert i + 1 <= n;",
         "forall i n, Nat.leb (2 * i) (2 * n + 1) = true -> Nat.leb (2 * n + 1) (2 * i) = true -> "
         "Nat.leb (i + 1) n = true"),
        ("div_round", b"assert k <= n;",
         "forall k i n, Nat.leb (2 * i) (2 * n + 1) = true -> Nat.leb (2 * k) (2 * i + 1) = true -> "
         "Nat.leb k n = true"),
        ("align8", b"assert c <= b;",
         "forall c a b, Nat.leb (8 * a) (8 * b + 7) = true -> Nat.leb (8 * c) (8 * a + 7) = true -> "
         "Nat.leb c b = true"),
        ("balanced_sum", b"assert a + c + e <= b + d + f;",
         "forall a b c d e f, Nat.leb a b = true -> Nat.leb c d = true -> Nat.leb e f = true -> "
         "Nat.leb (a + c + e) (b + d + f) = true"),
    ):
        start = source.index(assertion)
        end = start + len(assertion)
        [name] = [item for item in solver_ledger.math_exports(gallina)
                  if item.startswith(f"holdfast_assert_{start}_{end}_")]
        definition_start = gallina.index(f"Definition {name} :")
        definition_end = gallina.index(".\n", definition_start)
        definition = gallina[definition_start:definition_end]
        if label == "balanced_sum":
            ensure(definition.count("holdfast_affine_add ") == 3,
                   "expected three additions combining the negated goal and three premises")
        else:
            ensure("holdfast_affine_div_cut" in definition, f"{label} did not emit holdfast_affine_div_cut")
        if label == "align8":
            # Keep the statement and the reflected input inequalities intact.
            # In this fixture the environment contains only variables.
            cut = definition.index("holdfast_affine_div_cut ")
            operand = definition.index("holdfast_npe_", cut)
            divisor = definition.index("(8 : Corelib.Init.Datatypes.nat)", cut, operand)
            digit = definition_start + divisor + 1
            tampered = gallina[:digit] + "7" + gallina[digit + 1:]
        consumers.append(f"Example {label} : {statement} := {module}.{name}.\nPrint Assumptions {label}.\n")
    _replay_gallina("NatAffineDivCut", gallina, "".join(consumers), len(consumers), batch=batch)
    if tampered is None:
        raise AssertionError("missing div-cut corruption control")
    with raises(AssertionError) as rejected:
        _replay_gallina("NatAffineDivCutTampered", tampered, "", 0, batch=batch)
    message = str(rejected.exception)
    ensure("rocq c failed:" in message and ("expected to have type" in message or "was expected" in message),
           f"wrong Rocq refusal for corrupt div-cut certificate: {message}")


def _finite_domain_unit_limits() -> None:
    from toolchain.elaborate_types import _UNIT, _UnionCtor, _UnionInfo

    proto = _SurfaceSyntaxDecoder(b"module FiniteLimits;")
    elab = _Elaborator(proto)
    ctors = tuple(
        _UnionCtor(
            name=f"C{i}",
            ctor_const=f"c{i}",
            ctor_binding=_Binding(_constant(f"c{i}"), _constant("U"), 0),
            fields=(),
            payload_type=_UNIT,
            index=i,
        )
        for i in range(4)
    )
    uinfo = _UnionInfo(
        name="U",
        type_const="U_t",
        generic_vars=(),
        constructors=ctors,
        suffix_types=(_constant("U_t"),),
    )
    elab.unions_by_type["U_t"] = uinfo
    u_ty = _constant("U_t")
    # 4^4 = 256 > MAX_FINITE_CASE_COMBINATIONS (64) must refuse without exploding.
    vs = [elab.fresh(u_ty) for _ in range(4)]
    goal = _apps(_constant("Eq"), _BOOL, _term("bool", value=1), _term("bool", value=1))
    # Build a goal referencing vs[0] and pull all 4 finite variables via equality facts.
    goal_4 = _apps(_constant("Eq"), u_ty, vs[0], vs[0])
    # Use facts to pull all 4 finite variables into the candidate set.
    facts = tuple(
        _Binding(_constant(f"h{i}"), _apps(_constant("Eq"), u_ty, vs[i], vs[i + 1]))
        for i in range(3)
    )
    prover = FiniteDomainCaseProver(elab)
    cands = prover._candidate_vars(goal_4, facts)
    ensure(len(cands) == 4, f"expected 4 finite candidates, got {len(cands)}")
    ensure(MAX_FINITE_CASE_COMBINATIONS < 4 ** 4, "test fixture must exceed combination budget")
    ensure(prover.prove(goal_4, facts) is None, "expected budget refusal for 4^4 finite combinations")
    ensure(prover.prove(goal, ()) is None, "expected pure non-union goal to defer away from FiniteDomainCaseProver")


def _finite_domain_case_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module FiniteDomainReplay;

public union Light
{
    Red;
    Yellow;
    Green;
}

public union Singleton
{
    Only;
}

public union SlotState
{
    Free;
    Writing;
    Terminal;
    Reclaimed;
}

public definition Light Next(Light l)
    => match (l) {
        Red => Green,
        Green => Yellow,
        Yellow => Red,
    };

public definition bool IsGo(Light l)
    => match (l) {
        Green => true,
        _ => false,
    };

public definition Nat Code(SlotState s)
    => match (s) {
        Free => 0,
        Writing => 1,
        Terminal => 2,
        Reclaimed => 3,
    };

public definition bool CanReclaim(SlotState s, Nat readers)
    => match (s) {
        Terminal => readers == 0,
        _ => false,
    };

public lemma LightCycle(Light l)
    ensures Next(Next(Next(l))) == l
    proof {}

public lemma GuardedLightBool(Light l, bool override)
    requires l != Red
    requires override == false
    ensures l == Green || l == Yellow
    proof {}

public lemma EqualityGuardContradiction(Light l)
    requires l == Red
    ensures IsGo(l) == false
    proof {}

public lemma SingletonTrivial(Singleton s)
    ensures s == Only
    proof {}

public lemma SlotCodeBounded(SlotState s)
    ensures Code(s) < 4
    proof {}

public lemma ReclaimRequiresNoReaders(SlotState s, Nat readers)
    requires CanReclaim(s, readers) == true
    ensures readers == 0
    proof {}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    ensure(not solver_ledger.ledger(checked.gallina), f"unexpected axioms:\n{checked.gallina}")
    exports = [e for e in solver_ledger.math_exports(checked.gallina)
               if any(name in e for name in (
                   "LightCycle", "GuardedLightBool", "EqualityGuardContradiction",
                   "SingletonTrivial", "SlotCodeBounded", "ReclaimRequiresNoReaders",
               ))]
    ensure(len(exports) == 6, f"expected 6 theorem exports, got {exports!r}")
    module = elaborate.gallina_module_name("FiniteDomainReplay")
    consumers = "".join(f"Print Assumptions {module}.{e}.\n" for e in exports)
    _replay_gallina("FiniteDomainReplay", checked.gallina, consumers, len(exports), batch=batch)

    bad_source = b"""module FiniteDomainBad;
public union Light { Red; Yellow; Green; }
public definition Light Next(Light l)
    => match (l) { Red => Green, Green => Yellow, Yellow => Red, };
public lemma WrongCycle(Light l)
    ensures Next(Next(l)) == l
    proof {}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        bad_parsed = parser.parse_source(compiled, bad_source, surface=True)
    with raises(HoldFastError):
        elaborate.elaborate(bad_source, bad_parsed)


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("versioned-egraph-unit", _versioned_egraph_unit_cases),
        Case("affine-sum-shape", _affine_sum_shape),
        Case("modular polynomial bounds", _modular_limits),
        Case("slotted-egraph-unit", _slotted_egraph_unit_cases),
        Case("int-order-shared-guard", _int_order_shared_guard),
        Case("mizar-equalizer-prechecker-unit-limits", _mizar_unit_limits),
        Case("finite-domain-unit-limits", _finite_domain_unit_limits),
        Case("egraph-congruence-and-branch-isolation",
             partial(_egraph_congruence_and_branch_isolation, batch=batch), lane="toolchain"),
        Case("slotted-egraph-and-int-congruence",
             partial(_slotted_egraph_and_int_congruence, batch=batch), lane="toolchain"),
        Case("assert-by-slotted-egraph-replay",
             partial(_assert_by_slotted_egraph_replay, batch=batch), lane="toolchain"),
        Case("weighted-nat-difference-logic",
             partial(_weighted_nat_difference_logic, batch=batch), lane="toolchain"),
        Case("nat-affine-capacity-certificates",
             partial(_nat_affine_capacity_certificates, batch=batch), lane="toolchain"),
        Case("nat-affine-div-cut-certificates",
             partial(_nat_affine_div_cut_certificates, batch=batch), lane="toolchain"),
        Case("natural arithmetic round trips and corruption",
             partial(_natural_arithmetic, batch=batch), lane="toolchain"),
        Case("natural arithmetic scope, witnesses and imports",
             partial(_arithmetic_scope, batch=batch), lane="toolchain"),
        Case("modular congruence and corrupted witness",
             partial(_modular_congruence, batch=batch), lane="toolchain"),
        Case("fixed-int-order-certificates",
             partial(_fixed_int_order_certificates, batch=batch), lane="toolchain"),
        Case("mizar-equalizer-nat-poly-replay",
             partial(_mizar_equalizer_nat_poly_replay, batch=batch), lane="toolchain"),
        Case("mizar-equalizer-properties-replay",
             partial(_mizar_equalizer_properties_replay, batch=batch), lane="toolchain"),
        Case("mizar-prechecker-replay",
             partial(_mizar_prechecker_replay, batch=batch), lane="toolchain"),
        Case("mizar-multi-by-replay",
             partial(_mizar_multi_by_replay, batch=batch), lane="toolchain"),
        Case("finite-domain-case-replay",
             partial(_finite_domain_case_replay, batch=batch), lane="toolchain"),
        Case("kernel check proof certificates with rocqchk", batch.verify_all, lane="toolchain"),
    ]
