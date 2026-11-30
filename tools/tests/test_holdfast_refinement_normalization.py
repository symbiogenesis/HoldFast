# SPDX-License-Identifier: Apache-2.0
"""Proof replay for stable branch aliases and explicitly justified match normalization."""

from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, elaborate_proofs, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError


_ALIAS_SOURCE = b"""module StableGuard;
public bool Observe(bool flag, Nat n) {
    var count = n;
    let ready = match (flag) { true => count < 5, false => count < 7 };
    if (ready) {
        count = 8;
        assert ready == true;
        return true;
    } else {
        assert ready == false;
        return false;
    }
}
"""

_NORMALIZATION_SOURCE = b"""module NormalizeMatch;
public definition Nat Decode(Nat tag, bool status) => match (tag) {
    0 => match (status) { true => 7, false => 9 },
    Succ(p) => 11
};
public lemma DecodeZero(Nat tag, bool status, Nat width, type[Eq<Nat>(tag, 0)] tagZero,
    type[Eq<bool>(true, status)] statusGood, type[Eq<bool>(width <= 1, true)] hasRoom)
    ensures Decode(tag, status) + width <= 8
proof {
    assert Decode(tag, status) + width <= 8 by (statusGood, tagZero, hasRoom);
}
"""


def _stable_guard() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(_ALIAS_SOURCE)
        opposite = _ALIAS_SOURCE.replace(b"assert ready == true;", b"assert ready == false;", 1)
        mutable = _ALIAS_SOURCE.replace(b"let ready", b"var ready")
        changed = _ALIAS_SOURCE.replace(
            b"assert ready == true;",
            b"assert (match (flag) { true => count < 5, false => count < 7 }) == true;",
        )
        joined = _ALIAS_SOURCE[:_ALIAS_SOURCE.index(b"    if (ready)")] + b"""    if (ready) {
        assert ready == true;
    }
    assert ready == true;
    return ready;
}
"""
        for label, program, line in (
            ("opposite guard", opposite, 7), ("mutable binding", mutable, 7),
            ("reread after assignment", changed, 7), ("branch join", joined, 8),
        ):
            with raises(HoldFastError) as failure:
                check(program)
            ensure(failure.exception.kind == "type" and failure.exception.line == line
                   and "assertion could not be established" in failure.exception.message,
                   f"wrong refusal for {label}: {failure.exception}")

    module = elaborate.gallina_module_name("StableGuard")
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "stable guard proof introduced solver assumptions")
    witnesses = []
    for outcome in ("true", "false"):
        assertion = f"assert ready == {outcome};".encode()
        start = _ALIAS_SOURCE.index(assertion)
        end = start + len(assertion)
        [name] = [name for name in solver_ledger.math_exports(gallina)
                  if name.startswith(f"holdfast_assert_{start}_{end}_")]
        witnesses.append(
            f"Example guard_{outcome} : forall (flag : bool) (n : nat),\n"
            f"  (if flag then Nat.ltb n 5 else Nat.ltb n 7) = {outcome} ->\n"
            f"  (if flag then Nat.ltb n 5 else Nat.ltb n 7) = {outcome} := {module}.{name}.\n"
            f"Print Assumptions guard_{outcome}.\n",
        )
    rocq_cache.replay_gallina(
        "StableGuard", gallina,
        f"Example observed : forall flag n, {module}.holdfast_d0_Observe flag n =\n"
        "  (if flag then Nat.ltb n 5 else Nat.ltb n 7).\n"
        f"Proof. intros [|] n; unfold {module}.holdfast_d0_Observe;\n"
        "  [destruct (Nat.ltb n 5) | destruct (Nat.ltb n 7)]; reflexivity. Qed.\n"
        "Print Assumptions observed.\n" + "".join(witnesses),
        expected_reports=3, audit_module=module, entries=entries,
    )


def _normalize_match() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(_NORMALIZATION_SOURCE)
        for old, new in (
            (b"tag, 0", b"tag, 1"), (b"true, status", b"false, status"),
            (b"width <= 1, true", b"width <= 2, true"),
            (b"statusGood, tagZero, hasRoom", b"statusGood, hasRoom"),
            (b"statusGood, tagZero, hasRoom", b"tagZero, hasRoom"),
            (b"statusGood, tagZero, hasRoom", b"statusGood, tagZero"),
        ):
            with raises(HoldFastError) as failure:
                check(_NORMALIZATION_SOURCE.replace(old, new))
            ensure(failure.exception.kind == "type" and failure.exception.line == 10
                   and "does not establish" in failure.exception.message,
                   f"wrong refusal after changed proof input {old!r}: {failure.exception}")
        with patch.object(elaborate_proofs, "_MAX_EXPLICIT_MATCH_STEPS", 1), raises(HoldFastError) as failure:
            check(_NORMALIZATION_SOURCE)
        ensure(failure.exception.kind == "type" and failure.exception.line == 10
               and "does not establish" in failure.exception.message,
               f"partial normalization established a proof: {failure.exception}")

    module = elaborate.gallina_module_name("NormalizeMatch")
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "normalization proof introduced solver assumptions")
    rocq_cache.replay_gallina(
        "NormalizeMatch", gallina,
        f"Example checked : forall (tag : nat) (status : bool) (width : nat), tag = 0 -> true = status -> "
        f"Nat.leb width 1 = true -> Nat.leb ({module}.holdfast_d0_Decode tag status + width) 8 = true :=\n"
        f"  {module}.holdfast_d1_DecodeZero.\nPrint Assumptions checked.\n",
        expected_reports=1, audit_module=module, entries=entries,
    )


def cases() -> list[Case]:
    return [
        Case("stable Boolean match aliases yield scoped checked evidence", _stable_guard, lane="toolchain"),
        Case("explicit constructor equality normalizes a stuck match", _normalize_match, lane="toolchain"),
    ]
