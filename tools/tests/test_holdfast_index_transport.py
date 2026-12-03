# SPDX-License-Identifier: Apache-2.0
"""Check multi-occurrence constructor-equality index transport through Rocq."""

import re
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure
from tests.test_holdfast_graded import _elaborate_command
from toolchain import rocq_cache

_POSITIVE_SOURCE = """// SPDX-License-Identifier: Apache-2.0
module IndexTransport;

union Indexed<ghost Nat extent> {
    Empty : Indexed<0>;
    Payload(Nat stored, Vec<Nat, stored> values, bool preferred) : Indexed<(Succ(stored))>;
}

definition Vec<Nat, (n + (n + n))> ForwardMixed<ghost Nat n>(
    Indexed<(Succ(n))> input,
    Vec<Nat, n> outerValues,
    Fn(Nat x, Nat y, Vec<Nat, x> first, Vec<Nat, y> second) -> Vec<Nat, (x + (y + y))> build,
    Fn(Nat x, Nat y, Vec<Nat, (x + (y + y))> mixed) -> Vec<Nat, (x + (y + y))> consume
) =>
    match (input) {
        Payload(stored, values, _) => consume(stored, n, build(n, stored, outerValues, values)),
    };

definition Vec<Nat, (n + (n + n))> ReverseMixed<ghost Nat n>(
    Indexed<(Succ(n))> input,
    Vec<Nat, n> outerValues,
    Fn(Nat x, Nat y, Vec<Nat, x> first, Vec<Nat, y> second) -> Vec<Nat, (x + (y + y))> build,
    Fn(Nat x, Nat y, Vec<Nat, (x + (y + y))> mixed) -> Vec<Nat, (x + (y + y))> consume
) =>
    match (input) {
        Payload(stored, values, _) => consume(n, stored, build(stored, n, values, outerValues)),
    };

definition (Vec<Nat, (n + (n + n))>, Fn(bool prefer) -> Vec<Nat, (n + (n + n))>) NestedCallbackMixed<ghost Nat n>(
    Indexed<(Succ(n))> outer,
    Indexed<(Succ(n))> inner,
    Vec<Nat, n> baseline,
    Fn(Nat x, Nat y, Vec<Nat, x> first, Vec<Nat, y> second) -> Vec<Nat, (x + (y + y))> build,
    Fn(Nat x, Nat y) -> (Fn(Vec<Nat, (x + (y + y))> xs) -> Vec<Nat, (y + (x + x))>) makeAdapter,
    Fn(Nat x, Nat y, Fn(Vec<Nat, (x + (y + y))> xs) -> Vec<Nat, (y + (x + x))> adapter,
       Vec<Nat, (x + (y + y))> item) -> Vec<Nat, (y + (x + x))> applyAdapter
) =>
    match (outer) {
        Payload(outerLen, outerVec, _) => match (inner) {
            Payload(innerLen, innerVec, _) => (
                applyAdapter(innerLen, outerLen, makeAdapter(outerLen, innerLen),
                             build(innerLen, outerLen, innerVec, outerVec)),
                prefer =>
                    if (prefer)
                        applyAdapter(n, outerLen, makeAdapter(outerLen, n),
                                     build(n, outerLen, baseline, outerVec))
                    else
                        build(outerLen, n, outerVec, baseline)
            ),
        },
    };

definition Vec<Nat, (k0 + (n + (n + n)))> DependentCallbackAndUnaligned<ghost Nat n>(
    Indexed<(Succ(n))> input,
    Nat k0,
    Vec<Nat, (k0 + (n + (n + n)))> init,
    Vec<Nat, ((Succ(n)) + (n + n))> initSucc,
    Fn(Nat x, Nat y) -> (Fn(Nat k, Vec<Nat, (k + (x + (y + y)))> xs) -> Vec<Nat, (k + (y + (x + x)))>) makeDep,
    Fn(Nat x, Nat y, Fn(Nat k, Vec<Nat, (k + (x + (y + y)))> xs) -> Vec<Nat, (k + (y + (x + x)))> dep,
       Nat k, Vec<Nat, (k + (x + (y + y)))> xs) -> Vec<Nat, (k + (y + (x + x)))> applyDep,
    Fn(Nat a, Nat b, Nat c) -> Vec<Nat, ((1 + a) + (b + c))> makeUnaligned,
    Fn(Nat a, Nat b, Nat c, Vec<Nat, ((Succ(a)) + (b + c))> xs) -> Vec<Nat, (k0 + (n + (n + n)))> useSucc
) =>
    match (input) {
        Payload(stored, _, true) =>
            applyDep(stored, n, makeDep(n, stored), k0, init),
        Payload(stored, _, false) =>
            useSucc(n, stored, n, makeUnaligned(stored, stored, stored)),
    };
"""

_NEGATIVE_DIRECT = """// SPDX-License-Identifier: Apache-2.0
module IndependentIndexDirect;

definition Vec<Nat, (b + (a + a))> RejectIndependent<ghost Nat a, ghost Nat b>(
    Vec<Nat, (a + (b + b))> xs
) => xs;
"""

_NEGATIVE_MATCH = """// SPDX-License-Identifier: Apache-2.0
module IndependentIndexMatch;

union Indexed<ghost Nat extent> {
    Empty : Indexed<0>;
    Payload(Nat stored, Vec<Nat, stored> values, bool preferred) : Indexed<(Succ(stored))>;
}

definition Vec<Nat, (b + (a + a))> RejectIndependentInMatch<ghost Nat a, ghost Nat b>(
    Indexed<(Succ(a))> left,
    Indexed<(Succ(b))> right,
    Vec<Nat, (a + (b + b))> xs
) =>
    match (left) {
        Payload(storedA, _, _) => match (right) {
            Payload(storedB, _, _) => xs,
        },
    };
"""

_NEGATIVE_CALLBACK = """// SPDX-License-Identifier: Apache-2.0
module IndependentIndexCallback;

union Indexed<ghost Nat extent> {
    Empty : Indexed<0>;
    Payload(Nat stored, Vec<Nat, stored> values, bool preferred) : Indexed<(Succ(stored))>;
}

definition Fn(Vec<Nat, (b + (a + a))> xs) -> Vec<Nat, (a + (b + b))> RejectIndependentCallback<ghost Nat a, ghost Nat b>(
    Indexed<(Succ(a))> left,
    Indexed<(Succ(b))> right,
    Fn(Vec<Nat, (a + (b + b))> xs) -> Vec<Nat, (b + (a + a))> cb
) =>
    match (left) {
        Payload(storedA, _, _) => match (right) {
            Payload(storedB, _, _) => cb,
        },
    };
"""


def _multi_occurrence_index_transport() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-index-transport-") as temporary:
        positive = Path(temporary) / "index-transport.hf"
        positive.write_text(_POSITIVE_SOURCE, encoding="utf-8")
        status, gallina, error = _elaborate_command(positive)
        ensure(status == 0, error)
        ensure("Corelib.Init.Logic.eq_rect" in gallina, "expected eq_rect transport in Gallina output")

        [payload] = re.findall(r"^Definition (\S+_Indexed_Payload) :", gallina, re.MULTILINE)
        [forward_mixed] = re.findall(r"^Definition (\S+_ForwardMixed) :", gallina, re.MULTILINE)
        [reverse_mixed] = re.findall(r"^Definition (\S+_ReverseMixed) :", gallina, re.MULTILINE)
        [nested_cb] = re.findall(r"^Definition (\S+_NestedCallbackMixed) :", gallina, re.MULTILINE)
        [dep_unaligned] = re.findall(r"^Definition (\S+_DependentCallbackAndUnaligned) :", gallina, re.MULTILINE)

        proof = f"""
Import HoldFast_IndexTransport.

Theorem forward_mixed_reduces : forall n
  (outerValues values : holdfast_Vec nat n) priority
  (build : forall x y, holdfast_Vec nat x -> holdfast_Vec nat y -> holdfast_Vec nat (x + (y + y)))
  (consume : forall x y, holdfast_Vec nat (x + (y + y)) -> holdfast_Vec nat (x + (y + y))),
  @{forward_mixed} n (@{payload} n values priority) outerValues build consume =
    consume n n (build n n outerValues values).
Proof. reflexivity. Qed.

Theorem reverse_mixed_reduces : forall n
  (outerValues values : holdfast_Vec nat n) priority
  (build : forall x y, holdfast_Vec nat x -> holdfast_Vec nat y -> holdfast_Vec nat (x + (y + y)))
  (consume : forall x y, holdfast_Vec nat (x + (y + y)) -> holdfast_Vec nat (x + (y + y))),
  @{reverse_mixed} n (@{payload} n values priority) outerValues build consume =
    consume n n (build n n values outerValues).
Proof. reflexivity. Qed.

Theorem nested_callback_mixed_reduces : forall n
  (outerVec innerVec baseline : holdfast_Vec nat n) p1 p2
  (build : forall x y, holdfast_Vec nat x -> holdfast_Vec nat y -> holdfast_Vec nat (x + (y + y)))
  (makeAdapter : forall x y, holdfast_Vec nat (x + (y + y)) -> holdfast_Vec nat (y + (x + x)))
  (applyAdapter : forall x y,
    (holdfast_Vec nat (x + (y + y)) -> holdfast_Vec nat (y + (x + x))) ->
    holdfast_Vec nat (x + (y + y)) -> holdfast_Vec nat (y + (x + x))),
  let pairResult := @{nested_cb} n (@{payload} n outerVec p1) (@{payload} n innerVec p2)
                      baseline build makeAdapter applyAdapter in
  fst pairResult = applyAdapter n n (makeAdapter n n) (build n n innerVec outerVec) /\\
  snd pairResult true = applyAdapter n n (makeAdapter n n) (build n n baseline outerVec) /\\
  snd pairResult false = build n n outerVec baseline.
Proof. intros. repeat split; reflexivity. Qed.

Theorem dependent_callback_and_unaligned_reduce : forall n k0
  (values : holdfast_Vec nat n)
  (init : holdfast_Vec nat (k0 + (n + (n + n))))
  (initSucc : holdfast_Vec nat (S n + (n + n)))
  (makeDep : forall x y k, holdfast_Vec nat (k + (x + (y + y))) -> holdfast_Vec nat (k + (y + (x + x))))
  (applyDep : forall x y,
    (forall k, holdfast_Vec nat (k + (x + (y + y))) -> holdfast_Vec nat (k + (y + (x + x)))) ->
    forall k, holdfast_Vec nat (k + (x + (y + y))) -> holdfast_Vec nat (k + (y + (x + x))))
  (makeUnaligned : forall a b c, holdfast_Vec nat ((1 + a) + (b + c)))
  (useSucc : forall a b c, holdfast_Vec nat (S a + (b + c)) -> holdfast_Vec nat (k0 + (n + (n + n)))),
  @{dep_unaligned} n (@{payload} n values true) k0 init initSucc makeDep applyDep makeUnaligned useSucc =
    applyDep n n (makeDep n n) k0 init /\\
  @{dep_unaligned} n (@{payload} n values false) k0 init initSucc makeDep applyDep makeUnaligned useSucc =
    useSucc n n n (makeUnaligned n n n).
Proof. intros. split; reflexivity. Qed.

Print Assumptions forward_mixed_reduces.
Print Assumptions reverse_mixed_reduces.
Print Assumptions nested_callback_mixed_reduces.
Print Assumptions dependent_callback_and_unaligned_reduce.
"""
        rocq_cache.replay_gallina(
            "IndexTransportReplay", gallina, proof, expected_reports=4, audit_module="IndexTransportReplay",
        )

        forward_line = next(
            number for number, line in enumerate(_POSITIVE_SOURCE.splitlines(), 1)
            if "Payload(stored, values, _) => consume(stored, n," in line
        )
        with patch("toolchain.elaborate_patterns.MAX_INDEX_TRANSPORT_TYPES", 1):
            lim_status, lim_output, lim_error = _elaborate_command(positive)
        ensure(
            lim_status == 1
            and not lim_output
            and f"{positive.name}:{forward_line}:" in lim_error
            and "indexed match transport search budget exhausted" in lim_error,
            lim_error,
        )

        for filename, content in (
            ("independent-direct.hf", _NEGATIVE_DIRECT),
            ("independent-match.hf", _NEGATIVE_MATCH),
            ("independent-callback.hf", _NEGATIVE_CALLBACK),
        ):
            negative = Path(temporary) / filename
            negative.write_text(content, encoding="utf-8")
            bad_status, bad_output, bad_error = _elaborate_command(negative)
            ensure(
                bad_status == 1
                and not bad_output
                and "terms or dependent indices are not definitionally equal" in bad_error,
                bad_error,
            )


def cases() -> list[Case]:
    return [
        Case(
            "multi-occurrence constructor-equality index transport replays in Rocq and refuses independent indices",
            _multi_occurrence_index_transport,
            lane="toolchain",
        ),
    ]
