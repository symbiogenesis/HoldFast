# SPDX-License-Identifier: Apache-2.0
"""A domain lemma for the two-bound, read-only partition search."""

from dataclasses import dataclass
from typing import TYPE_CHECKING

from toolchain.elaborate_ranges import _range, _truth
from toolchain.elaborate_types import (
    _INT_SPECS,
    _U8,
    _USIZE,
    _WORD_SPAN_ELEMENTS,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _IntSpec,
    _Term,
    _term,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator

_ZERO = _int_term(_INT_SPECS["usize"], 0)


@dataclass(frozen=True, slots=True)
class Search:
    element: _IntSpec
    span: _Term
    key: _Term
    order: _Term
    low: _Term
    high: _Term

    @property
    def length(self) -> _Term:
        return _apps(_constant("Span_Length"), self.element.const, self.span)

    def partition(self, elab: _Elaborator, goal: _Term, lo: _Term, hi: _Term) -> str | None:
        rule = _range(elab, goal)
        if rule is None or rule.domain != _USIZE or len(rule.indices) != 1:
            return None
        index = _term("var", value=rule.indices[0])
        read = _apps(_constant("Span_Read"), self.element.const, self.span, index)
        if (rule.lo == _ZERO and rule.hi == lo
                and rule.body == _truth(_apps(_constant(f"int_lt_{self.element.name}"), read, self.key))):
            return "prefix"
        if (rule.lo == hi and rule.hi == self.length
                and rule.body == _truth(_apps(_constant(f"int_le_{self.element.name}"), self.key, read))):
            return "suffix"
        return None

    def prove(self, elab: _Elaborator, goal: _Term, result: _Term) -> _Term | None:
        if goal == _truth(_apps(_constant("int_le_usize"), result, self.length)):
            name = "bound"
        else:
            name = self.partition(elab, goal, result, result)
            if name is None:
                return None
        view = _apps(_constant("search_bytes"), self.span) if self.element.const == _U8 else self.span
        return _apps(_constant(f"search_{name}"), _term("nat", value=self.element.tag), view, self.key, self.order)


def search_step(
    elab: _Elaborator, entry: dict[str, _Binding], before: dict[str, _Binding], after: dict[str, _Binding],
    changed: list[str], guard: _Term, measure: _Term,
) -> Search | None:
    """Match typed operations and the ordering hypothesis, independently of source names."""
    if len(changed) != 2 or any(entry[name].type != _USIZE for name in changed):
        return None
    first, last = changed
    lo, hi = before[first].term, before[last].term
    low, high = after[first].term, after[last].term
    if (guard != _apps(_constant("int_lt_usize"), lo, hi) or entry[first].term != _ZERO
            or measure != _apps(_constant("int_sub_usize"), hi, lo) or low.kind != "if" or high.kind != "if"):
        return None
    _, decision, advance, unchanged = low.args
    _, other, same, mid = high.args
    if (decision != other or unchanged != lo or same != hi or elab._guarded_midpoint(mid, [guard]) != (lo, hi)
            or advance != _apps(_constant("int_add_usize"), mid, _int_term(_INT_SPECS["usize"], 1))):
        return None
    op, comparison = elab.spine(decision)
    if len(comparison) != 2:
        return None
    read, key = comparison
    projection, operands = elab.spine(read)
    if projection != _constant("Span_Read") or len(operands) != 3 or operands[2] != mid:
        return None
    ty, span, _ = operands
    spec = elab._int_spec(ty)
    if ((ty != _U8 and ty not in _WORD_SPAN_ELEMENTS) or spec is None or op != _constant(f"int_lt_{spec.name}")
            or entry[last].term != _apps(_constant("Span_Length"), ty, span)):
        return None
    # The branch operands must keep their entry meanings across the fold.
    mutable = {before[name].term.value for name in entry if before[name].term != entry[name].term}
    if (elab.free(key) | elab.free(span)).intersection(mutable):
        return None
    for binding in entry.values():
        rule = _range(elab, binding.type)
        if rule is None or rule.domain != _USIZE or len(rule.indices) != 2 or rule.hi != entry[last].term:
            continue
        points = [_apps(projection, ty, span, _term("var", value=i)) for i in rule.indices]
        if rule.body == _truth(_apps(_constant(f"int_le_{spec.name}"), *points)):
            return Search(spec, span, key, binding.term, low, high)
    return None


_SEARCH_PRELUDE = r"""
Module HoldFastSearch.
Definition bytes (s : holdfast_Span (holdfast_int 0)) : holdfast_WordSpan (holdfast_int 0) :=
  (s, holdfast_Span_Read _ s).
Local Open Scope Z_scope.
Module W := HoldFastWordReplay.
Module M := HoldFastMidpoint.

Lemma decode_count bs acc :
  Z.of_nat (holdfast_bits_to_nat_acc bs acc) = HoldFastUnsigned.big bs (Z.of_nat acc).
Proof.
  revert acc. induction bs as [|x bs IH]; intro acc; [reflexivity |].
  cbn [holdfast_bits_to_nat_acc HoldFastUnsigned.big].
  rewrite IH, Nat2Z.inj_add, Nat2Z.inj_mul. destruct x; reflexivity.
Qed.

Lemma count len :
  Z.of_nat (holdfast_int_to_nat 4 (holdfast_int_sub 4 len holdfast_usize_zero)) = W.unsigned 4 len.
Proof.
  change (Z.of_nat (holdfast_bits_to_nat_acc
    (holdfast_int_bits 4 (holdfast_int_sub 4 len holdfast_usize_zero)) O) = W.unsigned 4 len).
  rewrite decode_count, holdfast_int_sub_bits.
  change (Z.of_nat O) with 0.
  pose proof (W.range 4 len) as B.
  assert (Z0 : W.unsigned 4 holdfast_usize_zero = 0) by reflexivity.
  unfold W.unsigned in *.
  rewrite (proj2 (M.subtract (holdfast_int_bits 4 len) (holdfast_int_bits 4 holdfast_usize_zero)
    ltac:(now rewrite !holdfast_int_width) ltac:(lia))). lia.
Qed.

Definition state := (holdfast_int 4 * (holdfast_int 4 * unit))%type.
Section Loop.
Context (tag : nat) (a : holdfast_WordSpan (holdfast_int tag)) (key : holdfast_int tag).
Let len := holdfast_WordSpan_Length _ a.
Let read := holdfast_WordSpan_Read _ a.
Definition sorted := forall i j,
  holdfast_and (holdfast_int_le 4 i j) (holdfast_int_lt 4 j len) = true ->
  holdfast_int_le tag (read i) (read j) = true.
Definition left r := forall i,
  holdfast_and (holdfast_int_le 4 holdfast_usize_zero i) (holdfast_int_lt 4 i r) = true ->
  holdfast_int_lt tag (read i) key = true.
Definition right r := forall i,
  holdfast_and (holdfast_int_le 4 r i) (holdfast_int_lt 4 i len) = true ->
  holdfast_int_le tag key (read i) = true.
Definition invariant lo hi :=
  W.unsigned 4 lo <= W.unsigned 4 hi <= W.unsigned 4 len /\ left lo /\ right hi.

Definition step (_ : nat) (s : state) : state :=
  let lo := fst s in let hi := fst (snd s) in
  if holdfast_int_lt 4 lo hi then
    let mid := M.middle lo hi in
    let less := holdfast_int_lt tag (read mid) key in
    (if less then holdfast_int_add 4 mid (holdfast_nat_to_usize 1) else lo,
      (if less then hi else mid, tt))
  else s.

Local Opaque holdfast_int_le holdfast_int_lt W.unsigned M.middle holdfast_int_add.
Lemma back_edge n (s : state) :
  sorted ->
  let lo := fst s in let hi := fst (snd s) in
  invariant lo hi -> holdfast_int_lt 4 lo hi = true ->
  let lo' := fst (step n s) in let hi' := fst (snd (step n s)) in
  invariant lo' hi' /\ W.unsigned 4 hi' - W.unsigned 4 lo' < W.unsigned 4 hi - W.unsigned 4 lo.
Proof.
  intros Sort lo hi [Bounds [L R]] G.
  destruct (M.midpoint lo hi G) as [_ [_ [Mid _]]].
  set (m := M.middle lo hi) in *.
  pose proof (W.range 4 hi).
  unfold step. cbv zeta. fold lo hi. rewrite G. fold m.
  destruct (holdfast_int_lt tag (read m) key) eqn:T; cbn [fst snd].
  - assert (One : W.unsigned 4 (holdfast_nat_to_usize 1) = 1) by reflexivity.
    assert (Next : W.unsigned 4 (holdfast_int_add 4 m (holdfast_nat_to_usize 1)) =
                   W.unsigned 4 m + 1) by (rewrite W.sum by lia; lia).
    split; [|lia]. split; [lia |]. split; [|exact R].
    intros i P. apply holdfast_and_right, (proj1 (W.lt 4 _ _ eq_refl)) in P.
    refine (holdfast_int_le_lt_trans tag _ _ _ (Sort i m _) T).
    apply holdfast_and_intro; [apply (proj2 (W.le 4 _ _ eq_refl)) | apply (proj2 (W.lt 4 _ _ eq_refl))]; lia.
  - split; [|lia]. split; [lia |]. split; [exact L |].
    intros i P. exact (holdfast_int_le_trans tag _ _ _ (holdfast_int_le_of_lt_false tag _ _ T) (Sort m i P)).
Qed.

Definition run n := holdfast_NatFold state step (holdfast_usize_zero, (len, tt)) n.
Lemma progress n :
  sorted ->
  let lo := fst (run n) in let hi := fst (snd (run n)) in
  invariant lo hi /\
  W.unsigned 4 hi - W.unsigned 4 lo <= Z.max 0 (W.unsigned 4 len - Z.of_nat n).
Proof.
  intro Sort. induction n as [|n IH].
  - cbn [run holdfast_NatFold fst snd].
    assert (Zero : W.unsigned 4 holdfast_usize_zero = 0) by reflexivity.
    pose proof (W.range 4 len). split; [|lia]. split; [lia |].
    split; intros i P; pose proof (holdfast_and_left _ _ P) as B;
      apply (proj1 (W.le 4 _ _ eq_refl)) in B;
      apply holdfast_and_right, (proj1 (W.lt 4 _ _ eq_refl)) in P; lia.
  - cbv zeta in *. destruct IH as [Inv Bound].
    change (run (S n)) with (step n (run n)).
    destruct (holdfast_int_lt 4 (fst (run n)) (fst (snd (run n)))) eqn:G.
    + destruct (back_edge n (run n) Sort Inv G) as [Next Shrink].
      split; [exact Next |]. destruct Next as [[B _] _]. lia.
    + assert (Idle : step n (run n) = run n) by (unfold step; now rewrite G).
      rewrite Idle. split; [exact Inv |].
      apply holdfast_int_le_of_lt_false, (proj1 (W.le 4 _ _ eq_refl)) in G. lia.
Qed.

Definition result := fst (run (holdfast_int_to_nat 4 (holdfast_int_sub 4 len holdfast_usize_zero))).
Theorem correct : sorted ->
  holdfast_int_le 4 result len = true /\ left result /\ right result.
Proof.
  intro Sort. unfold result.
  pose proof (progress (holdfast_int_to_nat 4 (holdfast_int_sub 4 len holdfast_usize_zero)) Sort) as H.
  rewrite count in H. cbv zeta in H. destruct H as [[Bounds [L R]] Width].
  split; [apply (proj2 (W.le 4 _ _ eq_refl)); lia |]. split; [exact L |].
  unfold right in *. intros i P. apply R. apply holdfast_and_intro.
  - apply (proj2 (W.le 4 _ _ eq_refl)).
    apply holdfast_and_left, (proj1 (W.le 4 _ _ eq_refl)) in P. lia.
  - exact (holdfast_and_right _ _ P).
Qed.
Definition bound (H : sorted) := proj1 (correct H).
Definition prefix (H : sorted) := proj1 (proj2 (correct H)).
Definition suffix (H : sorted) := proj2 (proj2 (correct H)).
End Loop.
End HoldFastSearch.
"""
