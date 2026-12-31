(* SPDX-License-Identifier: Apache-2.0 *)
(* [Finite local assertions](../../docs/assurance/source-theory.md#contract-rules). A schema lists the bit
   widths of successive locals. A Boolean occupies one bit. *)
From Stdlib Require Import List Bool Lia.
Require Import source_contracts source_contracts_manifest.
Import ListNotations Contracts.

Module Locals.

Fixpoint store (fields : list nat) : Type :=
  match fields with
  | [] => unit
  | n :: rest => (Finite.bits n * store rest)%type
  end.

Fixpoint stores fields : list (store fields) :=
  match fields with
  | [] => [tt]
  | n :: rest => flat_map (fun x => map (pair x) (stores rest)) (Finite.domain n)
  end.

Lemma exhaustive fields : forall s, In s (stores fields).
Proof.
  induction fields as [|n fields IH].
  - intros []; now left.
  - intros [x s]. apply in_flat_map. exists x. split; [apply Finite.covered|apply in_map, IH].
Qed.

Fixpoint word n : Finite.bits n -> list bool :=
  match n with
  | 0 => fun _ => []
  | S m => fun x => fst x :: word m (snd x)
  end.

Fixpoint read n (input : list bool) : option (Finite.bits n * list bool) :=
  match n with
  | 0 => Some (tt,input)
  | S m =>
      match input with
      | [] => None
      | b :: tail => option_map (fun p => ((b,fst p),snd p)) (read m tail)
      end
  end.

Lemma word_read n : forall x tail, read n (word n x ++ tail) = Some (x,tail).
Proof.
  induction n; [intros [] tail; reflexivity|].
  intros [b x] tail. cbn [read word app fst snd]. now rewrite IHn.
Qed.

Lemma read_word n : forall input x tail, read n input = Some (x,tail) -> input = word n x ++ tail.
Proof.
  induction n; [intros input [] tail E; now inversion E|].
  intros [|b input] [a x] tail E; [discriminate|].
  cbn [read] in E. destruct (read n input) as [[v rest]|] eqn:R; [|discriminate].
  inversion E; subst. cbn. f_equal. now apply IHn.
Qed.

Fixpoint pack fields : store fields -> list bool :=
  match fields with
  | [] => fun _ => []
  | n :: rest => fun s => word n (fst s) ++ pack rest (snd s)
  end.

Fixpoint unpack fields (input : list bool) : option (store fields) :=
  match fields with
  | [] => match input with [] => Some tt | _ => None end
  | n :: rest =>
      match read n input with
      | Some (x,tail) => option_map (pair x) (unpack rest tail)
      | None => None
      end
  end.

Theorem roundtrip fields s input :
  unpack fields input = Some s <-> input = pack fields s.
Proof.
  revert s input. induction fields as [|n fields IH].
  - intros [] [|b tail]; cbn; intuition discriminate.
  - intros [x s] input. cbn [unpack pack fst snd]. split.
    + destruct (read n input) as [[a tail]|] eqn:R; [|discriminate].
      destruct (unpack fields tail) as [t|] eqn:T; [|discriminate].
      intro E. inversion E; subst. apply IH in T. subst. now apply read_word.
    + intros ->. rewrite word_read, (proj2 (IH s _) eq_refl). reflexivity.
Qed.

Definition equal fields (x y : store fields) : {x = y} + {x <> y}.
Proof.
  destruct (list_eq_dec Bool.bool_dec (pack fields x) (pack fields y)) as [E|N].
  - left. pose proof (proj2 (roundtrip fields y _ ) E) as Y.
    rewrite (proj2 (roundtrip fields x _) eq_refl) in Y. now inversion Y.
  - right. intros ->; contradiction.
Defined.

(* A row is a conjunction of equalities of individual fields with literals.
   The tail constructor shifts every field reference by one local. *)
Inductive predicate : list nat -> Type :=
| Const (fields : list nat) (v : bool) : predicate fields
| First (n : nat) (rest : list nat) (value : Finite.bits n) : predicate (n::rest)
| Shift (n : nat) (rest : list nat) (p : predicate rest) : predicate (n::rest)
| And (fields : list nat) (p q : predicate fields) : predicate fields
| Or (fields : list nat) (p q : predicate fields) : predicate fields.

Fixpoint interpret {fields} (p : predicate fields) : store fields -> bool :=
  match p with
  | Const _ b => fun _ => b
  | First n _ x => fun s => Finite.same n (fst s) x
  | Shift _ _ q => fun s => interpret q (snd s)
  | And _ a b => fun s => interpret a s && interpret b s
  | Or _ a b => fun s => interpret a s || interpret b s
  end.

Fixpoint row fields : store fields -> predicate fields :=
  match fields with
  | [] => fun _ => Const [] true
  | n::rest => fun s =>
      And _ (First n rest (fst s)) (Shift n rest (row rest (snd s)))
  end.

Lemma row_exact fields : forall s t, interpret (row fields t) s = true <-> s = t.
Proof.
  induction fields as [|n fields IH]; [intros [] []; easy|].
  intros [a s] [b t]. cbn [row interpret fst snd]. rewrite andb_true_iff, Finite.equal, IH.
  intuition congruence.
Qed.

Fixpoint cases {fields} (xs : list (store fields)) : predicate fields :=
  match xs with
  | [] => Const fields false
  | x :: rest => Or _ (row fields x) (cases rest)
  end.

Lemma cases_exact fields (s : store fields) xs :
  interpret (cases xs) s = true <-> In s xs.
Proof.
  induction xs; cbn [cases interpret In]; [intuition discriminate|].
  rewrite orb_true_iff, row_exact, IHxs. firstorder congruence.
Qed.

Definition quote fields p := @cases fields (filter p (stores fields)).
Definition compile fields p := interpret (quote fields p).

Theorem faithful_cases fields : faithful (compile fields).
Proof.
  intros p s. apply Bool.eq_true_iff_eq.
  unfold compile, quote. rewrite cases_exact, filter_In. split; [tauto|].
  intro P; split; [apply exhaustive|assumption].
Qed.

Section Conditions.
Context (fields : list nat).
Local Abbreviation state := (store fields).
Local Abbreviation program := (@code state unit).
Definition invariant := history -> nat -> predicate fields.

(* Materialize the assertion syntax at every nesting depth. *)
Fixpoint decorate (c : program) (q : history -> @check state) : @code state invariant :=
  match c with
  | Call f => Call f
  | Sequence a b =>
      Sequence (decorate a (fun h => follow (wp (run b) (q h)) (q h))) (decorate b q)
  | Branch g a b => Branch g (decorate a q) (decorate b q)
  | Loop n g _ body =>
      let inv := fun h j => quote fields (wp (iterate j g (run body)) (q h)) in
      Loop n g inv (decorate body (fun h =>
        match h with [] => q [] | j::tail => back (interpret (inv tail j)) (q tail) end))
  end.

Fixpoint denote (c : @code state invariant) : @code state (@annotation state) :=
  match c with
  | Call f => Call f
  | Sequence a b => Sequence (denote a) (denote b)
  | Branch g a b => Branch g (denote a) (denote b)
  | Loop n g inv body => Loop n g (fun h j => interpret (inv h j)) (denote body)
  end.

Theorem meaning c : forall q,
  denote (decorate c q) = annotate (compile fields) c q.
Proof.
  induction c as [f|a A b B|g a A b B|n g [] b B]; intro q;
    cbn [denote decorate annotate]; now rewrite ?A, ?B.
Qed.

Theorem erases c q : erase (denote (decorate c q)) = c.
Proof. rewrite meaning. apply unchanged. Qed.

Theorem complete P c Q q (R : represents q Q) :
  derives P c Q <-> verifies P (denote (decorate c (fun _ => q))) [] Q.
Proof.
  rewrite meaning, <- (relative P c Q q R).
  apply Contracts.complete; [apply faithful_cases|assumption].
Qed.

Context (pre : list (@guard state)).
Context (after : state -> exit -> list (@guard state)).
Definition review (c : program) := Manifest.replay pre after (equal fields) (stores fields) c.

Theorem checked c evidence :
  review c evidence = true <->
  evidence = Manifest.manifest pre after (stores fields) c /\
  (forall s, clauses pre s <> None) /\
  (forall s, clauses pre s = Some true ->
    verifies (fun t => t = s)
      (denote (decorate c (fun _ => Manifest.target after s))) [] (Manifest.promised after s)).
Proof.
  unfold review. rewrite (Manifest.exact _ _ _ _ (exhaustive fields)),
    (Manifest.coverage _ _ _ (faithful_cases fields)).
  unfold Manifest.certified. setoid_rewrite meaning. reflexivity.
Qed.

End Conditions.
End Locals.
