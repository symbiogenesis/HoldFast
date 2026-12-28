(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import mutation_cell_laws counter_word.
Import ListNotations.

(* Each command belongs to a particular handle. The caller supplies the
   linearization order, including the old values reported to each child.
   A rejected command has no successor and transfers no rights. *)
Module CounterHistory.
Import MutationCellLaws CounterWord.

Inductive Command :=
| Issue (key : nat) (amount : N)
| Commit (key : nat) (amount old : N)
| Cancel (key : nat) (amount : N)
| Sample (value : N)
| Join (key : nat).

Record State := state {
  cell : CountCellState;
  closed : list nat;
  joined : list nat;
  bank : Memory
}.

Definition start d m id gen :=
  state (mkCountCellState id gen 0 [] true) [] [] (put d m 0).

Record Valid d s : Prop := valid {
  bounds : count_cell_inv (cell s);
  represented : represents d (bank s) (cell s);
  unique : NoDup (closed s);
  separate : forall t, In t (cc_tokens (cell s)) -> ~ In (ao_req t) (closed s);
  once : NoDup (joined s);
  terminal : incl (joined s) (closed s);
  capacity : length (closed s) + length (cc_tokens (cell s)) <= 8
}.

Lemma initialized d m id gen : authorized d = true -> Valid d (start d m id gen).
Proof.
  intro grant. constructor.
  - unfold count_cell_inv. cbn. split; [discriminate|]. split; [constructor|contradiction].
  - exact (proj1 (put_exact d m 0 grant (N.le_0_l _))).
  - constructor.
  - intros t. contradiction.
  - constructor.
  - intros k. contradiction.
  - cbn. lia.
Qed.

Definition step d h s cmd :=
  let cc := cell s in
  if handle_valid cc h then
    match cmd with
    | Issue k n =>
        if mem_nat k (closed s) || (8 <=? length (closed s) + length (cc_tokens cc))
        then None else
        match cc_issue_allowance cc k n with
        | Some next => Some (state next (closed s) (joined s) (bank s))
        | None => None
        end
    | Commit k n old =>
        match take_req k (cc_tokens cc), cc_commit_add cc h k,
              execute d (bank s) opcode n with
        | Some (tok, _), Some next, Some (seen, after) =>
            if N.eqb (ao_amount tok) n && N.eqb seen old
            then Some (state next (k :: closed s) (joined s) after) else None
        | _, _, _ => None
        end
    | Cancel k n =>
        match take_req k (cc_tokens cc), cc_cancel_precommit cc k with
        | Some (tok, _), Some next =>
            if N.eqb (ao_amount tok) n
            then Some (state next (k :: closed s) (joined s) (bank s)) else None
        | _, _ => None
        end
    | Sample v =>
        match observe d (bank s) with
        | Some seen => if N.eqb seen v then Some s else None
        | None => None
        end
    | Join k =>
        if mem_nat k (closed s) && negb (mem_nat k (joined s))
        then Some (state cc (closed s) (k :: joined s) (bank s)) else None
    end
  else None.

(* Sequential specification over scalar observations, independent of byte
   execution and token lookup. A cancelled request contributes zero. *)
Definition contribution cmd :=
  match cmd with Commit _ n _ => n | _ => 0%N end.
Definition observed (total : N) cmd :=
  match cmd with Commit _ _ old | Sample old => old = total | _ => True end.
Definition finished cmd := match cmd with Commit k _ _ | Cancel k _ => [k] | _ => [] end.

Record Advances d s cmd t : Prop := advances {
  stable : Valid d t;
  framed : frame d (bank s) (bank t);
  witnessed : observed (cc_committed (cell s)) cmd;
  balance : cc_committed (cell t) = (cc_committed (cell s) + contribution cmd)%N;
  completed : closed t = finished cmd ++ closed s;
  identity : cc_id (cell t) = cc_id (cell s) /\ cc_gen (cell t) = cc_gen (cell s)
}.

Lemma none_seen k xs : mem_nat k xs = false -> ~ In k xs.
Proof. intros no yes. apply mem_nat_In in yes. congruence. Qed.

Lemma removed k xs tok rest : take_req k xs = Some (tok, rest) -> length xs = S (length rest).
Proof.
  revert rest. induction xs as [|x xs ih]; intros rest found; [discriminate|].
  cbn [take_req] in found. destruct (k =? ao_req x) in found.
  - inversion found. reflexivity.
  - destruct (take_req _ _) as [[t ys]|] eqn:pick; [|discriminate].
    inversion found; subst. cbn [length]. now rewrite (ih ys eq_refl).
Qed.

Lemma retire_token d s k tok rest next after :
  Valid d s -> take_req k (cc_tokens (cell s)) = Some (tok, rest) ->
  count_cell_inv next -> cc_tokens next = rest -> represents d after next ->
  Valid d (state next (k :: closed s) (joined s) after).
Proof.
  intros [[_ [nd _]] _ uniq sep joins incls size] found inv tokens read.
  destruct (take_req_sound _ _ _ _ found) as [req [member [_ [subset gone]]]].
  destruct (gone nd) as [_ absent].
  constructor; cbn [cell bank closed joined]; try assumption.
  - constructor; [rewrite <- req; exact (sep tok member)|assumption].
  - rewrite tokens. intros t inside [same|past].
    + apply absent. rewrite same. now apply in_map.
    + exact (sep t (subset t inside) past).
  - intros r hr. right. now apply incls.
  - rewrite tokens. pose proof (removed _ _ _ _ found). cbn [length]. lia.
Qed.

Lemma commit_identity cc h k next :
  cc_commit_add cc h k = Some next ->
  cc_id next = cc_id cc /\ cc_gen next = cc_gen cc.
Proof.
  unfold cc_commit_add. destruct (negb _); [discriminate|].
  destruct (take_req _ _) as [[tok rest]|]; [|discriminate].
  destruct (_ && _); [|discriminate]. intro ok. inversion ok. auto.
Qed.

Theorem one_step d h s cmd t : Valid d s -> step d h s cmd = Some t -> Advances d s cmd t.
Proof.
  intros inv. unfold step. destruct (handle_valid (cell s) h) eqn:live; [|discriminate].
  destruct cmd as [k n|k n old|k n|v|k].
  - destruct (_ || _) eqn:gate; [discriminate|].
    apply orb_false_iff in gate as [fresh space]. apply none_seen in fresh. apply Nat.leb_gt in space.
    destruct (cc_issue_allowance _ _ _) as [next|] eqn:issue; [|discriminate].
    intro ok. inversion ok; subst t.
    destruct inv as [safe read distinct sep unique_j subset size].
    pose proof (proj1 (proj1 (mut_count_cell_conserves_bound _ safe) _ _ _ issue)) as safe'.
    unfold cc_issue_allowance in issue.
    destruct (_ || _) in issue; [discriminate|].
    destruct (N.leb _ _) in issue; [|discriminate]. inversion issue; subst next.
    constructor; cbn [cell bank closed joined cc_committed cc_id cc_gen contribution observed finished app].
    + constructor; cbn [cell bank closed joined cc_tokens]; try assumption.
      * intros t [<-|inside]; [exact fresh|now apply sep].
      * cbn [length]. lia.
    + intros q _. auto.
    + exact I.
    + now rewrite N.add_0_r.
    + reflexivity.
    + auto.
  - destruct (take_req _ _) as [[tok rest]|] eqn:found; [|discriminate].
    destruct (cc_commit_add _ _ _) as [next|] eqn:commit; [|discriminate].
    destruct (commit_refines _ _ _ _ _ _ _ _ (bounds _ _ inv) (represented _ _ inv) found commit)
      as [_ [_ [_ [_ [sum [tokens [update [read [kept [safe _]]]]]]]]]].
    destruct (execute d (bank s) opcode n) as [[seen after]|] eqn:exec; [|discriminate].
    destruct (_ && _) eqn:check; [|discriminate].
    rewrite andb_true_iff, !N.eqb_eq in check. destruct check as [<- <-].
    rewrite update in exec. inversion exec; subst seen after.
    intro ok. inversion ok; subst t.
    constructor.
    + eapply retire_token; eassumption.
    + exact kept.
    + reflexivity.
    + exact sum.
    + reflexivity.
    + exact (commit_identity _ _ _ _ commit).
  - destruct (take_req _ _) as [[tok rest]|] eqn:found; [|discriminate].
    destruct (cc_cancel_precommit _ _) as [next|] eqn:cancel; [|discriminate].
    destruct (N.eqb _ _); [|discriminate]. intro ok. inversion ok; subst t.
    destruct (mut_count_cell_conserves_bound _ (bounds _ _ inv)) as [_ [_ [preserve _]]].
    pose proof (proj1 (preserve _ _ cancel)) as safe.
    unfold cc_cancel_precommit in cancel. rewrite found in cancel. inversion cancel; subst next.
    constructor.
    + eapply retire_token; [exact inv|exact found|exact safe|reflexivity|exact (represented _ _ inv)].
    + intros q _. auto.
    + exact I.
    + cbn [cell cc_committed contribution]. now rewrite N.add_0_r.
    + reflexivity.
    + auto.
  - pose proof (represented _ _ inv) as read. unfold represents in read. rewrite read.
    destruct (N.eqb _ _) eqn:check; [|discriminate]. apply N.eqb_eq in check.
    intro ok. inversion ok; subst t. constructor; try assumption.
    + intros q _. auto.
    + exact (eq_sym check).
    + cbn [contribution]. now rewrite N.add_0_r.
    + reflexivity.
    + auto.
  - destruct (_ && _) eqn:gate; [|discriminate].
    rewrite andb_true_iff, negb_true_iff, mem_nat_In in gate. destruct gate as [done fresh].
    intro ok. inversion ok; subst t.
    constructor.
    + destruct inv. constructor; cbn [cell bank closed joined]; try assumption.
      * constructor; [now apply none_seen|assumption].
      * intros x [<-|inside]; auto.
    + intros q _. auto.
    + exact I.
    + cbn [cell contribution]. now rewrite N.add_0_r.
    + reflexivity.
    + auto.
Qed.

Fixpoint run d s (events : list (CountHandle * Command)) :=
  match events with
  | [] => Some s
  | (h, cmd) :: more =>
      match step d h s cmd with
      | None => None
      | Some next => run d next more
      end
  end.

Fixpoint credits (events : list (CountHandle * Command)) :=
  match events with
  | [] => 0%N
  | (_, cmd) :: more => (contribution cmd + credits more)%N
  end.

Fixpoint linearized (old : N) (events : list (CountHandle * Command)) : Prop :=
  match events with
  | [] => True
  | (_, cmd) :: more => observed old cmd /\ linearized (old + contribution cmd) more
  end.

Definition decisions (events : list (CountHandle * Command)) :=
  flat_map (fun event => finished (snd event)) events.

Theorem history d s events t : Valid d s -> run d s events = Some t ->
  Valid d t /\ frame d (bank s) (bank t) /\
  linearized (cc_committed (cell s)) events /\
  cc_committed (cell t) = (cc_committed (cell s) + credits events)%N /\
  closed t = rev (decisions events) ++ closed s /\
  cc_id (cell t) = cc_id (cell s) /\ cc_gen (cell t) = cc_gen (cell s).
Proof.
  revert s. induction events as [|[h cmd] more ih]; intros s safe replay.
  - inversion replay; subst t. cbn [credits decisions flat_map rev app linearized].
    rewrite N.add_0_r. split; [assumption|]. split; [intros q _; auto|auto].
  - cbn [run] in replay. destruct (step _ _ _ _) as [next|] eqn:ok; [|discriminate].
    destruct (one_step _ _ _ _ _ safe ok) as [inv unchanged reads total done [id gen]].
    destruct (ih _ inv replay) as [end_inv [kept [obs [sum [seen [id' gen']]]]]].
    split; [assumption|]. split.
    + intros q away. destruct (unchanged q away), (kept q away). split; congruence.
    + cbn [credits linearized]. rewrite <- total. split; [auto|].
      split; [lia|]. split; [|split; congruence].
      unfold decisions in *. cbn [flat_map snd]. rewrite seen, done, rev_app_distr, app_assoc.
      destruct cmd; reflexivity.
Qed.

Theorem from_zero d m id gen events t :
  authorized d = true -> run d (start d m id gen) events = Some t ->
  linearized 0 events /\ NoDup (decisions events) /\
  observe d (bank t) = Some (credits events) /\
  (credits events + outstanding_sum (cc_tokens (cell t)) <= U64_MAX)%N /\
  frame d m (bank t).
Proof.
  intros grant replay.
  destruct (history _ _ _ _ (initialized _ _ _ _ grant) replay)
    as [safe [kept [obs [balance' [seen _]]]]].
  change (cc_committed (cell t) = credits events) in balance'.
  destruct safe as [[bound _] read distinct _ _ _ _].
  unfold represents in read. rewrite balance' in bound, read.
  rewrite seen in distinct. cbn [start closed] in distinct. rewrite app_nil_r in distinct.
  split; [exact obs|]. split.
  - apply NoDup_rev in distinct. now rewrite rev_involutive in distinct.
  - split; [assumption|]. split; [assumption|].
    intros q away. destruct (kept q away) as [b a]. rewrite b, a.
    apply (proj2 (put_exact d m 0 grant (N.le_0_l _))). exact away.
Qed.

(* Reset is an exclusive act after all completions have been collected.
   The eight request slots stay reserved until this transition. *)
Definition retire d s :=
  let cc := cell s in
  if forallb (fun k => mem_nat k (joined s)) (closed s) &&
     N.ltb (N.of_nat (cc_gen cc)) 4294967295 && authorized d then
    match cc_retire_generation cc with
    | None => None
    | Some next => Some (state next [] [] (put d (bank s) 0))
    end
  else None.

Theorem joined_reset d s t : Valid d s -> retire d s = Some t ->
  cc_tokens (cell s) = [] /\ incl (closed s) (joined s) /\ incl (joined s) (closed s) /\
  cc_gen (cell t) = S (cc_gen (cell s)) /\ (N.of_nat (cc_gen (cell t)) <= 4294967295)%N /\
  Valid d t /\ observe d (bank t) = Some 0%N /\ frame d (bank s) (bank t) /\
  (forall events final h cmd, run d t events = Some final ->
    ch_gen h <= cc_gen (cell s) -> step d h final cmd = None).
Proof.
  intro safe. unfold retire. destruct (_ && _) eqn:ready; [|discriminate].
  rewrite !andb_true_iff, N.ltb_lt, forallb_forall in ready.
  destruct ready as [[collected bound] grant].
  unfold cc_retire_generation. destruct (cc_tokens _) as [|tok rest]; [|discriminate].
  intro ok. inversion ok; subst t.
  pose proof (initialized d (bank s) (cc_id (cell s)) (S (cc_gen (cell s))) grant) as fresh.
  split; [reflexivity|]. split; [intros r hr; now apply mem_nat_In, collected|].
  split; [exact (terminal _ _ safe)|]. split; [reflexivity|].
  split; [cbn [cell cc_gen]; lia|]. split; [exact fresh|].
  destruct (put_exact d (bank s) 0 grant (N.le_0_l _)) as [read kept].
  split; [exact read|]. split; [exact kept|].
  intros events final h cmd replay stale.
  destruct (history _ _ _ _ fresh replay) as [_ [_ [_ [_ [_ [_ same]]]]]].
  cbn [start cell cc_gen] in same. unfold step, handle_valid.
  rewrite (proj2 (Nat.eqb_neq (ch_gen h) (cc_gen (cell final))) ltac:(lia)), andb_false_r.
  reflexivity.
Qed.

(* A stale request must also fail after further generations, even when
   both its scalar index and its key are reused. *)
Inductive Sessions d : State -> State -> Prop :=
| ongoing s events t : run d s events = Some t -> Sessions d s t
| restart s events mid next t :
    run d s events = Some mid -> retire d mid = Some next ->
    Sessions d next t -> Sessions d s t.

Theorem no_revival d s t : Sessions d s t -> Valid d s ->
  Valid d t /\ cc_gen (cell s) <= cc_gen (cell t) /\
  forall h cmd, ch_gen h < cc_gen (cell s) -> step d h t cmd = None.
Proof.
  intro run'. induction run' as [s events t ok|s events mid next t ok reset _ ih]; intro safe.
  - destruct (history _ _ _ _ safe ok) as [closed' [_ [_ [_ [_ [_ same]]]]]].
    split; [assumption|]. split; [lia|]. intros h cmd stale.
    unfold step, handle_valid.
    rewrite (proj2 (Nat.eqb_neq (ch_gen h) (cc_gen (cell t))) ltac:(lia)), andb_false_r.
    reflexivity.
  - destruct (history _ _ _ _ safe ok) as [valid_mid [_ [_ [_ [_ [_ same]]]]]].
    destruct (joined_reset _ _ _ valid_mid reset) as [_ [_ [_ [succ [_ [fresh _]]]]]].
    destruct (ih fresh) as [final [mono refuse]]. split; [assumption|]. split; [lia|].
    intros h cmd stale. apply refuse. lia.
Qed.

Definition a := mkCountHandle 9 7 0.
Definition b := mkCountHandle 9 7 1.
Definition initial := start example empty_bank 9 7.
Definition reserve := [(a, Issue 1 3); (b, Issue 2 2)].
Definition settle events :=
  match run example initial events with Some s => observe example (bank s) | None => None end.
Definition reset events :=
  match run example initial events with
  | Some s => retire example s
  | None => None
  end.

Example interleaved :
  settle (reserve ++ [(a, Commit 1 3 0); (a, Sample 3); (b, Commit 2 2 3)]) = Some 5%N /\
  settle (reserve ++ [(b, Commit 2 2 0); (a, Sample 2); (a, Commit 1 3 2)]) = Some 5%N /\
  settle [(a, Issue 1 U64_MAX); (a, Cancel 1 U64_MAX);
          (b, Issue 2 U64_MAX); (b, Commit 2 U64_MAX 0)] = Some U64_MAX /\
  (match reset (reserve ++ [(a, Commit 1 3 0); (b, Cancel 2 2); (b, Join 2); (a, Join 1)]) with
   | Some s =>
       match step example (mkCountHandle 9 8 0) s (Issue 1 4) with
       | Some t => observe example (bank t) = Some 0%N /\ step example a t (Commit 1 4 0) = None
       | None => False
       end
   | None => False
   end).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example refused_histories :
  settle (reserve ++ [(a, Commit 1 2 0)]) = None /\
  settle (reserve ++ [(b, Commit 2 2 0); (a, Commit 1 3 0)]) = None /\
  settle (reserve ++ [(a, Commit 1 3 0); (a, Sample 0)]) = None /\
  settle (reserve ++ [(a, Commit 1 3 0); (a, Cancel 1 3)]) = None /\
  settle (reserve ++ [(a, Cancel 1 3); (a, Issue 1 3)]) = None /\
  settle (reserve ++ [(a, Commit 1 3 0); (a, Join 1); (a, Issue 1 3)]) = None /\
  settle (reserve ++ [(a, Cancel 1 2)]) = None /\
  settle (reserve ++ [(a, Join 1)]) = None /\
  settle (reserve ++ [(a, Cancel 1 3); (a, Join 1); (a, Join 1)]) = None /\
  settle [(a, Issue 1 U64_MAX); (b, Sample 0); (b, Issue 2 1)] = None /\
  reset (reserve ++ [(a, Commit 1 3 0); (b, Cancel 2 2); (b, Join 2)]) = None /\
  reset (reserve ++ [(a, Commit 1 3 0); (a, Join 1)]) = None.
Proof. repeat split; reflexivity. Qed.

End CounterHistory.
