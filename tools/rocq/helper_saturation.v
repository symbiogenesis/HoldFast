(* SPDX-License-Identifier: Apache-2.0 *)
(* Least [helper footprints](../../docs/language/first-release.md#package-effect-contracts)
   on a fixed finite set of resolved effects and substitutions. Each
   visible place maps to its actual place. Each invoked callback expands
   to its checked footprint, which may call a forwarded parameter. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import release_effects loan_saturation.
Import ListNotations ReleaseEffects.

Module HelperSaturation.

Inductive atom := Read (p : nat) | Write (p : nat) | Invoke (f : CallIdentity).
Definition row := (CallIdentity * atom)%type.

(* A write also discharges a read, as in [fp_subset](release_effects.v#fp_subset). *)
Definition atoms fp :=
  map Read (fp_reads fp ++ fp_writes fp) ++ map Write (fp_writes fp) ++ map Invoke (fp_calls fp).
Definition allows fp a := In a (atoms fp).
Lemma read fp p : allows fp (Read p) <-> In p (fp_reads fp ++ fp_writes fp).
Proof.
  unfold allows, atoms. rewrite !in_app_iff, !in_map_iff.
  split.
  - intros [[x [eq hit]]|[[x [eq hit]]|[x [eq hit]]]]; try discriminate.
    injection eq as <-. now apply in_app_iff.
  - intro H. left. exists p. split; [reflexivity|now apply in_app_iff].
Qed.
Lemma write fp p : allows fp (Write p) <-> In p (fp_writes fp).
Proof.
  unfold allows, atoms. rewrite !in_app_iff, !in_map_iff.
  split.
  - intros [[x [eq hit]]|[[x [eq hit]]|[x [eq hit]]]]; try discriminate.
    now injection eq as <-.
  - intro H. right. left. now exists p.
Qed.
Lemma invoke fp f : allows fp (Invoke f) <-> In f (fp_calls fp).
Proof.
  unfold allows, atoms. rewrite !in_app_iff, !in_map_iff.
  split.
  - intros [[x [eq hit]]|[[x [eq hit]]|[x [eq hit]]]]; try discriminate.
    now injection eq as <-.
  - intro H. right. right. now exists f.
Qed.
Lemma reads_write fp p : allows fp (Write p) -> allows fp (Read p).
Proof. rewrite write,read. intro H. apply in_or_app. now right. Qed.

Lemma subset x y : fp_subset x y <-> forall a, allows x a -> allows y a.
Proof.
  split.
  - intros [R [W C]] [p|p|f].
    + rewrite !read. intros H. apply in_app_or in H as [h|h]; [now apply R|].
      apply in_or_app. right. now apply W.
    + rewrite !write. apply W.
    + rewrite !invoke. apply C.
  - intro H. split; [|split]; intros p h.
    + apply read,H,read. apply in_or_app. now left.
    + now apply write,H,write.
    + now apply invoke,H,invoke.
Qed.

Inductive binding :=
| Place (callee caller : CallIdentity) (formal actual : nat)
| Callback (callee caller formal : CallIdentity) (actual : Footprint).
Record program := Program {
  bodies : list (CallIdentity * Footprint);
  binds : list binding
}.

Inductive derives (g : program) : row -> Prop :=
| direct f fp a : In (f,fp) (bodies g) -> allows fp a -> derives g (f,a)
| read_place f h p q : In (Place f h p q) (binds g) -> derives g (f,Read p) -> derives g (h,Read q)
| write_place f h p q : In (Place f h p q) (binds g) -> derives g (f,Write p) -> derives g (h,Write q)
| callback f h c fp a : In (Callback f h c fp) (binds g) ->
    derives g (f,Invoke c) -> allows fp a -> derives g (h,a).

Definition closed g (b : CallIdentity -> Footprint) :=
  (forall f fp, In (f,fp) (bodies g) -> fp_subset fp (b f)) /\
  (forall f h p q, In (Place f h p q) (binds g) ->
    (allows (b f) (Read p) -> allows (b h) (Read q)) /\
    (allows (b f) (Write p) -> allows (b h) (Write q))) /\
  (forall f h c fp, In (Callback f h c fp) (binds g) ->
    allows (b f) (Invoke c) -> fp_subset fp (b h)).

Lemma bounded g b : closed g b -> forall x, derives g x -> allows (b (fst x)) (snd x).
Proof.
  intros [body [place call]] x H. induction H as [f fp a hit ok|f h p q hit _ IH|f h p q hit _ IH|f h c fp a hit _ IH ok].
  - exact (proj1 (subset _ _) (body _ _ hit) a ok).
  - exact (proj1 (place _ _ _ _ hit) IH).
  - exact (proj2 (place _ _ _ _ hit) IH).
  - exact (proj1 (subset _ _) (call _ _ _ _ hit IH) a ok).
Qed.

Definition same (x y : row) := call_id_eqb (fst x) (fst y) &&
  match snd x, snd y with
  | Read p,Read q | Write p,Write q => p =? q
  | Invoke f,Invoke h => call_id_eqb f h
  | _,_ => false
  end.
Lemma same_eq x y : same x y = true <-> x = y.
Proof.
  destruct x as [x [p|p|p]], y as [y [q|q|q]]; unfold same; cbn [fst snd];
    rewrite andb_true_iff,call_id_eqb_eq; try rewrite Nat.eqb_eq; try rewrite call_id_eqb_eq;
    (split; [intros [-> H]; try discriminate; now subst|intro H; inversion H; auto]).
Qed.

Definition member x := existsb (same x).
Lemma member_in x rows : member x rows = true <-> In x rows.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros [y [hit eq]]. now apply same_eq in eq; subst.
  - intro H. exists x. split; [assumption|now apply same_eq].
Qed.
Definition seeds g := flat_map (fun b => map (fun a => (fst b,a)) (atoms (snd b))) (bodies g).
Definition routes (b : binding) : list (row * row) :=
  match b with
  | Place f h p q => [((f,Read p),(h,Read q)); ((f,Write p),(h,Write q))]
  | Callback f h c fp => map (fun a => ((f,Invoke c),(h,a))) (atoms fp)
  end.
Definition rules g := flat_map routes (binds g).
Definition next g x := map snd (filter (fun r => same x (fst r)) (rules g)).
Lemma move g x y :
  In y (next g x) <-> exists b, In b (binds g) /\ In (x,y) (routes b).
Proof.
  unfold next,rules. rewrite in_map_iff. split.
  - intros [[s t] [<- hit]]. apply filter_In in hit as [inside eq]. apply same_eq in eq.
    cbn in eq. subst x. now apply in_flat_map.
  - intro H. exists (x,y). split; [reflexivity|]. apply filter_In.
    split; [now apply in_flat_map|now apply same_eq].
Qed.

Lemma matches g x : FiniteFlow.derives (seeds g) (next g) x <-> derives g x.
Proof.
  split.
  - induction 1 as [x H|x y _ IH H].
    + apply in_flat_map in H as [[f fp] [hit row]]. apply in_map_iff in row as [a [<- ok]].
      exact (direct g f fp a hit ok).
    + apply move in H as [[f h p q|f h c fp] [hit row]].
      * destruct row as [eq|[eq|[]]]; injection eq as <- <-.
        -- exact (read_place _ _ _ _ _ hit IH).
        -- exact (write_place _ _ _ _ _ hit IH).
      * apply in_map_iff in row as [a [eq ok]]. injection eq as <- <-.
        exact (callback _ _ _ _ _ _ hit IH ok).
  - induction 1 as [f fp a hit ok|f h p q hit _ IH|f h p q hit _ IH|f h c fp a hit _ IH ok].
    + apply FiniteFlow.seed. apply in_flat_map. exists (f,fp). split; [exact hit|].
      apply in_map_iff. now exists a.
    + eapply FiniteFlow.step; [exact IH|apply move]. exists (Place f h p q). split; [exact hit|now left].
    + eapply FiniteFlow.step; [exact IH|apply move]. exists (Place f h p q). split; [exact hit|now right; left].
    + eapply FiniteFlow.step; [exact IH|apply move]. exists (Callback f h c fp).
      split; [exact hit|apply in_map_iff; now exists a].
Qed.

Definition run g fuel := FiniteFlow.run member (seeds g) (next g) fuel [].
Definition space g := seeds g ++ map snd (rules g).
Definition budget g := S (length (space g)).

Theorem terminates g : exists rows, forall fuel, budget g <= fuel -> run g fuel = Some rows.
Proof.
  assert (cover : forall x, FiniteFlow.derives (seeds g) (next g) x -> In x (space g)).
  { intros x H. destruct H as [x hit|x y _ hit]; apply in_or_app; [now left|right].
    apply move in hit. apply in_map_iff. exists (x,y). split; [reflexivity|now apply in_flat_map]. }
  destruct (FiniteFlow.sufficient member member_in _ _ _ (budget g) [] cover)
    as [rows done]; [intros x []|apply NoDup_nil|exact (Nat.lt_succ_diag_r _)|].
  exists rows. intros fuel bound. replace fuel with (budget g + (fuel - budget g)) by lia.
  exact (FiniteFlow.stable _ _ _ _ _ _ _ done).
Qed.

Definition select rows f := map snd (filter (fun x : row => call_id_eqb f (fst x)) rows).
Lemma selected g fuel rows : run g fuel = Some rows ->
  forall f a, In a (select rows f) <-> derives g (f,a).
Proof.
  intros H f a. rewrite <- matches,
      <- (FiniteFlow.exact member member_in _ _ fuel [] rows (fun _ h => False_ind _ h) H (f,a)).
  unfold select. rewrite in_map_iff. split.
  - intros [[h b] [<- hit]]. apply filter_In in hit as [row eq]. apply call_id_eqb_eq in eq. now subst.
  - intro hit. exists (f,a). split; [reflexivity|]. apply filter_In. split; [exact hit|now apply call_id_eqb_eq].
Qed.

Definition collect {A : Type} (get : atom -> option A) xs :=
  flat_map (fun a => match get a with Some x => [x] | None => [] end) xs.
Lemma collected {A} (get : atom -> option A) inject xs x :
  (forall a y, get a = Some y <-> a = inject y) ->
  (In x (collect get xs) <-> In (inject x) xs).
Proof.
  intro H. unfold collect. rewrite in_flat_map. split.
  - intros [a [hit found]]. destruct (get a) eqn:E; [|contradiction].
    destruct found as [<-|[]]. now apply H in E; subst.
  - intro hit. exists (inject x). split; [assumption|].
    rewrite (proj2 (H _ _) eq_refl). now left.
Qed.
Definition summary rows f :=
  let xs := select rows f in
  mkFootprint (collect (fun a => match a with Read p => Some p | _ => None end) xs)
              (collect (fun a => match a with Write p => Some p | _ => None end) xs)
              (collect (fun a => match a with Invoke c => Some c | _ => None end) xs).

Lemma read_back g f p : derives g (f,Write p) -> derives g (f,Read p).
Proof.
  intro H. remember (f,Write p) as x eqn:E. revert f p E.
  induction H as [f fp a hit ok|f h p q hit _ IH|f h p q hit _ IH|f h c fp a hit src IH ok];
    intros k r E; inversion E; subst.
  - eapply direct; [exact hit|now apply reads_write].
  - eapply read_place; [exact hit|now apply IH].
  - eapply callback; [exact hit|exact src|now apply reads_write].
Qed.

Theorem exact g fuel rows : run g fuel = Some rows ->
  forall f a, allows (summary rows f) a <-> derives g (f,a).
Proof.
  intros H f a. pose proof (selected _ _ _ H f) as hit.
  assert (R : forall p, In p (fp_reads (summary rows f)) <-> derives g (f,Read p)).
  { intro p. rewrite <- hit. apply collected. intros [q|q|c] y; split; congruence. }
  assert (W : forall p, In p (fp_writes (summary rows f)) <-> derives g (f,Write p)).
  { intro p. rewrite <- hit. apply collected. intros [q|q|c] y; split; congruence. }
  destruct a as [p|p|c].
  - rewrite read,in_app_iff,R,W. split; [intros [ok|ok]; [assumption|now apply read_back]|now left].
  - now rewrite write,W.
  - rewrite invoke, <- hit. apply collected. intros [q|q|d] y; split; congruence.
Qed.

Theorem least g fuel rows : run g fuel = Some rows ->
  closed g (summary rows) /\ forall b, closed g b -> forall f, fp_subset (summary rows f) (b f).
Proof.
  intro H. pose proof (exact _ _ _ H) as E. split.
  - split; [|split].
    + intros f fp hit. apply subset. intros a ok. apply E. now apply direct with fp.
    + intros f h p q hit. rewrite !E. split; intro hyp.
      * exact (read_place _ _ _ _ _ hit hyp).
      * exact (write_place _ _ _ _ _ hit hyp).
    + intros f h c fp hit src. apply subset. intros a ok. apply E. apply E in src.
      exact (callback _ _ _ _ _ _ hit src ok).
  - intros b valid f. apply subset. intros a ok. apply E in ok.
    exact (bounded _ _ valid (f,a) ok).
Qed.

Theorem restored g fuel rows f h c p : run g fuel = Some rows ->
  In (Callback f h c (exec_write_and_restore p)) (binds g) ->
  derives g (f,Invoke c) -> ~ fp_subset (summary rows h) (reads_only_bound p).
Proof.
  intros H hit invoked bound. destruct (least _ _ _ H) as [[_ [_ cb]] _].
  apply (write_and_restore_violates_reads_only_direct p).
  eapply footprint_subset_trans; [|exact bound]. apply (cb _ _ _ _ hit). now apply (exact _ _ _ H).
Qed.

Definition checks g fuel f bound :=
  option_map (fun rows =>
    forallb (fun a => member (f,a) (map (fun b => (f,b)) (atoms bound))) (select rows f))
    (run g fuel).
Definition within g f bound := forall a, derives g (f,a) -> allows bound a.

Theorem decision g fuel f bound : budget g <= fuel ->
  (checks g fuel f bound = Some true <-> within g f bound) /\
  (checks g fuel f bound = Some false <-> ~ within g f bound).
Proof.
  intro enough. destruct (terminates g) as [rows done].
  specialize (done fuel enough). unfold checks. rewrite done. cbn [option_map].
  assert (iff : forallb (fun a => member (f,a) (map (fun b => (f,b)) (atoms bound)))
    (select rows f) = true <-> within g f bound).
  { rewrite forallb_forall. split.
    - intros H a need. apply (selected _ _ _ done) in need. apply H,member_in in need.
      apply in_map_iff in need as [b [E ok]]. now injection E as ->.
    - intros H a need. apply member_in,in_map_iff. exists a. split; [reflexivity|].
      apply H. now apply (selected _ _ _ done). }
  rewrite <- iff. destruct (forallb _ _); intuition discriminate.
Qed.
End HelperSaturation.

Module HelperAudit.
Import HelperSaturation.
Definition terminates : forall g, exists rows, forall fuel,
  budget g <= fuel -> run g fuel = Some rows := HelperSaturation.terminates.
Definition exact : forall g fuel rows, run g fuel = Some rows -> forall f a,
  allows (summary rows f) a <-> derives g (f,a) := HelperSaturation.exact.
Definition least : forall g fuel rows, run g fuel = Some rows ->
  closed g (summary rows) /\ forall b, closed g b -> forall f, fp_subset (summary rows f) (b f) :=
  HelperSaturation.least.
Definition restored : forall g fuel rows f h c p, run g fuel = Some rows ->
  In (Callback f h c (exec_write_and_restore p)) (binds g) ->
  derives g (f,Invoke c) -> ~ fp_subset (summary rows h) (reads_only_bound p) := HelperSaturation.restored.
Definition decision : forall g fuel f bound, budget g <= fuel ->
  (checks g fuel f bound = Some true <-> forall a, derives g (f,a) -> allows bound a) /\
  (checks g fuel f bound = Some false <-> ~ (forall a, derives g (f,a) -> allows bound a)) :=
  HelperSaturation.decision.

(* A callback travels through two parameters. A mapped write travels
   further through a place argument, including a recursive identity edge. *)
Local Definition helper n := mkCallId 1 2 n n.
Local Definition action n := mkCallId 1 3 n n.
Local Definition forwarded := Program
  [(helper 0,mkFootprint [] [] [action 1])]
  [Callback (helper 0) (helper 1) (action 1) (mkFootprint [] [] [action 2]);
   Callback (helper 1) (helper 2) (action 2) (exec_write_and_restore 7);
   Callback (helper 1) (helper 3) (action 2) fp_empty;
   Callback (helper 1) (helper 3) (action 3) (exec_write_and_restore 7);
   Place (helper 2) (helper 4) 7 9;
   Place (helper 4) (helper 4) 9 9;
   Place (helper 3) (helper 3) 1 1].

Example controls :
  let check := checks forwarded (budget forwarded) in
  check (helper 1) (mkFootprint [] [] [action 2]) = Some true /\
  check (helper 1) (mkFootprint [] [] [helper 2]) = Some false /\
  check (helper 2) (reads_only_bound 7) = Some false /\
  check (helper 3) fp_empty = Some true /\
  check (helper 4) (exec_write_and_restore 7) = Some false /\
  check (helper 4) (mkFootprint [] [9] []) = Some true /\
  checks forwarded 1 (helper 4) fp_empty = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
End HelperAudit.
