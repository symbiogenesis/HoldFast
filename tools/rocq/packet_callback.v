(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_registers packet_caller_switch
  packet_context packet_context_roots packet_scratch.
Import ListNotations.

(* A callback can reach memory outside the harness stack. Keep the
   [instruction rules](packet_steps.v#execute_with), including tagged
   transfers, but allow ordinary traffic everywhere. The stack exclusion
   below follows from data authority, independently of the text or PC. *)
Module PacketCallback.
Import PacketSteps.
Module R := PacketContextRoots.
Module S := PacketCallerSwitch.
Module V := PacketRegisters.
Module E := PacketExecution.
Module A := PacketContext.
Local Open Scope N_scope.

Definition step := execute_with (transfer_in (fun _ _ => true)).

(* Every successful tagged load needs an initialized first byte. Enumerate
   candidate aligned slots from store addresses and consult the current
   tags. Repeated candidates do not change the set of reachable roots. *)
Definition registers := map N.of_nat (seq 0 32).
Definition cell s q :=
  if q mod 8 =? 0 then
    match C.project (tags s (q/8)), B.last_write (memory s) q with
    | Some c, Some _ => [(q,c)]
    | _, _ => []
    end
  else [].

Definition inventory s waiting :=
  R.snapshot
    (flat_map (fun r =>
      match C.project (bank s r) with Some c => [c] | None => [] end) registers)
    waiting
    (flat_map (fun entry => cell s (fst entry)) (memory s)).

Lemma census s waiting q c :
  In (q,c) (R.tags (inventory s waiting)) <->
  q mod 8 = 0 /\ C.project (tags s (q/8)) = Some c /\
    exists b, B.last_write (memory s) q = Some b.
Proof.
  cbn [inventory R.tags]. rewrite in_flat_map. split.
  - intros [[a v] [_ member]]. cbn [fst] in member. unfold cell in member.
    destruct (N.eqb_spec (a mod 8) 0) as [aligned|]; [|contradiction].
    destruct (C.project _) eqn:cap; [|contradiction].
    destruct (B.last_write _ _) eqn:byte; [|contradiction].
    destruct member as [equal|[]]. injection equal as -> ->.
    split; [assumption|]. split; [assumption|eauto].
  - intros [aligned [cap [b byte]]]. exists (q,Some b). split.
    + revert byte. induction (memory s) as [|[a v] xs ih]; [discriminate|].
      cbn [B.last_write]. destruct (N.eqb_spec a q) as [->|ne]; [intros ->; now left|intro; right; auto].
    + cbn [fst]. unfold cell. rewrite aligned, cap, byte. now left.
Qed.

Definition grants inv := R.closure (R.seed inv) (R.tags inv).
Definition outside q := q < C.stack \/ C.top <= q.
Definition apart world := forall q, A.covers world q -> outside q.

Lemma separate inv :
  R.permit S.stack inv = true -> apart (grants inv).
Proof.
  intros approved q [c [known hit]].
  pose proof (proj1 (R.decision _ _) approved c (proj1 (R.exact_closure _ _ _) known) q hit) as clear.
  assert (absent : ~ (C.stack <= q < C.top)).
  { intro inside. apply Bool.diff_false_true. rewrite <- clear. now apply E.A.interval. }
  unfold outside. lia.
Qed.

Lemma numbered r : In r registers <-> r < 32.
Proof.
  unfold registers. rewrite in_map_iff. split.
  - intros [n [<- member]]. apply in_seq in member. lia.
  - intro low. exists (N.to_nat r). rewrite in_seq. lia.
Qed.

Lemma index w pos : F.bits w pos 5 < 32.
Proof.
  unfold F.bits. change (2^5 - 1) with (N.ones 5). rewrite N.land_ones.
  apply N.mod_lt. discriminate.
Qed.

Definition check s waiting :=
  R.permit S.stack (inventory s waiting) &&
  forallb (fun r => match bank s r with
                    | C.Data lo pos _ _ => lo <=? pos
                    | _ => true end) registers.

Section Authority.
Context (world : A.Bank).
Definition bounded v :=
  match v with
  | C.Data l _ h _ => forall q, l <= q < h -> A.covers world q
  | _ => True
  end.
Definition cursor_ok v :=
  match v with C.Data l p _ _ => l <= p | _ => True end.

Record confined s : Prop := {
  zero : bank s 0 = C.Scalar 0;
  roots : forall r, r < 32 -> bounded (bank s r) /\ cursor_ok (bank s r);
  cells : forall q b, A.covers world q -> q mod 8 = 0 ->
    B.last_write (memory s) q = Some b -> bounded (tags s (q/8))
}.

Lemma in_bounds v : valid v = true -> cursor_ok v.
Proof.
  destruct v; try easy. cbn [valid]. rewrite !andb_true_iff, !N.leb_le. unfold cursor_ok. tauto.
Qed.

Lemma derived w x y :
  bounded x -> cursor_ok x -> bounded (compute w x y).
Proof.
  destruct x as [|b|l pos h perm|addr|addr|addr]; cbn [compute]; try easy.
  - unfold arithmetic. destruct y; repeat match goal with
    | |- _ -> _ -> bounded (if ?b then _ else _) => destruct b; [easy|]
    end; easy.
  - intros span low.
    repeat match goal with
    | |- bounded (if ?b then _ else _) => destruct b; [easy|]
    end.
    destruct y; try easy.
    destruct (_ =? _); [easy|]. destruct (_ =? _); [easy|].
    destruct (_ =? _); [easy|]. destruct (_ && _) eqn:fits; [|easy].
    rewrite andb_true_iff, N.leb_le in fits. unfold cursor_ok in low.
    intros q inside. apply span. lia.
  - destruct (_ =? _); [easy|]. destruct (_ =? _); easy.
  - destruct (_ || _); easy.
  - destruct (_ || _); easy.
Qed.

Definition visible e :=
  match e with
  | Load q n _ _ | Store q n _ _ => forall a, q <= a < q + n -> A.covers world a
  | _ => True
  end.

Definition preserved s t :=
  forall q, C.stack <= q < C.top ->
    B.last_write (memory t) q = B.last_write (memory s) q /\ tags t (q/8) = tags s (q/8).

Definition safe s (result : Result) := forall changes t, result = Some (changes,t) ->
  confined t /\ Forall visible changes /\ preserved s t.

Lemma refused s : safe s None.
Proof. intros changes t. discriminate. Qed.

Section Instruction.
Context (s : Machine) (ok : confined s) (isolated : apart world).

Lemma fixed t changes : bank t = bank s -> memory t = memory s -> tags t = tags s ->
  Forall visible changes -> safe s (Some (changes,t)).
Proof.
  intros regs bytes saved quiet es u eq. injection eq as <- <-.
  split; [constructor; rewrite ?regs, ?bytes, ?saved; apply ok|].
  split; [assumption|]. intros q inside. now rewrite bytes, saved.
Qed.

Lemma goto next : safe s (Some ([],jump s next)).
Proof. apply fixed; constructor. Qed.

Lemma written next stack rd v : bounded v -> safe s (write s next stack rd v).
Proof.
  unfold write. intros limits. destruct (valid v) eqn:valid_v; [|apply refused].
  destruct (N.eqb_spec rd 0) as [->|ne]; [apply goto|].
  intros changes t eq. injection eq as <- <-. split; [|split; [repeat constructor|intros; now split]].
  constructor; cbn [bank memory tags]; unfold replace.
  - destruct (N.eqb_spec 0 rd); [congruence|exact (zero _ ok)].
  - intros r small. destruct (r =? rd); [now split; [|apply in_bounds]|exact (roots _ ok r small)].
  - exact (cells _ ok).
Qed.

Lemma loading rd addr n bits v :
  bounded v -> (forall q, addr <= q < addr + n -> A.covers world q) ->
  safe s (loaded s rd addr n bits v).
Proof.
  intros covered span. unfold loaded. pose proof (written (pc s + 4) (returns s) rd v covered) as write_ok.
  destruct (write s _ _ _ _) as [[changes u]|]; [|apply refused].
  intros es t eq. injection eq as <- <-.
  destruct (write_ok _ _ eq_refl) as [valid_run [events kept]].
  split; [exact valid_run|]. split; [now constructor|assumption].
Qed.

Lemma reading rd addr n tagged :
  (forall q, addr <= q < addr + n -> A.covers world q) ->
  (tagged = true -> n = 8 /\ addr mod 8 = 0) -> safe s (read s rd addr n tagged).
Proof.
  intros span aligned. unfold read. destruct (B.little_endian _ _ _) as [bits|] eqn:loaded_bits;
    [|apply refused].
  destruct tagged; [|apply loading; easy]. destruct (_ && _); [|apply refused].
  apply loading; [|assumption]. destruct (aligned eq_refl) as [-> multiple].
  change (B.little_endian (memory s) addr 8 = Some bits) in loaded_bits.
  cbn [B.little_endian] in loaded_bits.
  destruct (B.last_write (memory s) addr) eqn:byte; [|discriminate].
  eapply cells; [exact ok |apply span; lia|assumption|exact byte].
Qed.

Lemma stack_granule a q : a / 8 = q / 8 -> C.stack <= q < C.top ->
  C.stack <= a < C.top.
Proof.
  intros same [lo hi].
  assert (C.stack / 8 <= q / 8) by (apply N.Div0.div_le_mono; assumption).
  assert (q / 8 < (C.top / 8)) by (apply N.Div0.div_lt_upper_bound; exact hi).
  split.
  - destruct (N.le_gt_cases C.stack a); [assumption|].
    assert (a / 8 < C.stack / 8) by (apply N.Div0.div_lt_upper_bound; assumption). lia.
  - destruct (N.lt_ge_cases a C.top); [assumption|].
    assert ((C.top / 8) <= a / 8) by (apply N.div_le_lower_bound; [discriminate|assumption]). lia.
Qed.

Lemma storing addr n src :
  bounded src -> (forall q, addr <= q < addr + n -> A.covers world q) ->
  0 < n -> (forall q, addr <= q < addr + n -> q/8 = addr/8) -> safe s (store_value s addr n src).
Proof.
  intros limited span positive granule es t eq. injection eq as <- <-. split.
  - constructor; [apply ok|apply ok|].
    intros q b reachable aligned written_byte. cbn [tags memory] in *.
    unfold replace. destruct (N.eqb_spec (q/8) (addr/8)) as [same|different].
    + destruct src; exact limited.
    + rewrite V.frame in written_byte.
      * eapply cells; eassumption.
      * rewrite N2Nat.id. destruct (N.lt_ge_cases q addr); [now left|right].
        destruct (N.le_gt_cases (addr+n) q); [assumption|].
        (* Any access touching an aligned initial byte must start in
           the same granule. The decoder enforces this below. *)
        exfalso. apply different. apply granule. lia.
  - split; [constructor; [exact span|constructor]|].
    intros q inside. cbn [memory tags]. rewrite V.frame.
    + unfold replace. destruct (N.eqb_spec (q/8) (addr/8)) as [same|]; [|now split].
      pose proof (isolated _ (span addr ltac:(lia))) as far.
      pose proof (stack_granule addr q (eq_sym same) inside).
      unfold outside in far. exfalso. lia.
    + rewrite N2Nat.id. destruct (N.lt_ge_cases q addr); [now left|right].
      destruct (N.le_gt_cases (addr+n) q); [assumption|].
      pose proof (isolated q (span q ltac:(lia))) as far. unfold outside in far. lia.
Qed.

Lemma contained addr n :
  (n = 1 \/ n = 4 \/ n = 8) -> addr mod n = 0 ->
  forall q, addr <= q < addr+n -> q/8 = addr/8.
Proof.
  intros cases aligned q inside.
  pose proof (N.div_mod addr n ltac:(lia)).
  apply N.le_antisymm; [|apply N.Div0.div_le_mono; lia].
  apply N.lt_succ_r. apply N.Div0.div_lt_upper_bound.
  pose proof (N.div_mod addr 8 ltac:(discriminate)).
  pose proof (N.mod_lt addr 8 ltac:(discriminate)).
  destruct cases as [->|[->| ->]]; lia.
Qed.

Lemma transfer_safe w rd y x :
  bounded x -> bounded y -> safe s (transfer_in (fun _ _ => true) s w rd y x).
Proof.
  destruct x as [| |lo pos hi perm| | |]; intros authority src; try apply refused.
  unfold transfer_in. cbv zeta. destruct (_ && _) eqn:checked; [|apply refused].
  rewrite !andb_true_iff, !N.leb_le, N.eqb_eq in checked.
  destruct checked as [[[[low high] aligned] _] _].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [|apply refused]. apply storing; [exact src| | |].
    + intros q inside. apply authority. lia.
    + repeat match goal with |- 0 < (if ?b then _ else _) => destruct b end; reflexivity.
    + apply contained; [|exact aligned].
      repeat match goal with |- (if ?b then _ else _) = _ \/ _ => destruct b end; auto.
  - apply reading.
    + intros q inside. apply authority. lia.
    + intros tagged. rewrite tagged in *. split; [reflexivity|exact aligned].
Qed.

Lemma branch_safe w x y : safe s (branch s w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- safe _ (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [apply goto|apply refused].
Qed.

Theorem instruction w : safe s (step s w).
Proof.
  pose proof (roots _ ok _ (index w 15)) as [x lower].
  pose proof (roots _ ok _ (index w 20)) as [y _].
  unfold step, execute_with. cbv zeta.
  destruct (existsb _ _); [now apply transfer_safe|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_safe|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written; easy|].
    destruct (F.bits w 7 5 =? 0); [apply goto|apply refused].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); try apply refused. apply written. easy.
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused|].
        destruct (_ =? _); [apply fixed; constructor|apply refused].
      * destruct (F.bits w 0 7 =? 0x37); [apply written; easy|].
        destruct (F.bits w 0 7 =? 0x17); [apply written; easy|].
        destruct (w =? 0x03c4805b); [|apply written; now apply derived].
        destruct (bank s _); try apply refused. destruct (_ =? _); [|apply refused].
        apply fixed; repeat constructor.
Qed.
End Instruction.
End Authority.

Lemma initial s waiting :
  bank s 0 = C.Scalar 0 -> check s waiting = true ->
  confined (grants (inventory s waiting)) s.
Proof.
  intros fixed. unfold check. rewrite andb_true_iff, forallb_forall. intros [_ valid_cursor].
  constructor; [exact fixed| |].
  - intros r small. apply numbered in small. specialize (valid_cursor r small).
    split.
    + remember (bank s r) as v eqn:def. destruct v as [| |lo pos hi perm| | |]; try easy.
      intros q hit. exists (C.E.mkCapArg 1 0 lo pos (hi-lo) perm).
      split; [|cbn [C.E.arg_base C.E.arg_len]; lia].
      apply R.included. unfold R.seed. apply in_or_app. left.
      cbn [inventory R.running]. apply in_flat_map. exists r. split; [exact small|].
      rewrite <- def. now left.
    + destruct (bank s r); try easy. now apply N.leb_le.
  - intros q b reachable aligned defined.
    remember (tags s (q/8)) as v eqn:def. destruct v as [| |lo pos hi perm| | |]; try easy.
    intros a hit. exists (C.E.mkCapArg 1 0 lo pos (hi-lo) perm).
    split; [|cbn [C.E.arg_base C.E.arg_len]; lia].
    unfold grants, R.closure. eapply R.closed; [apply Nat.le_refl| |exact reachable].
    apply census. rewrite <- def. split; [assumption|]. split; [reflexivity|eauto].
Qed.

Inductive Trace text : Machine -> list Sample -> Machine -> Prop :=
| Stop s : Trace text s [] s
| Next s w changes t tail final :
    stopped s = false -> fetch text (pc s) = Some w -> step s w = Some (changes,t) ->
    Trace text t tail final ->
    Trace text s (retired (pc s) w changes :: tail) final.


Fixpoint run text fuel s : option (list Sample * Machine) :=
  match fuel with
  | O => Some ([],s)
  | Datatypes.S k =>
      if stopped s then None else
      match fetch text (pc s) with
      | None => None
      | Some w =>
          match step s w with
          | None => None
          | Some (changes,t) =>
              match run text k t with
              | None => None
              | Some (rows,u) => Some (retired (pc s) w changes :: rows,u)
              end
          end
      end
  end.

Theorem sound text fuel s rows t :
  run text fuel s = Some (rows,t) -> Trace text s rows t /\ length rows = fuel.
Proof.
  revert s rows t. induction fuel as [|k ih]; intros s rows t executed.
  - injection executed as <- <-. split; constructor.
  - cbn [run] in executed. destruct (stopped s) eqn:active; [discriminate|].
    destruct (fetch text (pc s)) as [w|] eqn:fetched; [|discriminate].
    destruct (step s w) as [[changes mid]|] eqn:done; [|discriminate].
    destruct (run text k mid) as [[later last]|] eqn:rest; [|discriminate].
    injection executed as <- <-. destruct (ih _ _ _ rest) as [path measure].
    split; [econstructor; eauto|cbn [length]; congruence].
Qed.
Lemma reached world text s rows t :
  Trace text s rows t -> apart world -> confined world s ->
  confined world t /\ Forall (fun row => Forall (visible world) (effects row)) rows /\
  preserved s t /\ PacketScratch.reflects (memory s) (E.transfers rows) (memory t).
Proof.
  induction 1 as [s|s w changes u tail t active fetched done rest ih]; intros disjoint before.
  - split; [assumption|]. split; [constructor|]. split; [intros; now split|now split].
  - destruct (instruction world s before disjoint w _ _ done) as [safe_now [events framed]].
    destruct (ih disjoint safe_now) as [final [later [same bytes]]].
    split; [assumption|]. split; [now constructor|]. split.
    + intros q inside. destruct (same _ inside) as [keep retain]. rewrite keep, retain. now apply framed.
    + exact (PacketScratch.join _ _ _ _ _
        (proj1 (PacketScratch.instruction_in (fun _ _ => true) s w _ _ done)) bytes).
Qed.

Definition admitted s waiting := bank s 0 = C.Scalar 0 /\ check s waiting = true.

Theorem isolation s waiting text rows t :
  admitted s waiting -> Trace text s rows t ->
  let world := grants (inventory s waiting) in
  confined world t /\ Forall (fun row => Forall (visible world) (effects row)) rows /\
  preserved s t /\ PacketScratch.reflects (memory s) (E.transfers rows) (memory t).
Proof.
  intros [fixed checked] run.
  exact (reached _ _ _ _ _ run (separate _ (proj1 (proj1 (andb_true_iff _ _) checked)))
    (initial _ _ fixed checked)).
Qed.
End PacketCallback.
