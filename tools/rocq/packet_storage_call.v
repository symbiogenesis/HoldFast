(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_residue packet_storage packet_storage_replay
  packet_startup packet_roundtrip packet_observation packet_scratch.
Import ListNotations.

(* Follow a sequence of calls to the [stored interpreter](packet_storage_replay.v#replay).
   A segment takes exactly one unit of fuel per retired instruction.
   The next segment must start from this very bank, memory and tag map. *)
Module PacketStorageCall.
Import PacketSteps PacketExecution.
Module S := PacketStorage.
Module R := PacketStorageReplay.
Module D := PacketResidue.
Module V := PacketObservation.
Local Open Scope N_scope.

Definition segment text p rows q :=
  R.replay text (length rows) p = (rows, if S.halted q then R.Halted else R.Exhausted, q).

Theorem lift text p s rows t :
  S.Represents p s -> Steps text s rows t ->
  exists q, segment text p rows q /\ S.Represents q t.
Proof.
  intros rep path. pose proof (R.agreement text (length rows) _ _ rep) as result.
  rewrite (R.prefix _ _ _ _ path) in result.
  unfold segment. destruct (R.replay _ _ _) as [[seen reason] q].
  cbn [fst snd] in result. destruct result as [same next].
  exists q. split; [now rewrite same, (S.at_halt _ _ next)|exact next].
Qed.

(* Equality of decoded registers alone loses malformed words. Recover every
   actual bit from the retired writes, including the untouched tag of a
   granule containing undecodable bytes. *)
Theorem contents text p rows q :
  segment text p rows q ->
  (forall r, S.registers q r =
     fold_left (S.update_word r) (flat_map effects rows) (S.registers p r)) /\
  (forall g, S.marks q g =
     fold_left (S.update_mark g) (flat_map effects rows) (S.marks p g)).
Proof.
  unfold segment, R.replay. revert p.
  induction rows as [|row rows ih]; intro p; cbn [length R.run]; destruct (S.halted p);
    try (injection 1 as eq; subst; split; reflexivity); try discriminate.
  destruct (fetch text (S.address p)) as [w|]; [|discriminate].
  unfold S.step. destruct (execute (S.expand p) w) as [[es t]|]; [|discriminate].
  set (next := S.commit p es t).
  destruct (R.run _ _ _ _ _ next) as [[seen reason] last] eqn:later.
  injection 1 as <- <- -> ->.
  destruct (ih next later) as [regs flags].
  split; intro k; cbn [flat_map effects]; rewrite fold_left_app; [apply regs|apply flags].
Qed.

Lemma marks text p rows q :
  segment text p rows q -> PacketScratch.read_only rows = true ->
  forall g, S.marks q g = S.marks p g.
Proof.
  intros ran clean g. rewrite (proj2 (contents _ _ _ _ ran)).
  clear ran. induction rows as [|row rows ih]; [reflexivity|].
  cbn [PacketScratch.read_only forallb] in clean. apply andb_true_iff in clean as [now_ok later].
  cbn [flat_map]. rewrite fold_left_app.
  assert (unchanged : forall b, fold_left (S.update_mark g) (effects row) b = b).
  { clear ih. induction (effects row) as [|e es rest]; [reflexivity|].
    destruct e; try discriminate; apply rest; exact now_ok. }
  rewrite unchanged. now apply ih.
Qed.

Lemma exact_word p r v :
  bank (S.expand p) r = v -> v <> C.Unknown ->
  S.registers p r = Some (tag v =? 1, packed v).
Proof.
  cbn [bank S.expand].
  destruct (S.registers p r) as [[flag word]|]; [|cbn [S.operand]; congruence].
  cbn [S.operand]. unfold S.value.
  destruct (S.Bits.checked (bit flag) word) as [x|] eqn:ok; [|congruence].
  intros -> _. apply S.Bits.exact_encoding in ok as [_ [-> ->]]. now destruct flag.
Qed.

Lemma argument p r a :
  C.project (bank (S.expand p) r) = Some a -> S.registers p r = Some (true,C.encoded a).
Proof.
  destruct (bank (S.expand p) r) eqn:actual; try discriminate.
  injection 1 as <-. exact (exact_word _ _ _ actual ltac:(discriminate)).
Qed.

Definition arguments p a :=
  S.registers p 10 = Some (true, C.encoded (C.E.ea_arena a)) /\
  S.registers p 11 = Some (true, C.encoded (C.E.ea_result a)) /\
  S.registers p 12 = Some (true, C.encoded (C.E.ea_dst a)) /\
  S.registers p 13 = Some (true, C.encoded (C.E.ea_pkt a)).

Lemma words p a : inputs (S.expand p) = Some a -> arguments p a.
Proof.
  unfold inputs. destruct (C.project (bank _ 10)) eqn:a10; [|discriminate].
  destruct (C.project (bank _ 11)) eqn:a11; [|discriminate].
  destruct (C.project (bank _ 12)) eqn:a12; [|discriminate].
  destruct (C.project (bank _ 13)) eqn:a13; [|discriminate].
  injection 1 as <-. exact (conj (argument _ _ _ a10)
    (conj (argument _ _ _ a11) (conj (argument _ _ _ a12) (argument _ _ _ a13)))).
Qed.

Lemma extend old s t p :
  D.MoreState old s t -> S.Represents p t -> D.MoreState old s (S.expand p).
Proof.
  intros [here regs mem caps ret stop] [addr reg data marks stack status].
  constructor; cbn [S.expand pc memory returns stopped]; try congruence.
  - intro r. now rewrite reg.
  - intro g. now rewrite marks.
Qed.

Definition setup i p init raw :=
  PacketStartup.approach i (prefix p) = true /\ PacketStartup.S.inside i (checks p) /\
  transfers (checks p) = [] /\
  segment (F.linked i) init (prefix p ++ checks p) raw.

Lemma startup i entered a p :
  Steps (F.linked i) start (prefix p ++ checks p) (checked p) -> PacketStartup.crossed i a entered p ->
  forall prior old flags, exists raw,
    setup i p (R.reset prior old flags) raw /\ D.MoreState old (checked p) (S.expand raw).
Proof.
  intros entry_steps [approach [inside [_ [quiet _]]]] prior old flags.
  destruct (D.replay _ _ _ _ _ entry_steps _
    (D.starting (fun r => S.operand (prior r)) old (fun g => S.saved old (flags g) g)))
    as [end_state [path extension]].
  destruct (lift _ _ _ _ _ (R.starting prior old flags) path) as [raw [run same]].
  exists raw. split; [exact (conj approach (conj inside (conj quiet run)))|].
  exact (extend _ _ _ _ extension same).
Qed.

Definition admitted i a m dst pkt p init raw :=
  setup i p init raw /\ arguments raw a /\
  PacketStartup.metadata i a m dst pkt (S.expand raw) /\ PacketRoundtrip.held p (S.expand raw).

Lemma enter i a m d pkt p census :
  PacketStartup.opening i true p -> objects a (memory (entry p)) = m ->
  PacketStartup.crossed i a true p -> PacketStartup.W.policy i a m census ->
  PacketRoundtrip.M.prepare a m = Some (d,pkt) ->
  forall prior old flags, exists raw,
    admitted i a m d pkt p (R.reset prior old flags) raw /\
    D.MoreState old (checked p) (S.expand raw).
Proof.
  intros opening stores guard policy prep prior old flags.
  pose proof (compose _ _ _ _ _ _ (proj1 (sound _ _ _ _ _ _ (proj1 opening)))
    (proj1 (sound _ _ _ _ _ _ (proj2 opening)))) as entry_steps.
  destruct (startup _ _ _ _ entry_steps guard prior old flags) as [raw [initial same]].
  pose proof (PacketStartup.at_raw _ _ _ _ _ _ _ _ _ _ opening stores guard policy prep same
    (PacketStartup.self _)) as entry_data.
  exists raw. split; [|exact same]. split; [exact initial|].
  split; [exact (words _ _ (proj1 (proj2 entry_data)))|].
  split; [exact entry_data|].
  assert (supplied : inputs (entry p) = Some a).
  { destruct guard as (_ & _ & _ & _ & _ & _ & _ & _ & args & (_ & _ & _ & _ & keep) & arena & _).
    unfold inputs in args |- *. rewrite arena in args. now rewrite !keep in args by discriminate. }
  exact (PacketRoundtrip.arguments _ _ _ _ _ _ supplied guard same (PacketStartup.self _)).
Qed.

(* Entry evidence is obtained from startup alone. The return value and
   even successful execution of the validator body are unnecessary. *)
Definition ready i a m :=
  exists p d pkt, PacketStartup.opening i true p /\ PacketRoundtrip.M.prepare a m = Some (d,pkt) /\
    forall prior old flags, exists raw, admitted i a m d pkt p (R.reset prior old flags) raw.

Theorem before_metadata i a m census :
  PacketStartup.ready i a m -> PacketStartup.W.policy i a m census -> ready i a m.
Proof.
  intros (p & d & pkt & opening & stores & guard & prep & _) policy.
  exists p,d,pkt. split; [exact opening|]. split; [exact prep|].
  intros prior old flags. destruct (enter _ _ _ _ _ _ _ opening stores guard policy prep prior old flags)
    as [raw [arrived _]]. now exists raw.
Qed.

Definition denied i log a m :=
  exists p, agrees i false log a m [] p /\ body p = [] /\
    forall prior old flags, exists reply, setup i p (R.reset prior old flags) reply /\
      S.address reply = F.resume i /\ S.registers reply 10 = Some (false,1) /\
      S.links reply = tl (returns (entry p)).

Theorem refusal i log a m : PacketStartup.refused i log a m -> denied i log a m.
Proof.
  intros (p & matching & guard & empty & _).
  exists p. split; [exact matching|]. split; [exact empty|].
  intros prior old flags.
  destruct matching as [[boot [_ [test [target _]]]] _].
  destruct (startup _ _ _ _ (compose _ _ _ _ _ _ boot test) guard prior old flags)
    as [reply [ran actual]].
  destruct guard as (_ & _ & _ & _ & _ & _ & _ & _ & status & ret).
  exists reply. split; [exact ran|].
  split; [exact (eq_trans (D.at_pc _ _ _ actual) target)|].
  split; [|exact (eq_trans (D.links _ _ _ actual) ret)].
  apply R.raw_scalar. change (bank (S.expand reply) 10 = C.Scalar 1).
  destruct (D.registers _ _ _ actual 10); congruence.
Qed.

(* If a register started with a canonical representation, even absence
   has an exact representation on exit. An unsupported tagged encoding
   would also decode to Unknown, so decoding alone does not prove this. *)
Definition slot (pair : option (N*N)) : S.Word :=
  option_map (fun x => (fst x =? 1, snd x)) pair.

Lemma fold_slot r g es prior :
  fold_left (S.update_word r) es (slot (fst (fst prior))) =
  slot (fst (fst (fold_left (V.update r g) es prior))).
Proof.
  revert prior. induction es as [|e es ih]; intro prior; [reflexivity|].
  cbn [fold_left]. rewrite <- ih. destruct e; cbn [S.update_word V.update];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Theorem register text p s rows t q r :
  Steps text s rows t -> segment text p rows q ->
  S.registers p r = slot (V.register (bank s r)) ->
  S.registers q r = slot (V.register (bank t r)).
Proof.
  intros path ran initial. rewrite (proj1 (contents _ _ _ _ ran)), initial.
  change (V.register (bank s r)) with (fst (fst (V.view s r 0))).
  now rewrite (fold_slot r 0), (proj1 (V.recover _ _ _ _ path)).
Qed.

End PacketStorageCall.
