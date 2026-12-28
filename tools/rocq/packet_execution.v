(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_caller_words packet_caller_projection
  packet_history packet_history_claim packet_history_review packet_publication.
Import ListNotations.

Module PacketExecution.
Import PacketSteps.
Module P := PacketCallerProjection.
Module H := PacketHistory.
Module A := PacketPublication.
Local Open Scope N_scope.

Definition inputs s :=
  match C.project (bank s 10), C.project (bank s 11), C.project (bank s 12), C.project (bank s 13) with
  | Some a, Some r, Some d, Some p => Some (C.E.mkEntryArgs a r d p)
  | _, _, _, _ => None
  end.

Definition objects args (m : B.Stores) := filter (fun cell => A.private args (fst cell)) m.

Lemma object_byte args m q : A.private args q = true ->
  B.last_write m q = B.last_write (objects args m) q.
Proof.
  intros inside. unfold objects. induction m as [|[a v] rest ih]; [reflexivity|].
  cbn [B.last_write filter fst].
  destruct (N.eqb_spec a q) as [->|ne].
  - rewrite inside. cbn [B.last_write]. now rewrite N.eqb_refl.
  - destruct (A.private args a); cbn [B.last_write]; [rewrite (proj2 (N.eqb_neq _ _) ne)|]; exact ih.
Qed.

Fixpoint expand (make : N -> N -> H.Event) addr n value :=
  match n with
  | O => []
  | S k => make addr (value mod 256) :: expand make (addr + 1) k (value / 256)
  end.

Definition access e :=
  match e with
  | Load addr width _ bits => expand H.Read addr (N.to_nat width) bits
  | Store addr width _ bits => expand H.Write addr (N.to_nat width) bits
  | _ => []
  end.

Definition transfers rows := flat_map (fun row => flat_map access (effects row)) rows.
Definition history args rows :=
  filter (fun e => A.private args (A.address e)) (transfers rows).

(* Split at the actual instruction fetches. A truncated invocation must
   reach the caller's resume PC without a single memory access. *)
Definition boundary i (entered : bool) := if entered then F.raw i else F.resume i.

Record Path := path {
  prefix : list Sample; entry : Machine;
  checks : list Sample; checked : Machine;
  body : list Sample; returned : Machine;
  suffix : list Sample; final : Machine
}.

Definition transcript p := prefix p ++ checks p ++ body p ++ suffix p.

Definition evaluate i entered :=
  let text := F.linked i in
  match run text (F.guard i) 2000 start with
  | Some (a, s) =>
      match run text (boundary i entered) 2000 s with
      | Some (b, t) =>
          match run text (F.resume i) 2000 t with
          | Some (c, u) =>
              match run text halt 2000 u with
              | Some (d, v) => Some (path a s b t c u d v)
              | None => None end
          | None => None end
      | None => None end
  | None => None end.

Definition execution i entered p :=
  let text := F.linked i in
  Steps text start (prefix p) (entry p) /\ pc (entry p) = F.guard i /\
  Steps text (entry p) (checks p) (checked p) /\ pc (checked p) = boundary i entered /\
  Steps text (checked p) (body p) (returned p) /\ pc (returned p) = F.resume i /\
  Steps text (returned p) (suffix p) (final p) /\ pc (final p) = halt /\
  Steps text start (transcript p) (final p).

Theorem evaluated i entered p : evaluate i entered = Some p -> execution i entered p.
Proof.
  unfold evaluate. set (text := F.linked i).
  destruct (run text (F.guard i) _ start) as [[a s]|] eqn:one; [|discriminate].
  destruct (run text (boundary i entered) _ s) as [[b t]|] eqn:two; [|discriminate].
  destruct (run text (F.resume i) _ t) as [[c u]|] eqn:three; [|discriminate].
  destruct (run text halt _ u) as [[d v]|] eqn:four; [|discriminate].
  injection 1 as <-.
  destruct (sound _ _ _ _ _ _ one) as [ha ga].
  destruct (sound _ _ _ _ _ _ two) as [hb gb].
  destruct (sound _ _ _ _ _ _ three) as [hc gc].
  destruct (sound _ _ _ _ _ _ four) as [hd gd].
  repeat split; try assumption.
  exact (compose _ _ _ _ _ _ ha (compose _ _ _ _ _ _ hb (compose _ _ _ _ _ _ hc hd))).
Qed.

Definition completed p :=
  stopped (final p) &&
  match returns (final p), bank (final p) 2, bank (returned p) 2 with
  | [], C.Data lo pos hi perm, C.Data lo' pos' hi' perm' =>
      (lo =? C.stack) && (pos =? C.top) && (hi =? C.top) && (perm =? 254) &&
      (lo' =? C.stack) && (pos' =? C.frame) && (hi' =? C.top) && (perm' =? 254)
  | _, _, _ => false
  end.

Definition refused p :=
  match body p, bank (returned p) 10 with
  | [], C.Scalar 1 => true
  | _, _ => false
  end.

Record Report := report {
  rows : list Sample;
  args : C.E.EntryArgs;
  before : B.Stores;
  events : list H.Event;
  after : B.Stores
}.

Definition project i entered :=
  match evaluate i entered with
  | Some p =>
      match inputs (entry p), transfers (checks p) with
      | Some a, [] =>
          if completed p && (entered || refused p) && Nat.leb (length (transcript p)) 2000
          then Some (report (transcript p) a (objects a (memory (entry p))) (history a (body p))
                    (objects a (memory (returned p))))
          else None
      | _, _ => None end
  | None => None end.

Definition agrees i entered log a m es p :=
  execution i entered p /\ transcript p = log /\ (length log <= 2000)%nat /\
  inputs (entry p) = Some a /\ objects a (memory (entry p)) = m /\
  transfers (checks p) = [] /\ history a (body p) = es /\
  (forall q, A.private a q = true ->
    B.last_write (memory (returned p)) q = B.last_write (H.effects m es) q) /\
  completed p = true /\ (entered = false -> body p = [] /\ bank (returned p) 10 = C.Scalar 1).

Theorem evidence i entered log a m es :
  project i entered = Some (report log a m es (H.effects m es)) ->
  exists p, evaluate i entered = Some p /\ agrees i entered log a m es p.
Proof.
  unfold project. destruct (evaluate i entered) as [p|] eqn:ev; [|discriminate].
  destruct (inputs (entry p)) as [actual|] eqn:args_at; [|discriminate].
  destruct (transfers (checks p)) as [|e rest] eqn:guard; [|discriminate].
  destruct (_ && _) eqn:ok; [|discriminate].
  rewrite !andb_true_iff, Nat.leb_le in ok. destruct ok as [[done result] limit].
  injection 1 as same -> initial reads writes.
  exists p. split; [reflexivity |]. unfold agrees. subst log m es.
  split; [exact (evaluated _ _ _ ev) |].
  split; [reflexivity |]. split; [exact limit |]. split; [exact args_at |].
  split; [reflexivity |]. split; [exact guard |]. split; [reflexivity |]. split.
  - intros q member. now rewrite (object_byte a _ _ member), writes.
  - split; [exact done |]. intros no. rewrite no in result. change (refused p = true) in result.
    unfold refused in result.
    destruct (body p); [|discriminate].
    destruct (bank (returned p) 10); try discriminate.
    destruct bits as [|[x|x|]]; try discriminate. now split.
Qed.

(* Transfer the reviewed result, view and loan laws to the complete stack
   memory at the return PC, including all spills and callee scratch bytes. *)
Definition delivered model execute i log a m es :=
  P.delivered model execute i es /\
  exists p dst pkt,
    evaluate i true = Some p /\
    agrees i true log a m es p /\
    H.H.prepare a m = Some (dst, pkt) /\
    PacketHistoryClaim.postcondition execute a m dst pkt (memory (returned p)).

Theorem to_memory model execute i log a m es :
  project i true = Some (report log a m es (H.effects m es)) ->
  P.ready i a m -> P.delivered model execute i es ->
  delivered model execute i log a m es.
Proof.
  intros computation ready result. split; [exact result |].
  destruct (evidence _ _ _ _ _ _ computation) as [p [ev matching]].
  unfold P.delivered in result. rewrite (proj1 (proj2 ready)) in result.
  destruct result as [_ [[[dst [pkt [prepared [entry_ok [_ [_ post]]]]]] _] _]].
  exists p, dst, pkt. split; [exact ev |]. split; [exact matching |]. split; [exact prepared |].
  destruct matching as [_ [_ [_ [_ [_ [_ [_ [same _]]]]]]]].
  rewrite H.effects_initial in same. exact (A.release a _ _ same _ _ _ _ entry_ok post).
Qed.

Theorem no_metadata i log a m :
  project i false = Some (report log a m [] m) ->
  P.refused i a m ->
  P.refused i a m /\ exists p,
    agrees i false log a m [] p /\ transfers (checks p ++ body p) = [] /\
    bank (returned p) 10 = C.Scalar 1.
Proof.
  intros computation static. split; [exact static |].
  destruct (evidence i false log a m [] computation) as [p [_ matching]].
  exists p. split; [exact matching |].
  destruct matching as [_ [_ [_ [_ [_ [guard [_ [_ [_ reject]]]]]]]]].
  destruct (reject eq_refl) as [empty value]. now rewrite empty, app_nil_r.
Qed.
End PacketExecution.
