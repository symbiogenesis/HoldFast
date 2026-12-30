(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_callback packet_callback_privacy
  packet_callback_order packet_interruption packet_registers packet_scrub packet_startup
  packet_roundtrip packet_owner packet_handoff packet_scratch.
Import ListNotations.

(* Retire the switcher's actual instructions at each requested cut. Use
   [serial callbacks](packet_callback_order.v#Serial) as the specification.
   The schedule specifies a linked instruction count per gap. It supplies
   no register values, PCs or effects to the linked machine. *)
Module PacketSchedule.
Import PacketSteps PacketExecution.
Import PacketCallbackOrder PacketRoundtrip.
Local Open Scope N_scope.

Lemma transpose s t : P.external s t -> P.external t s.
Proof. intros same q far. destruct (same q far) as [byte tag]. now rewrite byte, tag. Qed.

Lemma chain s t u : P.external s t -> P.external t u -> P.external s u.
Proof. intros st tu q far. destruct (tu q far) as [byte tag]. rewrite byte, tag. now apply st. Qed.

Lemma move s t c u :
  P.external s t -> invokes s c u -> exists v, invokes t c v /\ P.external u v.
Proof.
  intros outside [entry run].
  destruct (P.indistinguishable _ _ outside (registers c) (waiting c)) as [same both].
  destruct (proj2 (both entry _ _) _ run) as [v [path [match_v _]]].
  exists v. split; [|exact (P.frame _ _ match_v)]. split; [|exact path].
  split; [exact (proj1 entry)|now rewrite <- same; apply entry].
Qed.

(* The block checks the decoder and the fetched word at every step.
   Determinism also rules out traces that claim different load values. *)
Definition block code s log t :=
  Steps code (V.armed s) log t /\ map word log = code.

Lemma unique text s rows t :
  Steps text s rows t ->
  forall other v, Steps text s other v -> length rows = length other -> rows = other /\ t = v.
Proof.
  induction 1 as [s|s w effects u rest t active fetched ran more ih];
    intros other v path count; inversion path; subst; try discriminate; [now split|].
  match goal with
  | a : fetch _ _ = Some ?x, b : execute _ ?x = Some (_,_) |- _ =>
    rewrite fetched in a; injection a as <-; rewrite ran in b; injection b as <- <-
  end.
  injection count as eq.
  match goal with
  | tail : Steps text u _ v |- _ => destruct (ih _ _ tail eq); now subst
  end.
Qed.

Lemma same_block code s log t u :
  block code s log t -> V.ran code (V.armed s) u -> t = u.
Proof.
  intros [ran words] [other [path [same _]]].
  assert (count : length log = length other).
  { now rewrite <- (length_map word log), <- (length_map word other), words, same. }
  exact (proj2 (unique _ _ _ _ ran _ _ path count)).
Qed.

Definition save s := V.save_code (V.modes (bank s)).
Definition load s := V.load_code (V.modes (bank s)).

Inductive Switch s c : list Sample -> Machine -> Prop :=
| Trap t u v w first second third :
    block (save s) s first t -> invokes t c u ->
    block (load s) u second v -> block PacketScrub.code v third w ->
    Switch s c (first ++ observations c ++ second ++ third) (V.resume s w).

Lemma size code s log t : block code s log t -> length log = length code.
Proof. intros [_ words]. now rewrite <- (length_map word log), words. Qed.

Theorem charge s c log t :
  Switch s c log t -> length log = (123 + length (observations c))%nat.
Proof.
  intros [a b d e first second third x _ y z].
  rewrite !length_app, (size _ _ _ _ x), (size _ _ _ _ y), (size _ _ _ _ z).
  change (61 + (length (observations c) + (30 + 32)) = 123 + length (observations c))%nat. lia.
Qed.

(* The physical save is invisible to admission. In particular a callback
   rejected by the check in isolation cannot execute through a switch. *)
Lemma suspend s : V.legal s ->
  exists t, V.ran (save s) (V.armed s) t /\ P.external s t /\
    forall c u, invokes t c u ->
      exists v w, V.ran (load s) (V.armed u) v /\ V.ran PacketScrub.code (V.armed v) w /\
        I.aligned s (V.resume s w) /\ PacketScrub.blank (V.resume s w) /\ P.external u (V.resume s w).
Proof.
  intro valid_bank.
  destruct (I.suspend_prefix [] s [] s [] s (fun _ _ => True) (Done _ _) valid_bank
    (Done _ _) (Forall_nil _) (fun _ _ _ _ => Logic.I))
    as [t [ran [_ [preserved [_ [_ [private_run resume]]]]]]].
  exists t. split; [exact ran|]. split.
  - intros q far. apply preserved. unfold K.outside, C.top in far. lia.
  - intros c u [[fixed admitted] steps].
    rewrite <- (proj1 (private_run (registers c) (waiting c))) in admitted.
    destruct (resume _ _ _ _ _ (conj fixed admitted) steps) as [_ [_ restored]].
    destruct restored as [v [loaded [_ [_ [_ [w [clean [_ [blank [same [last [path [_ [_ [kept _]]]]]]]]]]]]]]].
    inversion path; subst. exists v,w. exact (conj loaded (conj clean (conj same (conj blank kept)))).
Qed.

Theorem insert s x c y :
  V.legal s -> P.external s x -> invokes x c y ->
  exists log t, Switch s c log t /\ I.aligned s t /\ PacketScrub.blank t /\ P.external t y.
Proof.
  intros ok same invoke.
  destruct (suspend _ ok) as [a [[first [saved [before _]]] [frame resume]]].
  destruct (move _ _ _ _ (chain _ _ _ (transpose _ _ same) frame) invoke) as [b [actual equal]].
  destruct (resume _ _ actual) as [v [w [[second [loaded [read _]]] [[third [clean [zero _]]] [rel [blank kept]]]]]].
  eexists. exists (V.resume s w). split.
  - eapply Trap; [exact (conj saved before)|exact actual|exact (conj loaded read)|exact (conj clean zero)].
  - exact (conj rel (conj blank (transpose _ _ (chain _ _ _ equal kept)))).
Qed.

Theorem remove s x c log t :
  V.legal s -> P.external s x -> Switch s c log t ->
  I.aligned s t /\ PacketScrub.blank t /\ exists y, invokes x c y /\ P.external t y.
Proof.
  intros ok same [a b v w first second third saved invoke loaded cleared].
  destruct (suspend _ ok) as [a' [before [frame resume]]].
  rewrite <- (same_block _ _ _ _ _ saved before) in frame, resume.
  destruct (resume _ _ invoke) as [v' [w' [read [clean [rel [blank kept]]]]]].
  rewrite <- (same_block _ _ _ _ _ loaded read) in clean.
  rewrite <- (same_block _ _ _ _ _ cleared clean) in rel, blank, kept.
  destruct (move _ _ _ _ (chain _ _ _ (transpose _ _ frame) same) invoke) as [y [serial external]].
  split; [exact rel|]. split; [exact blank|]. exists y.
  exact (conj serial (chain _ _ _ (transpose _ _ kept) external)).
Qed.

(* Each gap is relative to the preceding switch. Zero allows successive
   interruptions at the same PC, including after the last linked word.
   Keep the complete retirement stream as well as its linked projection. *)
Definition Plan := list (nat * Call).

Fixpoint gaps (plan : Plan) : nat :=
  match plan with [] => 0 | (n,_)::tail => n + gaps tail end.

Fixpoint work (plan : Plan) : nat :=
  match plan with
  | [] => 0
  | (_,c)::tail => 123 + length (observations c) + work tail
  end.

Fixpoint visit text (plan : Plan) s rows log t : Prop :=
  match plan with
  | [] => Steps text s rows t /\ log = rows
  | (n,c)::tail =>
      (n <= length rows)%nat /\
      exists a b turn rest, Steps text s (firstn n rows) a /\
        Switch a c turn b /\ visit text tail b (skipn n rows) rest t /\
        log = firstn n rows ++ turn ++ rest
  end.

Theorem count text plan :
  forall s rows log t, visit text plan s rows log t ->
    (gaps plan <= length rows)%nat /\ length log = (length rows + work plan)%nat.
Proof.
  induction plan as [|[n c] tail ih]; intros s rows log t.
  - intros [_ ->]. cbn [work gaps]. lia.
  - intros [room [a [b [turn [rest [_ [sw [later ->]]]]]]]].
    destruct (ih _ _ _ _ later) as [bound used].
    cbn [gaps work]. rewrite !length_app, (charge _ _ _ _ sw), used, length_firstn, length_skipn.
    rewrite length_skipn in bound. lia.
Qed.

Lemma cut text s rows t x n :
  Steps text s rows t -> Forall I.local_access (transfers rows) -> P.external s x ->
  exists a, Steps text s (firstn n rows) a /\ Steps text a (skipn n rows) t /\
    Forall I.local_access (transfers (skipn n rows)) /\ P.external a x.
Proof.
  intros path local same.
  destruct (I.split_execution _ _ _ _ path _ _ (eq_sym (firstn_skipn n rows))) as [a [first rest]].
  unfold transfers in local. rewrite <- (firstn_skipn n rows), flat_map_app, Forall_app in local.
  exists a. split; [exact first|]. split; [exact rest|]. split; [exact (proj2 local)|].
  exact (chain _ _ _ (transpose _ _ (proj2 (external _ _ _ _ first (proj1 local)))) same).
Qed.

Theorem progress text plan :
  forall s rows t x y, V.legal s -> Steps text s rows t ->
  Forall I.local_access (transfers rows) -> P.external s x ->
  (gaps plan <= length rows)%nat -> Serial x (map snd plan) y ->
  exists log v, visit text plan s rows log v /\ P.external v y.
Proof.
  induction plan as [|[n c] tail ih]; intros s rows t x y ok path local same room serial.
  - inversion serial; subst. exists rows,t. split; [now split|].
    exact (chain _ _ _ (transpose _ _ (proj2 (external _ _ _ _ path local))) same).
  - cbn [gaps] in room. cbn [map snd] in serial.
    destruct (cut _ _ _ _ _ n path local same) as [a [prefix [suffix [safe frame]]]].
    pose proof (V.prefix_legal _ _ _ _ prefix ok) as legal.
    assert (head : exists u, invokes x c u /\ Serial u (map snd tail) y).
    { inversion serial; subst. eauto. }
    destruct head as [u [call later]].
    destruct (insert _ _ _ _ legal frame call) as [turn [b [run [rel [_ external]]]]].
    destruct (I.replay _ _ _ _ suffix safe b rel) as [last [remaining _]].
    destruct (ih _ _ _ _ _ (J.legal _ _ legal rel) remaining safe external
      ltac:(rewrite length_skipn; lia) later) as [rest [v [more kept]]].
    exists (firstn n rows ++ turn ++ rest), v. split; [|assumption].
    split; [lia|]. exists a,b,turn,rest. exact (conj prefix (conj run (conj more eq_refl))).
Qed.

Definition clean plan s t := plan <> (@nil (nat * Call)) \/ PacketScrub.blank s -> PacketScrub.blank t.

(* Start with any retirement record of the given length. The exact
   protected transcript and the serial observations both follow. *)
Theorem recover text plan :
  forall s rows t x linked log v, V.legal s -> Steps text s rows t ->
  Forall I.local_access (transfers rows) -> P.external s x ->
  length linked = length rows -> visit text plan s linked log v ->
  linked = rows /\ I.aligned t v /\ clean plan s v /\
  exists y, Serial x (map snd plan) y /\ P.external v y.
Proof.
  induction plan as [|[n c] tail ih]; intros s rows t x linked log v ok path local same len.
  - intros [steps _]. destruct (unique _ _ _ _ steps _ _ path len) as [-> ->].
    destruct (external _ _ _ _ path local) as [keep frame].
    split; [reflexivity|]. split; [apply U.self|]. split.
    + intros [absurd|blank] q inside; [contradiction|].
      destruct (keep q ltac:(lia)) as [byte tag]. rewrite byte, tag. now apply blank.
    + exists x. split; [constructor|]. exact (chain _ _ _ (transpose _ _ frame) same).
  - intros [_ [a [b [turn [rest [prefix [sw [later _]]]]]]]].
    destruct (cut _ _ _ _ _ n path local same) as [a' [first [suffix [safe frame]]]].
    destruct (unique _ _ _ _ prefix _ _ first ltac:(now rewrite !length_firstn, len)) as [front <-].
    pose proof (V.prefix_legal _ _ _ _ prefix ok) as legal.
    destruct (remove _ _ _ _ _ legal frame sw) as [rel [blank [u [callback external]]]].
    destruct (I.replay _ _ _ _ suffix safe b rel) as [last [remaining [aligned _]]].
    destruct (ih _ _ _ _ (skipn n linked) _ _ (J.legal _ _ legal rel) remaining safe external
       ltac:(now rewrite !length_skipn, len) later)
      as [back [agree [reset [y [serial preserved]]]]].
    split.
    + rewrite <- (firstn_skipn n linked), front, back. apply firstn_skipn.
    + split; [exact (U.trans _ _ _ aligned agree)|].
      split; [intro; apply reset; now right|].
      exists y. split; [eapply OneCall; eassumption|exact preserved].
Qed.

Definition procedures text s rows (post : Machine -> Prop) :=
  forall plan x, P.external s x ->
    ((gaps plan <= length rows)%nat /\ (exists y, Serial x (map snd plan) y) <->
      exists log v, visit text plan s rows log v) /\
    forall linked log v, length linked = length rows -> visit text plan s linked log v ->
      linked = rows /\ length log = (length rows + work plan)%nat /\
      clean plan s v /\ post v /\
      exists y, Serial x (map snd plan) y /\ P.external v y.

Theorem scheduled text s rows t (post : Machine -> Prop) :
  V.legal s -> Steps text s rows t -> Forall I.local_access (transfers rows) ->
  (forall v, I.aligned t v -> post v) -> procedures text s rows post.
Proof.
  intros ok path local release plan x same. split.
  - split.
    + intros [room [y serial]].
      destruct (progress _ _ _ _ _ _ _ ok path local same room serial) as [log [v [visited _]]].
      now exists log,v.
    + intros [log [v visited]]. split; [apply (count _ _ _ _ _ _ visited)|].
      destruct (recover _ _ _ _ _ _ _ _ _ ok path local same eq_refl visited)
        as [_ [_ [_ [y [serial _]]]]]. now exists y.
  - intros linked log v len visited.
    destruct (recover _ _ _ _ _ _ _ _ _ ok path local same len visited)
      as [-> [same_end [blank serial]]].
    split; [reflexivity|]. split; [exact (proj2 (count _ _ _ _ _ _ visited))|].
    exact (conj blank (conj (release _ same_end) serial)).
Qed.

Definition delivered_to reader code execute i a m p dst pkt w :=
  pc w = F.resume i /\ Q.postcondition execute a m dst pkt (memory w) /\
  PacketHandoff.applied reader code a m p dst pkt w.

Definition guarded reader code execute i log a m es :=
  exists p dst pkt,
    agrees i true log a m es p /\ U.crossed i a true p /\
    M.prepare a m = Some (dst,pkt) /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      procedures (F.linked i) (D.previous prior old saved) (prefix p ++ checks p)
        (fun u => U.metadata i a m dst pkt u /\ J.held p u /\
          procedures (F.linked i) u (body p) (delivered_to reader code execute i a m p dst pkt)).

(* Use the exact resumed state for the next phase. An external reference
   returned by the first phase supplies the initial callback memory for
   the second, even when a callback stored tagged capabilities. *)
Theorem handoff reader code i a m log es model execute words :
  U.S.check i = true -> U.witness i = Some a -> W.policy i a m words ->
  delivered model execute i log a m es -> PacketScratch.funded i a m = true ->
  PacketOwner.check reader code i a m = true -> PacketHandoff.check reader code i a m = true ->
  guarded reader code execute i log a m es.
Proof.
  intros layout supplied policy [_ [p [dst [pkt [ev [matching [prep post]]]]]]] funded gate footprint.
  assert (decision_ok : U.decision a true).
  { unfold M.prepare, M.describe in prep. unfold U.decision.
    destruct (E.run_entry_guard a); [reflexivity|discriminate]. }
  pose proof (U.opened _ _ _ ev) as init.
  pose proof (U.cross _ _ _ _ layout supplied decision_ok init) as guard.
  exists p,dst,pkt. split; [exact matching|]. split; [exact guard|]. split; [exact prep|].
  intros prior old saved valid_regs.
  destruct (U.at_entry _ _ _ _ init guard prior old saved valid_regs)
    as [t [path [extension [ok local]]]].
  apply (scheduled _ _ _ _ _ (V.init _ _ _ valid_regs) path local).
  intros u same. destruct matching as [[_ [_ [_ [_ [run [done _]]]]]] [_ [_ [args [stores _]]]]].
  split; [exact (U.at_raw _ _ _ _ _ _ _ _ _ _ init stores guard policy prep extension same)|].
  split; [exact (J.arguments _ _ _ _ _ _ args guard extension same)|].
  pose proof (J.body_local _ _ _ _ _ policy ev funded) as safe.
  destruct (D.replay _ _ _ _ _ run _ extension) as [end_t [body_t prior_memory]].
  destruct (I.replay _ _ _ _ body_t safe _ same) as [v [rest [agree _]]].
  apply (scheduled _ _ _ _ _ (J.legal _ _ ok same) rest safe).
  intros w restored. pose proof (U.trans _ _ _ agree restored) as final.
  split; [now rewrite (I.position _ _ final), (D.at_pc _ _ _ prior_memory)|].
  assert (kept : U.includes a (memory (returned p)) (memory w)).
  { intros q value inside defined.
    rewrite (proj1 (I.bytes_and_tags _ _ final q (W.disjoint_window _ _ _ _ policy q inside))).
    rewrite (D.bytes _ _ _ prior_memory). now apply D.byte. }
  pose proof (J.extend _ _ _ _ _ _ _ kept post) as result. split; [exact result|].
  exact (PacketHandoff.returned_view _ _ _ _ _ _ _ _ _ _ gate footprint ev prep post kept result).
Qed.

Definition denied i log a m :=
  exists p, agrees i false log a m [] p /\ body p = [] /\ transfers (checks p) = [] /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      procedures (F.linked i) (D.previous prior old saved) (prefix p ++ checks p)
        (fun u => pc u = F.resume i /\ bank u 10 = C.Scalar 1 /\
          returns u = tl (returns (entry p))).

Theorem refusal i log a m : U.refused i log a m -> denied i log a m.
Proof.
  intros [p [matching [crossed [empty next]]]].
  destruct crossed as [setup [_ [_ [quiet _]]]].
  exists p. split; [exact matching|]. split; [exact empty|]. split; [exact quiet|].
  intros prior old saved valid_regs.
  destruct (next prior old saved valid_regs) as [t [run resume]].
  assert (local : Forall I.local_access (transfers (prefix p ++ checks p))).
  { unfold transfers. rewrite flat_map_app. fold (transfers (checks p)).
    rewrite quiet, app_nil_r. exact (U.stack_writes _ _ setup). }
  apply (scheduled _ _ _ _ _ (V.init _ _ _ valid_regs) run local).
  intros v same. destruct (resume 0%nat) as [_ [here [status stack]]].
  rewrite (I.position _ _ same), (I.registers _ _ same), (I.shadow _ _ same) by reflexivity.
  now split.
Qed.

(* Deciding a schedule needs only the public starting memory, counts
   and callbacks. Neither the protected execution nor the trap blocks
   are replayed during this check. *)
Definition equal (a b : list Sample) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.

Definition invoke x c :=
  let s := P.startup x (registers c) in
  match bank s 0 with
  | C.Scalar 0 =>
      if K.check s (waiting c) then
        match K.run (program c) (length (observations c)) s with
        | Some (rows,u) => if equal rows (observations c) then Some u else None
        | None => None
        end
      else None
  | _ => None
  end.

Lemma replay text s rows u :
  K.Trace text s rows u -> K.run text (length rows) s = Some (rows,u).
Proof.
  induction 1 as [s|s w changes t rest u active fetched ran later ih]; [reflexivity|].
  cbn [length K.run]. now rewrite active, fetched, ran, ih.
Qed.

Lemma checked x c u : invoke x c = Some u <-> invokes x c u.
Proof.
  unfold invoke, invokes. cbv zeta. split.
  - remember (P.startup x (registers c)) as s.
    destruct (bank s 0) as [|[|]| | | |] eqn:fixed; try discriminate.
    destruct (K.check s (waiting c)) eqn:permitted; [|discriminate].
    destruct (K.run _ _ _) as [[rows t]|] eqn:ran; [|discriminate].
    destruct (equal _ _) as [->|]; [|discriminate]. injection 1 as ->.
    exact (conj (conj fixed permitted) (proj1 (K.sound _ _ _ _ _ ran))).
  - intros [[fixed admitted] trace]. rewrite fixed, admitted, (replay _ _ _ _ trace).
    now destruct (equal _ _).
Qed.

Fixpoint accept x calls :=
  match calls with
  | [] => Some x
  | c::tail =>
    match invoke x c with
    | Some y => accept y tail
    | None => None
    end
  end.

Theorem serial x calls y : accept x calls = Some y <-> Serial x calls y.
Proof.
  split.
  - revert x. induction calls as [|c tail ih]; intros x outcome; cbn [accept] in outcome.
    + injection outcome as ->. constructor.
    + destruct (invoke x c) as [z|] eqn:step; [|discriminate]. apply checked in step.
      eapply OneCall; [exact step|now apply ih].
  - induction 1 as [x|x c u tail y step later ih]; [reflexivity|].
    cbn [accept]. now rewrite (proj2 (checked _ _ _) step).
Qed.

Definition check budget x plan :=
  if Nat.leb (gaps plan) budget then accept x (map snd plan) else None.

Theorem decision text s rows post :
  procedures text s rows post -> forall plan x, P.external s x ->
  ((exists y, check (length rows) x plan = Some y) <->
     exists linked log v, length linked = length rows /\ visit text plan s linked log v) /\
  forall linked log v, length linked = length rows -> visit text plan s linked log v ->
    linked = rows /\ length log = (length rows + work plan)%nat /\
    clean plan s v /\ post v /\
    exists y, check (length rows) x plan = Some y /\ P.external v y.
Proof.
  intros contract plan x same.
  destruct (contract plan x same) as [before after].
  assert (sound : forall linked log v, length linked = length rows -> visit text plan s linked log v ->
    linked = rows /\ length log = (length rows + work plan)%nat /\
    clean plan s v /\ post v /\
    exists y, check (length rows) x plan = Some y /\ P.external v y).
  { intros linked log v len actual. destruct (after _ _ _ len actual)
      as [-> [charged [reset [result [y [calls external]]]]]].
    split; [reflexivity|]. split; [exact charged|]. split; [exact reset|]. split; [exact result|].
    exists y. split; [|exact external].
    unfold check. rewrite (proj2 (Nat.leb_le _ _) (proj1 (count _ _ _ _ _ _ actual))).
    now apply serial. }
  split; [|exact sound]. split.
  - intros [y ok]. unfold check in ok.
    destruct (Nat.leb _ _) eqn:fits; [apply Nat.leb_le in fits|discriminate].
    destruct (proj1 before (conj fits (ex_intro _ y (proj1 (serial _ _ _) ok)))) as [log [v path]].
    now exists rows,log,v.
  - intros [linked [log [v [len ran]]]].
    destruct (sound _ _ _ len ran) as [_ [_ [_ [_ [y [ok _]]]]]]. now exists y.
Qed.

(* Use one serial state across the guard-to-validator boundary. In
   particular no callback can see an old external byte by choosing a
   cut on the opposite side of the boundary. *)
Definition both x n m early late :=
  match check n x early with
  | Some y => check m y late
  | None => None
  end.

Definition phases text s n m early late front back log u v :=
  length front = n /\ length back = m /\
  exists first last, visit text early s front first u /\
    visit text late u back last v /\ log = first ++ last.

Definition combined text s before after (enter exit : Machine -> Prop) :=
  forall early late x, P.external s x ->
    let n := length before in let m := length after in
    ((exists y, both x n m early late = Some y) <->
      exists front back log u v, phases text s n m early late front back log u v) /\
    forall front back log u v, phases text s n m early late front back log u v ->
      front = before /\ back = after /\ enter u /\ exit v /\
      length log = (n + m + work early + work late)%nat /\
      clean (early ++ late) s v /\
      exists y, both x n m early late = Some y /\ P.external v y.

Theorem compose text s before after enter exit :
  procedures text s before (fun u => enter u /\ procedures text u after exit) ->
  combined text s before after enter exit.
Proof.
  intros contract early late x initial n m.
  destruct (decision _ _ _ _ contract early x initial) as [exists_early all_early].
  assert (sound : forall front back log u v, phases text s n m early late front back log u v ->
      front = before /\ back = after /\ enter u /\ exit v /\
      length log = (n + m + work early + work late)%nat /\
      clean (early ++ late) s v /\
      exists y, both x n m early late = Some y /\ P.external v y).
  { intros front back log u v [flen [blen [first [last [a [b ->]]]]]].
    destruct (all_early _ _ _ flen a)
      as [-> [used [erased [[ready second] [y [checked_y frame]]]]]].
    destruct (proj2 (decision _ _ _ _ second late y frame) _ _ _ blen b)
      as [-> [spent [reset [result [z [checked_z final]]]]]].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact ready|]. split; [exact result|].
    split; [rewrite length_app, used, spent; unfold n,m; lia|]. split.
    - intros reason. apply reset. destruct late; [right|left; discriminate].
      apply erased. now rewrite app_nil_r in reason.
    - exists z. split; [unfold both, n,m; now rewrite checked_y|exact final]. }
  split; [|exact sound]. split.
  - intros [z ok]. unfold both in ok.
    destruct (check n x early) as [y|] eqn:checked_y; [|discriminate].
    destruct (proj1 exists_early (ex_intro _ y checked_y)) as [front [first [u [len run]]]].
    destruct (all_early _ _ _ len run) as [_ [_ [_ [[_ second] [actual [same frame]]]]]].
    change (check n x early = Some actual) in same. rewrite checked_y in same. injection same as <-.
    destruct (proj1 (proj1 (decision _ _ _ _ second late y frame)) (ex_intro _ z ok))
      as [back [last [v [size path]]]].
    exists front,back,(first ++ last),u,v. split; [exact len|]. split; [exact size|].
    exists first,last. now split.
  - intros [front [back [log [u [v path]]]]].
    destruct (sound _ _ _ _ _ path) as [_ [_ [_ [_ [_ [_ [y [ok _]]]]]]]]. now exists y.
Qed.

Definition joined reader code execute i log a m es :=
  exists p dst pkt,
    agrees i true log a m es p /\ U.crossed i a true p /\
    M.prepare a m = Some (dst,pkt) /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
      combined (F.linked i) (D.previous prior old saved) (prefix p ++ checks p) (body p)
        (fun u => U.metadata i a m dst pkt u /\ J.held p u)
        (delivered_to reader code execute i a m p dst pkt).

Theorem link reader code execute i log a m es :
  guarded reader code execute i log a m es -> joined reader code execute i log a m es.
Proof.
  intros [p [dst [pkt [matching [crossed [prep phases_ok]]]]]].
  exists p,dst,pkt. split; [exact matching|]. split; [exact crossed|]. split; [exact prep|].
  intros prior old saved valid_regs. apply compose. intros plan x same.
  destruct (phases_ok prior old saved valid_regs plan x same) as [start finish].
  split; [exact start|]. intros linked log' v len actual.
  destruct (finish _ _ _ len actual) as [-> [cost [blank [[meta [args next]] serial_run]]]].
  split; [reflexivity|]. split; [exact cost|]. split; [exact blank|].
  exact (conj (conj (conj meta args) next) serial_run).
Qed.

End PacketSchedule.
