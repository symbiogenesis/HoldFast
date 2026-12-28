(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith ZArith.ZArith Lia.
Require Import packet_guard_words packet_image_flow packet_frame_bound.
Import ListNotations PacketImageFlow PacketFrameBound.

(* Project the stack, return register and tagged spills of the
   [linked images](../README.md#linked-packet-control-flow).
   Offsets are signed bytes relative to the harness's initial stack top.
   A return jumps to the value reloaded into the link register. The proof
   compares that value with the call history, including after nested calls. *)
Module PacketFrameIntegrity.
Local Open Scope N_scope.

Definition link r := match role r with Caller => 304 | _ => 8 end.
Definition lo r := match role r with Compiled => 16 | _ => 0 end.
Definition hi r := match role r with Caller => 304 | _ => size r end.
Definition framed r :=
  match role r with Harness => false | Caller => size r =? 320 | Compiled => 16 <=? size r end.

Definition fits r off width :=
  (0 <? width) && (lo r <=? off) && (off + width <=? hi r) &&
  (off <? 2048) && (off mod width =? 0).

(* Direct transfers include the entire accessed width, including a scalar
   store that would clear part of a tagged spill. Indirect addressing has
   a separate caller or scratch-object premise. *)
Inductive Access := NoneHere | Direct (off width : N) | Indirect (width : N).
Definition access w :=
  let op := bits w 0 7 in
  let kind := bits w 12 3 in
  let store := op =? 0x23 in
  let cap := op =? 0x0f in
  if store || cap || (op =? 3) then
    let width := if cap then (if kind =? 2 then 8 else 0)
                 else if kind =? 2 then 4 else if kind =? 3 then 8
                 else if store then (if kind =? 0 then 1 else if kind =? 4 then 8 else 0)
                 else if kind =? 4 then 1 else 0 in
    if bits w 15 5 =? 2
    then Direct (if store then bits w 7 5 + 32 * bits w 25 7 else bits w 20 12) width
    else Indirect width
  else NoneHere.

Definition checked_access r w :=
  match role r with
  | Harness => true
  | _ =>
    match access w with
    | Direct off width => fits r off width
    | Indirect width => 0 <? width
    | NoneHere =>
      (* Only immediate offsets can derive a local pointer in the body. *)
      if (bits w 0 7 =? 0x5b) && (bits w 15 5 =? 2) then
        (bits w 12 3 =? 1) && fits r (bits w 20 12) 1
      else true
    end
  end.

Definition same_region (x y : Region) : bool :=
  (start x =? start y) && (stop x =? stop y) && (size x =? size y) && (peak x =? peak y) &&
  match role x, role y with
  | Caller, Caller | Compiled, Compiled | Harness, Harness => true
  | _, _ => false
  end.

Definition ready r pc :=
  match phase r pc with Work => true | Pop => framed r | _ => false end.

Definition enter r pc :=
  framed r &&
  match role r, phase r pc with Caller, Reserve | Compiled, CopyOld => true | _, _ => false end.

Definition next_phase r pc dst :=
  match phase r pc, phase r dst with
  | CopyOld, Reserve | SaveOld, Push => match role r with Compiled => true | _ => false end
  | Reserve, SaveOld => match role r with Compiled => true | _ => false end
  | Reserve, Push => match role r with Caller => true | _ => false end
  | Push, _ | Work, _ => ready r dst
  | Pop, Restore | Restore, Exit => framed r
  | _, _ => false
  end.

Definition call_ok rs pc dst back :=
  let r := owner rs pc in
  same_region r (owner rs back) &&
  match phase r pc with Work => true | _ => false end &&
  ready r back && enter (owner rs dst) dst.

Definition local_ok rs pc w choice :=
  let r := owner rs pc in
  match choice with
  | [] => match phase r pc with Exit => framed r | _ => false end
  | [dst] =>
    same_region r (owner rs dst) && next_phase r pc dst &&
    match phase r pc with Work => checked_access r w | _ => true end
  | [dst; back] => call_ok rs pc dst back
  | _ => false
  end.

Definition checked i rs bound :=
  accepts i && planned i rs bound &&
  match role (owner rs base) with Harness => size (owner rs base) =? 0 | _ => false end &&
  call_ok rs (site i) (raw i) (resume i) &&
  forallb (fun cell => let '(pc, w) := cell in
    forallb (local_ok rs pc w) (successors pc w)) (code i).

Lemma same_region_eq x y : same_region x y = true -> y = x.
Proof.
  destruct x as [[] a b c d], y as [[] e f g h]; unfold same_region; cbn [role start stop size peak];
    rewrite !andb_true_iff, !N.eqb_eq; intros [[[[? ?] ?] ?] ?]; subst; congruence.
Qed.

(* An eight-byte tagged transfer replaces the token stored at its address.
   A scalar or data-capability access may change any overlapping token. *)
Inductive Token :=
| SavedLink (pc : N)
| SavedPointer (sp : Z)
| Data (low cursor high : Z)
| Scalar (value : Z)
| Untagged.
Definition Memory := Z -> Token.
Definition store (m : Memory) a value : Memory := fun b =>
  if Z.eqb b a then value else if (Z.leb (a+8) b || Z.leb (b+8) a) then m b else Untagged.

Definition modifies (m m' : Memory) a n :=
  forall b, (b + 8 <= a \/ a + Z.of_N n <= b)%Z -> m' b = m b.

Lemma store_here m a value : store m a value a = value.
Proof. unfold store. now rewrite Z.eqb_refl. Qed.

Lemma store_frame m a value : modifies m (store m a value) a 8.
Proof.
  unfold modifies, store. intros b disjoint.
  destruct (Z.eqb_spec b a); [lia|].
  destruct (Z.leb_spec (a + 8) b), (Z.leb_spec (b + 8) a); try reflexivity; lia.
Qed.

Definition floor rs s := (- Z.of_N (reserved rs s))%Z.
Definition bottom r top := (top - Z.of_N (size r))%Z.
Definition data_range r sp a n :=
  (sp + Z.of_N (lo r) <= a /\ a + Z.of_N n <= sp + Z.of_N (hi r))%Z.

(* The indirect-access contract permits passing pointers into a caller's
   payload, e.g. the two scratch spans used by the copy helper. *)
Fixpoint grant rs (s : list frame) a n : Prop :=
  match s with
  | [] => False
  | (pc, _) :: rest =>
    let r := owner rs pc in
    data_range r (bottom r (floor rs rest)) a n \/ grant rs rest a n
  end.

Definition transfer rs s r sp w (m m' : Memory) :=
  match role r with
  | Harness => m' = m
  | _ =>
    match access w with
    | NoneHere => m' = m
    | Direct off n => modifies m m' (sp + Z.of_N off)%Z n
    | Indirect n => exists a, grant rs s a n /\ modifies m m' a n
    end
  end.

Record State := state { sp : Z; tmp : Z; ra : N; mem : Memory }.
Definition save r top := (bottom r top + Z.of_N (link r))%Z.
Definition return_pc (s : list frame) := fst (hd (0, None) s).
Definition stored_pointer r top m :=
  match role r with Compiled => m (bottom r top) = SavedPointer top | _ => True end.
Definition stored r top pc m :=
  match role r with
  | Harness => size r = 0
  | _ => framed r = true /\ stored_pointer r top m /\ m (save r top) = SavedLink pc
  end.

Fixpoint pending rs (s : list frame) m : Prop :=
  match s with
  | [] => True
  | (pc, _) :: rest =>
    let r := owner rs pc in
    stored r (floor rs rest) (return_pc rest) m /\ pending rs rest m
  end.

Lemma floor_cons rs pc context rest :
  floor rs ((pc, context) :: rest) = bottom (owner rs pc) (floor rs rest).
Proof. unfold floor, bottom. cbn [reserved fst]. unfold charge. lia. Qed.

Lemma framed_facts r :
  framed r = true ->
  8 <= link r /\ link r + 8 <= size r /\ hi r <= size r.
Proof.
  unfold framed, link, hi. destruct (role r); [discriminate|now rewrite N.eqb_eq; intros ->|].
  rewrite N.leb_le. lia.
Qed.

Lemma local_separation r top a n :
  framed r = true -> data_range r (bottom r top) a n ->
  (bottom r top <= a /\ a + Z.of_N n <= top /\
   (role r = Compiled -> bottom r top + 8 <= a) /\
   (save r top + 8 <= a \/ a + Z.of_N n <= save r top))%Z.
Proof.
  unfold framed, data_range, lo, hi, save, bottom, link.
  destruct (role r); [discriminate|rewrite N.eqb_eq|rewrite N.leb_le]; intros; intuition (congruence || lia).
Qed.

Lemma grant_above rs s a n :
  grant rs s a n -> (floor rs s <= a)%Z.
Proof.
  induction s as [|[pc context] rest ih]; [contradiction|].
  rewrite floor_cons. cbn [grant]. intros [[first _]|later]; unfold bottom in *; [lia|].
  specialize (ih later). lia.
Qed.

Lemma keep_stored r top pc m m' a n :
  stored r top pc m -> modifies m m' a n ->
  ((a + Z.of_N n <= bottom r top)%Z \/ (top <= a)%Z \/
   data_range r (bottom r top) a n) -> stored r top pc m'.
Proof.
  unfold stored. destruct (role r) eqn:kind; [auto| |];
    intros [bounds [pointer saved]] change place;
    pose proof (framed_facts _ bounds) as size_ok;
    assert (local : (data_range r (bottom r top) a n ->
      (role r = Compiled -> bottom r top + 8 <= a) /\
       (save r top + 8 <= a \/ a + Z.of_N n <= save r top))%Z)
       by (intros d; exact (proj2 (proj2 (local_separation _ _ _ _ bounds d))));
    unfold stored_pointer in *; rewrite kind in *; unfold save, bottom in *;
    (split; [assumption|split; try exact I]);
    rewrite change; try assumption; intuition (congruence || lia).
Qed.

Lemma pending_below rs s m m' a n :
  pending rs s m -> modifies m m' a n ->
  (a + Z.of_N n <= floor rs s)%Z -> pending rs s m'.
Proof.
  induction s as [|[pc context] rest ih]; [easy|].
  rewrite floor_cons. intros [saved tail] change below. split.
  - eapply keep_stored; [exact saved|exact change|auto].
  - apply ih; try assumption. unfold bottom in below. lia.
Qed.

Theorem data_preserved rs s m m' a n :
  pending rs s m -> grant rs s a n -> modifies m m' a n -> pending rs s m'.
Proof.
  induction s as [|[pc context] rest ih]; [easy|].
  intros [saved tail] [local|outer] change.
  - split.
    + eapply keep_stored; [exact saved|exact change|auto].
    + eapply pending_below; [exact tail|exact change|].
      unfold stored in saved. unfold data_range, bottom, hi in local.
      destruct (role (owner rs pc)) eqn:kind; try lia.
      destruct saved as [bounds _]. unfold framed in bounds. rewrite kind, N.eqb_eq in bounds. lia.
  - split; [|now apply ih].
    eapply keep_stored; [exact saved|exact change|]. right; left.
    exact (grant_above rs rest a n outer).
Qed.

Lemma work_preserved rs pc context rest w m m' :
  let r := owner rs pc in
  let s := (pc, context) :: rest in
  checked_access r w = true ->
  transfer rs s r (bottom r (floor rs rest)) w m m' ->
  pending rs s m -> pending rs s m'.
Proof.
  intros r s. unfold checked_access, transfer. destruct (role r); [intros _ ->; auto| |];
    destruct (access w) as [|off n|n]; try (intros _ ->; auto);
    try (intros _ [a [granted change]] before;
         exact (data_preserved rs s m m' a n before granted change)).
  all: unfold fits; rewrite !andb_true_iff, !N.leb_le;
    intros bounds change before; eapply data_preserved; [exact before| |exact change];
    left; change (data_range r (bottom r (floor rs rest))
            (bottom r (floor rs rest) + Z.of_N off)%Z n); unfold data_range; lia.
Qed.

Definition layout_ok r (rest : list frame) : Prop :=
  match role r with
  | Harness => size r = 0 /\ rest = []
  | _ => framed r = true /\ rest <> []
  end.
Fixpoint suspended rs (s : list frame) : Prop :=
  match s with
  | [] => True
  | (pc, _) :: rest =>
    let r := owner rs pc in
    layout_ok r rest /\ ready r pc = true /\ suspended rs rest
  end.

Definition active r p top back x :=
  match p with
  | CopyOld => sp x = top /\ ra x = back
  | Reserve => sp x = top /\ ra x = back /\ (role r = Compiled -> tmp x = top)
  | SaveOld => sp x = bottom r top /\ ra x = back /\ tmp x = top
  | Push => sp x = bottom r top /\ ra x = back /\ stored_pointer r top (mem x)
  | Work | Pop => sp x = bottom r top /\ stored r top back (mem x)
  | Restore => sp x = bottom r top /\ ra x = back /\ stored_pointer r top (mem x)
  | Exit => sp x = top /\ ra x = back
  end.

Definition invariant rs pc rest x :=
  let r := owner rs pc in
  layout_ok r rest /\ suspended rs rest /\ pending rs rest (mem x) /\
  active r (phase r pc) (floor rs rest) (return_pc rest) x.

(* A concrete step in the stack projection. The surrounding word checker
   identifies each setup and teardown instruction, including the distinct
   caller increment and compiled pointer reload. *)
Definition update rs s r w p x y : Prop :=
  match p with
  | CopyOld => y = state (sp x) (sp x) (ra x) (mem x)
  | Reserve => y = state (bottom r (sp x)) (tmp x) (ra x) (mem x)
  | SaveOld => y = state (sp x) (tmp x) (ra x) (store (mem x) (sp x) (SavedPointer (tmp x)))
  | Push => y = state (sp x) (tmp x) (ra x)
      (store (mem x) (sp x + Z.of_N (link r))%Z (SavedLink (ra x)))
  | Work => sp y = sp x /\ transfer rs s r (sp x) w (mem x) (mem y)
  | Pop => sp y = sp x /\ mem y = mem x /\
      mem x (sp x + Z.of_N (link r))%Z = SavedLink (ra y)
  | Restore => ra y = ra x /\ mem y = mem x /\
      match role r with
      | Compiled => mem x (sp x) = SavedPointer (sp y)
      | _ => sp y = (sp x + Z.of_N (size r))%Z
      end
  | Exit => False
  end.

Lemma resume_active r dst top back x :
  ready r dst = true ->
  sp x = bottom r top -> stored r top back (mem x) ->
  active r (phase r dst) top back x.
Proof. unfold ready. destruct (phase r dst); cbn [active]; intuition discriminate. Qed.

Lemma setup r pc top back x :
  enter r pc = true -> sp x = top -> ra x = back ->
  active r (phase r pc) top back x.
Proof.
  unfold enter. rewrite andb_true_iff.
  destruct (role r) eqn:kind, (phase r pc); try (intros [_ impossible]; discriminate).
  all: cbn [active]; intuition congruence.
Qed.

Lemma save_link r top back m :
  framed r = true -> stored_pointer r top m ->
  stored r top back (store m (save r top) (SavedLink back)).
Proof.
  intros bounds pointer. pose proof (framed_facts r bounds) as [wide _].
  unfold stored, stored_pointer in *. destruct (role r) eqn:kind.
  - unfold framed in bounds. rewrite kind in bounds. discriminate.
  - split; [assumption|]. split; [exact I|apply store_here].
  - split; [assumption|]. split; [|apply store_here].
    rewrite (store_frame m (save r top) (SavedLink back)); [assumption|].
    unfold save. lia.
Qed.

Lemma local_preserved rs pc context rest w dst x y :
  invariant rs pc rest x ->
  local_ok rs pc w [dst] = true ->
  update rs ((pc, context) :: rest) (owner rs pc) w (phase (owner rs pc) pc) x y ->
  invariant rs dst rest y.
Proof.
  intros [layout [tail [before current]]].
  cbn [local_ok]. rewrite !andb_true_iff. intros [[same follows] safe] change.
  unfold invariant. rewrite (same_region_eq _ _ same).
  split; [exact layout|]. split; [exact tail|].
  unfold next_phase in follows.
  set (r := owner rs pc) in *.
  set (top := floor rs rest) in *.
  destruct (phase r pc) eqn:src; cbn [active] in current; cbn [update] in change.
  - subst y. destruct (phase r dst); try discriminate.
    cbn [active sp ra tmp mem]. intuition.
  - destruct current as [s [l tmp_ok]]. subst y.
    destruct (phase r dst); try discriminate; cbn [active sp ra tmp mem]; rewrite s, l;
      unfold stored_pointer; destruct (role r); intuition discriminate.
  - destruct current as [s [l t]]. subst y.
    destruct (phase r dst); try discriminate.
    destruct (role r) eqn:kind; try discriminate.
    unfold layout_ok in layout. rewrite kind in layout.
    pose proof (framed_facts _ (proj1 layout)) as bounds.
    cbn [active sp ra tmp mem]. rewrite s, l, t. split.
    + eapply pending_below; [exact before|apply store_frame|].
      unfold bottom, top. lia.
    + unfold stored_pointer. rewrite kind, store_here. intuition.
  - destruct current as [s [l pointer]]. subst y.
    change (ready r dst = true) in follows.
    assert (bounds : framed r = true).
    { unfold layout_ok in layout. destruct (role r) eqn:kind; try tauto.
      unfold phase in src. rewrite kind in src. discriminate. }
    pose proof (framed_facts _ bounds) as wide.
    split.
    + cbn [mem]. rewrite s. eapply pending_below; [exact before|apply store_frame|].
      unfold bottom, top. lia.
    + apply resume_active; [exact follows|cbn [sp]; assumption|].
      cbn [mem]. rewrite s, l. now apply save_link.
  - destruct current as [s saved]. destruct change as [sp_eq access_ok].
    assert (wholly : pending rs ((pc, context) :: rest) (mem y)).
    { eapply work_preserved; [exact safe| |exact (conj saved before)].
      fold r top. rewrite <- s. exact access_ok. }
    destruct wholly as [held more]. split; [exact more|].
    apply resume_active; [exact follows|congruence|exact held].
  - destruct (phase r dst); try discriminate.
    destruct current as [s saved]. destruct change as [sp_eq [mem_eq read_link]].
    cbn [active]. rewrite sp_eq, s, mem_eq.
    rewrite s in read_link. fold (save r top) in read_link.
    unfold stored in saved. unfold framed in follows. destruct (role r);
      intuition congruence.
  - destruct (phase r dst); try discriminate.
    destruct current as [s [l pointer]]. destruct change as [ra_eq [mem_eq restore]].
    cbn [active]. rewrite mem_eq, ra_eq, l. rewrite s in restore.
    unfold stored_pointer in pointer. unfold bottom in restore, pointer.
    destruct (role r); intuition (congruence || lia).
  - contradiction.
Qed.

Lemma call_preserved rs pc rest dst back context x y :
  invariant rs pc rest x ->
  call_ok rs pc dst back = true ->
  sp y = sp x -> ra y = back -> mem y = mem x ->
  invariant rs dst ((back, context) :: rest) y.
Proof.
  intros [layout [tail [before current]]].
  unfold call_ok. rewrite !andb_true_iff. intros [[[same body] next] entry] sp_eq ra_eq mem_eq.
  destruct (phase (owner rs pc) pc); try discriminate.
  destruct current as [s saved]. apply same_region_eq in same.
  pose proof entry as checked_entry. unfold enter in checked_entry.
  apply andb_true_iff in checked_entry as [bounds _].
  unfold invariant. split.
  - unfold layout_ok. destruct (role (owner rs dst)) eqn:kind; try (split; [exact bounds|discriminate]).
    unfold framed in bounds. rewrite kind in bounds. discriminate.
  - cbn [suspended pending]. rewrite same, mem_eq, floor_cons, same.
    split; [tauto|]. split; [tauto|].
    apply setup; [exact entry|congruence|exact ra_eq].
Qed.

Lemma guard_refusal_preserved rs pc rest dst back x y :
  invariant rs pc rest x ->
  call_ok rs pc dst back = true ->
  sp y = sp x -> mem y = mem x -> invariant rs back rest y.
Proof.
  intros [layout [tail [before current]]].
  unfold call_ok. rewrite !andb_true_iff. intros [[[same body] next] _] sp_eq mem_eq.
  destruct (phase (owner rs pc) pc); try discriminate.
  destruct current as [s saved]. unfold invariant. rewrite (same_region_eq _ _ same), mem_eq.
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  apply resume_active; congruence.
Qed.

Definition jumped x (rest : list frame) :=
  (ra x, snd (hd (0, None) rest)) :: tl rest.

Lemma return_preserved rs pc rest x :
  invariant rs pc rest x ->
  local_ok rs pc 0 [] = true ->
  jumped x rest = rest /\
  forall dst context tail, rest = (dst, context) :: tail -> invariant rs dst tail x.
Proof.
  intros [layout [suspended_rest [saved current]]] returns.
  cbn [local_ok] in returns.
  destruct (phase (owner rs pc) pc); try discriminate.
  destruct current as [s l].
  destruct rest as [|[dst ctxt] rest].
  - unfold layout_ok in layout. unfold framed in returns.
    destruct (role (owner rs pc)); intuition congruence.
  - unfold jumped. unfold return_pc in l. cbn [snd fst hd tl] in *. rewrite l.
    split; [reflexivity|]. intros dst' ctxt' rest' eq. inversion eq; subst.
    destruct suspended_rest as [shape [ok tail]]. destruct saved as [slots history].
    split; [exact shape|]. split; [exact tail|]. split; [exact history|].
    apply resume_active; [exact ok|now rewrite s, floor_cons|exact slots].
Qed.

(* Only the ghost annotations and the indirect data grants consult the
   history. Return uses the reloaded link, even if corrupted.
   Harness initialization and host signalling are abstracted away. *)
Inductive execution i rs : list frame -> State -> Prop :=
| StartRun x :
    sp x = 0%Z -> execution i rs [(base, None)] x
| Walk pc context rest w dst x y :
    execution i rs ((pc, context) :: rest) x ->
    In (pc, w) (code i) -> In [dst] (successors pc w) ->
    update rs ((pc, context) :: rest) (owner rs pc) w (phase (owner rs pc) pc) x y ->
    execution i rs ((dst, context) :: rest) y
| Invoke pc context rest w dst back x y :
    execution i rs ((pc, context) :: rest) x ->
    In (pc, w) (code i) -> In [dst; back] (successors pc w) ->
    sp y = sp x -> ra y = back -> mem y = mem x ->
    execution i rs ((dst, context) :: (back, context) :: rest) y
| Return pc context rest w x :
    execution i rs ((pc, context) :: rest) x ->
    In (pc, w) (code i) -> In [] (successors pc w) ->
    execution i rs (jumped x rest) x
| Guard args registers context rest x y :
    execution i rs ((site i, context) :: rest) x ->
    B.call_address_bounded args ->
    sp y = sp x -> ra y = resume i -> mem y = mem x ->
    execution i rs (dispatch i args registers ++ rest) y.

Definition sound rs (s : list frame) x :=
  forall pc context rest, s = (pc, context) :: rest -> invariant rs pc rest x.

Lemma edge_ok i rs bound pc w choice :
  checked i rs bound = true ->
  In (pc, w) (code i) -> In choice (successors pc w) -> local_ok rs pc w choice = true.
Proof.
  unfold checked. intros checks member edge. apply andb_true_iff in checks as [_ all].
  apply forallb_forall with (x := (pc, w)) in all; [|exact member].
  now apply forallb_forall with (x := choice) in all.
Qed.

Theorem simulation i rs bound s x :
  checked i rs bound = true ->
  execution i rs s x -> reachable i s /\ sound rs s x.
Proof.
  intros certificate trace. pose proof certificate as props.
  unfold checked in props. rewrite !andb_true_iff in props.
  destruct props as [[[[accept plan] boot] enter_ok] _].
  induction trace as [x initial
    |pc context rest w dst x y _ [path inv] member choice effect
    |pc context rest w dst back x y _ [path inv] member choice same address unchanged
    |pc context rest w x _ [path inv] member choice
    |args regs context rest x y _ [path inv] limits same address unchanged].
  - split; [constructor|].
    intros pc context rest eq. inversion eq; subst.
    unfold invariant, layout_ok, phase.
    destruct (role (owner rs base)) eqn:kind; try discriminate.
    apply N.eqb_eq in boot. cbn [active suspended pending]. unfold stored, bottom.
    rewrite kind, boot. change (floor rs [] - Z.of_N 0)%Z with 0%Z. intuition.
  - specialize (inv _ _ _ eq_refl). split.
    + eapply Advance; [exact path|]. exact (LocalStep i pc w context rest [dst] member choice).
    + intros p c tail eq. inversion eq; subst.
      eapply local_preserved; [exact inv|eapply edge_ok; eassumption|eassumption].
  - specialize (inv _ _ _ eq_refl). split.
    + eapply Advance; [exact path|]. exact (LocalStep i pc w context rest [dst; back] member choice).
    + pose proof (edge_ok _ _ _ _ _ _ certificate member choice) as ok.
      intros p c tail eq. inversion eq; subst.
      eapply call_preserved; [exact inv|exact ok|exact same|reflexivity|exact unchanged].
  - specialize (inv _ _ _ eq_refl).
    destruct (return_preserved rs pc rest x inv
      (edge_ok _ _ _ _ _ _ certificate member choice)) as [jump resumed].
    rewrite jump. split; [|exact resumed].
    eapply Advance; [exact path|]. exact (LocalStep i pc w context rest [] member choice).
  - specialize (inv _ _ _ eq_refl). split.
    + eapply Advance; [exact path|]. exact (EntryStep i args regs context rest limits).
    + unfold dispatch. destruct (G.run G.program args regs);
        intros p c tail eq; inversion eq; subst.
      * eapply call_preserved; eassumption.
      * eapply guard_refusal_preserved; eassumption.
Qed.

Theorem restored i rs bound pc context rest x w :
  checked i rs bound = true ->
  execution i rs ((pc, context) :: rest) x ->
  In (pc, w) (code i) -> In [] (successors pc w) ->
  exists back caller tail,
    rest = (back, caller) :: tail /\ ra x = back /\
    sp x = floor rs rest /\ jumped x rest = rest.
Proof.
  intros certificate run member choice.
  destruct (simulation _ _ _ _ _ certificate run) as [_ inv].
  specialize (inv _ _ _ eq_refl).
  pose proof (edge_ok _ _ _ _ _ _ certificate member choice) as ret.
  destruct (return_preserved rs pc rest x inv ret) as [exact_jump _].
  destruct inv as [_ [_ [_ current]]]. cbn [local_ok] in ret.
  destruct (phase (owner rs pc) pc); try discriminate.
  destruct rest as [|[back caller] tail]; [discriminate|].
  exists back, caller, tail. unfold return_pc in current. cbn [fst hd active] in current. intuition congruence.
Qed.

Lemma stack_cursor rs pc rest x :
  invariant rs pc rest x ->
  (bottom (owner rs pc) (floor rs rest) <= sp x <= 0)%Z.
Proof.
  intros [_ [_ [_ current]]]. destruct (phase (owner rs pc) pc);
    cbn [active] in current; unfold bottom, floor in *; lia.
Qed.

Definition protected_stack i rs bound : Prop :=
  forall pc context rest x,
    execution i rs ((pc, context) :: rest) x ->
    pending rs rest (mem x) /\
    (- Z.of_N bound <= sp x <= 0)%Z /\
    (inside i pc = true ->
      exists args, context = Some args /\ B.call_address_bounded args /\
                   E.run_entry_guard args = E.ReachRaw) /\
    forall w, In (pc, w) (code i) -> In [] (successors pc w) ->
    exists back caller tail,
      rest = (back, caller) :: tail /\ ra x = back /\
      sp x = floor rs rest /\ jumped x rest = rest.

Theorem integrity i rs bound :
  checked i rs bound = true -> protected_stack i rs bound.
Proof.
  intros certificate pc context rest x run.
  destruct (simulation _ _ _ _ _ certificate run) as [path inv].
  specialize (inv _ _ _ eq_refl).
  pose proof (stack_cursor _ _ _ _ inv) as cursor.
  rewrite <- (floor_cons rs pc context rest) in cursor.
  pose proof certificate as checks. unfold checked in checks.
  rewrite !andb_true_iff in checks. destruct checks as [[[[accept plan] _] _] _].
  split; [exact (proj1 (proj2 (proj2 inv)))|].
  split; [pose proof (frame_bound _ _ _ _ plan path); unfold floor in cursor; lia|].
  split; [exact (no_bypass _ _ _ _ accept path)|].
  intros w. exact (restored i rs bound pc context rest x w certificate run).
Qed.

Lemma checked_components i rs bound :
  checked i rs bound = true ->
  accepts i = true /\ planned i rs bound = true /\ protected_stack i rs bound.
Proof.
  intros cert. pose proof (integrity _ _ _ cert) as effects.
  unfold checked in cert. rewrite !andb_true_iff in cert. tauto.
Qed.

Theorem direct_range i rs bound pc context rest x w dst off n :
  checked i rs bound = true ->
  execution i rs ((pc, context) :: rest) x ->
  In (pc, w) (code i) -> In [dst] (successors pc w) ->
  role (owner rs pc) <> Harness ->
  phase (owner rs pc) pc = Work ->
  access w = Direct off n ->
  let addr := (sp x + Z.of_N off)%Z in
  0 < n /\ off mod n = 0 /\
  data_range (owner rs pc) (sp x) addr n /\
  (- Z.of_N bound <= addr /\ addr + Z.of_N n <= floor rs rest)%Z.
Proof.
  intros cert run member choice body work op addr.
  pose proof (edge_ok _ _ _ _ _ _ cert member choice) as ok.
  cbn [local_ok] in ok. rewrite work in ok.
  apply andb_true_iff in ok as [_ direct].
  destruct (simulation _ _ _ _ _ cert run) as [_ inv].
  destruct (inv _ _ _ eq_refl) as [layout [_ [_ current]]].
  rewrite work in current. destruct current as [cursor _].
  pose proof (integrity _ _ _ cert _ _ _ _ run) as [_ [bounds _]].
  unfold checked_access in direct. unfold layout_ok in layout.
  assert (access_ok : fits (owner rs pc) off n = true /\ framed (owner rs pc) = true).
  { destruct (role (owner rs pc)); try contradiction; rewrite op in direct; tauto. }
  destruct access_ok as [fits_here frame_ok].
  pose proof (framed_facts _ frame_ok) as [_ [_ fits_in_frame]].
  unfold fits in fits_here. rewrite !andb_true_iff, N.ltb_lt, !N.leb_le, N.eqb_eq in fits_here.
  unfold addr, data_range. unfold bottom in cursor. lia.
Qed.

(* A nontrapping reload can always find its expected tagged value.
   This rules out a vacuous return proof through a missing spill. *)
Theorem reload_available i rs bound pc context rest x w dst :
  checked i rs bound = true ->
  execution i rs ((pc, context) :: rest) x ->
  In (pc, w) (code i) -> In [dst] (successors pc w) ->
  let r := owner rs pc in
  phase r pc = Pop \/ phase r pc = Restore ->
  exists y, update rs ((pc, context) :: rest) r w (phase r pc) x y.
Proof.
  intros cert run member choice r late.
  destruct (simulation _ _ _ _ _ cert run) as [_ inv].
  destruct (inv _ _ _ eq_refl) as [layout [_ [_ current]]]. fold r in current.
  destruct late as [pop|restore].
  - rewrite pop in *. destruct current as [cursor saved].
    exists (state (sp x) (tmp x) (return_pc rest) (mem x)).
    cbn [update sp ra mem]. rewrite cursor. fold (save r (floor rs rest)).
    unfold stored in saved. unfold phase in pop. destruct (role r); intuition discriminate.
  - rewrite restore in *. destruct current as [cursor [return_link old]].
    exists (state (floor rs rest) (tmp x) (ra x) (mem x)).
    cbn [update sp ra mem]. rewrite cursor. unfold stored_pointer in old.
    unfold bottom in *. destruct (role r); intuition (congruence || lia).
Qed.

(* A recorded indirect access names the instruction, suspended PCs,
   observed cursor depth, access depth and byte width. The checker
   reconstructs the frame layout without consulting runtime data tags. *)
Record Observation := observation {
  location : N; callers : list N; instruction : N;
  cursor_depth : N; access_depth : N; width : N
}.

Fixpoint permitted rs (s : list frame) a n :=
  match s with
  | [] => false
  | (pc, _) :: rest =>
    let r := owner rs pc in
    let here := bottom r (floor rs rest) in
    (Z.leb (here + Z.of_N (lo r)) a &&
      Z.leb (a + Z.of_N n) (here + Z.of_N (hi r))) || permitted rs rest a n
  end.

Lemma permitted_sound rs s a n :
  permitted rs s a n = true -> grant rs s a n.
Proof.
  induction s as [|[pc context] rest ih]; [discriminate|].
  cbn [permitted grant]. unfold data_range.
  rewrite orb_true_iff, andb_true_iff, !Z.leb_le. tauto.
Qed.

Definition observed_stack e : list frame := map (fun pc => (pc, None)) (location e :: callers e).
Definition displacement n := (- Z.of_N n)%Z.

Definition fetch i pc :=
  nth_error (linked i) (N.to_nat ((pc - base) / 4)).

Definition recorded i rs e :=
  (base <=? location e) && aligned (location e) &&
  match fetch i (location e) with Some w => w =? instruction e | None => false end &&
  match access (instruction e) with Indirect n => (0 <? n) && (n =? width e) | _ => false end &&
  Z.eqb (floor rs (observed_stack e)) (displacement (cursor_depth e)) &&
  permitted rs (observed_stack e) (displacement (access_depth e)) (width e).

Definition granted i rs e :=
  fetch i (location e) = Some (instruction e) /\
  access (instruction e) = Indirect (width e) /\ 0 < width e /\
  floor rs (observed_stack e) = displacement (cursor_depth e) /\
  grant rs (observed_stack e) (displacement (access_depth e)) (width e).

Theorem indirect_grants i rs events :
  forallb (recorded i rs) events = true -> Forall (granted i rs) events.
Proof.
  rewrite forallb_forall, Forall_forall. intros checks e listed.
  specialize (checks e listed). unfold recorded in checks.
  rewrite !andb_true_iff, Z.eqb_eq in checks.
  destruct checks as [[[[[_ _] word] kind] cursor] allow].
  unfold granted. apply permitted_sound in allow.
  destruct (fetch i (location e)); [apply N.eqb_eq in word|discriminate].
  destruct (access (instruction e)); try discriminate.
  rewrite andb_true_iff, N.ltb_lt, N.eqb_eq in kind. intuition congruence.
Qed.

Lemma erase_contexts rs (s : list frame) a n :
  let bare := map (fun pc => (pc, None)) (map fst s) in
  floor rs bare = floor rs s /\ (grant rs bare a n -> grant rs s a n).
Proof.
  induction s as [|[pc context] rest ih]; [easy|].
  cbn [map fst grant]. rewrite !floor_cons. destruct ih as [same valid]. rewrite same. tauto.
Qed.

Theorem recorded_transfer i rs e (s : list frame) m m' :
  granted i rs e ->
  map fst s = location e :: callers e ->
  role (owner rs (location e)) <> Harness ->
  modifies m m' (displacement (access_depth e)) (width e) ->
  floor rs s = displacement (cursor_depth e) /\
  transfer rs s (owner rs (location e)) (floor rs s) (instruction e) m m'.
Proof.
  intros [_ [op [_ [cursor admitted]]]] stack compiled change.
  pose proof (erase_contexts rs s (displacement (access_depth e)) (width e)) as facts.
  rewrite stack in facts. unfold observed_stack in *. destruct facts as [same applies].
  split; [congruence|]. unfold transfer. rewrite op.
  destruct (role (owner rs (location e))); [contradiction| |];
    exists (displacement (access_depth e)); tauto.
Qed.

End PacketFrameIntegrity.
