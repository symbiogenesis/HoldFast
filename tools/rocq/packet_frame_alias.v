(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith ZArith.ZArith Lia.
Require Import packet_image_flow packet_frame_bound packet_frame_integrity.
Import ListNotations PacketImageFlow PacketFrameBound PacketFrameIntegrity.

(* The [component](../README.md#linked-packet-control-flow) uses two
   kinds of data pointers. The argument capabilities are bounded within
   the caller's data area. Scratch descriptors are derived from the much
   wider stack root. Track their exact cursors, even across nested calls.
   All coordinates are relative to the initial stack top. *)
Module PacketFrameAlias.
Local Open Scope N_scope.

Definition Bank := N -> Token.
Inductive Place := Reg (r : N) | Slot (a : Z).
Inductive Fact := Argument (low high : Z) | Pointer (cursor : Z) | Literal (n : Z) | Any.
Definition Facts := list (Place * Fact).

Definition holds k v :=
  match k with
  | Any => True
  | Literal n => v = Scalar n
  | Pointer pos => exists l h, v = Data l pos h
  | Argument lower upper => exists l pos h, v = Data l pos h /\ (lower <= l /\ h <= upper)%Z
  end.

Definition same x y :=
  match x, y with
  | Reg a, Reg b => a =? b
  | Slot a, Slot b => Z.eqb a b
  | _, _ => false
  end.

Lemma same_spec x y : same x y = true <-> x = y.
Proof.
  destruct x, y; cbn [same]; try rewrite N.eqb_eq; try rewrite Z.eqb_eq; split; congruence.
Qed.

Definition same_fact x y :=
  match x, y with
  | Any, Any => true
  | Argument a b, Argument c d => Z.eqb a c && Z.eqb b d
  | Pointer a, Pointer b | Literal a, Literal b => Z.eqb a b
  | _, _ => false
  end.

Lemma equal_fact x y : same_fact x y = true -> x = y.
Proof.
  destruct x, y; cbn [same_fact]; try rewrite andb_true_iff; try rewrite !Z.eqb_eq; intuition congruence.
Qed.

Definition value (b : Bank) (m : Memory) p :=
  match p with Reg r => b r | Slot a => m a end.

Definition realizes (b : Bank) (m : Memory) (fs : Facts) :=
  forall p k, In (p, k) fs -> holds k (value b m p).

Definition read (fs : Facts) p :=
  match find (fun f => same (fst f) p) fs with Some (_, k) => k | _ => Any end.

Lemma lookup b m fs p :
  realizes b m fs -> holds (read fs p) (value b m p).
Proof.
  intro ok. unfold read.
  destruct (find _ fs) as [[loc k]|] eqn:f; [|exact I].
  apply find_some in f as [listed test]. apply same_spec in test.
  subst p. exact (ok loc k listed).
Qed.

Definition keep (fs : Facts) (p : Place) k :=
  match k with Any => fs | _ => (p, k) :: fs end.

Lemma remember b m fs p k :
  realizes b m fs -> holds k (value b m p) -> realizes b m (keep fs p k).
Proof.
  intros ok here. destruct k; try exact ok; intros q t [eq|listed];
    try (inversion eq; subst; exact here); exact (ok _ _ listed).
Qed.

Definition assign fs rd k :=
  keep (filter (fun f => negb (same (fst f) (Reg rd))) fs) (Reg rd) k.

Definition writes (b b' : Bank) rd v := b' rd = v /\ forall r, r <> rd -> b' r = b r.

Lemma assign_ok b m fs rd k b' v :
  realizes b m fs -> holds k v -> writes b b' rd v ->
  realizes b' m (assign fs rd k).
Proof.
  intros ok here [result rest]. apply remember; [|cbn [value]; now rewrite result].
  intros p t listed. apply filter_In in listed as [member other].
  specialize (ok _ _ member). destruct p; [|exact ok].
  cbn [value]. rewrite rest; [exact ok|]. cbn [fst same] in other.
  now rewrite negb_true_iff, N.eqb_neq in other.
Qed.

(* A write may destroy any tag overlapping any byte it touches. *)
Definition avoid (fs : Facts) (low high : Z) :=
  filter (fun f => match fst f with
    | Reg _ => true
    | Slot pos => Z.leb (pos + 8) low || Z.leb high pos
    end) fs.

Lemma forget_ok b m fs low high :
  realizes b m fs -> realizes b m (avoid fs low high).
Proof. intros ok p k item. apply filter_In in item as [member _]. exact (ok _ _ member). Qed.

Lemma avoid_ok b m fs low high a n m' :
  realizes b m fs -> modifies m m' a n ->
  (low <= a /\ a + Z.of_N n <= high)%Z ->
  realizes b m' (avoid fs low high).
Proof.
  intros ok changed range p k item. apply filter_In in item as [member apart].
  specialize (ok _ _ member). destruct p; [exact ok|].
  cbn [fst] in apart. rewrite orb_true_iff, !Z.leb_le in apart.
  cbn [value]. rewrite changed; [exact ok|lia].
Qed.

(* A scratch cursor can only advance by a known scalar. An argument
   capability keeps its bounds across arbitrary cursor changes. *)
Definition advance v delta :=
  match v, delta with
  | Argument l h, _ => Argument l h
  | Pointer a, Literal k => Pointer (a + k)
  | _, _ => Any
  end.

Definition offset (src delta result : Token) :=
  exists l a h d, src = Data l a h /\ delta = Scalar d /\ result = Data l (a+d) h.

Lemma advance_ok k n src delta result :
  holds k src -> holds n delta -> offset src delta result -> holds (advance k n) result.
Proof.
  intros source amount [l [a [h [d [-> [-> ->]]]]]].
  destruct k; try exact I.
  - destruct source as [l' [a' [h' [eq bounds]]]].
    inversion eq; subst. cbn [advance holds]. eauto 8.
  - destruct source as [l' [h' eq]]. inversion eq; subst.
    destruct n; try exact I. cbn [holds] in amount. inversion amount; subst.
    cbn [advance holds]. eauto.
Qed.

Definition token (k : Fact) :=
  match k with Argument _ _ | Pointer _ => true | _ => false end.

Lemma tagged k v :
  token k = true -> holds k v -> exists l a h, v = Data l a h.
Proof.
  destruct k; try discriminate; cbn [holds]; intros _; firstorder.
Qed.

(* The disjointness check covers the entire authority of an argument,
   even for offsets obtained from untracked scalar calculations. *)
Definition window (k : Fact) n : option (Z * Z) :=
  match k with
  | Argument l h => Some (l, h)
  | Pointer a => Some (a, a + Z.of_N n)%Z
  | _ => None
  end.

Definition nontrapping (v : Token) a n :=
  exists l h, v = Data l a h /\ (l <= a /\ a + Z.of_N n <= h)%Z.

Lemma window_ok k v n a low high :
  window k n = Some (low, high) -> holds k v -> nontrapping v a n ->
  (low <= a /\ a + Z.of_N n <= high)%Z.
Proof.
  intros win src [l [h [-> fits_here]]]. destruct k; inversion win; subst.
  - destruct src as [l' [a' [h' [eq bounds]]]]. inversion eq; subst. lia.
  - destruct src as [l' [h' eq]]. inversion eq; subst. lia.
Qed.

Definition below rs s low high :=
  permitted rs s low (Z.to_N (high - low)).

Lemma shrink rs s low high a n :
  below rs s low high = true ->
  (low <= a /\ a + Z.of_N n <= high)%Z ->
  grant rs s a n.
Proof.
  unfold below. intros ok extent. apply permitted_sound in ok.
  induction s as [|[pc c] rest ih]; [contradiction|].
  destruct ok as [here|there]; [left|now right; apply ih].
  unfold data_range in *. lia.
Qed.

(* Work instructions expose their register effects separately from
   frame setup and teardown. Unknown scalar results are unconstrained.
   Exact integer literals are needed for compiled scratch-field offsets. *)
Definition dst w := bits w 7 5.
Definition left w := bits w 15 5.
Definition right w := bits w 20 5.
Definition imm w := (Z.of_N (bits w 20 11) - 2048 * Z.of_N (bits w 31 1))%Z.
Definition move_op w := N.land w 0xfff0707f =? 0xfea0005b.
Definition offset_op w := N.land w 0xfe00707f =? 0x2200005b.
Definition immediate_op w := N.land w 0x707f =? 0x105b.
Definition constant_op w := (N.land w 0x707f =? 0x13) && (left w =? 0).
Definition branch_op w := (bits w 0 7 =? 0x63) || (bits w 0 7 =? 0x6f).

Definition prediction fs cursor w :=
  let src := read fs (Reg (left w)) in
  if move_op w then src
  else if offset_op w then advance src (read fs (Reg (right w)))
  else if immediate_op w then
    if left w =? 2 then Pointer (cursor + imm w)
    else advance src (Literal (imm w))
  else if constant_op w then Literal (imm w)
  else Any.

Definition calculate (b : Bank) cursor w result :=
  let src := b (left w) in
  if move_op w then result = src
  else if offset_op w then offset src (b (right w)) result
  else if immediate_op w then
    if left w =? 2 then exists l h, result = Data l (cursor + imm w) h
    else offset src (Scalar (imm w)) result
  else if constant_op w then result = Scalar (imm w)
  else True.

Lemma prediction_ok b m fs cursor w v :
  realizes b m fs -> calculate b cursor w v -> holds (prediction fs cursor w) v.
Proof.
  intro ok. unfold calculate, prediction.
  pose proof (lookup _ _ _ (Reg (left w)) ok) as source.
  pose proof (lookup _ _ _ (Reg (right w)) ok) as amount.
  destruct (move_op w); [now intros -> |].
  destruct (offset_op w); [eapply advance_ok; eassumption|].
  destruct (immediate_op w).
  - destruct (left w =? 2); [easy|]. eapply advance_ok; [exact source|reflexivity].
  - destruct (constant_op w); easy.
Qed.

Definition storing w := bits w 0 7 =? 0x23.
Definition saving w := bits w 12 3 =? 4.
Definition loading w := bits w 0 7 =? 0x0f.

Definition scalar_store (m : Memory) a n : Memory := fun pos =>
  if Z.leb (pos + 8) a || Z.leb (a + Z.of_N n) pos then m pos else Untagged.

Lemma scalar_frame m a n : modifies m (scalar_store m a n) a n.
Proof.
  intros pos apart. unfold scalar_store.
  rewrite (proj2 (orb_true_iff _ _)); [reflexivity|now rewrite !Z.leb_le].
Qed.

Definition mem_effect w (b b' : Bank) (m m' : Memory) a n :=
  if storing w then
    b' = b /\ m' = if saving w then store m a (b (right w)) else scalar_store m a n
  else m' = m /\
       if loading w then writes b b' (dst w) (m a)
       else exists v, writes b b' (dst w) v.

Definition displacement12 w :=
  if storing w then bits w 7 5 + 32 * bits w 25 7 else bits w 20 12.

Definition ordinary_effect w b b' x y :=
  sp y = sp x /\
  match access w with
  | NoneHere =>
    mem y = mem x /\
      if branch_op w then b' = b
      else exists v, calculate b (sp x) w v /\ writes b b' (dst w) v
  | Direct off n => mem_effect w b b' (mem x) (mem y) (sp x + Z.of_N off)%Z n
  | Indirect n =>
    exists a, nontrapping (b (left w)) a n /\
      mem_effect w b b' (mem x) (mem y) a n
  end.

(* In the body, only direct aligned loads and stores transfer tags.
   In particular a signed or nonzero indirect displacement, a tag reload
   after a partial scalar overwrite and an unknown spill all refuse. *)
Definition direct fs w a n :=
  let k := read fs (Reg (right w)) in
  let k' := read fs (Slot a) in
  let remaining := avoid fs a (a + Z.of_N n) in
  if storing w then
    if saving w then
      if (n =? 8) && token k then Some (keep remaining (Slot a) k) else None
    else Some remaining
  else if loading w then
    if (n =? 8) && token k' then Some (assign fs (dst w) k') else None
  else Some (assign fs (dst w) Any).

Definition indirect rs s fs w n :=
  let scalar := if storing w then negb (saving w) else negb (loading w) in
  if scalar && (displacement12 w =? 0) then
    match window (read fs (Reg (left w))) n with
    | Some (low, high) =>
      if below rs s low high then
        Some (if storing w then avoid fs low high else assign fs (dst w) Any)
      else None
    | _ => None
    end
  else None.

Definition body_step rs s fs w :=
  if negb (storing w || branch_op w) && ((dst w =? 0) || (dst w =? 2)) then None
  else match access w with
  | NoneHere =>
    if branch_op w then Some fs
    else Some (assign fs (dst w) (prediction fs (floor rs s) w))
  | Direct off n => direct fs w (floor rs s + Z.of_N off)%Z n
  | Indirect n => indirect rs s fs w n
  end.

Lemma direct_ok b b' m m' fs w a n next :
  realizes b m fs ->
  direct fs w a n = Some next ->
  mem_effect w b b' m m' a n ->
  realizes b' m' next /\ modifies m m' a n.
Proof.
  intros ok. unfold direct, mem_effect.
  pose proof (lookup _ _ _ (Reg (right w)) ok) as source.
  pose proof (lookup _ _ _ (Slot a) ok) as saved.
  destruct (storing w) eqn:st.
  - destruct (saving w) eqn:sc.
    + destruct ((n =? 8) && _) eqn:t; [|discriminate].
      apply andb_true_iff in t as [eight _]. apply N.eqb_eq in eight. subst n.
      intros eq [-> ->]. inversion eq; subst. split; [|apply store_frame].
      apply remember.
      * eapply avoid_ok; [exact ok|apply store_frame|lia].
      * cbn [value]. rewrite store_here. exact source.
    + intros eq [-> ->]. inversion eq; subst. split; [|apply scalar_frame].
      eapply avoid_ok; [exact ok|apply scalar_frame|lia].
  - destruct (loading w) eqn:lc.
    + destruct ((n =? 8) && _) eqn:t; [|discriminate].
      intros eq [-> write]. inversion eq; subst. split; [|intros ? ?; reflexivity].
      eapply assign_ok; [exact ok|exact saved|exact write].
    + intros eq [-> [v write]]. inversion eq; subst. split; [|intros ? ?; reflexivity].
      exact (assign_ok _ _ _ _ Any _ _ ok I write).
Qed.

Theorem tag_available b m fs w a n next :
  realizes b m fs ->
  direct fs w a n = Some next ->
  (storing w = false -> loading w = true -> exists l v h, m a = Data l v h) /\
  (storing w = true -> saving w = true -> exists l v h, b (right w) = Data l v h).
Proof.
  intros ok. unfold direct. destruct (storing w); intros accepted; split; try discriminate;
    intros _ flag; rewrite flag in accepted; destruct ((n =? 8) && _) eqn:t; try discriminate;
    apply andb_true_iff in t as [_ tag].
  - exact (tagged _ _ tag (lookup _ _ _ (Reg (right w)) ok)).
  - exact (tagged _ _ tag (lookup _ _ _ (Slot a) ok)).
Qed.

Theorem indirect_ok rs s b b' m m' fs w a n next :
  realizes b m fs ->
  indirect rs s fs w n = Some next ->
  nontrapping (b (left w)) a n ->
  mem_effect w b b' m m' a n ->
  realizes b' m' next /\ grant rs s a n /\ modifies m m' a n.
Proof.
  intros ok. unfold indirect.
  destruct (_ && _) eqn:kind; [|discriminate].
  apply andb_true_iff in kind as [scalar _].
  destruct (window _ n) as [[low high]|] eqn:win; [|discriminate].
  destruct (below rs s low high) eqn:safe; [|discriminate].
  intros eq within. inversion eq; subst.
  pose proof (window_ok _ _ _ _ _ _ win (lookup _ _ _ (Reg (left w)) ok) within) as range.
  pose proof (shrink _ _ _ _ _ _ safe range) as permitted_here.
  unfold mem_effect. destruct (storing w).
  - apply negb_true_iff in scalar. rewrite scalar. intros [-> ->].
    split; [|split; [exact permitted_here|apply scalar_frame]].
    eapply avoid_ok; [exact ok|apply scalar_frame|exact range].
  - apply negb_true_iff in scalar. rewrite scalar. intros [-> [v write]].
    split; [|split; [exact permitted_here|intros ? ?; reflexivity]].
    exact (assign_ok _ _ _ _ Any _ _ ok I write).
Qed.

Theorem body_ok rs s r b b' fs w x y next :
  role r = Compiled ->
  sp x = floor rs s ->
  realizes b (mem x) fs ->
  body_step rs s fs w = Some next ->
  ordinary_effect w b b' x y ->
  realizes b' (mem y) next /\ update rs s r w Work x y.
Proof.
  intros compiled cursor ok. unfold body_step, ordinary_effect.
  destruct (_ && _); [discriminate|].
  intros accepted [sp_eq effect]. cbn [update]. unfold transfer. rewrite compiled, cursor in *.
  destruct (access w) as [|off n|n].
  - destruct effect as [same_mem effect]. rewrite same_mem. split; [|easy].
    destruct (branch_op w); inversion accepted; subst; [exact ok|].
    destruct effect as [v [calc written]].
    eapply assign_ok; [exact ok|eapply prediction_ok; [exact ok|exact calc]|exact written].
  - pose proof (direct_ok _ _ _ _ _ _ _ _ _ ok accepted effect). tauto.
  - destruct effect as [a [within effect]].
    destruct (indirect_ok _ _ _ _ _ _ _ _ _ _ _ ok accepted within effect) as [post grant_here].
    split; [exact post|]. split; [exact sp_eq|]. now exists a.
Qed.

(* Ignore register facts invalidated by a call or frame transition.
   The [frame invariant](packet_frame_integrity.v#invariant) supplies
   the real link and stack cursor separately. *)
Definition reserved_reg r := (r =? 1) || (r =? 2) || (r =? 30).
Definition unchanged (b b' : Bank) := forall r, reserved_reg r = false -> b' r = b r.
Definition prune (fs : Facts) :=
  filter (fun f => match fst f with Reg r => negb (reserved_reg r) | Slot _ => true end) fs.

Lemma prune_ok b b' m fs :
  realizes b m fs -> unchanged b b' -> realizes b' m (prune fs).
Proof.
  intros ok kept p k item. apply filter_In in item as [member other].
  specialize (ok _ _ member). destruct p; [|exact ok]. cbn [value].
  rewrite kept; [exact ok|now apply negb_true_iff].
Qed.

Definition step_facts rs s p fs w :=
  let base := floor rs s in
  match p with
  | Work => body_step rs s fs w
  (* A reused frame inherits no spill facts from an earlier invocation. *)
  | Reserve => Some (prune (avoid fs base (floor rs (tl s))))
  | SaveOld | Push => Some (prune (avoid fs base (base + 16)))
  | _ => Some (prune fs)
  end.

Definition step_effect rs s r p w b b' x y :=
  match p with
  | Work => ordinary_effect w b b' x y
  | _ => unchanged b b' /\ update rs s r w p x y
  end.

Theorem step_ok rs pc context rest w b b' x y fs fs' :
  let r := owner rs pc in
  let s := (pc, context) :: rest in
  let p := phase r pc in
  role r = Compiled ->
  invariant rs pc rest x ->
  realizes b (mem x) fs ->
  step_facts rs s p fs w = Some fs' ->
  step_effect rs s r p w b b' x y ->
  realizes b' (mem y) fs' /\ update rs s r w p x y.
Proof.
  intros r s p compiled [_ [_ [_ current]]] ok.
  fold r p in current. unfold step_facts, step_effect.
  destruct p; try (eapply body_ok; [exact compiled|unfold s; rewrite floor_cons; exact (proj1 current)|exact ok]).
  all: intros eq [regs change]; inversion eq; subst fs'; split; [|exact change].
  all: apply (prune_ok b); [|exact regs].
  all: cbn [update] in change; try (rewrite change; exact ok);
    try (rewrite change; apply forget_ok; exact ok);
    try (rewrite (proj1 (proj2 change)); exact ok); try contradiction.
  all: rewrite change; cbn [mem]; unfold s; rewrite floor_cons; fold r;
    rewrite (proj1 current); eapply avoid_ok; [exact ok|apply store_frame|].
  - lia.
  - unfold link. rewrite compiled. lia.
Qed.

End PacketFrameAlias.
