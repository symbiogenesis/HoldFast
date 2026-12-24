(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lia Lists.List Strings.String.
From compcert.lib Require Import Integers Coqlib.
From compcert.common Require Import AST Memory Values Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.
Require Import PacketClightRead PacketClightCaller PacketClightReject PacketClightPublish PacketClightCoverage.
Import ListNotations.
Local Open Scope Z_scope.

Module PacketPrimitive.
Local Unset Implicit Arguments.
Import ListNotations.
Local Open Scope Z_scope.

(* A single semantics for the [typed sites](packet_clight_sites.py).
   Address materialization and pointer moves have distinct codes. A byte
   register and a full int also have distinct argument and result types. *)
Inductive instruction :=
| Pointer (taking_address : bool)
| Adjust
| Word64
| Word32 (byte : bool)
| Read (width : memory_chunk)
| Write (width : memory_chunk).

Definition contract code :=
  match code with
  | Pointer _ => mksignature [Xptr] Xptr cc_default
  | Adjust => mksignature [Xptr; Xlong] Xptr cc_default
  | Word64 => mksignature [Xlong] Xlong cc_default
  | Word32 byte =>
      let t := if byte then Xint8unsigned else Xint in mksignature [t] t cc_default
  | Read width => mksignature [Xptr] (xtype_of_chunk width) cc_default
  | Write width => mksignature [Xptr; xtype_of_chunk width] Xvoid cc_default
  end.

Inductive payload : memory_chunk -> val -> Prop :=
| octet x : x = Int.zero_ext 8 x -> payload Mint8unsigned (Vint x)
| flag x : payload Mint32 (Vint x)
| count x : payload Mint64 (Vlong x).

Inductive execute cp m : instruction -> list val -> val -> mem -> Prop :=
| pointer addr b a : execute cp m (Pointer addr) [Vptr b a] (Vptr b a) m
| adjust b a delta : execute cp m Adjust [Vptr b a; Vlong delta]
    (Val.offset_ptr (Vptr b a) (Ptrofs.of_int64s delta)) m
| word x : execute cp m Word64 [Vlong x] (Vlong x) m
| scalar byte x : (byte = true -> x = Int.zero_ext 8 x) ->
    execute cp m (Word32 byte) [Vint x] (Vint x) m
| read ch b a v : Mem.loadv ch m (Vptr b a) cp = Some v ->
    execute cp m (Read ch) [Vptr b a] v m
| write ch b a x after : payload ch x ->
    Mem.storev ch m (Vptr b a) x cp = Some after ->
    execute cp m (Write ch) [Vptr b a; x] Vundef after.

Lemma typed cp m code args v after :
  execute cp m code args v after ->
  Val.has_argtype_list args (sig_args (contract code)) /\
  Val.has_rettype v (sig_res (contract code)).
Proof.
  intros e. destruct e; try (split; [repeat constructor|exact I]).
  - destruct byte; split; repeat constructor; cbn; auto.
  - split; [repeat constructor|]. eapply Mem.load_xtype; eassumption.
  - destruct H; cbn; auto.
Qed.

Lemma deterministic cp m code args v after v' after' :
  execute cp m code args v after -> execute cp m code args v' after' ->
  v = v' /\ after = after'.
Proof.
  intros first second. destruct first; inversion second; subst; split; congruence.
Qed.

Lemma footprint cp m code args v after :
  execute cp m code args v after ->
  m = after \/ exists ch b pos x, Mem.store ch m b pos x cp = Some after.
Proof.
  intros e. destruct e; try (left; reflexivity).
  right. do 4 eexists. exact H0.
Qed.

(* Even when a reader uses another compartment, every read-only range
   lies entirely outside the store. *)
Lemma readonly_bytes ch m b pos x cp after obj start n reader :
  Mem.store ch m b pos x cp = Some after ->
  (forall i, start <= i < start + n -> ~ Mem.perm m obj i Max Writable) ->
  Mem.loadbytes after obj start n reader = Mem.loadbytes m obj start n reader.
Proof.
  intros stored ro. apply (Mem.loadbytes_store_other _ _ _ _ _ _ _ stored).
  destruct (peq obj b) as [->|ne]; [right|now left].
  destruct (Z_le_dec n 0); [now left|right].
  destruct (Z_le_dec (start + n) pos); [now left|right].
  destruct (Z_le_dec (pos + size_chunk ch) start); [assumption|].
  exfalso. apply (ro (Z.max start pos) ltac:(lia)).
  apply Mem.perm_cur_max. apply (proj1 (Mem.store_valid_access_3 _ _ _ _ _ _ _ stored)).
  pose proof (size_chunk_pos ch). lia.
Qed.

Lemma extended cp m code args v after m' args' :
  execute cp m code args v after -> Mem.extends m m' -> Val.lessdef_list args args' ->
  exists v' after', execute cp m' code args' v' after' /\ Val.lessdef v v' /\
    Mem.extends after after' /\ Mem.unchanged_on (loc_out_of_bounds m) m' after'.
Proof.
  intros e ext more.
  assert (defined : ~ In Vundef args).
  { destruct e; try match goal with p : payload _ _ |- _ => destruct p end; simpl; intuition discriminate. }
  destruct (Val.lessdef_list_inv _ _ more) as [<-|bad]; [|contradiction].
  destruct e.
  1-4: eexists; exists m'; split; [econstructor; eauto|auto using Mem.unchanged_on_refl].
  - destruct (Mem.loadv_extends _ _ _ _ _ _ _ ext H (Val.lessdef_refl _)) as [y [load more']].
    exists y, m'. split; [now constructor|auto using Mem.unchanged_on_refl].
  - destruct (Mem.storev_extends _ _ _ _ _ _ _ _ _ ext H0 (Val.lessdef_refl _) (Val.lessdef_refl _))
      as [n [store preserved]].
    exists Vundef, n. split; [now constructor|]. split; [constructor|]. split; [exact preserved|].
    eapply Mem.store_unchanged_on; [exact store|].
    intros i inside outside. apply outside. apply Mem.perm_cur_max.
    eapply Mem.perm_implies; [exact (proj1 (Mem.store_valid_access_3 _ _ _ _ _ _ _ H0) i inside)|constructor].
Qed.

Lemma injected cp m code args v after f m' args' :
  execute cp m code args v after -> Mem.inject f m m' -> Val.inject_list f args args' ->
  exists v' after', execute cp m' code args' v' after' /\ Val.inject f v v' /\
    Mem.inject f after after' /\ Mem.unchanged_on (loc_unmapped f) m after /\
    Mem.unchanged_on (loc_out_of_reach f m) m' after'.
Proof.
  intros e inj more. destruct e.
  all: repeat match goal with
    | h : Val.inject_list _ _ _ |- _ => inversion h; subst; clear h
    | h : Val.inject _ (Vptr _ _) _ |- _ => inversion h; subst; clear h
    | h : Val.inject _ (Vlong _) _ |- _ => inversion h; subst; clear h
    | h : Val.inject _ (Vint _) _ |- _ => inversion h; subst; clear h
    end.
  1-4: eexists; exists m'; split; [econstructor; eauto|].
  1-4: split; [try apply Val.offset_ptr_inject; econstructor; eauto|auto using Mem.unchanged_on_refl].
  - assert (mapped : Val.inject f (Vptr b a) (Vptr b2 (Ptrofs.add a (Ptrofs.repr delta))))
      by (econstructor; eauto).
    destruct (Mem.loadv_inject _ _ _ _ _ _ _ _ inj H mapped) as [y [load maps]].
    exists y, m'. split; [now constructor|auto using Mem.unchanged_on_refl].
  - assert (mapped : Val.inject f (Vptr b a) (Vptr b2 (Ptrofs.add a (Ptrofs.repr delta))))
      by (econstructor; eauto).
    match goal with h : Val.inject _ x ?y |- _ =>
      assert (same : x = y) by (destruct H; inversion h; reflexivity); subst y
    end.
    destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ _ inj H0 mapped ltac:(destruct H; constructor))
      as [n [store preserved]].
    exists Vundef, n. split; [now constructor|]. split; [constructor|]. split; [exact preserved|]. split.
    + eapply Mem.store_unchanged_on; [exact H0|]. unfold loc_unmapped. intros. congruence.
    + eapply Mem.store_unchanged_on; [exact store|].
      intros i inside outside.
      assert (access : Mem.valid_access m ch b (Ptrofs.unsigned a) Nonempty cp).
      { eapply Mem.valid_access_implies; [eapply Mem.store_valid_access_3; exact H0|constructor]. }
      match goal with h : f b = Some (b2, delta) |- _ =>
        rewrite (Mem.address_inject' _ _ _ _ _ _ _ _ _ inj access h) in inside;
        apply (outside b delta h)
      end.
      apply Mem.perm_cur_max. apply (proj1 access). lia.
Qed.

Definition behavior code : extcall_sem :=
  fun _ cp args m t v after => t = E0 /\ execute cp m code args v after.

(* Check the entire Q39 external-call interface for arbitrary symbol
   environments and syscall policies. All stores stay in the caller's
   compartment and every memory injection uses its original block map. *)
Theorem operation_properties wfse code cp :
  extcall_properties wfse (behavior code) cp (contract code).
Proof.
  constructor.
  - intros ge args m t v after [_ e]. exact (proj2 (typed _ _ _ _ _ _ e)).
  - intros ge ge' args m t v after _ run. exact run.
  - intros ge args m t v after b [_ e] valid.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [assumption|].
    eapply Mem.store_valid_block_1; eassumption.
  - intros ge args m t v after b owner [_ e] access.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [assumption|].
    eapply Mem.store_can_access_block_inj_1; eassumption.
  - intros ge args m t v after [_ e].
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [apply Mem.unchanged_on_refl|].
    eapply Mem.store_unchanged_on; [exact store|].
    intros i _ outside. apply outside. eapply Mem.store_can_access_block_1; eassumption.
  - intros ge args m t v after b [_ e] _.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [reflexivity|].
    eapply Mem.store_preserves_comp; eassumption.
  - intros ge args m t v after b [_ e] invalid valid.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [contradiction|].
    exfalso. apply invalid. eapply Mem.store_valid_block_2; eassumption.
  - intros ge args m t v after b a p [_ e] _ perm.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [assumption|].
    eapply Mem.perm_store_2; eassumption.
  - intros ge args m t v after b a n bytes reader [_ e] _ load ro.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [assumption|].
    rewrite <- (readonly_bytes _ _ _ _ _ _ _ _ _ _ reader store ro). exact load.
  - intros ge args m t v after b a n bytes reader [_ e] _ load ro.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & pos & x & store)]; [assumption|].
    rewrite (readonly_bytes _ _ _ _ _ _ _ _ _ _ reader store ro). exact load.
  - intros ge args m t v after m' args' [-> e] ext more.
    destruct (extended _ _ _ _ _ _ _ _ e ext more) as (y & n & step & rest).
    exists y, n. exact (conj (conj eq_refl step) rest).
  - intros ge ge' args m t v after f m' args' _ [-> e] inj more.
    destruct (injected _ _ _ _ _ _ _ _ _ e inj more) as (y & n & step & val & mem & src & dst).
    exists f, y, n. split; [exact (conj eq_refl step)|]. split; [exact val|]. split; [exact mem|].
    split; [exact src|]. split; [exact dst|]. split; [unfold inject_incr; auto|].
    split; [unfold inject_separated; intros; congruence|]. split.
    + intros b invalid valid. exfalso. apply invalid.
      destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & obj & pos & x & store)]; [assumption|].
      eapply Mem.store_valid_block_2; eassumption.
    + intros. congruence.
  - intros ge args m t v after [-> _]. simpl. lia.
  - intros ge args m t v after t' [-> e] matched. inversion matched; subst.
    exists v, after. exact (conj eq_refl e).
  - intros ge args m t v after t' y n [-> e] [-> e'].
    split; [constructor|]. intros _. eapply deterministic; eassumption.
  - intros ge args m t v after [-> _]. exact I.
  - intros ge args m t v after b pos k [_ e] _ _.
    destruct (footprint _ _ _ _ _ _ e) as [<-|(ch & dst & a & x & store)]; [reflexivity|].
    split; intros p; [eapply Mem.perm_store_1|eapply Mem.perm_store_2]; eassumption.
Qed.

End PacketPrimitive.
Export PacketPrimitive.

Definition builtin row :=
  match row with
  | Preserve ef _ | StoreByte ef | RejectOp ef _ | PublishOp ef _ => ef
  end.

Definition decode row :=
  match row with
  | Preserve _ MoveCap | RejectOp _ CopyPtr | PublishOp _ Ptr => Pointer false
  | RejectOp _ FieldAddr | PublishOp _ Address => Pointer true
  | Preserve _ Advance | RejectOp _ Shift | PublishOp _ Offset => Adjust
  | Preserve _ Move64 | PublishOp _ Long => Word64
  | Preserve ef Move32 =>
      Word32 (match sig_res (ef_sig ef) with Xint8unsigned => true | _ => false end)
  | Preserve _ Load8 => Read Mint8unsigned
  | PublishOp _ LoadFlag => Read Mint32
  | Preserve _ Load64 | RejectOp _ ReadLong | PublishOp _ LoadWord => Read Mint64
  | StoreByte _ => Write Mint8unsigned
  | RejectOp _ WriteInt | PublishOp _ StoreFlag => Write Mint32
  | RejectOp _ WriteLong | PublishOp _ StoreWord => Write Mint64
  end.

Lemma pointwise {A B} (f g : A -> B) rows :
  List.map f rows = List.map g rows -> forall r, In r rows -> f r = g r.
Proof.
  induction rows as [|x xs ih]; intros same r found; [contradiction|].
  injection same as first rest. destruct found as [<-|later]; auto.
Qed.

Theorem exact_signatures row :
  In row requirements -> builtin row = EF_builtin (token row) (contract (decode row)).
Proof.
  apply (pointwise builtin (fun r => EF_builtin (token r) (contract (decode r))) requirements).
  reflexivity.
Qed.

Definition locate name rows := List.find (fun r => String.eqb name (token r)) rows.

Lemma unique_site row rows :
  NoDup (List.map token rows) -> In row rows -> locate (token row) rows = Some row.
Proof.
  induction rows as [|r rs ih]; intros distinct found; [contradiction|].
  inversion distinct as [|? ? fresh unique]; subst.
  unfold locate. cbn [List.find]. destruct found as [<-|later].
  - now rewrite String.eqb_refl.
  - destruct (String.eqb (token row) (token r)) eqn:same.
    + apply String.eqb_eq in same. exfalso. apply fresh. rewrite <- same. now apply in_map.
    + now apply ih.
Qed.

Definition dispatch name sg : extcall_sem :=
  match locate name requirements with
  | Some row =>
      if signature_eq sg (contract (decode row)) then behavior (decode row)
      else fun _ _ _ _ _ _ _ => False
  | None => fun _ _ _ _ _ _ _ => False
  end.

Theorem dispatch_properties wfse name sg cp :
  extcall_properties wfse (dispatch name sg) cp sg.
Proof.
  unfold dispatch. destruct (locate name requirements) as [row|].
  - destruct signature_eq as [->|different]; [apply operation_properties|].
    constructor; intros; contradiction.
  - constructor; intros; contradiction.
Qed.

Theorem dispatch_site row :
  In row requirements -> dispatch (token row) (contract (decode row)) = behavior (decode row).
Proof.
  intros found. unfold dispatch. rewrite (unique_site _ _ distinct_operations found).
  destruct signature_eq; congruence.
Qed.

Lemma realizes cp m row :
  match row with
  | Preserve _ kind => forall args v, interpret cp m kind args = Some v ->
      execute cp m (decode row) args v m
  | StoreByte _ => forall ptr x after, Int.zero_ext 8 x = x ->
      Mem.storev Mint8unsigned m ptr (Vint x) cp = Some after ->
      execute cp m (decode row) [ptr; Vint x] Vundef after
  | RejectOp _ kind => forall args v after, reject_effect cp m kind args v after ->
      execute cp m (decode row) args v after
  | PublishOp _ kind => forall args v after, action cp m kind args v after ->
      execute cp m (decode row) args v after
  end.
Proof.
  destruct row as [ef k|ef|ef k|ef k].
  - intros args v ran.
    destruct args as [|x [|y [|z rest]]], k; try discriminate;
      destruct x; try discriminate; try (destruct y; try discriminate).
    all: try (cbn [interpret] in ran; destruct Int.eq_dec; [|discriminate]).
    all: try (injection ran as <-; constructor; auto).
    all: constructor; assumption.
  - intros ptr x after small store. destruct ptr; try discriminate.
    constructor; [now constructor|exact store].
  - intros args v after ran. destruct ran; cbn [decode]; constructor; auto using flag, count.
  - intros args v after ran. destruct ran; try (destruct ptr; try discriminate);
      cbn [decode]; constructor; auto using flag, count.
Qed.

(* The concrete model can replace the abstract parameter in every
   [row law](PacketClightCoverage.v#row_law). The installed compiler
   must separately realize these behaviors on the observed sites. *)
Theorem laws_from_dispatch (sem : string -> signature -> extcall_sem) ge cp :
  (forall name sg args m v after,
    dispatch name sg ge cp args m E0 v after -> sem name sg ge cp args m E0 v after) ->
  Forall (row_law sem ge cp) requirements.
Proof.
  intros link. apply Forall_forall. intros row found.
  assert (use : forall name sg args m v after,
    builtin row = EF_builtin name sg -> execute cp m (decode row) args v after ->
    sem name sg ge cp args m E0 v after).
  { intros name sg args m v after eq ran. apply link.
    rewrite (exact_signatures row found) in eq. injection eq as <- <-.
    rewrite (dispatch_site row found). exact (conj eq_refl ran). }
  pose proof (exact_signatures row found) as valid.
  pose proof (fun m => realizes cp m row) as run.
  destruct row as [ef k|ef|ef k|ef k]; destruct ef; try discriminate; cbn [row_law] in *.
  - intros name' sg' m args v eq ran. now apply use, run.
  - intros m ptr x after small store. apply use; [reflexivity|]. now apply run.
  - intros m args v after ran. apply use; [reflexivity|]. now apply run.
  - intros m args v after ran. apply use; [reflexivity|]. now apply run.
Qed.

Theorem modeled_operations ge cp : Forall (row_law dispatch ge cp) requirements.
Proof. apply laws_from_dispatch. auto. Qed.

Theorem installed_operations (ge : genv) cp :
  (forall name sg args m v after, dispatch name sg ge cp args m E0 v after ->
    external_functions_sem name sg ge cp args m E0 v after) ->
  Forall (satisfies ge cp) requirements.
Proof. apply laws_from_dispatch. Qed.

(* An executable specification for the compiler-side comparison. A failed
   load or store has no result. A successful read may return Vundef. *)
Definition fits (byte : bool) x := if byte then Int.eq x (Int.zero_ext 8 x) else true.

Definition encodes ch v :=
  match ch, v with
  | Mint8unsigned, Vint x => fits true x
  | Mint32, Vint _ | Mint64, Vlong _ => true
  | _, _ => false
  end.

Definition evaluate code cp m (args : list val) : option (val * mem) :=
  match code, args with
  | Pointer _, [Vptr b a] => Some (Vptr b a, m)
  | Adjust, [Vptr b a; Vlong delta] => Some (advance b a delta, m)
  | Word64, [Vlong x] => Some (Vlong x, m)
  | Word32 byte, [Vint x] => if fits byte x then Some (Vint x, m) else None
  | Read ch, [ptr] => option_map (fun v => (v, m)) (Mem.loadv ch m ptr cp)
  | Write ch, [ptr; x] =>
      if encodes ch x then option_map (fun n => (Vundef, n)) (Mem.storev ch m ptr x cp)
      else None
  | _, _ => None
  end.

Lemma fits_spec byte x : fits byte x = true <-> (byte = true -> x = Int.zero_ext 8 x).
Proof.
  destruct byte; cbn [fits]; [|intuition congruence].
  generalize (Int.eq_spec x (Int.zero_ext 8 x)). destruct Int.eq; intuition congruence.
Qed.

Lemma encodes_spec ch x : encodes ch x = true <-> payload ch x.
Proof.
  split.
  - destruct ch, x; cbn [encodes]; intros ok; try discriminate; constructor.
    exact (proj1 (fits_spec _ _) ok eq_refl).
  - intros e. destruct e; cbn [encodes]; try reflexivity. apply fits_spec. auto.
Qed.

Theorem evaluation code cp m args v after :
  evaluate code cp m args = Some (v, after) <-> execute cp m code args v after.
Proof.
  split.
  - destruct code; destruct args as [|a [|x [|y rest]]]; try discriminate;
      try solve [destruct a; try destruct x; discriminate].
    + destruct a; try discriminate. intros e. injection e as <- <-. constructor.
    + destruct a, x; try discriminate. intros e. injection e as <- <-. constructor.
    + destruct a; try discriminate. intros e. injection e as <- <-. constructor.
    + destruct a; try discriminate. cbn [evaluate]. destruct fits eqn:ok; try discriminate.
      intros e. injection e as <- <-. constructor. exact (proj1 (fits_spec _ _) ok).
    + destruct a; try discriminate. cbn [evaluate].
      destruct Mem.loadv eqn:load; try discriminate. intros e. injection e as <- <-. now constructor.
    + cbn [evaluate]. destruct encodes eqn:ok; try discriminate. destruct a; try discriminate.
      destruct Mem.storev eqn:stored; try discriminate. intros e. injection e as <- <-.
      constructor; [now apply encodes_spec|assumption].
  - intros ran. destruct ran; cbn [evaluate]; try reflexivity.
    + rewrite (proj2 (fits_spec _ _) H). reflexivity.
    + rewrite H. reflexivity.
    + rewrite (proj2 (encodes_spec _ _) H), H0. reflexivity.
Qed.

Definition run name sg cp m args :=
  match locate name requirements with
  | Some row =>
      if signature_eq sg (contract (decode row)) then evaluate (decode row) cp m args else None
  | None => None
  end.

Theorem dispatch_execution name sg ge cp args m t v after :
  dispatch name sg ge cp args m t v after <-> t = E0 /\ run name sg cp m args = Some (v, after).
Proof.
  unfold dispatch, run, behavior. destruct (locate name requirements).
  - destruct signature_eq; [now rewrite evaluation|intuition discriminate].
  - intuition discriminate.
Qed.

Theorem dispatch_domain name sg cp m args v after :
  run name sg cp m args = Some (v, after) <->
  exists row, In row requirements /\ token row = name /\ contract (decode row) = sg /\
    execute cp m (decode row) args v after.
Proof.
  unfold run. split.
  - destruct (locate name requirements) as [row|] eqn:here; [|discriminate].
    destruct signature_eq as [->|]; [|discriminate].
    apply List.find_some in here as [found same]. apply String.eqb_eq in same.
    intro ran. exists row. repeat split; auto. now apply evaluation.
  - intros (row & found & <- & <- & ran).
    rewrite (unique_site _ _ distinct_operations found).
    destruct signature_eq; [now apply evaluation|contradiction].
Qed.

Theorem operation_controls cp m b a :
  let n := Int.repr 256 in
  evaluate (Word32 false) cp m [Vint n] = Some (Vint n, m) /\
  evaluate (Word32 true) cp m [Vint n] = None /\
  evaluate (Write Mint8unsigned) cp m [Vptr b a; Vint n] = None /\
  evaluate (Read Mint64) cp Mem.empty [Vptr b a] = None /\
  evaluate (Write Mint32) cp Mem.empty [Vptr b a; Vint n] = None.
Proof.
  intros n. do 3 (split; [reflexivity|]).
  assert (denied : forall ch p, ~ Mem.valid_access Mem.empty ch b (Ptrofs.unsigned a) p cp).
  { intros ch p [access _]. apply (Mem.perm_empty b (Ptrofs.unsigned a) Cur p).
    apply access. pose proof (size_chunk_pos ch). lia. }
  cbn [evaluate Mem.loadv Mem.storev]. split.
  - destruct Mem.load eqn:e; [|reflexivity]. exfalso. eapply denied. eapply Mem.load_valid_access; exact e.
  - destruct Mem.store eqn:e; [|reflexivity]. exfalso. eapply denied. eapply Mem.store_valid_access_3; exact e.
Qed.
