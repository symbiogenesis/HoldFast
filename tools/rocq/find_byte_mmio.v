(* SPDX-License-Identifier: Apache-2.0 *)
(* [Device contract](../../docs/assurance/device-replay.md). A single reader
   consumes one latched completion per status load. Model the aligned
   register window separately from ordinary payload and output memory. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import mutation_cell_laws arena_systems_trial publication_dma find_byte
  find_byte_blocks find_byte_device.
Import ListNotations MutationCellLaws ArenaSystemsTrial SearchDevice.
Module SearchMMIO.

Inductive Op :=
| Write (reg address width : nat)
| Read (reg address width : nat)
| Copy (reg address width : nat)
| Publish | Acquire | Order | Ret.

Definition access (opcode : N) (base reg address width : nat) :=
  (opcode + 1024 * N.of_nat (address / width)%nat + 32 * N.of_nat base + N.of_nat reg)%N.

Definition encode op :=
  match op with
  | Write r a n => access (if n =? 4 then 0xb9000000 else 0xf9000000) 0 r a n
  | Read r a n => access (if n =? 4 then 0xb9400000 else 0xf9400000) 0 r a n
  | Copy r a n => access (if n =? 4 then 0xb9000000 else 0xf9000000) 1 r a n
  | Publish => 0xd50332bf%N
  | Acquire => 0xd50331bf%N
  | Order => 0xd50333bf%N
  | Ret => 0xd65f03c0%N
  end.

Definition submit := [Write 1 4 4; Write 2 8 4; Write 3 12 4; Write 4 16 4;
  Write 5 20 4; Write 6 24 8; Publish; Write 2 0 4; Ret].
Definition cancel := [Publish; Write 1 32 4; Ret].
Definition receive := [Read 2 40 4; Acquire; Read 3 44 4; Read 4 48 4; Read 5 52 4;
  Read 6 56 4; Read 7 60 4; Read 8 64 8; Order; Copy 2 0 4; Copy 3 4 4;
  Copy 4 8 4; Copy 5 12 4; Copy 6 16 4; Copy 7 20 4; Copy 8 24 8; Ret].

Inductive Action :=
| Put (address width value : nat)
| Get (address width value : nat)
| Store (address width value : nat)
| Release | Latch | Fence.

Fixpoint execute ops (registers device : nat -> nat) :=
  match ops with
  | [] | Ret::_ => []
  | Write r a n::tail => Put a n (registers r) :: execute tail registers device
  | Read r a n::tail => Get a n (device a) ::
      execute tail (fun q => if q =? r then device a else registers q) device
  | Copy r a n::tail => Store a n (registers r) :: execute tail registers device
  | Publish::tail => Release :: execute tail registers device
  | Acquire::tail => Latch :: execute tail registers device
  | Order::tail => Fence :: execute tail registers device
  end.

Definition dispatch code ops regs dev :=
  if list_eq_dec N.eq_dec code (map encode ops) then Some (execute ops regs dev) else None.

Definition fits n x := (N.of_nat x <? 2 ^ (8 * N.of_nat n))%N.
Definition representable e :=
  forallb (fits 4) [allocation e; D.serial (grant e); D.revision (grant e);
    D.offset (grant e); D.extent (grant e)] && fits 8 (pointer e).

Definition args m r i :=
  match i with
  | 1 => identity m | 2 => D.serial r | 3 => D.revision r | 4 => D.offset r
  | 5 => D.extent r | 6 => origin m + D.offset r | _ => 0
  end.

Definition launch code m r bank payload :=
  if representable (confirmation m r) then
    match dispatch code submit (args m r) (fun _ => 0) with
    | Some [Put 4 4 id; Put 8 4 g; Put 12 4 rev; Put 16 4 off;
            Put 20 4 size; Put 24 8 ptr; Release; Put 0 4 bell] =>
      if (bell =? g) && (g =? D.serial r) && (rev =? D.revision r) && (off =? D.offset r)
      then if list_eq_dec Nat.eq_dec (visible bank r) payload then
        replay m r (state bank false false) [SearchDevice.Publish; Ring id ptr size]
      else None else None
    | _ => None
    end
  else None.

Theorem issued code m r bank payload :
  code = map encode submit -> representable (confirmation m r) = true ->
  launch code m r bank payload = ring m r bank payload.
Proof.
  intros -> bounded. unfold launch, dispatch. rewrite bounded.
  destruct (list_eq_dec N.eq_dec _ _); [|contradiction].
  cbn [submit execute args]. now rewrite !Nat.eqb_refl.
Qed.

Theorem search code send m limit before a s off al ready a' s' r z u feature key :
  code = SearchBlocks.body -> send = map encode submit ->
  representable (confirmation m r) = true -> key < 256 ->
  origin m + span m <= limit -> (N.of_nat limit <= 2 ^ 64)%N -> capacity a <= span m ->
  D.submit a s off al ready = Some (a',s',r) -> D.pending r a' s' z u ->
  let bank := D.stage before off (slot_data s) in
  let payload := D.payload (slot_data u) in
  exists active out,
    launch send m r bank payload = Some active /\ sent active = true /\
    SearchBlocks.invoke code 0 feature (key mod 256) (visible (data active) r) = Some out /\
    SearchBlocks.x0 out = FindByte.first key payload /\
    SearchBlocks.retired out <= 7 * D.extent r + 26 /\
    FindByte.traffic (SearchBlocks.loads out) <= D.extent r + 32 /\
    (forall p w, In (p,w) (SearchBlocks.loads out) ->
      p+w <= D.extent r /\ origin m + D.offset r + p + w <= limit /\
      (N.of_nat (origin m + D.offset r + p + w) <= 2 ^ 64)%N) /\
    (forall q, q < D.offset r \/ D.offset r + D.extent r <= q -> data active q = before q) /\
    arena_try_reset z = None.
Proof.
  intros exact_code bytes fits_desc byte below address_limit capacity_ok issue pending bank payload.
  rewrite (issued _ _ _ _ _ bytes fits_desc).
  destruct (delivered _ _ _ before _ _ _ _ _ _ _ _ _ _ feature _ exact_code byte below capacity_ok issue pending)
    as [active [out [door [live [ran [first [cost [reads [bounded frame]]]]]]]]].
  exists active,out. split; [exact door|]. split; [exact live|]. split; [exact ran|].
  split; [exact first|]. split; [exact cost|]. split; [exact reads|]. split; [|exact frame].
  intros p w seen. destruct (bounded _ _ seen) as [inside top].
  split; [exact inside|]. split; [exact top|].
  eapply N.le_trans; [|exact address_limit]. lia.
Qed.

Definition request code r a :=
  if device_grant_live a && fits 4 (D.serial r) then
    match dispatch code cancel (fun _ => D.serial r) (fun _ => 0) with
    | Some [Release; Put 32 4 n] =>
        if n =? generation a then Some (arena_cancel_device a) else None
    | _ => None
    end
  else None.

Theorem cancellation code a s r :
  code = map encode cancel -> D.holds a s r -> fits 4 (D.serial r) = true ->
  request code r a = Some (arena_cancel_device a) /\
  D.holds (arena_cancel_device a) s r /\
  arena_try_reset (arena_cancel_device a) = None /\
  publication_step s ReclaimPayload = None /\
  (forall xs, publication_step s (StorePayload xs) = None).
Proof.
  intros -> live size.
  pose proof (proj1 (D.stable_until_completion _ _ _ _ _ (D.cancel _ _ _ _ _ (D.unchanged _ _ _)) live))
    as still.
  split; [|exact (conj still (D.blocked _ _ _ still))].
  destruct (proj1 (proj2 live)) as [alignment slot].
  unfold request, dispatch, device_grant_live. rewrite slot, size.
  destruct (list_eq_dec N.eq_dec _ _); [|contradiction].
  cbn [cancel execute]. now rewrite (proj1 live), Nat.eqb_refl.
Qed.

Definition snapshot e a :=
  match a with
  | 40 => if drained e then 1 else 0
  | 44 => allocation e | 48 => D.serial (grant e) | 52 => D.revision (grant e)
  | 56 => D.offset (grant e) | 60 => D.extent (grant e) | 64 => pointer e
  | _ => 0
  end.

Definition read_once code e :=
  if representable e then
    match dispatch code receive (fun _ => 0) (snapshot e) with
    | Some [Get 40 4 _; Latch; Get 44 4 _; Get 48 4 _; Get 52 4 _;
            Get 56 4 _; Get 60 4 _; Get 64 8 _; Fence;
            Store 0 4 status; Store 4 4 id; Store 8 4 generation; Store 12 4 rev;
            Store 16 4 start; Store 20 4 size; Store 24 8 ptr] =>
        Some (message id ptr (D.receipt generation rev start size) (status =? 1))
    | _ => None
    end
  else None.

Theorem latched code e :
  code = map encode receive -> representable e = true -> read_once code e = Some e.
Proof.
  intros -> fits_message. unfold read_once, dispatch. rewrite fits_message.
  destruct (list_eq_dec N.eq_dec _ _); [|contradiction].
  destruct e as [id addr [g rev start size] flag]. destruct flag; reflexivity.
Qed.

(* A failed decoder grants nothing. An unmatched completion consumes
   precisely one queue record before comparing the next one. *)
Fixpoint collect code m a s queue :=
  match queue with
  | [] => Some (0,None,[])
  | e::tail =>
    match read_once code e with
    | None => None
    | Some row =>
      match pop m a s row with
      | Some done => Some (1,Some done,tail)
      | None =>
        match collect code m a s tail with
        | None => None
        | Some (n,result,rest) => Some (S n,result,rest)
        end
      end
    end
  end.

Theorem poll_exact code m a s queue :
  code = map encode receive -> Forall (fun e => representable e = true) queue ->
  collect code m a s queue = Some (poll m a s queue).
Proof.
  intros bytes valid. induction valid as [|e tail fits_message ready IH]; [reflexivity|].
  cbn [collect poll]. rewrite (latched _ _ bytes fits_message).
  destruct (pop _ _ _ _); [reflexivity|]. rewrite IH.
  now destruct (poll m a s tail) as [[n result] rest].
Qed.

(* Only the consumed prefix needs to be representable. *)
Lemma through_match code m a s r prefix tail :
  code = map encode receive -> D.holds a s r ->
  representable (confirmation m r) = true ->
  Forall (fun e => representable e = true) prefix ->
  collect code m a s (prefix ++ confirmation m r :: tail) =
    Some (poll m a s (prefix ++ confirmation m r :: tail)).
Proof.
  intros bytes live fits_event valid. induction valid as [|e rest fit more IH].
  - cbn [app collect poll]. rewrite (latched _ _ bytes fits_event).
    destruct (proj2 (SearchDevice.exact m _ _ _ (confirmation m r) live) eq_refl) as [done pop_ok].
    now rewrite pop_ok.
  - cbn [app collect poll]. rewrite (latched _ _ bytes fit).
    destruct (pop _ _ _ _); [reflexivity|]. rewrite IH.
    now destruct (poll m a s (rest ++ confirmation m r :: tail)) as [[n result] extra].
Qed.

Theorem until_drained stop take m a s r prefix tail :
  stop = map encode cancel -> take = map encode receive ->
  D.holds a s r -> fits 4 (D.serial r) = true ->
  ~ In (confirmation m r) prefix ->
  Forall (fun e => representable e = true) prefix -> representable (confirmation m r) = true ->
  let z := arena_cancel_device a in
  request stop r a = Some z /\
  collect take m z s prefix = Some (length prefix,None,[]) /\
  arena_try_reset z = None /\ publication_step s ReclaimPayload = None /\
  exists done p,
    collect take m z s (prefix ++ confirmation m r :: tail) =
      Some (S (length prefix),Some (done,p),tail) /\
    device_grant done = None /\ slot_data p = slot_data s /\
    (forall later, pop m done p later = None).
Proof.
  intros send receive_ok live size absent early fits_event z.
  destruct (cancellation _ _ _ _ send live size) as [asked [still [held [blocked _]]]].
  unfold z. rewrite (through_match _ _ _ _ _ _ _ receive_ok still fits_event early).
  rewrite (poll_exact _ _ _ _ _ receive_ok early), (proj1 (timeout _ _ _ _ _ still absent)).
  split; [assumption|]. split; [reflexivity|]. split; [assumption|]. split; [assumption|].
  destruct (SearchDevice.release _ _ _ _ _ tail still absent) as [done [p [ran status]]].
  exists done,p. split; [now rewrite ran|exact status].
Qed.

Theorem reclaimed stop take m a s r prefix tail :
  stop = map encode cancel -> take = map encode receive ->
  D.holds a s r -> fits 4 (D.serial r) = true ->
  ~ In (confirmation m r) prefix ->
  Forall (fun e => representable e = true) prefix -> representable (confirmation m r) = true ->
  active_allocs a = [] -> slot_mode s = PublishedPacket [D.ticket (D.serial r)] ->
  exists z done p reset writer,
    request stop r a = Some z /\
    collect take m z s (prefix ++ confirmation m r :: tail) =
      Some (S (length prefix),Some (done,p),tail) /\
    arena_try_reset (arena_pass_release_gate done) = Some reset /\
    generation reset = D.serial r /\ publication_step p ReclaimPayload = Some writer /\
    slot_data writer = slot_data s /\ slot_mode writer = PrivatePacket true /\
    In (D.ticket (D.serial r)) (slot_retired writer).
Proof.
  intros send receive_ok live size absent early fits_event empty last.
  destruct (cancellation _ _ _ _ send live size) as [asked [still _]].
  assert (clear : active_allocs (arena_cancel_device a) = []).
  { unfold arena_cancel_device. destruct (device_grant_live a); exact empty. }
  destruct (D.joint_reuse _ _ _ still clear last)
    as [done [p [reset [writer [finished reuse_ok]]]]].
  exists (arena_cancel_device a),done,p,reset,writer.
  split; [exact asked|]. split; [|exact reuse_ok].
  rewrite (through_match _ _ _ _ _ _ _ receive_ok still fits_event early).
  rewrite (stale _ _ _ _ _ _ still absent).
  cbn [poll]. unfold pop, confirmation.
  cbn [allocation pointer grant drained]. rewrite !Nat.eqb_refl, finished.
  cbn. now rewrite Nat.add_1_r.
Qed.

Theorem late take m prior old a s off al ready a' s' r z u :
  take = map encode receive -> representable (confirmation prior old) = true ->
  (identity prior <> identity m \/ D.serial old <= generation a) ->
  D.submit a s off al ready = Some (a',s',r) -> D.pending r a' s' z u ->
  collect take m z u [confirmation prior old] = Some (1,None,[]) /\
  D.holds z u r /\ arena_try_reset z = None /\ publication_step u ReclaimPayload = None.
Proof.
  intros bytes fits_old replaced issue pending.
  pose proof (proj1 (D.issued _ _ _ _ _ _ _ _ issue)) as live.
  pose proof (proj1 (D.stable_until_completion _ _ _ _ _ pending live)) as still.
  destruct (D.blocked _ _ _ still) as [held [locked _]].
  split; [|auto]. cbn [collect]. rewrite (latched _ _ bytes fits_old).
  now rewrite (reuse _ _ _ _ _ _ _ _ _ _ _ _ _ replaced issue pending).
Qed.

Example controls :
  let m := binding 7 128 32 in
  let r := D.receipt 2 8 0 4 in
  let e := confirmation m r in
  let send := fun ops => launch (map encode ops) m r (fun _ => 9) [9;9;9;9] in
  let read := fun ops => read_once (map encode ops) e in
  option_map sent (send submit) = Some true /\
  send (firstn 6 submit ++ skipn 7 submit) = None /\
  send (firstn 5 submit ++ Write 6 24 4 :: skipn 6 submit) = None /\
  read receive = Some e /\
  read (Read 2 40 4 :: receive) = None /\
  read (Read 2 40 8 :: tl receive) = None /\
  read (Read 2 40 4 :: skipn 2 receive) = None /\
  read (firstn 8 receive ++ skipn 9 receive) = None /\
  read (firstn 2 receive ++ Read 3 48 4 :: skipn 3 receive) = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

End SearchMMIO.
