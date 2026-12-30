(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith.
Require Import packet_image_flow packet_guard_words packet_entry_exclusion packet_entry_bridge.
Import ListNotations.

(* A partial interpretation of the [harness](../toolchain/compiler_diff.py)
   and the [caller](../toolchain/packet_protected.py#assembly). The entry
   state assumes a tagged full-range data root in c1 and privileged code
   authority. Only exactly representable bounds and in-range cursors are
   supported. No instruction here reads memory. *)
Module PacketCallerWords.
Module F := PacketImageFlow.
Module G := PacketGuardWords.
Module E := PacketEntryExclusion.
Module B := PacketEntryBridge.
Local Open Scope N_scope.

(* The [independent execution](../toolchain/packet_machine.py) compares
   the tagged register writes with Sail. Check the raw words against the
   projected fields, including the packet mask on the early refusal. *)
Definition encoded cap :=
  let permission := match E.arg_perm cap with
    | 255 => 25 | 254 => 9 | 6 => 2 | 2 => 1 | _ => 32 end in
  let exponent := N.log2 (E.arg_len cap) - 5 in
  let granule := 2^(exponent - 1) in
  let lo := E.arg_base cap / granule mod 256 in
  let hi := (E.arg_base cap + E.arg_len cap) / granule mod 64 in
  permission * 2^59 + (31 - exponent) * 2^50 + lo * 2^42 + hi * 2^36 + E.arg_addr cap.

Inductive Value :=
| Unknown
| Scalar (bits : N)
| Data (low cursor high permissions : N)
| Code (pc : N)
| Sentry (pc : N)
| Link (pc : N).

Record State := state {
  regs : N -> Value;
  saved : option N;
  writes : B.Stores
}.

Definition initial := state
  (fun r => if r =? 0 then Scalar 0 else if r =? 1 then Data 0 0 (2^36) 255 else Unknown) None [].

Definition put s r v :=
  if r =? 0 then None
  else Some (state (fun i => if i =? r then v else regs s i) (saved s) (writes s)).

Definition stack := 0x80008100.
Definition top := stack + 16384.
Definition frame := top - 320.

Definition signed width n :=
  let value := n mod 2^width in
  if N.testbit value (width - 1) then 2^64 - 2^width + value else value.

Definition advance x y := (x + y) mod 2^64.

Definition move s rd lo at' hi perm :=
  if (lo <=? at') && (at' <=? hi) && (at' <? 2^36)
  then put s rd (Data lo at' hi perm)
  else None.

(* Bounds use byte granules below 128 bytes. Longer ranges require
   both ends to be multiples of the normalized granule. *)
Definition narrow s rd pos hi perm width :=
  let unit := 2^(N.log2 width - 6) in
  let finish := pos + width in
  if (0 <? width) && (finish <=? hi) &&
     (pos mod unit =? 0) && (finish mod unit =? 0)
  then put s rd (Data pos pos finish perm)
  else None.

Fixpoint store_bytes (n : nat) addr value (stores : B.Stores) : B.Stores :=
  match n with
  | O => stores
  | S k => store_bytes k (addr + 1) (value / 256) ((addr, Some (value mod 256)) :: stores)
  end.

(* Keep every scalar write to the four argument objects, newest first.
   The link spill is separate, aligned, and beyond all four extents. *)
Definition store s w :=
  let offset := F.bits w 7 5 + 32 * F.bits w 25 7 in
  let src := regs s (F.bits w 20 5) in
  match regs s (F.bits w 15 5) with
  | Data lo pos hi perm =>
    if (lo =? stack) && (pos =? frame) && (hi =? top) && (perm =? 254) then
      match src, saved s with
      | Link pc, None =>
          if (F.bits w 12 3 =? 4) && (offset =? 304)
          then Some (state (regs s) (Some pc) (writes s)) else None
      | Scalar v, Some ret =>
          let mode := F.bits w 12 3 in
          let bytes := 2^mode in
          if ((mode =? 0) || (mode =? 2) || (mode =? 3)) &&
             (offset mod bytes =? 0) && (offset + bytes <=? 272)
          then Some (state (regs s) (Some ret)
                 (store_bytes (N.to_nat bytes) (pos + offset) v (writes s)))
          else None
      | _, _ => None
      end
    else None
  | _ => None
  end.

Definition execute pc w s :=
  let rd := F.bits w 7 5 in
  let x := regs s (F.bits w 15 5) in
  let y := regs s (F.bits w 20 5) in
  let imm := signed 12 (F.bits w 20 12) in
  let upper := signed 32 (4096 * F.bits w 12 20) in
  let op := F.bits w 0 7 in
  let form := N.land w 0x707f in
  let binary := N.land w 0xfe00707f in
  let unary := N.land w 0xfff0707f in
  if op =? 0x23 then store s w
  else if op =? 0x37 then put s rd (Scalar upper)
  else if op =? 0x17 then put s rd (Code (advance pc upper))
  else if (op =? 0x6f) && (rd =? 1) then put s rd (Link (pc + 4))
  else match x with
  | Scalar v =>
      if form =? 0x1b then put s rd (Scalar (signed 32 (v + imm)))
      else if form =? 0x13 then put s rd (Scalar (advance v imm))
      else if N.land w 0xfc00707f =? 0x1013 then
        put s rd (Scalar (N.shiftl v (F.bits w 20 6) mod 2^64))
      else None
  | Data lo pos hi perm =>
      if unary =? 0xfea0005b then put s rd x
      else if form =? 0x105b then move s rd lo (advance pos imm) hi perm
      else match y with
      | Scalar v =>
          if binary =? 0x2000005b then move s rd lo v hi perm
          else if binary =? 0x1000005b then narrow s rd pos hi perm v
          else if binary =? 0x1a00005b then put s rd (Data lo pos hi (N.land perm v))
          else None
      | _ => None
      end
  | Code address =>
      if (w =? 0x03c4805b) && (address =? F.base + 136) then Some s
      else if (form =? 0x105b) && (advance address imm <? 2^36)
        then put s rd (Code (advance address imm))
      else if unary =? 0xff10005b then put s rd (Sentry address)
      else None
  | _ => None
  end.

Definition project v :=
  match v with
  | Data lo cursor hi mask => Some (E.mkCapArg 1 0 lo cursor (hi - lo) mask)
  | _ => None
  end.

(* Only the link can be spilled by this fragment. Collect every tagged
   data register, including authority with a cursor outside the objects. *)
Definition data_registers s :=
  flat_map (fun index =>
    let r := N.of_nat index in
    match project (regs s r) with Some cap => [(r, cap)] | None => [] end) (seq 0 32).

Definition arguments s :=
  match project (regs s 10), project (regs s 11), project (regs s 12), project (regs s 13) with
  | Some a, Some r, Some d, Some p => Some (E.mkEntryArgs a r d p, writes s, data_registers s)
  | _, _, _, _ => None
  end.

(* Interpret the sentry sequence from the [linked image](packet_image_flow.v#linked).
   Its final cjalr must enter the checked guard and save the designated
   resume PC. The earlier call to main must still have its own link. *)
Fixpoint enter (words : list N) pc guard resume ret s :=
  match words with
  | [] => None
  | w :: rest =>
      if w =? 0x700e7 then
        match rest, regs s 14, regs s 1, saved s with
        | [], Sentry target, Link original, Some spill =>
            if (target =? guard) && (pc + 4 =? resume) && (original =? ret) && (spill =? ret)
            then arguments s else None
        | _, _, _, _ => None
        end
      else match execute pc w s with
      | Some next => enter rest (pc + 4) guard resume ret next
      | None => None
      end
  end.

Definition fetch i pc := find (fun cell => fst cell =? pc) (F.cells F.base (F.before i)).

(* Only a deterministic fallthrough or direct call is legal on the way
   to the sentry. Keep the actual continuation stack for the flow proof. *)
Fixpoint drive i fuel (pcs : list N) s :=
  match pcs with
  | [] => None
  | pc :: tail =>
    if pc =? F.site i then
      match tail with
      | [ret] => enter (F.sentry i) pc (F.guard i) (F.resume i) ret s
      | _ => None
      end
    else match fuel with
    | O => None
    | S n =>
      match fetch i pc with
      | Some (_, w) =>
        match F.successors pc w, execute pc w s with
        | [next], Some updated => drive i n (next ++ tail) updated
        | _, _ => None
        end
      | None => None
      end
    end
  end.

Definition evaluate i := drive i (length (F.before i)) [F.base] initial.
Definition run i := option_map fst (evaluate i).
Definition frames (pcs : list N) : list F.frame := map (fun pc => (pc, None)) pcs.

Lemma drive_reaches_site i fuel pcs s result :
  drive i fuel pcs s = Some result ->
  F.reachable i (frames pcs) ->
  exists ret, F.reachable i [(F.site i, None); (ret, None)].
Proof.
  revert pcs s. induction fuel as [|n ih]; intros [|pc tail] s done path;
    cbn [drive] in done; try discriminate;
    destruct (N.eqb_spec pc (F.site i)) as [->|ne];
    try (destruct tail as [|ret [|extra rest]]; [discriminate|now exists ret|discriminate]);
    try discriminate.
  destruct (fetch i pc) as [[found w]|] eqn:word; [|discriminate].
  destruct (F.successors pc w) as [|next [|other rest]] eqn:choices; try discriminate.
  destruct (execute pc w s) as [updated|]; [|discriminate].
  apply (ih _ _ done). unfold frames. rewrite map_app.
  eapply F.Advance; [exact path |].
  unfold fetch in word. apply find_some in word as [member addr].
  cbn in addr. apply N.eqb_eq in addr. subst found.
  apply (F.LocalStep i pc w None (frames tail) next).
  - unfold F.code. apply in_or_app. now left.
  - rewrite choices. now left.
Qed.

Theorem caller_dispatch i args stores :
  run i = Some (args, stores) ->
  B.call_address_bounded args ->
  exists ret, forall scratch, F.reachable i (F.dispatch i args scratch ++ [(ret, None)]).
Proof.
  intros computed bounded.
  unfold run in computed.
  destruct (evaluate i) as [[[a w] roots]|] eqn:execution; [|discriminate].
  destruct (drive_reaches_site _ _ _ _ _ execution (F.Start i)) as [ret site].
  exists ret. intro scratch. eapply F.Advance; [exact site |].
  exact (F.EntryStep i args scratch None [(ret, None)] bounded).
Qed.

Theorem caller_enters i args stores :
  run i = Some (args, stores) ->
  B.call_address_bounded args ->
  E.run_entry_guard args = E.ReachRaw ->
  (forall scratch, G.run G.program args scratch = true) /\
  exists ret, F.reachable i [(F.raw i, Some args); (F.resume i, None); (ret, None)].
Proof.
  intros computed bounded pass.
  assert (tested : forall r, G.run G.program args r = true).
  { intro r. rewrite <- (G.guard_decision args r bounded) in pass.
    destruct (G.run G.program args r); [reflexivity|discriminate]. }
  split; [exact tested |].
  destruct (caller_dispatch _ _ _ computed bounded) as [ret reaches].
  exists ret. specialize (reaches (G.regs 0 0 0 0)).
  unfold F.dispatch in reaches. now rewrite tested in reaches.
Qed.

Theorem caller_refused i args stores :
  run i = Some (args, stores) ->
  B.call_address_bounded args ->
  E.run_entry_guard args = E.ExitRefuse 1 ->
  (forall scratch, G.run G.program args scratch = false) /\
  exists ret, F.reachable i [(F.resume i, None); (ret, None)].
Proof.
  intros computed bounded reject. split.
  - intro r. rewrite <- (G.guard_decision args r bounded) in reject.
    destruct (G.run G.program args r); [discriminate|reflexivity].
  - destruct (caller_dispatch _ _ _ computed bounded) as [ret reaches].
    exists ret. specialize (reaches (G.regs 0 0 0 0)).
    now rewrite (F.refused_call _ _ _ bounded reject) in reaches.
Qed.
End PacketCallerWords.
