(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request handler_reactions handler_storage handler_delivery.
Import ListNotations HandlerRequest HandlerReactions HandlerStorage.

(* Numerical model of the [C visitor](../toolchain/handler_request.c#hf_visit).
   An image contains triples, with no tree, symbolic instruction or log
   available to a visit. Failed checks stop the replay. *)
Module HandlerVisitor.

Definition Image := list (nat * nat * nat).
Record Registers := regs {
  pc : nat;
  ticks : nat;
  done : bool;
  status : nat;
  data : Frame
}.

Definition initial := regs 0 0 false 0 empty.
Definition binary t := map encode (lower t).

(* Partial stores must preserve every field that the visitor leaves alone. *)
Definition stores x y arg d :=
  let h := helper d in let c := child d in let l := left d in let r := right d in
  let b := published d in let v := result d in let g := reusable d in
  match arg with
  | 0 => frame true c l r b v g
  | 2 => frame false c x r b v g
  | 3 | 4 | 8 | 9 | 10 => frame false false 0 0 b v g
  | 5 => frame h true l r b v g
  | 7 => frame h false l y b v g
  | 11 => frame h c 0 0 true (l+r) g
  | 15 => frame h c l r b v true
  | _ => d
  end.

Definition visit (code : Image) x y mask s : option (Registers * nat) :=
  let i := S (pc s) in let n := ticks s in let d := data s in
  match nth_error code (pc s) with
  | Some (0, arg, skip) =>
      if (arg <? 12) && (i + skip <? length code) then
        let bit := Nat.testbit mask arg in
        Some (regs (if bit then i else i + skip) (S n) false (status s) d,
              16 + 2*arg + if bit then 1 else 0)
      else None
  | Some (1, arg, cost) =>
      if arg <? 16 then
        Some (regs i (n+cost) false (status s) (stores x y arg d), arg)
      else None
  | Some (2, arg, _) =>
      if arg <? 5 then Some (regs i (S n) true arg d, 40+arg) else None
  | _ => None
  end.

Definition Snapshot := option (Registers * list nat).
Definition ready : Snapshot := Some (initial, []).
Definition push (code : Image) x y (s : Snapshot) mask : Snapshot :=
  match s with
  | Some (r, log) =>
      if done r then s else
      match visit code x y mask r with
      | Some (u, event) => Some (u, log ++ [event])
      | None => None
      end
  | None => None
  end.
Definition execute code x y masks s := fold_left (push code x y) masks s.

Lemma stopped code x y masks s log :
  done s = true -> fold_left (push code x y) masks (Some (s,log)) = Some (s,log).
Proof.
  intro D. induction masks; [reflexivity|].
  unfold execute in *. cbn [fold_left push]. rewrite D. exact IHmasks.
Qed.

(* One assignment explains the entire transcript even if the caller changes
   the input mask at every visit, including visits after a pending return. *)
Fixpoint transcript (a : Answers) t :=
  match t with
  | Stop r => [40 + exit_code r]
  | Emit e k => action_code e :: transcript a k
  | Ask i l r => (16 + 2*i + if a i then 1 else 0) ::
                  (if a i then transcript a l else transcript a r)
  end.

Lemma unused i b a t :
  HandlerDelivery.absent i t = true ->
  let a' := HandlerDelivery.patch i b a in
  path a' t = path a t /\ elapsed a' t = elapsed a t /\ transcript a' t = transcript a t.
Proof.
  induction t as [r|e k IH|j l L r R]; cbn; intro H.
  - auto.
  - destruct (IH H) as [P [E T]]. now rewrite P, E, T.
  - repeat rewrite andb_true_iff in H. destruct H as [[N A] B].
    apply negb_true_iff in N. unfold HandlerDelivery.patch at 1 4 7 8.
    rewrite N. destruct (a j).
    + destruct (L A) as [P [E T]]. now rewrite P, E, T.
    + destruct (R B) as [P [E T]]. now rewrite P, E, T.
Qed.

Lemma store_law p q e x y :
  consistent p -> advance p e = Some q ->
  stores x y (action_code e) (layout x y p) = update x y (layout x y p) e.
Proof.
  destruct p, e; cbn; intros H E; try discriminate; try reflexivity;
    destruct H as [H|H]; subst; reflexivity.
Qed.

Fixpoint allowed t :=
  match t with
  | Stop _ => true
  | Emit _ k => allowed k
  | Ask i l r => (i <? 12) && allowed l && allowed r
  end.

Definition small (code : Image) x y s :=
  pc s <= length code /\ ticks s <= 34 /\ status s <= 4 /\
  exists q, data s = layout x y q.

Definition reaches x y s log t r trace :=
  exists a, done r = true /\ status r = exit_code (snd (path a t)) /\
    ticks r = ticks s + elapsed a t /\
    data r = fold_left (update x y) (fst (path a t)) (data s) /\
    trace = log ++ transcript a t.

Lemma fetch (code : Image) i row tail :
  skipn i code = row :: tail ->
  nth_error code i = Some row /\ skipn (S i) code = tail /\
  length code = S i + length tail.
Proof.
  revert code. induction i; intros [|a xs] E; try discriminate.
  - injection E as A B. subst. repeat split.
  - destruct (IHi xs E) as [N [T L]]. cbn [length]. split; [exact N|]. split; [exact T|lia].
Qed.

Lemma skip_plus {A} (xs : list A) i j :
  skipn (i+j) xs = skipn j (skipn i xs).
Proof.
  revert xs. induction i; intros [|x xs]; cbn; auto.
  destruct j; reflexivity.
Qed.

Lemma nonempty t : 0 < length (binary t).
Proof. destruct t; cbn [binary lower map length]; lia. Qed.

Theorem simulation code x y t :
  allowed t = true -> HandlerDelivery.single t = true ->
  forall p s log tail masks,
  consistent p -> valid p t ->
  done s = false -> status s = 0 -> data s = layout x y p ->
  ticks s + bound t <= 34 -> skipn (pc s) code = binary t ++ tail ->
  exists r trace, execute code x y masks (Some (s,log)) = Some (r,trace) /\
    small code x y r /\ (depth t <= length masks -> reaches x y s log t r trace).
Proof.
  induction t as [res|e k IH|i l L r R];
    intros Allowed Single p s log tail masks C V D Z Data B Loc.
  all: destruct masks as [|mask masks].
  all: try solve [
    pose proof (f_equal (@length _) Loc) as Len;
    rewrite length_skipn, length_app in Len;
    match type of Loc with _ = binary ?t ++ _ => pose proof (nonempty t) end;
    exists s, log; split; [reflexivity|]; split;
    [unfold small; repeat split; try lia; now exists p|cbn [depth length]; lia]].
  - cbn [binary lower map app] in Loc.
    destruct (fetch _ _ _ _ Loc) as [Row [_ Len]].
    assert (Ok : (exit_code res <? 5) = true) by (destruct res; reflexivity).
    cbn [execute fold_left push]. rewrite D. cbn [encode] in Row. unfold visit. cbv zeta. rewrite Row, Ok.
    cbn beta iota. rewrite stopped by reflexivity.
    eexists. eexists. split; [reflexivity|]. split.
    + unfold small. cbn [bound] in B. apply Nat.ltb_lt in Ok.
      cbn [pc ticks status data]. repeat split; try lia. now exists p.
    + intros _. exists (fun _ => false). cbn. rewrite Nat.add_1_r. auto.
  - cbn [valid] in V. destruct (advance p e) as [q|] eqn:A; [|contradiction].
    destruct (preservation x y p q e C A) as [K U].
    cbn [binary lower map app] in Loc.
    destruct (fetch _ _ _ _ Loc) as [Row [Rest _]].
    assert (Ok : (action_code e <? 16) = true) by (destruct e; reflexivity).
    cbn [execute fold_left push]. rewrite D. cbn [encode] in Row. unfold visit. cbv zeta. rewrite Row, Ok, Data, (store_law p q e x y C A).
    cbn [bound] in B.
    destruct (IH Allowed Single q
      (regs (S (pc s)) (ticks s + charge e) false (status s) (update x y (layout x y p) e))
      (log ++ [action_code e]) tail masks K V eq_refl Z U ltac:(cbn [ticks]; lia) Rest)
      as [u [trace [Run [Safe End]]]].
    exists u, trace. split; [exact Run|]. split; [exact Safe|].
    intro Enough. cbn [depth length] in Enough.
    destruct (End ltac:(lia)) as [a [F [Status [Cost [Fields T]]]]].
    exists a. cbn [path elapsed transcript]. destruct (path a k) as [es v].
    cbn [fst snd ticks data fold_left] in *. rewrite Data, <- app_assoc in *.
    repeat split; auto; lia.
  - cbn [allowed] in Allowed. cbn [HandlerDelivery.single] in Single.
    repeat rewrite andb_true_iff in Allowed. repeat rewrite andb_true_iff in Single.
    destruct Allowed as [[Ok AL] AR]. destruct Single as [[[NL NR] SL] SR].
    destruct V as [VL VR]. cbn [bound] in B.
    cbn [binary lower map app] in Loc. rewrite map_app in Loc.
    destruct (fetch _ _ _ _ Loc) as [Row [Rest Len]].
    rewrite length_app, length_app, length_map in Len.
    pose proof (nonempty r) as Positive. unfold binary in Positive.
    assert (Jump : (S (pc s) + length (lower l) <? length code) = true) by
      (apply Nat.ltb_lt; lia).
    cbn [execute fold_left push]. rewrite D. cbn [encode] in Row. unfold visit. cbv zeta. rewrite Row, Ok, Jump. cbn [andb].
    destruct (Nat.testbit mask i) eqn:Bit.
    + rewrite <- app_assoc in Rest.
      destruct (L AL SL p (regs (S (pc s)) (S (ticks s)) false (status s) (data s))
        (log ++ [16 + 2*i + 1]) (binary r ++ tail) masks C VL eq_refl Z Data
        ltac:(cbn [ticks]; lia) Rest) as [u [trace [Run [Safe End]]]].
      exists u, trace. split; [exact Run|]. split; [exact Safe|].
      intro Enough. cbn [depth length] in Enough.
      destruct (End ltac:(lia)) as [a [F [Status [Cost [Fields T]]]]].
      exists (HandlerDelivery.patch i true a).
      destruct (unused i true a l NL) as [P [E Tr]].
      assert (Ans : HandlerDelivery.patch i true a i = true) by
        (unfold HandlerDelivery.patch; now rewrite Nat.eqb_refl).
      cbn [path elapsed transcript]. rewrite Ans, P, E, Tr.
      cbn [ticks data] in *. rewrite <- app_assoc in T. repeat split; auto; lia.
    + assert (Skip : skipn (S (pc s) + length (lower l)) code = binary r ++ tail).
      { rewrite skip_plus, Rest, <- app_assoc, <- (length_map encode (lower l)) at 1.
        rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
      destruct (R AR SR p
        (regs (S (pc s) + length (lower l)) (S (ticks s)) false (status s) (data s))
        (log ++ [16 + 2*i + 0]) tail masks C VR eq_refl Z Data
        ltac:(cbn [ticks]; lia) Skip) as [u [trace [Run [Safe End]]]].
      exists u, trace. split; [exact Run|]. split; [exact Safe|].
      intro Enough. cbn [depth length] in Enough.
      destruct (End ltac:(lia)) as [a [F [Status [Cost [Fields T]]]]].
      exists (HandlerDelivery.patch i false a).
      destruct (unused i false a r NR) as [P [E Tr]].
      assert (Ans : HandlerDelivery.patch i false a i = false) by
        (unfold HandlerDelivery.patch; now rewrite Nat.eqb_refl).
      cbn [path elapsed transcript]. rewrite Ans, P, E, Tr.
      cbn [ticks data] in *. rewrite <- app_assoc in T. repeat split; auto; lia.
Qed.

(* The checked image fixes the sites, displacements and input domain. *)
Theorem replay code x y masks :
  code = binary request ->
  exists r trace, execute code x y masks ready = Some (r,trace) /\
    small code x y r /\ (22 <= length masks -> reaches x y initial [] request r trace).
Proof.
  intro E. subst code.
  apply (simulation _ _ _ request eq_refl eq_refl Dormant initial [] [] masks);
    try reflexivity; try exact I.
  repeat split.
Qed.

Theorem bounds code x y masks :
  code = binary request -> x <= 255 -> y <= 255 ->
  exists r trace, execute code x y masks ready = Some (r,trace) /\
    pc r <= 387 /\ ticks r <= 34 /\ status r <= 4 /\
    left (data r) <= 255 /\ right (data r) <= 255 /\ result (data r) <= 510 /\
    (helper (data r) && child (data r)) = false /\
    (reusable (data r) = true -> helper (data r) = false /\ child (data r) = false).
Proof.
  intros E X Y. destruct (replay code x y masks E) as [r [trace [Run [[P [T [Z [q Q]]]] _]]]].
  exists r, trace. subst code. rewrite Q. split; [exact Run|]. split; [exact P|].
  split; [exact T|]. split; [exact Z|]. apply bounded; assumption.
Qed.

Definition finished x y r trace :=
  exists a,
    done r = true /\ status r = exit_code (snd (path a request)) /\
    ticks r = elapsed a request /\ trace = transcript a request /\
    data r = fold_left (update x y) (fst (path a request)) empty /\
    returns x y (snd (path a request)) (data r).

Theorem terminal_state code x y masks :
  code = binary request -> 22 <= length masks ->
  exists r trace, execute code x y masks ready = Some (r,trace) /\ finished x y r trace.
Proof.
  intros E L. destruct (replay code x y masks E) as [r [trace [Run [_ End]]]].
  destruct (End L) as [a [D [Z [T [F Log]]]]].
  exists r, trace. split; [exact Run|]. exists a.
  split; [exact D|]. split; [exact Z|]. split; [exact T|].
  split; [exact Log|]. split; [exact F|]. rewrite F. apply returned, protocol.
Qed.

Example bad_rows :
  visit [(0,12,0); (2,0,0)] 17 25 0 initial = None /\
  visit [(0,0,1); (2,0,0)] 17 25 1 initial = None /\
  visit [(1,16,1)] 17 25 0 initial = None /\
  visit [(2,5,0)] 17 25 0 initial = None /\
  visit [] 17 25 0 initial = None.
Proof. repeat split. Qed.

End HandlerVisitor.
