(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_caller_projection packet_steps packet_caller_switch packet_residue.
Import ListNotations.

(* A trap banks the displaced c31, return stack and interrupted PC and
   supplies the private save window in c31. The transfer form for each
   register is selected by its tag at entry. These are separate straight
   line blocks for the [partial instruction machine](packet_steps.v#execute).
   Installation, trap entry and selection of the tag mask remain premises. *)
Module PacketRegisters.
Import PacketSteps.
Module S := PacketCallerSwitch.
Local Open Scope N_scope.

Definition window := C.Data C.stack C.stack (C.stack + 256) 254.
Definition indices := map N.of_nat (seq 1 30).
Definition tagged v := match v with C.Scalar _ => false | _ => true end.
Definition spill r (cap : bool) :=
  (if cap then 0x4023 else 0x3023) + 31 * 2^15 + r * 2^20 +
    (8*r mod 32) * 2^7 + (8*r / 32) * 2^25.
Definition fill r (cap : bool) :=
  (if cap then 0x200f else 0x3003) + 31 * 2^15 + r * 2^7 + 8*r * 2^20.
Definition clear r := 0x37 + r * 2^7.

Lemma fits r : In r indices <-> 1 <= r <= 30.
Proof.
  unfold indices. rewrite in_map_iff. split.
  - intros [n [<- included]]. apply in_seq in included. lia.
  - intros bound. exists (N.to_nat r). rewrite in_seq. lia.
Qed.

Lemma packed_fits v : valid v = true -> packed v < 2^64.
Proof.
  destruct v as [|x|lo pos hi perm|p|p|p]; [discriminate|now apply N.ltb_lt| | | |].
  - cbn [valid]. rewrite !andb_true_iff, existsb_exists.
    intros [bounds [p [member eq]]]. apply N.eqb_eq in eq. subst perm.
    cbv beta iota zeta delta [packed PacketCallerProjection.encoded C.E.arg_perm C.E.arg_addr
      C.E.arg_base C.E.arg_len].
    assert (small : (match p with 255 => 25 | 254 => 9 | 6 => 2 | 2 => 1 | _ => 32 end) <= 25).
    { cbn in member. destruct member as [<-|[<-|[<-|[<-|[]]]]]; discriminate || reflexivity. }
    destruct bounds as [[[_ limit] _] _]. apply N.ltb_lt in limit.
    pose proof (N.mod_lt (lo / 2^(N.log2 (hi-lo) - 5 - 1)) 256 ltac:(discriminate)).
    pose proof (N.mod_lt ((lo + (hi-lo)) / 2^(N.log2 (hi-lo) - 5 - 1)) 64 ltac:(discriminate)).
    lia.
  - cbn [valid packed cursor]. rewrite N.ltb_lt. lia.
  - cbn [valid packed cursor]. rewrite N.ltb_lt. lia.
  - cbn [valid packed cursor]. rewrite N.ltb_lt. lia.
Qed.

(* Factor out decoding so that each of the two transfer forms at all
   thirty offsets can be checked independently of register contents. *)
Definition storing s addr src cap :=
  if valid src && (tag src =? (if cap : bool then 1 else 0)) && true
  then store_value s addr 8 src else None.

Lemma decode_store r cap s : In r indices -> bank s 31 = window ->
  execute s (spill r cap) = storing s (S.slot r) (bank s r) cap.
Proof.
  intros member base.
  do 30 (destruct member as [<-|member]; [destruct cap;
    match goal with |- execute _ ?w = storing _ _ (bank _ ?k) ?b =>
      let rhs := constr:(storing s (S.slot k) (bank s k) b) in
      change (transfer s w (F.bits w 7 5) (bank s k) (bank s 31) = rhs)
    end; rewrite base; reflexivity|]).
  contradiction.
Qed.

Lemma decode_load r cap s : In r indices -> bank s 31 = window ->
  execute s (fill r cap) = read s r (S.slot r) 8 cap.
Proof.
  intros member base.
  do 30 (destruct member as [<-|member]; [destruct cap;
    match goal with |- execute _ ?w = read _ ?k _ _ ?b => let rhs := constr:(read s k (S.slot k) 8 b) in
      change (transfer s w k (bank s (F.bits w 20 5)) (bank s 31) = rhs)
    end; rewrite base; reflexivity|]).
  contradiction.
Qed.

Lemma decode_clear r s : In r (31 :: indices) ->
  execute s (clear r) = Some ([Register r 0 0],
    machine (pc s + 4) (replace (bank s) r (C.Scalar 0)) (memory s) (tags s) (returns s) false).
Proof.
  intros member. do 31 (destruct member as [<-|member]; [reflexivity|]). contradiction.
Qed.

Lemma frame n addr bits m q :
  q < addr \/ addr + N.of_nat n <= q ->
  B.last_write (C.store_bytes n addr bits m) q = B.last_write m q.
Proof.
  revert addr bits m. induction n as [|n ih]; intros addr bits m away; [reflexivity|].
  cbn [C.store_bytes]. rewrite ih by lia. cbn [B.last_write].
  destruct (N.eqb_spec addr q); [lia |reflexivity].
Qed.

Lemma round_bytes n addr bits m :
  bits < 256 ^ N.of_nat n ->
  B.little_endian (C.store_bytes n addr bits m) addr n = Some bits.
Proof.
  revert addr bits m. induction n as [|k ih]; intros addr bits m bound.
  - change (bits < 1) in bound. replace bits with 0 by lia. reflexivity.
  - cbn [B.little_endian]. cbn [C.store_bytes]. rewrite frame by lia.
    cbn [B.last_write]. rewrite N.eqb_refl, ih.
    + rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt bits 256 ltac:(discriminate))).
      f_equal. pose proof (N.div_mod bits 256 ltac:(discriminate)). lia.
    + rewrite Nat2N.inj_succ, N.pow_succ_r' in bound.
      apply N.Div0.div_lt_upper_bound. exact bound.
Qed.

Lemma read_frame n q m m' :
  (forall addr, q <= addr < q + N.of_nat n -> B.last_write m addr = B.last_write m' addr) ->
  B.little_endian m q n = B.little_endian m' q n.
Proof.
  revert q. induction n as [|n ih]; intros q same; [reflexivity|].
  cbn [B.little_endian]. rewrite same by lia. rewrite ih by (intros; apply same; lia). reflexivity.
Qed.

Inductive Block : list N -> Machine -> Machine -> Prop :=
| Empty s : Block [] s s
| Next s w es t code u :
    stopped s = false -> execute s w = Some (es, t) -> pc t = pc s + 4 ->
    Block code t u -> Block (w :: code) s u.

Lemma consecutive first s t second u :
  Block first s t -> Block second t u -> Block (first ++ second) s u.
Proof. intros a b. induction a; [exact b|cbn [app]; econstructor; eauto]. Qed.

Lemma fetch_next prefix w rest :
  fetch (prefix ++ w :: rest) (F.base + F.extent prefix) = Some w.
Proof.
  unfold fetch, F.aligned, F.extent.
  rewrite (proj2 (N.leb_le F.base (F.base + 4 * N.of_nat (length prefix))) ltac:(lia)).
  replace (F.base + 4 * N.of_nat (length prefix) - F.base) with
    (N.of_nat (length prefix) * 4) by lia.
  rewrite N.div_mul by discriminate. rewrite Nat2N.id.
  rewrite N.mul_comm, N.Div0.mod_add.
  change (nth_error (prefix ++ w :: rest) (length prefix) = Some w).
  now rewrite nth_error_app2, Nat.sub_diag by lia.
Qed.

Lemma from_words code s t :
  Block code s t -> forall prefix, pc s = F.base + F.extent prefix ->
    exists log, Steps (prefix ++ code) s log t /\ map word log = code /\ pc t = pc s + F.extent code.
Proof.
  induction 1 as [s|s w es u code t active step advanced rest ih]; intros prefix here.
  - exists []. split; [constructor|]. split; [reflexivity|change (pc s = pc s + 0); now rewrite N.add_0_r].
  - destruct (ih (prefix ++ [w])) as [log [path [words last]]].
    { rewrite advanced, here. unfold F.extent. rewrite length_app. cbn [length]. lia. }
    rewrite <- app_assoc in path. exists (retired (pc s) w es :: log).
    split; [econstructor; [assumption|rewrite here; apply fetch_next|exact step|exact path]|].
    split; [cbn [map word]; now rewrite words|].
    rewrite last, advanced. unfold F.extent. cbn [length]. lia.
Qed.

Definition ran code s t := exists log,
  Steps code s log t /\ map word log = code /\ pc t = pc s + F.extent code.

Definition saved v := if tagged v then v else C.Unknown.
Definition stored s r v :=
  B.little_endian (memory s) (S.slot r) 8 = Some (packed v) /\
  tags s (S.slot r / 8) = saved v.

Definition slot_index r := S.slot r / 8.
Lemma slot_number r : slot_index r = C.stack / 8 + r.
Proof. unfold slot_index, S.slot. rewrite N.mul_comm. apply N.div_add. discriminate. Qed.

Definition preserves start finish :=
  forall q, q < C.stack \/ C.stack + 256 <= q ->
    B.last_write (memory finish) q = B.last_write (memory start) q /\
    tags finish (q / 8) = tags start (q / 8).

Lemma one_spill s r v :
  stopped s = false -> bank s 31 = window -> In r indices ->
  bank s r = v -> valid v = true ->
  exists t, Block [spill r (tagged v)] s t /\ stopped t = false /\ bank t = bank s /\
    preserves s t /\ stored t r v /\
    (forall k x, k <> r -> stored s k x -> stored t k x).
Proof.
  intros active base member value legal.
  pose proof (packed_fits _ legal) as bound.
  pose (t := machine (pc s + 4) (bank s) (C.store_bytes 8 (S.slot r) (packed v) (memory s))
                       (replace (tags s) (slot_index r) (saved v)) (returns s) false).
  exists t. split.
  - apply (Next s _ [Store (S.slot r) 8 (tag v) (packed v)] t); [exact active | | |constructor].
    + rewrite decode_store, value by assumption. unfold storing.
      rewrite legal. assert (tag v = (if tagged v then 1 else 0)) by (destruct v; reflexivity).
      rewrite H, N.eqb_refl. unfold store_value. rewrite N.mod_small by exact bound.
      assert (away : (S.slot r =? host) = false) by (apply N.eqb_neq; unfold S.slot, C.stack, host; lia).
      rewrite away. unfold t, saved, slot_index. destruct v; reflexivity.
    + reflexivity.
  - split; [reflexivity|]. split; [reflexivity|].
    apply fits in member. unfold stored, preserves, t. cbn [tags memory].
    split.
    + intros q away. split.
      * apply frame. unfold S.slot. lia.
      * unfold replace. rewrite slot_number.
        destruct (N.eqb_spec (q / 8) (C.stack / 8 + r)) as [collision|]; [|reflexivity].
        change (q / 8 = 0x10001020 + r) in collision.
        destruct away as [low|high].
        -- assert (q / 8 < 0x10001020) by (apply N.Div0.div_lt_upper_bound; exact low). lia.
        -- assert (q / 8 >= 0x10001040) by
             (apply N.ge_le_iff, N.div_le_lower_bound; [discriminate|exact high]). lia.
    + split.
      * split; [now apply round_bytes|unfold replace, slot_index; now rewrite N.eqb_refl].
      * intros k x ne [bytes sentinel]. split.
        -- rewrite <- bytes. apply read_frame. intros q position.
           apply frame. unfold S.slot in *. lia.
        -- unfold replace. fold (slot_index k). rewrite !slot_number.
           destruct (N.eqb_spec (C.stack / 8 + k) (C.stack / 8 + r)); [lia|].
           now rewrite <- slot_number.
Qed.

Definition spilling mask rs := map (fun r => spill r (mask r)) rs.
Definition filling mask rs := map (fun r => fill r (mask r)) rs.
Definition modes (regs : N -> C.Value) r := tagged (regs r).

Lemma spill_all rs s :
  incl rs indices -> stopped s = false -> bank s 31 = window ->
  (forall r, In r rs -> valid (bank s r) = true) ->
  exists t, Block (spilling (modes (bank s)) rs) s t /\ stopped t = false /\
    bank t = bank s /\ preserves s t /\ (forall r, In r rs -> stored t r (bank s r)) /\
    (forall k x, ~ In k rs -> stored s k x -> stored t k x).
Proof.
  revert s. induction rs as [|r rs ih]; intros s inc active base ok.
  - exists s. split; [constructor|]. split; [assumption|]. split; [reflexivity|].
    split; [intros q _; now split|]. split; [contradiction|auto].
  - destruct (one_spill s r (bank s r) active base (inc _ (or_introl eq_refl))
      eq_refl (ok _ (or_introl eq_refl))) as [t [first [live [regs [framed [here other]]]]]].
    destruct (ih t (fun k h => inc k (or_intror h)) live)
      as [u [last [running [same [outside [recorded earlier]]]]]].
    + now rewrite regs.
    + rewrite regs. intros k h. apply ok. now right.
    + rewrite regs in last, same, recorded. exists u. split.
      * change (Block ([spill r (tagged (bank s r))] ++ spilling (modes (bank s)) rs) s u).
        eapply consecutive; eauto.
      * split; [assumption|]. split; [assumption|]. split.
        -- intros q far. destruct (outside q far) as [a b]. rewrite a, b. now apply framed.
        -- split.
           ++ intros k [<-|member]; [|now apply recorded].
              destruct (in_dec N.eq_dec r rs); [now apply recorded|now apply earlier].
           ++ intros k x absent old. apply earlier; [intro hit; apply absent; now right|].
              apply other; [intros ->; apply absent; now left|assumption].
Qed.

Definition assign s r v :=
  machine (pc s + 4) (replace (bank s) r v) (memory s) (tags s) (returns s) false.

Lemma one_fill r s v : bank s 31 = window -> In r indices -> valid v = true ->
  stored s r v ->
  execute s (fill r (tagged v)) =
    Some ([Load (S.slot r) 8 (tag v) (packed v); Register r (tag v) (packed v)], assign s r v).
Proof.
  intros base member legal [bytes sentinel].
  rewrite decode_load by assumption. unfold read.
  change (N.to_nat 8) with 8%nat. rewrite bytes, sentinel.
  assert (target : (r =? 0) = false) by (apply fits in member; apply N.eqb_neq; lia).
  transitivity (loaded s r (S.slot r) 8 (packed v) v).
  - destruct v; [discriminate|reflexivity| | | |]; unfold saved, tagged;
      cbn [tag]; repeat rewrite N.eqb_refl; reflexivity.
  - unfold loaded, write. rewrite legal, target. reflexivity.
Qed.

(* Both register sweeps leave memory and its tags unchanged. The sweep
   for erasure writes zero into c31 as well as every saved register. *)
Definition sets rs source s t :=
  stopped t = false /\ memory t = memory s /\ tags t = tags s /\
  (forall r, In r rs -> bank t r = source r) /\
  (forall r, ~ In r rs -> bank t r = bank s r).

Lemma sweep (code : N -> N) values (inv : Machine -> Prop) rs s :
  stopped s = false -> inv s ->
  (forall t r, inv t -> In r rs -> exists changes,
    execute t (code r) = Some (changes, assign t r (values r))) ->
  (forall t r, inv t -> In r rs -> inv (assign t r (values r))) ->
  exists t, Block (map code rs) s t /\ sets rs values s t.
Proof.
  revert s. induction rs as [|r rs ih]; intros s active state step stable.
  - exists s. split; [constructor|]. split; [exact active|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros k hit; inversion hit|auto].
  - destruct (step s r state (or_introl eq_refl)) as [changes executed].
    destruct (ih (assign s r (values r)) eq_refl (stable s r state (or_introl eq_refl))
      (fun t k ok member => step t k ok (or_intror member))
      (fun t k ok member => stable t k ok (or_intror member)))
      as [u [tail [live [mem [saved [done other]]]]]].
    exists u. split.
    + cbn [map]. econstructor; [exact active|exact executed|reflexivity|exact tail].
    + split; [exact live|]. split; [exact mem|]. split; [exact saved|]. split.
      * intros k [<-|hit]; [|now apply done].
        destruct (in_dec N.eq_dec r rs); [now apply done|].
        rewrite other by assumption. cbn [assign bank]. unfold replace. now rewrite N.eqb_refl.
      * intros k absent. rewrite other by (intros hit; apply absent; now right).
        cbn [assign bank]. unfold replace.
        destruct (N.eqb_spec k r); [subst; exfalso; now apply absent, in_eq|reflexivity].
Qed.

Definition armed s := machine F.base (replace (bank s) 31 window) (memory s) (tags s) [] false.
Definition save_code mask := spilling mask indices ++ map clear (31 :: indices).
Definition load_code mask := filling mask indices.
Definition legal s := bank s 0 = C.Scalar 0 /\ forall r, In r indices -> valid (bank s r) = true.
Definition record s t := forall r, In r indices -> stored t r (bank s r).

Lemma armed_bank s r : In r indices -> bank (armed s) r = bank s r.
Proof.
  intros member. apply fits in member. unfold armed. cbn [bank]. unfold replace.
  destruct (N.eqb_spec r 31); [lia|reflexivity].
Qed.

Lemma save_bank s :
  legal s -> exists t, ran (save_code (modes (bank s))) (armed s) t /\
    (forall r, r < 32 -> bank t r = C.Scalar 0) /\ preserves s t /\ record s t.
Proof.
  intros [zero valid_regs].
  destruct (spill_all indices (armed s) (incl_refl _) eq_refl eq_refl)
    as [u [save [live [regs [outside [placed _]]]]]].
  { intros r member. now rewrite armed_bank by assumption; apply valid_regs. }
  destruct (sweep clear (fun _ => C.Scalar 0) (fun _ => True) (31 :: indices) u live I)
    as [t [cleared [active [mem [caps [blank untouched]]]]]].
  - intros m r _ member. eexists. apply decode_clear. assumption.
  - auto.
  - exists t. split.
    + assert (same : spilling (modes (bank s)) indices = spilling (modes (bank (armed s))) indices).
      { unfold spilling, modes. apply map_ext_in. intros r member. now rewrite armed_bank by assumption. }
      unfold save_code. rewrite same.
      exact (from_words _ _ _ (consecutive _ _ _ _ _ save cleared) [] eq_refl).
    + split.
      * intros r bound. destruct (N.eq_dec r 0) as [->|nz].
        -- rewrite untouched, regs; [exact zero|]. intros [eq|bad]; [discriminate|apply fits in bad; lia].
        -- apply blank. destruct (N.eq_dec r 31) as [->|]; [now left|right; apply fits; lia].
      * split.
        -- intros q far. rewrite mem, caps. exact (outside q far).
        -- intros r member. specialize (placed r member).
           rewrite armed_bank in placed by assumption. unfold stored. now rewrite mem, caps.
Qed.

Definition intact t u :=
  forall q, C.stack <= q < C.stack + 256 ->
    B.last_write (memory u) q = B.last_write (memory t) q /\ tags u (q / 8) = tags t (q / 8).

Lemma keep s t u : record s t -> intact t u -> record s u.
Proof.
  intros disk same r member. destruct (disk r member) as [bytes cap]. apply fits in member.
  split.
  - rewrite <- bytes. apply read_frame. intros q bounds. apply same.
    unfold S.slot in *. lia.
  - rewrite <- cap. apply same. unfold S.slot. lia.
Qed.

Definition resume s v :=
  machine (pc s) (replace (bank v) 31 (bank s 31)) (memory v) (tags v) (returns s) (stopped s).

Lemma load_bank s u :
  legal s -> bank u 0 = C.Scalar 0 -> record s u ->
  exists v, ran (load_code (modes (bank s))) (armed u) v /\
    (forall r, r < 32 -> bank (resume s v) r = bank s r) /\
    memory v = memory u /\ tags v = tags u.
Proof.
  intros [zero legal_regs] fixed slots.
  destruct (sweep (fun r => fill r (modes (bank s) r)) (bank s)
    (fun t => bank t 31 = window /\ record s t) indices (armed u)
    eq_refl (conj eq_refl slots)) as [v [block [active [mem [caps [all other]]]]]].
  - intros t r [base kept] member. eexists.
    exact (one_fill r t _ base member (legal_regs r member) (kept r member)).
  - intros t r [base kept] member. split; [|exact kept].
    cbn [assign bank]. unfold replace. apply fits in member. destruct (N.eqb_spec 31 r); [lia|assumption].
  - exists v. split; [exact (from_words _ _ _ block [] eq_refl)|].
    split; [|now split]. intros r bound. cbn [resume bank]. unfold replace.
    destruct (N.eqb_spec r 31) as [->|]; [reflexivity|].
    destruct (N.eq_dec r 0) as [->|nz].
    + rewrite other, zero; [exact fixed|]. intros bad. apply fits in bad. lia.
    + apply all, fits. lia.
Qed.

Definition safe_switch s :=
  exists t, ran (save_code (modes (bank s))) (armed s) t /\
    (forall r, r < 32 -> bank t r = C.Scalar 0) /\ preserves s t /\ record s t /\
    forall u, bank u 0 = C.Scalar 0 -> intact t u ->
    exists v, ran (load_code (modes (bank s))) (armed u) v /\
      (forall r, r < 32 -> bank (resume s v) r = bank s r) /\
      memory v = memory u /\ tags v = tags u.

Theorem round_trip s : legal s -> safe_switch s.
Proof.
  intros ok. destruct (save_bank _ ok) as [t [execution [cleared [framed kept]]]].
  exists t. split; [exact execution|]. split; [exact cleared|]. split; [exact framed|].
  split; [exact kept|]. intros u fixed same.
  exact (load_bank s u ok fixed (keep _ _ _ kept same)).
Qed.

Section Registers.
Context (s : Machine) (ok : legal s).
Definition safe (result : Result) :=
  forall es t, result = Some (es, t) -> legal t.

Lemma none : safe None.
Proof. intros es t. discriminate. Qed.

Lemma untouched changes t : bank t = bank s -> safe (Some (changes, t)).
Proof. intros same es u eq. injection eq as <- <-. unfold legal. now rewrite same. Qed.

Lemma write_safe next stack rd v : safe (write s next stack rd v).
Proof.
  unfold write. destruct (valid v) eqn:correct; [|apply none].
  destruct (N.eqb_spec rd 0) as [->|ne]; [apply untouched; reflexivity|].
  intros es t eq. injection eq as <- <-. unfold legal. cbn [bank]. unfold replace.
  split.
  - destruct (N.eqb_spec 0 rd); [congruence|exact (proj1 ok)].
  - intros r member. destruct (r =? rd); [assumption|exact (proj2 ok _ member)].
Qed.

Lemma load_safe rd addr width bits v : safe (loaded s rd addr width bits v).
Proof.
  unfold loaded. pose proof (write_safe (pc s + 4) (returns s) rd v) as safe_write.
  destruct (write s _ _ _ _) as [[changes t]|]; [|apply none].
  intros es u eq. injection eq as <- <-. exact (safe_write changes t eq_refl).
Qed.

Lemma transfer_safe w rd src base : safe (transfer s w rd src base).
Proof.
  unfold transfer. destruct base; try apply none.
  cbv zeta. destruct (_ && _); [|apply none].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [apply untouched; reflexivity|apply none].
  - destruct (_ && _); [|apply none]. unfold read.
    destruct (B.little_endian _ _ _); [|apply none].
    destruct (F.bits w 0 7 =? 0x0f); [destruct (_ && _)|]; first [apply none|apply load_safe].
Qed.

Lemma branch_safe w x y : safe (branch s w x y).
Proof.
  unfold branch. destruct x, y; try apply none.
  match goal with |- safe (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [apply untouched; reflexivity |apply none].
Qed.

Lemma instruction w : safe (execute s w).
Proof.
  unfold execute. cbv zeta.
  destruct (existsb _ _); [apply transfer_safe|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_safe|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply write_safe|].
    destruct (F.bits w 7 5 =? 0); [apply untouched; reflexivity|apply none].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [apply none|apply write_safe].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply none. destruct (returns s); [apply none|].
        destruct (_ =? _); [apply untouched; reflexivity|apply none].
      * destruct (F.bits w 0 7 =? 0x37); [apply write_safe|].
        destruct (F.bits w 0 7 =? 0x17); [apply write_safe|].
        destruct (w =? 0x03c4805b); [|apply write_safe].
        destruct (bank s _); try apply none. destruct (_ =? _); [apply untouched; reflexivity|apply none].
Qed.
End Registers.

Lemma prefix_legal text s log t : Steps text s log t -> legal s -> legal t.
Proof.
  induction 1 as [s|s w es t tail u active fetched step rest ih]; intros good; [exact good|].
  exact (ih (instruction s good w es t step)).
Qed.

Lemma init prior old saved :
  (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
  legal (PacketResidue.previous prior old saved).
Proof.
  intro valid_regs. split; [reflexivity|]. intros r member.
  cbn [PacketResidue.previous bank]. unfold replace. destruct (N.eqb_spec r 1); [reflexivity|].
  destruct (r =? 0); [reflexivity|]. apply valid_regs. apply fits in member. lia.
Qed.

(* Store a tagged link and restore it through c31. Even writing the
   same low byte clears the granule tag, so an unchanged byte history
   alone cannot justify restoration. *)
Definition probe :=
  machine F.base
    (fun r => if r =? 1 then C.Link F.base else if r =? 31 then window else C.Scalar 0)
    [] (fun _ => C.Unknown) [] false.

Definition reload words :=
  match run words (F.base + F.extent words) 8 probe with
  | Some (_, t) => Some (bank t 1)
  | None => None
  end.

Theorem controls :
  reload [spill 1 true; clear 1; fill 1 true] = Some (C.Link F.base) /\
  reload [spill 1 false; clear 1; fill 1 true] = None /\
  reload [spill 1 true; clear 1; 0x000f8423; fill 1 true] = None /\
  reload [spill 1 true; clear 1; spill 2 false; fill 1 true] = Some (C.Link F.base) /\
  reload [spill 1 true; clear 1; fill 1 false] = Some (C.Scalar (packed (C.Link F.base))) /\
  reload [spill 1 true; clear 1; clear 31; fill 1 true] = None.
Proof. vm_compute. repeat split. Qed.

End PacketRegisters.
