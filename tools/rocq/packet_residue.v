(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_caller_words.
Import ListNotations.

(* The [word evaluator](packet_steps.v#start) refuses reads of unknown
   state. Show that every successful execution has the same observable
   steps with any previous contents of the unused registers and stack. *)
Module PacketResidue.
Import PacketSteps PacketExecution.
Local Open Scope N_scope.

Definition supplies (x y : C.Value) := x = C.Unknown \/ y = x.
Definition extends (x y : N -> C.Value) := forall i, supplies (x i) (y i).

Record MoreState old s t : Prop := {
  at_pc : pc t = pc s;
  registers : extends (bank s) (bank t);
  bytes : memory t = memory s ++ old;
  capabilities : extends (tags s) (tags t);
  links : returns t = returns s;
  status : stopped t = stopped s
}.

Definition sim old (x y : Result) :=
  forall changes s, x = Some (changes, s) ->
    exists t, y = Some (changes, t) /\ MoreState old s t.

Lemma stuck old r : sim old None r.
Proof. intros changes s. discriminate. Qed.

Lemma move old changes s t :
  MoreState old s t -> sim old (Some (changes, s)) (Some (changes, t)).
Proof. intros h es u eq. injection eq as <- <-. now exists t. Qed.

Lemma put x y k v :
  extends x y -> extends (replace x k v) (replace y k v).
Proof. intros relation r. unfold replace. destruct (r =? k); [now right |apply relation]. Qed.

Lemma save n q v m old :
  C.store_bytes n q v (m ++ old) = C.store_bytes n q v m ++ old.
Proof.
  revert q v m. induction n as [|k ih]; intros q v m; [reflexivity|].
  cbn [C.store_bytes]. exact (ih _ _ ((q, Some (v mod 256)) :: m)).
Qed.

Lemma byte m old q value :
  B.last_write m q = Some value -> B.last_write (m ++ old) q = Some value.
Proof.
  induction m as [|[addr stored] rest ih]; [discriminate|].
  cbn [app B.last_write]. destruct (addr =? q); auto.
Qed.

Lemma initialized n q m old bits :
  B.little_endian m q n = Some bits -> B.little_endian (m ++ old) q n = Some bits.
Proof.
  revert q bits. induction n as [|k ih]; intros q bits; [auto|].
  cbn [B.little_endian].
  destruct (B.last_write m q) as [v|] eqn:lo; [|discriminate].
  destruct (B.little_endian m (q+1) k) as [high|] eqn:hi; [|discriminate].
  now rewrite (byte _ old _ _ lo), (ih _ _ hi).
Qed.

Lemma operation w x y x' y' :
  supplies x x' -> supplies y y' -> supplies (compute w x y) (compute w x' y').
Proof.
  intros [->| ->] [->| ->]; [now left |now left | |now right].
  destruct x; cbn [compute]; try solve [left; reflexivity |right; reflexivity].
  - unfold arithmetic. repeat match goal with
    | |- supplies (if ?b then _ else _) _ => destruct b; [now right |]
    end. now left.
  - repeat match goal with
    | |- supplies (if ?b then _ else _) _ => destruct b; [now right |]
    end. now left.
Qed.

Section Preservation.
Context (old : B.Stores) (s t : Machine) (extension : MoreState old s t).

Ltac related :=
  destruct extension as [loc regs mem caps ret done];
  constructor; cbn; auto using put.

Lemma goto changes next :
  sim old (Some (changes, jump s next)) (Some (changes, jump t next)).
Proof. apply move. related. Qed.

Lemma assign next stack rd v v' :
  supplies v v' -> sim old (write s next stack rd v) (write t next stack rd v').
Proof.
  intros [->| ->]; [apply stuck |].
  unfold write. destruct (valid v); [|apply stuck].
  destruct (rd =? 0); [apply goto |apply move; related].
Qed.

Lemma store addr width v :
  sim old (store_value s addr width v) (store_value t addr width v).
Proof.
  unfold store_value. rewrite (at_pc _ _ _ extension).
  apply move. related. now rewrite mem, save.
Qed.

Lemma load rd addr width bits v v' :
  supplies v v' -> sim old (loaded s rd addr width bits v) (loaded t rd addr width bits v').
Proof.
  intros [->| ->]; [apply stuck |].
  unfold loaded. rewrite (at_pc _ _ _ extension), (links _ _ _ extension).
  pose proof (assign (pc s + 4) (returns s) rd v v (or_intror eq_refl)) as h.
  destruct (write s _ _ _ _) as [[es u]|] eqn:w; [|apply stuck].
  destruct (h es u eq_refl) as [u' [same next]]. rewrite same. now apply move.
Qed.

Lemma memory_read rd addr width tagged :
  sim old (read s rd addr width tagged) (read t rd addr width tagged).
Proof.
  unfold read. rewrite (bytes _ _ _ extension).
  destruct (B.little_endian (memory s) addr (N.to_nat width)) as [bits|] eqn:ok; [|apply stuck].
  rewrite (initialized _ _ _ old _ ok). destruct tagged; [|apply load; now right].
  destruct (capabilities _ _ _ extension (addr / 8)) as [absent|same].
  - rewrite absent. destruct (_ && _); apply stuck.
  - rewrite same. destruct (_ && _); [apply load; now right |apply stuck].
Qed.

Lemma memory_op w rd x y x' y' :
  supplies x x' -> supplies y y' ->
  sim old (transfer s w rd y x) (transfer t w rd y' x').
Proof.
  intros [->| ->] source; [apply stuck |].
  unfold transfer. destruct x; try apply stuck.
  cbv zeta. destruct (_ && _); [|apply stuck].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct source as [->| ->]; [apply stuck |].
    destruct (_ && _); [apply store |apply stuck].
  - destruct (_ && _); [apply memory_read |apply stuck].
Qed.

Lemma control w x y x' y' :
  supplies x x' -> supplies y y' -> sim old (branch s w x y) (branch t w x' y').
Proof.
  intros [->| ->] [->| ->]; try apply stuck.
  all: destruct x; try apply stuck.
  destruct y; try apply stuck. unfold branch. rewrite (at_pc _ _ _ extension).
  destruct (F.bits w 12 3) as [|[p|p|]]; try apply goto;
    destruct p as [p|p|]; try apply goto; try apply stuck;
    destruct p; first [apply goto |apply stuck].
Qed.

Theorem instruction w : sim old (execute s w) (execute t w).
Proof.
  pose proof (registers _ _ _ extension (F.bits w 15 5)) as left.
  pose proof (registers _ _ _ extension (F.bits w 20 5)) as right_value.
  unfold execute. cbv zeta. rewrite (at_pc _ _ _ extension), (links _ _ _ extension).
  destruct (existsb _ _); [now apply memory_op |].
  destruct (F.bits w 0 7 =? 0x63); [now apply control |].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply assign; now right |].
    destruct (F.bits w 7 5 =? 0); [apply goto |apply stuck].
  - destruct (w =? 0x700e7).
    + destruct left as [absent|same]; [rewrite absent; apply stuck |rewrite same].
      destruct (bank s _); try apply stuck. apply assign. now right.
    + destruct (w =? 0x8067).
      * destruct left as [absent|same]; [rewrite absent; apply stuck |rewrite same].
        destruct (bank s _); try apply stuck. destruct (returns s); [apply stuck |].
        destruct (_ =? _); [apply move; related |apply stuck].
      * destruct (F.bits w 0 7 =? 0x37); [apply assign; now right |].
        destruct (F.bits w 0 7 =? 0x17); [apply assign; now right |].
        destruct (w =? 0x03c4805b); [|apply assign; now apply operation].
        destruct left as [absent|same]; [rewrite absent; apply stuck |rewrite same].
        destruct (bank s _); try apply stuck. destruct (_ =? _); [apply goto |apply stuck].
Qed.
End Preservation.

Theorem replay text s log final old :
  Steps text s log final ->
  forall t, MoreState old s t -> exists last, Steps text t log last /\ MoreState old final last.
Proof.
  intros path. induction path as [s|s w changes t tail v active word step rest ih];
    intros u h.
  - exists u. split; [constructor|exact h].
  - destruct (instruction old s u h w changes t step) as [next [advanced simulation]].
    destruct (ih next simulation) as [last [executed end_state]].
    exists last. split; [|exact end_state].
    rewrite <- (at_pc _ _ _ h). econstructor; [now rewrite (status _ _ _ h) | |exact advanced |exact executed].
    now rewrite (at_pc _ _ _ h).
Qed.

(* A completed derivation fixes every possible prefix, including the full
   memory and register observations. Each shorter run can make progress.
   A divergent run would have arbitrarily long prefixes. *)
Theorem continuation text s log last :
  Steps text s log last -> stopped last = true ->
  forall seen u, Steps text s seen u ->
    exists rest, log = seen ++ rest /\ Steps text u rest last.
Proof.
  intros path. induction path as [s|s w changes t tail v active fetched step rest ih];
    intros done seen u prefix_steps.
  - inversion prefix_steps; subst; [exists []; split; [reflexivity|constructor] |congruence].
  - inversion prefix_steps as [|s' w' effects' t' tail' u' ok fetched' step' suffix']; subst.
    + eexists. split; [reflexivity |econstructor; eauto].
    + rewrite fetched in fetched'. injection fetched' as <-.
      rewrite step in step'. injection step' as <- <-.
      destruct (ih done _ _ suffix') as [remaining [eq steps]].
      exists remaining. now rewrite eq.
Qed.

(* None denotes an abrupt exit without a resumable machine. It must be
   visible to the prefix quantifier even if no instruction retired. *)
Definition observations text s seen (outcome : option Machine) :=
  match outcome with Some u => Steps text s seen u | None => False end.

Definition total_for text (runs : list Sample -> option Machine -> Prop) log last :=
  runs log (Some last) /\ stopped last = true /\
  (forall seen outcome, runs seen outcome ->
    (seen = log /\ outcome = Some last) \/
    exists u next rest v, outcome = Some u /\ log = seen ++ next :: rest /\
      Steps text u [next] v /\ Steps text v rest last) /\
  ~ (forall n : nat, exists seen outcome, runs seen outcome /\ (n <= length seen)%nat).

Definition total text s := total_for text (observations text s).

Theorem progress text s log last :
  Steps text s log last -> stopped last = true -> total text s log last.
Proof.
  intros path done. split; [exact path |]. split; [exact done |]. split.
  - intros seen [u|] trace; [|contradiction].
    destruct (continuation _ _ _ _ path done _ _ trace) as [[|next rest] [eq steps]].
    + rewrite app_nil_r in eq. inversion steps; subst. auto.
    + right. inversion steps; subst. do 4 eexists. split; [reflexivity |]. split; [reflexivity |].
      split; [econstructor; [eassumption |eassumption |eassumption |constructor] |assumption].
  - intro infinite. destruct (infinite (S (length log))) as [seen [[u|] [trace longer]]]; [|contradiction].
    destruct (continuation _ _ _ _ path done _ _ trace) as [rest [eq _]].
    rewrite eq, length_app in longer. lia.
Qed.

(* Change only the execution relation. Every ordinary observation, hence
   every property of returns, survives this extra choice at entry. *)
Definition may_abort text s seen (outcome : option Machine) :=
  match outcome with Some u => Steps text s seen u | None => seen = [] end.

Theorem abort_control text s log last :
  total text s log last ->
  (forall seen u, may_abort text s seen (Some u) <-> observations text s seen (Some u)) /\
  (may_abort text s log (Some last) /\ stopped last = true) /\
  ~ total_for text (may_abort text s) log last.
Proof.
  intros [ran [done _]]. split; [intros; reflexivity|]. split; [now split|].
  intros [_ [_ [all_runs _]]].
  destruct (all_runs [] None eq_refl) as [[_ impossible]|[u [next [rest [v [impossible _]]]]]];
    discriminate.
Qed.

Definition previous (scratch : N -> C.Value) old saved :=
  machine F.base (replace (replace scratch 0 (C.Scalar 0)) 1 (C.Data 0 0 (2^36) 255))
    old saved [] false.

Lemma starting scratch old saved : MoreState old start (previous scratch old saved).
Proof.
  constructor; try reflexivity.
  - intro r. cbn [previous start C.initial C.regs bank]. unfold replace.
    destruct (N.eqb_spec r 0); [subst; now right|].
    destruct (r =? 1); [now right|now left].
  - intro r. now left.
Qed.

(* Even dormant capabilities and stale stack data are arbitrary. This
   does not grant a context the right to inspect that data. Only the two
   reset registers and the linked text are fixed. *)
Definition independent i entered log a m es :=
  forall scratch old saved,
    exists p t u v last,
    agrees i entered log a m es p /\
    total (F.linked i) (previous scratch old saved) log last /\
    Steps (F.linked i) (previous scratch old saved) (prefix p) t /\
    Steps (F.linked i) t (checks p) u /\
    Steps (F.linked i) u (body p) v /\
    Steps (F.linked i) v (suffix p) last /\
    MoreState old (entry p) t /\ MoreState old (checked p) u /\
    MoreState old (returned p) v /\ MoreState old (final p) last /\
    forall q value, A.private a q = true ->
      B.last_write (H.effects m es) q = Some value -> B.last_write (memory v) q = Some value.

Theorem arbitrary_state i entered log a m es :
  (exists p, agrees i entered log a m es p) -> independent i entered log a m es.
Proof.
  intros [p agreement] scratch old saved.
  pose proof agreement as [[init [_ [guard [_ [core [_ [exit_step _]]]]]]]
    [record [_ [_ [_ [_ [_ [values [finished _]]]]]]]]].
  destruct (replay _ _ _ _ _ init _ (starting scratch old saved)) as [t [pre ht]].
  destruct (replay _ _ _ _ _ guard _ ht) as [u [test hu]].
  destruct (replay _ _ _ _ _ core _ hu) as [v [call hv]].
  destruct (replay _ _ _ _ _ exit_step _ hv) as [last [end_steps hl]].
  exists p, t, u, v, last. split; [exact agreement |]. split.
  - apply progress.
    + rewrite <- record.
      exact (compose _ _ _ _ _ _ pre (compose _ _ _ _ _ _ test (compose _ _ _ _ _ _ call end_steps))).
    + rewrite (status _ _ _ hl). unfold completed in finished. now apply andb_true_iff in finished as [finish _].
  - split; [exact pre |]. split; [exact test |]. split; [exact call |]. split; [exact end_steps |].
    split; [exact ht |]. split; [exact hu |]. split; [exact hv |]. split; [exact hl |].
    intros q value inside defined. rewrite (bytes _ _ _ hv).
    apply byte. now rewrite values by assumption.
Qed.

End PacketResidue.
