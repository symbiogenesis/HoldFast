(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import source_machine source_machine_progress source_machine_search
  source_machine_fair source_machine_decision.
Import ListNotations SourceMachine MachineProgress MachineSearch MachineFair MachineDecision.

(* [Resolved machine expressions](../../docs/language/reference.md#finite-state-model-checking).
   The frontend checks types and resolves field and transition indices.
   False and true are represented by 0 and 1 respectively. Arithmetic
   outside the byte range is undefined, including in intermediate results. *)
Module MachineModel.

Inductive op := Add | Sub | Mul | Lt | Le | Gt | Ge | Eq | Ne | And | Or | Implies.

Inductive expr :=
| Literal (x : nat)
| Current (i : nat)
| Prior (i : nat)
| Negate (x : expr)
| Binary (operator : op) (x y : expr)
| Choose (test yes no : expr).

Definition bit (b : bool) := if b then 1 else 0.
Definition byte x := if x <? 256 then Some x else None.

Definition apply_op operator x y :=
  match operator with
  | Add => byte (x+y)
  | Sub => if y <=? x then Some (x-y) else None
  | Mul => byte (x*y)
  | Lt => Some (bit (x <? y))
  | Le => Some (bit (x <=? y))
  | Gt => Some (bit (y <? x))
  | Ge => Some (bit (y <=? x))
  | Eq => Some (bit (x =? y))
  | Ne => Some (bit (negb (x =? y)))
  | And | Or | Implies => Some y
  end.

Fixpoint eval (old current : state) e : option nat :=
  match e with
  | Literal x => byte x
  | Current i => nth_error current i
  | Prior i => nth_error old i
  | Negate x => option_map (fun n => bit (n =? 0)) (eval old current x)
  | Binary operator x y =>
      match eval old current x with
      | None => None
      | Some n =>
          match operator, n with
          | And, 0 => Some 0
          | Or, 1 | Implies, 0 => Some 1
          | _, _ =>
              match eval old current y with
              | None => None
              | Some k => apply_op operator n k
              end
          end
      end
  | Choose test yes no =>
      match eval old current test with
      | None => None
      | Some 0 => eval old current no
      | Some _ => eval old current yes
      end
  end.

Record rule := move {
  condition : expr;
  writes : list (option expr)
}.

Record declaration := resolved {
  initial : list expr;
  rules : list rule;
  invariants : list expr;
  always : list expr
}.

Definition holds old current e :=
  match eval old current e with Some 1 => true | _ => false end.

Definition defined {A} (x : option A) := match x with Some _ => true | None => false end.

Definition valid_rule s r :=
  match eval s s (condition r) with
  | Some 0 => true
  | Some 1 => forallb (fun e => match e with None => true | Some x => defined (eval s s x) end) (writes r)
  | _ => false
  end.

(* The defaults totalize the machine outside its specified domain.
   Initializers, guards and every enabled update must separately be
   defined at all the states where they are evaluated. *)
Definition total s e := match eval s s e with Some n => n | None => 0 end.

Definition interpret d := program
  (map (total []) (initial d)) (seq 0 (length (rules d)))
  (fun a s => match nth_error (rules d) a with Some r => holds s s (condition r) | None => false end)
  (fun a i =>
     match nth_error (rules d) a with
     | Some r =>
         match nth_error (writes r) i with
         | Some (Some e) => Some (fun s => total s e)
         | _ => None
         end
     | None => None
     end).

Definition invariant d s :=
  forallb (fun e => defined (eval [] [] e)) (initial d) &&
  forallb (valid_rule s) (rules d) && forallb (holds s s) (invariants d).

Definition preserved d old current := forallb (holds old current) (always d).

Definition test predicate s := holds s s predicate.

Definition audit d graph trigger goal weak strong :=
  decide (interpret d) (length graph) graph (invariant d) (preserved d)
    (test trigger) (test goal) weak strong.

Definition result d graph trigger goal weak strong answer :=
  eligible (interpret d) (length graph) graph (invariant d) (preserved d) (test trigger) /\
  (answer = false <-> failure (interpret d) (test trigger) (test goal) weak strong).

Theorem correspondence d graph trigger goal weak strong answer :
  audit d graph trigger goal weak strong = Some answer <->
  result d graph trigger goal weak strong answer.
Proof. apply decision. Qed.

End MachineModel.
