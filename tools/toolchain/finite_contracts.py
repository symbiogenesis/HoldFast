# SPDX-License-Identifier: Apache-2.0
"""Elaborate finite mathematical contracts from HoldFast surface syntax for kernel replay."""

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from toolchain import parser, solver_ledger
from toolchain.hashing import sha256_bytes

# Keep evidence in Prop. Reduction of an executable decision inspects only
# the tags of its subdecisions, including the finite quantifiers.
_LIBRARY = r"""
Definition every {A} (xs : list A) (p : A -> Prop) := forall x, In x xs -> p x.
Definition some {A} (xs : list A) (p : A -> Prop) := exists x, In x xs /\ p x.
Definition hf_length {A} (xs : list A) := N.of_nat (List.length xs).
Definition hf_upto (n : N) := map N.of_nat (seq 0 (S (N.to_nat n))).
Lemma hf_upto_intro x n : x <= n -> In x (hf_upto n).
Proof.
  intro H. apply in_map_iff. exists (N.to_nat x). split; [apply N2Nat.id|apply in_seq; lia].
Qed.
Definition hf_bit (xs : list bool) (n : N) :=
  nth (Nat.pred (N.to_nat n)) xs false.
Definition hf_max (base : N) (xs : list N) := fold_right N.max base xs.
Definition hf_sum (xs : list N) := fold_right N.add 0 xs.
Definition hf_repeat {A} (xs : list A) (n : N) := List.concat (repeat xs (N.to_nat n)).
Lemma hf_repeat_step {A} (xs : list A) (n : N) :
    hf_repeat xs (n + 1) = xs ++ hf_repeat xs n.
Proof. unfold hf_repeat. rewrite N2Nat.inj_add, Nat.add_1_r. reflexivity. Qed.
Lemma hf_sum_le xs ys : Forall2 N.le xs ys -> hf_sum xs <= hf_sum ys.
Proof. intro bounds. unfold hf_sum. induction bounds; cbn [fold_right]; lia. Qed.
Lemma hf_nat_ind (p : N -> Prop) :
    p 0 -> (forall n, p n -> p (n + 1)) -> forall n, p n.
Proof.
  intros base step n. induction n using N.peano_ind; [assumption|].
  rewrite <- N.add_1_r. auto.
Qed.
Fixpoint hf_ascii (s : string) : list N :=
  match s with EmptyString => [] | String c rest => N_of_ascii c :: hf_ascii rest end.
Definition hf_decimal (n : N) := hf_ascii (NilZero.string_of_uint (N.to_uint n)).
Fixpoint hf_product {A B} (xs : list A) (domain : A -> list B) : list (list B) :=
  match xs with
  | [] => [[]]
  | x :: tail => flat_map (fun y => map (cons y) (hf_product tail domain)) (domain x)
  end.
Lemma hf_product_intro {A B K} (xs : list A) (ys : list B)
    (key : A -> K) (id : B -> K) (domain : A -> list B) :
  map id ys = map key xs ->
  (forall x y, In x xs -> In y ys -> id y = key x -> In y (domain x)) ->
  In ys (hf_product xs domain).
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] eq cover; try discriminate.
  - now left.
  - injection eq as same rest. simpl. apply in_flat_map. exists y. split.
    + apply cover; auto; now left.
    + apply in_map. apply IH; auto. intros. apply cover; auto; now right.
Qed.
Lemma hf_unique_key {A K} (key : A -> K) (xs : list A) (x y : A) :
  NoDup (map key xs) -> In x xs -> In y xs -> key x = key y -> x = y.
Proof.
  revert x y. induction xs as [|a xs IH]; intros x y H Hx Hy E; [contradiction|].
  inversion H as [|? ? notin ok]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; auto.
  - exfalso. apply notin. rewrite E. now apply in_map.
  - exfalso. apply notin. rewrite <- E. now apply in_map.
Qed.
Lemma hf_flat_intro {A B} (f : A -> list B) xs y x :
  In x xs -> In y (f x) -> In y (flat_map f xs).
Proof. intros. apply in_flat_map. now exists x. Qed.
Lemma hf_map_intro {A B} (f : A -> B) xs y x :
  In x xs -> f x = y -> In y (map f xs).
Proof. intros. apply in_map_iff. exists x. auto. Qed.
Fixpoint hf_vectors (n : nat) : list (list bool) :=
  match n with
  | O => [[]]
  | S k => map (cons false) (hf_vectors k) ++ map (cons true) (hf_vectors k)
  end.
Definition hf_bits (n : N) := hf_vectors (N.to_nat n).
Lemma hf_bits_exact n xs : In xs (hf_bits n) <-> hf_length xs = n.
Proof.
  enough (forall k ys, In ys (hf_vectors k) <-> List.length ys = k) as H.
  { unfold hf_bits, hf_length. rewrite H. lia. }
  induction k as [|k IH]; intro ys.
  - destruct ys; simpl; intuition discriminate.
  - cbn [hf_vectors]. rewrite in_app_iff, !in_map_iff. split.
    + intros [[zs [<- H]]|[zs [<- H]]]; simpl; now rewrite (proj1 (IH zs) H).
    + destruct ys as [|[|] zs]; intro H; try discriminate; injection H as H.
      * right. exists zs. split; [reflexivity|now apply IH].
      * left. exists zs. split; [reflexivity|now apply IH].
Qed.
Definition hf_get {A} (x : option A) (d : A) := match x with Some a => a | None => d end.
Lemma hf_find_witness (xs : list N) (p : N -> bool) :
    (exists v, In v xs /\ p v = true) ->
    In (hf_get (find p xs) 0) xs /\ p (hf_get (find p xs) 0) = true.
Proof.
  intros [v [member ok]]. destruct (find p xs) as [y|] eqn:H.
  - exact (find_some _ _ H).
  - rewrite (find_none _ _ H v member) in ok. discriminate.
Qed.
Definition Dec (p : Prop) := {p} + {~p}.
Definition hf_and {p q} (d : Dec p) (e : Dec q) : Dec (p /\ q).
Proof. destruct d, e; [left|right|right|right]; tauto. Defined.
Definition hf_or {p q} (d : Dec p) (e : Dec q) : Dec (p \/ q).
Proof. destruct d, e; [left|left|left|right]; tauto. Defined.
Definition hf_imp {p q : Prop} (d : Dec p) (e : Dec q) : Dec (p -> q).
Proof. destruct d, e; [left|right|left|left]; tauto. Defined.
Definition hf_not {p} (d : Dec p) : Dec (~p).
Proof. destruct d; [right|left]; tauto. Defined.
Definition hf_every {A} (xs : list A) (p : A -> Prop) (d : forall x, Dec (p x)) :
    Dec (every xs p).
Proof.
  destruct (Forall_dec p d xs) as [ok|bad].
  - left. now rewrite Forall_forall in ok.
  - right. intro ok. apply bad. now rewrite Forall_forall.
Defined.
Definition hf_some {A} (xs : list A) (p : A -> Prop) (d : forall x, Dec (p x)) :
    Dec (some xs p).
Proof.
  destruct (Exists_dec p xs d) as [ok|bad].
  - left. now rewrite Exists_exists in ok.
  - right. intro ok. apply bad. now rewrite Exists_exists.
Defined.
Definition hf_optional (x y : option N) : Dec (x = y).
Proof. unfold Dec. decide equality. apply N.eq_dec. Defined.
Definition hf_le (x y : N) : Dec (x <= y).
Proof. destruct (x <=? y) eqn:E; [left; now apply N.leb_le|right; now apply N.leb_nle]. Defined.
Definition hf_unique (xs : list N) : Dec (NoDup xs).
Proof.
  induction xs as [|x xs IH].
  - left. constructor.
  - destruct (in_dec N.eq_dec x xs).
    + right. intro H. inversion H. contradiction.
    + destruct IH; [left; now constructor|right; intro H; inversion H; contradiction].
Defined.
Ltac hf_finite :=
  repeat first [apply hf_and | apply hf_or | apply hf_le | apply hf_not | apply hf_imp
               |apply hf_every; intro | apply hf_some; intro
               |apply hf_optional | apply hf_unique
               |apply (in_dec N.eq_dec) | apply (list_eq_dec N.eq_dec)
               |apply Bool.bool_dec | apply N.eq_dec].
"""

_OPERATORS = {"<": "<", "==": "=", "!=": "<>", "<=": "<=", "+": "+", "*": "*", "%": "mod",
              "&&": "/\\", "||": r"\/", "==>": "->", "<==>": "<->"}
_BUILTINS = {
    "First": "fst", "Second": "snd", "Min": "N.min", "Max": "N.max",
    "Contains": "In", "Unique": "NoDup", "Get": "hf_get", "Some": "Some",
    "Select": "filter", "ConcatMap": "flat_map", "Product": "hf_product",
    "Append": "app", "OneBasedBit": "hf_bit", "BitVectors": "hf_bits",
    "PointwiseLe": "(Forall2 N.le)", "RepeatList": "hf_repeat",
    "Length": "hf_length", "Through": "hf_upto", "MaxFrom": "hf_max", "Sum": "hf_sum",
    "Less": "N.ltb", "AtMost": "N.leb", "Subtract": "N.sub", "Or": "orb", "Find": "find",
    "Tail": "List.tl", "Prepend": "cons", "Fold": "fold_left", "FoldRight": "fold_right", "ExistsIn": "existsb",
    "Decimal": "hf_decimal", "Equal": "N.eqb", "And": "andb", "Not": "negb",
    "Every": "every", "Any": "some", "Map": "map",
}
_FACTS = {
    "SumLe": "hf_sum_le", "RepeatStep": "hf_repeat_step", "Refl": "eq_refl",
    "InHead": "in_eq", "FindWitness": "hf_find_witness", "EqSelf": "N.eqb_refl", "EqTrue": "N.eqb_eq",
    "EqFalse": "N.eqb_neq", "NotLess": "N.nlt_ge", "AndTrue": "Bool.andb_true_iff",
    "AtMostTrue": "N.leb_le", "AtMostFalse": "N.leb_gt",
    "Left": "proj1", "Right": "proj2", "Symmetric": "eq_sym", "Transitive": "eq_trans",
    "UniqueKey": "hf_unique_key", "BitLength": "hf_bits_exact", "ThroughIntro": "hf_upto_intro",
    "MapIntro": "hf_map_intro", "FlatIntro": "hf_flat_intro", "ProductIntro": "hf_product_intro",
}
_TYPES = {"Type": "Type", "Arrow": "Arrow", "Nat": "N", "bool": "bool", "Prop": "Prop", "List": "list", "Option": "option", "Pair": "prod"}
_RESERVED = {
    *_FACTS, *_BUILTINS.values(), *_TYPES.values(), *_FACTS.values(), "Items", "None", "Invoke",
    "Decide", "true", "false", "Dec", "N", "Bool", "List", "and", "or", "not", "eq", "nil",
}
type _Node = dict[str, Any]


def _name(node: _Node) -> str:
    text = str(node["name"]["text"])
    if not re.fullmatch("[A-Za-z][A-Za-z0-9_]*", text) or text.startswith("hf_"):
        raise ValueError("expected a finite contract identifier")
    return text


def _call(node: _Node) -> tuple[str, list[_Node]]:
    if node["kind"] != "call" or node["callee"]["kind"] != "name" or any(
        arg["kind"] != "argument" or arg["label"] is not None for arg in node["arguments"]
    ):
        raise ValueError("expected a direct positional call")
    return _name(node["callee"]), [arg["value"] for arg in node["arguments"]]


@dataclass
class _Context:
    parameters: set[str] = field(default_factory=set)
    types: set[str] = field(default_factory=set)
    functions: dict[str, str] = field(default_factory=dict)
    members: set[str] = field(default_factory=set)
    decisions: dict[str, dict[str, str]] = field(default_factory=dict)
    comparable: list[str] = field(default_factory=list)
    theorems: list[str] = field(default_factory=list)

    def _type(self, node: _Node) -> str:
        name = _name(node)
        if node["kind"] != "type" or (name not in self.types and name not in _TYPES and name not in self.parameters):
            raise ValueError(f"unknown finite type {name}")
        args = [self._type(arg) for arg in node["arguments"]]
        if name == "Arrow" and len(args) == 2:
            return f"({args[0]} -> {args[1]})"
        if name in self.parameters and not args:
            return f"hf_v_{name}"
        if name == "Arrow" or len(args) != {"Pair": 2, "Option": 1, "List": 1}.get(name, 0):
            raise ValueError(f"bad type arity for {name}")
        return f"({_TYPES[name]} {' '.join(args)})" if args else _TYPES.get(name, name)

    def _bind(self, node: _Node) -> dict[str, str]:
        params = node["parameters"]
        result = {_name(p): self._type(p["type"]) for p in params if p.get("type")}
        if len(params) != len(result) or any(
            p["kind"] not in {"parameter", "lambda_parameter"} or p["grade"] is not None for p in params
        ):
            raise ValueError("expected distinct typed parameters without grades")
        return result

    def _expr(self, node: _Node, bound: set[str], *, proof: bool = False) -> str:
        kind = node["kind"]

        def child(key: str) -> str:
            return self._expr(node[key], bound)

        if kind == "group":
            return child("value")
        if kind == "nat" and not node["suffix"] and re.fullmatch("0|[1-9][0-9]*", node["value"]):
            return str(node["value"])
        if kind == "bool":
            return "true" if node["value"] else "false"
        if kind == "name":
            name = _name(node)
            if name in bound:
                return f"hf_v_{name}"
            if name in {"Nat", "bool"}:
                return _TYPES[name]
            if name == "None":
                return "None"
        if kind == "member" and _name(node) in self.members:
            return f"({_name(node)} {child('value')})"
        if kind == "binary" and (op := node["operator"]["text"]) in _OPERATORS:
            return f"({child('left')} {_OPERATORS[op]} {child('right')})"
        if kind == "unary" and node["operator"]["text"] == "!":
            return f"(~ {child('value')})"
        if kind == "tuple" and len(node["values"]) == 2:
            return "(" + ", ".join(self._expr(x, bound) for x in node["values"]) + ")"
        if kind == "if_expression":
            return f"(if {child('condition')} then {child('then')} else {child('else')})"
        if kind == "quantifier" and node["quantifier"] in {"forall", "exists"}:
            params = self._bind(node)
            if not params or bound.intersection(params):
                raise ValueError("expected fresh quantifier parameters")
            body = self._expr(node["value"], bound.union(params))
            return f"({node['quantifier']} {_binders(params)}, {body})"
        if kind == "lambda":
            params = self._bind(node)
            if not params or bound.intersection(params):
                raise ValueError("expected fresh lambda parameters")
            return f"(fun {_binders(params)} => {self._expr(node['body'], bound.union(params))})"
        if kind == "call":
            name, args = _call(node)
            target = self.functions.get(name, _BUILTINS.get(name))
            if name == "Items":
                return "[" + "; ".join(self._expr(a, bound) for a in args) + "]"
            if name == "Invoke" and len(args) >= 2:
                return "(" + " ".join(self._expr(a, bound, proof=proof) for a in args) + ")"
            if name in bound:
                target = f"hf_v_{name}"
            elif proof:
                if name in self.theorems:
                    target = name
                elif name in _FACTS:
                    target = _FACTS[name]
            if target is None or (not args and name not in self.functions and name not in self.theorems):
                raise ValueError(f"unknown or ambiguous finite call {name}")
            return f"({target} {' '.join(self._expr(a, bound, proof=proof) for a in args)})"
        raise ValueError(f"unsupported finite expression {kind}")

    def _proof(self, node: _Node, bound: set[str]) -> str:
        """Elaborate structural proof steps, preserving subgoal order and binder scope."""
        op, args = _call(node)

        def value(arg: _Node) -> str:
            return self._expr(arg, bound, proof=True)

        def introduce(arg: _Node) -> str:
            key = _name(arg)
            if arg["kind"] != "name" or key in bound:
                raise ValueError("expected a fresh proof binder")
            bound.add(key)
            return f"hf_v_{key}"

        if op == "Steps" and args:
            return " ".join(self._proof(a, bound) for a in args)
        if op == "Given" and args:
            return f"intros {' '.join(map(introduce, args))}."
        if op == "Unpack" and len(args) >= 3:
            fact = value(args[0])
            names = list(map(introduce, args[1:]))
            pattern = names.pop()
            for name in reversed(names):
                pattern = f"[{name} {pattern}]"
            return f"destruct {fact} as {pattern}."
        if op == "Keep" and len(args) == 2:
            return f"pose proof {value(args[0])} as {introduce(args[1])}."
        if op == "Both" and len(args) == 2:
            left, right = (self._proof(a, bound.copy()) for a in args)
            return f"split. {{ {left} }} {{ {right} }}"
        if op == "Use" and args:
            goals = " ".join(f"{{ {self._proof(a, bound.copy())} }}" for a in args[1:])
            return f"apply {value(args[0])}. {goals}"
        single = {"By": "exact", "Witness": "exists", "Rewrite": "rewrite", "Reverse": "rewrite <-",
                  "Cases": "destruct"}
        if op in single and len(args) == 1:
            return f"{single[op]} {value(args[0])}."
        if op in {"FlatWitness", "MapWitness"} and len(args) == 2:
            step = "in_flat_map" if op == "FlatWitness" else "in_map_iff"
            proof = self._proof(args[1], bound.copy())
            branch = f"{{ {proof} }}" if op == "FlatWitness" else f"2: {{ {proof} }}"
            return f"apply {step}. exists {value(args[0])}. split. {branch}"
        if op == "Revert" and args and all(a["kind"] == "name" and _name(a) in bound for a in args):
            names = [value(a) for a in args]
            bound.difference_update(map(_name, args))
            return f"revert {' '.join(names)}."
        if op in {"InductList", "InductNat"} and len(args) == (6 if op == "InductList" else 5):
            target = value(args[0])
            base = self._proof(args[1], bound.copy())
            names = " ".join(map(introduce, args[2:-1]))
            step = self._proof(args[-1], bound.copy())
            using = " using hf_nat_ind" if op == "InductNat" else ""
            return f"induction {target} as [|{names}]{using}. {{ {base} }} {{ {step} }}"
        if op in {"Branch", "OptionCases"} and len(args) == (4 if op == "Branch" else 5):
            expr = value(args[0])
            fact = introduce(args[-3])
            negative = self._proof(args[-1], bound.copy())
            pattern = f" as [{introduce(args[1])}|]" if op == "OptionCases" else ""
            positive = self._proof(args[-2], bound.copy())
            return f"destruct {expr}{pattern} eqn:{fact}. {{ {positive} }} {{ {negative} }}"
        if op == "RewriteIn" and len(args) == 2 and args[1]["kind"] == "name":
            return f"rewrite {value(args[0])} in {value(args[1])}."
        if op == "Pointwise" and not args:
            return "repeat (apply Forall2_cons; [lia|]); apply Forall2_nil."
        if op == "Prove" and len(args) == 3:
            claim = value(args[0])
            proof = self._proof(args[2], bound.copy())
            return f"assert ({claim}) as {introduce(args[1])}. {{ {proof} }}"
        if op == "Substitute" and len(args) == 1 and args[0]["kind"] == "name":
            return f"subst {value(args[0])}."
        if op == "Either" and len(args) == 5:
            fact = value(args[0])
            left, right = introduce(args[1]), introduce(args[3])
            one = self._proof(args[2], bound - {_name(args[3])})
            two = self._proof(args[4], bound - {_name(args[1])})
            return f"destruct {fact} as [{left}|{right}]. {{ {one} }} {{ {two} }}"
        if op == "Compare" and len(args) == 5:
            x, y = value(args[0]), value(args[1])
            eq = introduce(args[2])
            yes, no = (self._proof(a, bound.copy()) for a in args[3:])
            return f"destruct (N.eq_dec {x} {y}) as [{eq}|{eq}]. {{ {yes} }} {{ {no} }}"
        if op == "ChooseLeft" and not args:
            return "left."
        if op == "ChooseRight" and not args:
            return "right."
        if op in {"Expand", "Compute"} and args and all(
            a["kind"] == "name" and (_name(a) in self.functions or _name(a) == "Sum") for a in args
        ):
            names = [_BUILTINS.get(_name(a), _name(a)) for a in args]
            if op == "Compute":
                return f"cbn [{' '.join(names)}] in *."
            return f"unfold {', '.join(names)} in *."
        if op == "Reduce" and not args:
            return "cbn in *."
        if op == "Logic" and not args:
            return "intuition (congruence || lia)."
        if op == "Evaluate" and not args:
            return "vm_compute. repeat split; reflexivity."
        if op == "Arithmetic" and not args:
            return "lia."
        if op == "Same" and not args:
            return "reflexivity."
        if op == "Decision" and len(args) == 1 and args[0]["kind"] == "name":
            decision = _name(args[0])
            if decision in self.decisions:
                return (f"unfold {decision}. destruct (hf_dec_{decision} "
                        f"{_args(self.decisions[decision])}); intuition congruence.")
        raise ValueError(f"unsupported finite proof step {op}")

    def declaration(self, node: _Node) -> str:
        name = _name(node)
        kind = node["kind"]
        if (kind not in {"record", "definition", "theorem", "alias"} or node["generics"]
                or node["modifiers"] != ["public"] or name in _BUILTINS or name in _TYPES
                or name in self.types or name in self.functions or name in self.members or name in self.theorems):
            raise ValueError(f"unsupported or repeated declaration {name}")
        self.parameters.clear()
        if name in _RESERVED:
            raise ValueError(f"reserved finite name {name}")
        if kind == "alias" and node["contracts"]:
            raise ValueError("finite aliases cannot carry contracts")
        if kind == "alias":
            ty = self._type(node["type"])
            self.types.add(name)
            return f"Definition {name} := {ty}."
        self.parameters = {_name(p) for p in node["parameters"] if p.get("type", {}).get("name", {}).get("text") == "Type"}
        if self.parameters.intersection(self.types | set(_TYPES)):
            raise ValueError("type parameter shadows a known type")
        params = self._bind(node)
        signature = f"{name} {_binders(params)}"
        contracts = node["contracts"]
        if kind == "theorem":
            if len(contracts) != 1 or contracts[0]["role"] != "ensures" or node["body"]["kind"] != "proof_by":
                raise ValueError("expected one postcondition with a proof")
            goal = self._expr(contracts[0]["value"], set(params))
            proof = self._proof(node["body"]["value"], set(params))
            self.theorems.append(name)
            return f"Theorem {signature} : {goal}.\nProof. {proof} Qed."
        if contracts or (kind == "record" and not params):
            raise ValueError(f"expected a nonempty ungraded declaration {name} without contracts")
        if kind == "record":
            if node["declarations"] or not name[0].isupper() or self.members.intersection(params):
                raise ValueError("expected plain record with distinct field names")
            ctor = name[0].lower() + name[1:]
            if ctor in _RESERVED or _RESERVED.intersection(params):
                raise ValueError("reserved finite record constructor or field")
            self.types.add(name)
            self.members.update(params)
            self.functions[name] = ctor
            fields = "; ".join(f"{key} : {value}" for key, value in params.items())
            decl = f"Record {name} := {ctor} {{ {fields} }}."
            if all(t == "N" for t in params.values()):
                self.comparable.append(name)
                decl += (f"\nDefinition hf_eq_{name} (x y : {name}) : Dec (x = y).\n"
                         "Proof. unfold Dec. decide equality; apply N.eq_dec. Defined.")
            return decl
        result = self._type(node["result"])
        value = node["value"]
        prefix = ""
        if value["kind"] == "call" and _call(value)[0] == "Decide":
            _, args = _call(value)
            if len(args) != 1 or result != "bool":
                raise ValueError("expected a Boolean decision on one proposition")
            prop = self._expr(args[0], set(params))
            equalities = "".join(f" | apply (list_eq_dec hf_eq_{ty})" for ty in self.comparable)
            prefix = (f"Definition hf_dec_{signature} : Dec {prop}.\n"
                      f"Proof. repeat first [ progress hf_finite{equalities} ]. Defined.\n")
            expr = f"if hf_dec_{name} {_args(params)} then true else false"
            self.decisions[name] = params
        else:
            expr = self._expr(value, set(params))
        self.functions[name] = name
        return f"{prefix}Definition {signature} : {result} := {expr}."


def _args(params: dict[str, str]) -> str:
    return " ".join(f"hf_v_{name}" for name in params)


def _binders(params: dict[str, str]) -> str:
    return " ".join(f"(hf_v_{name} : {ty})" for name, ty in params.items())


@dataclass(frozen=True)
class FiniteUnit:
    name: str
    gallina: str
    theorems: tuple[str, ...]


def finite_contracts(source: bytes, *extensions: bytes) -> FiniteUnit:
    """Translate one surface module. Type checking and proof acceptance require kernel replay."""
    with parser.cached_build(Path(__file__).resolve().parents[2]) as compiled:
        trees: list[Any] = [parser.parse_source(compiled, data, surface=True)["ast"]
                            for data in (source, *extensions)]
    context = _Context()
    lines = [
        f"(* HoldFast source SHA-256 {sha256_bytes(source)} *)",
        "From Stdlib Require Import List NArith PeanoNat Lia DecimalString String Ascii.",
        "Import ListNotations.",
        "Local Open Scope N_scope.",
        "Local Open Scope list_scope.",
        _LIBRARY,
    ]
    for index, tree in enumerate(trees):
        if _name(tree) in {_name(t) for t in trees[:index]}:
            raise ValueError("duplicate finite module")
        decls = tree["declarations"]
        if index:
            if (not decls or decls[0]["kind"] != "import" or decls[0]["modifiers"]
                    or _name(decls[0]) != _name(trees[index - 1])):
                raise ValueError("expected a direct import of the previous finite module")
            lines.append(f"(* HoldFast extension SHA-256 {sha256_bytes(extensions[index - 1])} *)")
            decls = decls[1:]
        lines.extend(context.declaration(node) for node in decls)
    if not context.theorems:
        raise ValueError("no finite theorems")
    text = "\n".join(lines) + "\n"
    solver_ledger.check_kernel_profile(text)
    if solver_ledger.ledger(text):
        raise ValueError("unexpected finite contract assumption")
    return FiniteUnit(_name(trees[0]), text, tuple(context.theorems))
