# SPDX-License-Identifier: Apache-2.0
"""Lift checked pointwise [contracts](../../docs/tooling/hosted-collections.md) over lists."""

from dataclasses import dataclass

from toolchain import CheckedSource, ast, gallina_module_name
from toolchain.hosted import _identifier


@dataclass(frozen=True)
class FilterCoverage:
    """A flag and three counts certify that the two lists have the same members."""

    name: str
    accept: str
    law: str


@dataclass(frozen=True)
class FoldInvariant:
    """Each allowed event preserves a predicate on the accumulator."""

    name: str
    step: str
    allowed: str
    invariant: str
    law: str


@dataclass(frozen=True)
class AnySummary:
    """Observe the result of a Boolean fold through a separate specification."""

    name: str
    step: str
    observe: str
    expected: str


type Contract = FilterCoverage | FoldInvariant | AnySummary


def _shape(checked: CheckedSource, name: str, *, result: str = "bool",
           parameters: tuple[str, ...] | None = None) -> tuple[str, ...]:
    function = next((item for item in checked.module.declarations if item.name.text == _identifier(name)), None)
    if (not isinstance(function, ast.Function) or function.is_const or function.const_parameters
            or function.result != result):
        raise ValueError(f"expected {name} to be a runtime function returning {result}")
    kinds = tuple(kind for _, kind in function.parameters)
    if parameters is not None and kinds != parameters:
        raise ValueError(f"expected {name} to take {parameters}")
    return kinds


def _coverage(checked: CheckedSource, contract: FilterCoverage, module: str, laws: str) -> str:
    fields = ("bool", "Nat", "Nat", "Nat")
    _shape(checked, contract.accept, parameters=fields)
    _shape(checked, contract.law, parameters=fields)
    accepts = f"{module}.f_{contract.accept} flag (length xs) (length ys) (length (filter p xs))"
    return rf"""
Theorem {contract.name} : forall (A : Type) (xs ys : list A) (p : A -> bool) flag,
  NoDup xs ->
  (forall x, p x = true <-> In x ys) ->
  {accepts} = true ->
  flag = true /\ (forall x, In x xs <-> In x ys).
Proof.
  intros A xs ys p flag unique member accept.
  pose proof ({laws}.{contract.law} flag (length xs) (length ys) (length (filter p xs))) as law.
  change (negb ({accepts}) ||
          (flag && (length xs =? length ys) && (length xs =? length (filter p xs))) = true) in law.
  rewrite accept in law. change (flag && (length xs =? length ys) &&
    (length xs =? length (filter p xs)) = true) in law.
  rewrite !andb_true_iff, !Nat.eqb_eq in law.
  destruct law as [[valid size] full]. symmetry in full.
  apply filter_length_forallb in full. rewrite forallb_forall in full.
  assert (incl xs ys) as covered by (intros x hx; apply member; now apply full).
  assert (incl ys xs) as exactKeys.
  {{ apply NoDup_length_incl; [exact unique | rewrite size; apply Nat.le_refl | exact covered]. }}
  split; [exact valid | intro x; split; [apply covered | apply exactKeys]].
Qed.
"""


def _invariant(checked: CheckedSource, contract: FoldInvariant, module: str, laws: str) -> str:
    fields = _shape(checked, contract.allowed)
    if not 1 <= len(fields) <= 8:
        raise ValueError("expected one to eight event fields")
    (state,) = _shape(checked, contract.invariant)
    _shape(checked, contract.step, result=state, parameters=(state, *fields))
    _shape(checked, contract.law, parameters=(state, *fields))
    types = " * ".join(kind.lower() for kind in fields)
    args = [f"x{i}" for i in range(len(fields))]
    pattern = "item"
    for arg in args:
        pattern = arg if pattern == "item" else f"[{pattern} {arg}]"

    def callback(entry: str) -> str:
        if len(fields) == 1:
            return f"{entry} item"
        return f"let '({', '.join(args)}) := item in {entry} {' '.join(args)}"

    holds = f"{module}.f_{contract.invariant}"
    allowed = f"{module}.f_{contract.allowed}"
    step = f"{module}.f_{contract.step}"
    values = " ".join(args)
    return f"""
Theorem {contract.name} : forall (items : list ({types})) (start : {state.lower()}),
  {holds} start = true ->
  Forall (fun item => ({callback(allowed)}) = true) items ->
  {holds} (fold_left (fun acc item => {callback(f'{step} acc')}) items start) = true.
Proof.
  induction items as [|{pattern} rest IH]; intros start initial valid.
  - exact initial.
  - inversion valid as [|item tail first subsequent]; subst.
    change ({allowed} {values} = true) in first.
    apply IH; [|exact subsequent].
    pose proof ({laws}.{contract.law} start {values}) as law.
    change (negb ({holds} start) || negb ({allowed} {values}) ||
      {holds} ({step} start {values}) = true) in law.
    rewrite initial, first in law. exact law.
Qed.
"""


def _summary(checked: CheckedSource, contract: AnySummary, module: str) -> str:
    _shape(checked, contract.step, parameters=("bool", "bool"))
    fields = _shape(checked, contract.observe, result="Nat")
    if not 1 <= len(fields) <= 8 or any(kind != "bool" for kind in fields):
        raise ValueError("expected one to eight Boolean observation inputs")
    _shape(checked, contract.expected, result="Nat", parameters=fields)
    flags = [f"x{i}" for i in range(len(fields) - 1)]
    args = " ".join(flags)
    variables = ", ".join(["start", *flags])
    step = f"{module}.f_{contract.step}"
    return f"""
Theorem {contract.name} : forall (items : list bool) (start {args} : bool),
  {module}.f_{contract.observe} (fold_left {step} items start) {args} =
  {module}.f_{contract.expected} (start || existsb (fun b => b) items) {args}.
Proof.
  induction items as [|item rest IH]; intros start {args}.
  - destruct {variables}; reflexivity.
  - cbn [fold_left existsb]. rewrite IH. destruct item, {variables}; reflexivity.
Qed.
"""


def collection_proofs(checked: CheckedSource, contracts: tuple[Contract, ...], *,
                      source_unit: str, property_unit: str, property_module: str, proof_module: str) -> str:
    """Generate list induction proofs for separate kernel replay with the named property unit."""
    if not contracts or len({_identifier(item.name) for item in contracts}) != len(contracts):
        raise ValueError("expected distinct collection contracts")
    module = gallina_module_name(checked.translation.module)
    laws = _identifier(property_module)
    lines = ["From Stdlib Require Import Bool.Bool Arith.PeanoNat Lists.List.",
             f"Require Import {_identifier(source_unit)} {_identifier(property_unit)}.",
             f"Module {_identifier(proof_module)}."]
    for item in contracts:
        if isinstance(item, FilterCoverage):
            lines.append(_coverage(checked, item, module, laws))
        elif isinstance(item, FoldInvariant):
            lines.append(_invariant(checked, item, module, laws))
        else:
            lines.append(_summary(checked, item, module))
    return "\n".join([*lines, f"End {proof_module}.", ""])
