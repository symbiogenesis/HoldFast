# SPDX-License-Identifier: Apache-2.0
"""Generate hosted C11 callers and proof units for checked HoldFast modules.

See the [hosted adapters](../../docs/tooling/pure-prototype.md#hosted-adapters).
"""

import re
from collections.abc import Mapping

from toolchain import CheckedSource, ast, gallina_module_name, runtime_primitives

_HOST = """
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && USHRT_MAX == 65535 && UINT_MAX == 4294967295U &&
               ULONG_MAX == 18446744073709551615UL && sizeof(void *) == 8 &&
               sizeof(int) == 4 && sizeof(unsigned long) == 8, "expected LP64");
"""


def _identifier(name: str) -> str:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError(f"expected an unqualified identifier, got {name!r}")
    return name


def _signature(name: str, result: str, types: list[str]) -> str:
    expected = f"{result} (*)({', '.join(types) or 'void'})"
    return (f'_Static_assert(_Generic(&{_identifier(name)}, {expected}: 1, default: 0), '
            '"HoldFast entry signature mismatch");')


def _scalar(name: str) -> str:
    if name == "bool":
        return "int"
    if name == "byte":
        name = "u8"
    spec = runtime_primitives.WIDTH_BY_NAME.get(name)
    if spec is None:
        raise ValueError(f"unsupported scalar {name!r}")
    return spec.c_type


def span_export(entry: str, parameters: tuple[str, ...] = (), *, writable: bool = False,
                spans: int = 1, result: str = "usize", output_index: int | None = None) -> str:
    """Expose adjacent byte spans in a single caller allocation, followed by scalar arguments."""
    if type(spans) is not int or not 0 <= spans <= 32 or (writable and not spans) or len(parameters) > 32:
        raise ValueError("invalid host argument layout")
    if output_index is not None and (type(output_index) is not int or writable or not 0 <= output_index < spans):
        raise ValueError("invalid mutable span position")
    if writable:
        output_index = spans - 1
    returns = _scalar(result)
    types = [_scalar(kind) for kind in parameters]
    native = ["unsigned char *", *(["struct holdfast_span_byte *"] * spans)] if spans else []
    lines = [_HOST, _signature(entry, returns, native + types)]
    args = ["unsigned char *hf_data"] if spans else []
    args.extend(f"unsigned long hf_n{i}" for i in range(spans))
    args.extend(f"{kind} hf_x{i}" for i, kind in enumerate(types))
    lines.append(f"{returns} hf_{entry}({', '.join(args) or 'void'}) {{")
    invalid = f"({returns})-1"
    call: list[str] = []
    if spans:
        lines.extend([f"    if (!hf_data) return {invalid};", "    unsigned long hf_base = 0UL;"])
        call.append("hf_data")
        for i in range(spans):
            access = int(i == output_index)
            lines.append(f"    if (hf_n{i} > ULONG_MAX - hf_base) return {invalid};")
            lines.append(f"    struct holdfast_span_byte hf_s{i} = "
                         f"{{hf_base, hf_base, hf_n{i}, 1, 1, {access}}};")
            call.append(f"&hf_s{i}")
            if i < spans - 1:
                lines.append(f"    hf_base += hf_n{i};")
    for i, kind in enumerate(parameters):
        if kind == "bool":
            lines.append(f"    if ((unsigned int)hf_x{i} > 1U) return {invalid};")
        call.append(f"hf_x{i}")
    lines.append(f"    return {entry}({', '.join(call)});")
    return "\n".join([*lines, "}", ""])


def truth_table_driver(entries: tuple[tuple[str, int], ...]) -> str:
    """Emit a binary result byte per Boolean tuple, first parameter changing slowest."""
    if not entries or len({name for name, _ in entries}) != len(entries):
        raise ValueError("expected distinct truth tables")
    checks = []
    body = []
    for name, arity in entries:
        if type(arity) is not int or not 0 <= arity <= 16:
            raise ValueError("invalid truth table arity")
        checks.append(_signature(name, _scalar("u8"), ["int"] * arity))
        args = ", ".join(f"(int)((hf_row >> {i}) & 1U)" for i in reversed(range(arity)))
        body.extend([f"    for (unsigned hf_row = 0; hf_row < {1 << arity}U; ++hf_row)",
                     f"        if (putchar({name}({args})) == EOF) return 1;"])
    return "\n".join([_HOST, "#include <stdio.h>", *checks, "int main(void) {", *body,
                      "    return fflush(stdout) != 0;", "}", ""])


def decimal_driver(entry: str, arity: int, *, bits: int = 32, reject: int | None = None) -> str:
    """Read unsigned decimal rows and print each result, stopping at the first error."""
    if type(arity) is not int or not 1 <= arity <= 32 or bits not in (8, 16, 32, 64):
        raise ValueError("invalid decimal entry shape")
    limit = (1 << bits) - 1
    if reject is not None and (type(reject) is not int or not 0 <= reject <= limit):
        raise ValueError("invalid rejection sentinel")
    scalar = _scalar(f"u{bits}")
    args = ", ".join(f"hf_args[{i}]" for i in range(arity))
    refused = "" if reject is None else f"hf_result == {reject}UL || "
    return _HOST + rf"""
#include <stdio.h>
{_signature(entry, scalar, [scalar] * arity)}
int main(void) {{
    {scalar} hf_args[{arity}];
    unsigned hf_count = 0;
    unsigned long hf_value = 0;
    int hf_digits = 0;
    for (;;) {{
        int hf_ch = getchar();
        if (hf_ch >= '0' && hf_ch <= '9') {{
            unsigned long hf_digit = (unsigned long)(hf_ch - '0');
            if (hf_value > ({limit}UL - hf_digit) / 10UL) return 1;
            hf_value = hf_value * 10UL + hf_digit;
            hf_digits = 1;
            continue;
        }}
        if (hf_ch == EOF && ferror(stdin)) return 1;
        if (hf_ch != ' ' && hf_ch != '\t' && hf_ch != '\r' && hf_ch != '\n' && hf_ch != EOF) return 1;
        if (hf_digits) {{
            if (hf_count == {arity}U) return 1;
            hf_args[hf_count++] = ({scalar})hf_value;
            hf_digits = 0;
            hf_value = 0;
        }}
        if (hf_ch != '\n' && hf_ch != EOF) continue;
        if (hf_count) {{
            if (hf_count != {arity}U) return 1;
            unsigned long hf_result = {entry}({args});
            if ({refused}printf("%lu\n", hf_result) < 0) return 1;
            hf_count = 0;
        }}
        if (hf_ch == EOF) return fflush(stdout) != 0;
    }}
}}
"""


def protocol_driver(context: str, methods: tuple[tuple[str, tuple[int, ...]], ...], *,
                    fields: int, steps: int) -> str:
    """Link a bounded HoldFast protocol to one zero-initialized external receiver."""
    if (type(fields) is not int or not 1 <= fields <= 16 or type(steps) is not int
            or not 1 <= steps <= 256 or not 1 <= len(methods) <= 64):
        raise ValueError("invalid protocol shape")
    state = f"static {_identifier(context)} hf_receiver;"
    word = _scalar("u64")
    inputs = [f"hf_input{i}" for i in range(fields)]
    formals = ", ".join(f"{word} {item}" for item in inputs)
    values = ", ".join(inputs)
    lines = [_HOST, state, _signature("Operation", word, [word]),
             _signature("Argument", word, [word] * (3 + fields)),
             _signature("Accept", "int", [word] * (2 + fields)),
             f"static {word} HoldFastRow({formals}) {{",
             "    unsigned long hf_saved = 0;",
             f"    for (unsigned long hf_step = 0; hf_step < {steps}UL; ++hf_step) {{",
             "        unsigned long hf_observation;",
             "        switch (Operation(hf_step)) {"]
    for index, (name, widths) in enumerate(methods):
        if len(widths) > 16 or any(width not in (8, 16, 32, 64) for width in widths):
            raise ValueError("expected unsigned scalar method arguments")
        lines.append(f"        case {index}: {{")
        args = ["&hf_receiver"]
        for i, width in enumerate(widths):
            var = f"hf_arg{i}"
            lines.append(f"            {word} {var} = Argument(hf_step, {i}UL, hf_saved, {values});")
            if width < 64:
                lines.append(f"            if ({var} > {(1 << width) - 1}UL) return 1;")
            args.append(f"({_scalar(f'u{width}')}){var}")
        lines.extend([f"            hf_observation = ({word}){_identifier(name)}({', '.join(args)});",
                      "            break;", "        }"])
    lines.extend(["        default: return 1;", "        }",
                  f"        if (!Accept(hf_step, hf_observation, {values})) return 1;",
                  "        if (!hf_step) hf_saved = hf_observation;",
                  "    }", "    return 0;", "}", decimal_driver("HoldFastRow", fields, bits=64, reject=1)])
    return "\n".join(lines)


def boolean_proofs(checked: CheckedSource, properties: tuple[str, ...], *,
                   source_unit: str, proof_module: str) -> str:
    """Emit universal statements. Only successful independent Rocq replay establishes them."""
    if not properties or len(set(properties)) != len(properties):
        raise ValueError("expected distinct Boolean properties")
    module = gallina_module_name(checked.translation.module)
    declarations = {item.name.text: item for item in checked.module.declarations}
    lines = [f"Require Import {_identifier(source_unit)}.", f"Module {_identifier(proof_module)}."]
    for name in properties:
        function = declarations.get(_identifier(name))
        if (not isinstance(function, ast.Function) or function.const_parameters or function.is_const
                or function.result != "bool" or len(function.parameters) > 10
                or any(kind != "bool" for _, kind in function.parameters)):
            raise ValueError(f"expected a Boolean property of at most ten Boolean inputs: {name}")
        args = [f"hf_b{i}" for i in range(len(function.parameters))]
        quantifier = f"forall {' '.join(args)} : bool, " if args else ""
        goal = " ".join([f"{module}.f_{name}", *args])
        steps = f"intros {' '.join(args)}; destruct {', '.join(args)}; " if args else ""
        lines.extend([f"Theorem {name} : {quantifier}{goal} = true.",
                      f"Proof. {steps}reflexivity. Qed."])
    return "\n".join([*lines, f"End {proof_module}.", ""])


_PREDICATE_SOLVER = r"""
Ltac hf_division x y :=
  match goal with
  | _ : x = y * (x / y) + x mod y, _ : x mod y < y |- _ => fail 1
  | _ =>
    let nz := fresh in
    assert (nz : y <> 0) by lia;
    pose proof (Nat.div_mod x y nz);
    pose proof (Nat.mod_upper_bound x y nz)
  end.

Local Lemma hf_gap (p q s : nat) : p*s+s <= q*s \/ p*s = q*s \/ q*s+s <= p*s.
Proof. destruct (Nat.lt_trichotomy p q) as [H | [H | H]]; [left | right; left | right; right]; nia. Qed.

Ltac hf_separate p q s :=
  tryif constr_eq p q then fail else
  match goal with
  | _ : p*s+s <= q*s \/ p*s = q*s \/ q*s+s <= p*s |- _ => fail 1
  | _ => pose proof (hf_gap p q s); try solve [nia]
  end.

Ltac hf_arithmetic :=
  first [ lia
        | progress (rewrite ?Nat.add_0_r, ?Nat.sub_0_r, ?Nat.add_0_l in *); hf_arithmetic
        | repeat match goal with
          | |- context [?x / ?y] => hf_division x y
          | |- context [?x mod ?y] => hf_division x y
          | H : context [?x / ?y] |- _ => hf_division x y
          | H : context [?x mod ?y] |- _ => hf_division x y
          end;
          first [ nia
                | repeat match goal with
                  | _ : ?x = ?s * (?x / ?s) + ?x mod ?s |- _ =>
                    match goal with
                    | _ : s * ?p + _ = _ |- _ => hf_separate (x / s) p s
                    | _ : _ = s * ?p + _ |- _ => hf_separate (x / s) p s
                    | |- context [?p * s] => hf_separate (x / s) p s
                    | _ : context [?p * s] |- _ => hf_separate (x / s) p s
                    end
                  end; nia ] ].

Local Lemma hf_digit_mod : forall a b n : nat, a mod b + n < b ->
    (a + n) mod b = a mod b + n.
Proof.
  intros a b n H. symmetry. apply Nat.mod_unique with (q := a / b); [exact H |].
  pose proof (Nat.div_mod a b ltac:(lia)). lia.
Qed.

Local Lemma hf_digit_div : forall a b n : nat, a mod b + n < b ->
    (a + n) / b = a / b.
Proof.
  intros a b n H. symmetry. apply Nat.div_unique with (r := a mod b + n); [exact H |].
  pose proof (Nat.div_mod a b ltac:(lia)). lia.
Qed.

Local Lemma hf_div_lt : forall a b n : nat, b <> 0 -> a / b < n -> a < b * n.
Proof.
  intros a b n H Hn. pose proof (Nat.div_mod a b H).
  pose proof (Nat.mod_upper_bound a b H). nia.
Qed.

Ltac hf_fits := first [assumption | apply Nat.mod_upper_bound; lia | lia].
Ltac hf_no_carry :=
  match goal with
  | |- ?a mod ?b + ?n < ?b =>
    match goal with
    | H : a mod b = 0 |- _ => rewrite H, Nat.add_0_l; hf_fits
    end
  end.
Ltac hf_pack :=
  repeat first [
    rewrite Nat.Div0.mod_mul
  | rewrite Nat.Div0.mod_add
  | rewrite Nat.div_add by lia
  | rewrite hf_digit_mod by hf_no_carry
  | rewrite hf_digit_div by hf_no_carry
  | rewrite Nat.mod_small by hf_fits
  | rewrite Nat.div_small by hf_fits
  | rewrite Nat.add_0_l ].
Ltac hf_digits :=
  first [
    match goal with
    | H : ?a < ?d * ?b * ?n |- _ < ?d * ?b * ?n =>
      apply hf_div_lt; [nia|];
      rewrite <- Nat.Div0.div_div;
      hf_pack; rewrite Nat.Div0.div_div; apply Nat.Div0.div_lt_upper_bound; exact H
    end
  | hf_pack; lia ].

Ltac hf_decide :=
  cbv beta iota zeta;
  try solve [exfalso; lia];
  try hf_pack;
  lazymatch goal with
  | |- true = true => reflexivity
  | |- false = true => exfalso; hf_arithmetic
  | |- context [if _ then _ else _] =>
    once (match goal with
    | |- context [if ?b then _ else _] =>
      lazymatch b with
      | context [if _ then _ else _] => fail
      | _ =>
        let H := fresh in
        destruct b eqn:H;
        lazymatch type of H with
        | (_ =? _) = true => apply Nat.eqb_eq in H
        | (_ =? _) = false => apply Nat.eqb_neq in H
        | (_ <? _) = true => apply Nat.ltb_lt in H
        | (_ <? _) = false => apply Nat.ltb_ge in H
        | (_ <=? _) = true => apply Nat.leb_le in H
        | (_ <=? _) = false => apply Nat.leb_gt in H
        end
      end
    end); hf_decide
  | |- (_ =? _) = true => apply Nat.eqb_eq; first [hf_digits | hf_arithmetic]
  | |- (_ <? _) = true => apply Nat.ltb_lt; first [hf_digits | hf_arithmetic]
  | |- (_ <=? _) = true => apply Nat.leb_le; first [hf_digits | hf_arithmetic]
  end.
"""


def predicate_proofs(checked: CheckedSource, properties: tuple[str, ...], *,
                     source_unit: str, proof_module: str,
                     cases: Mapping[str, tuple[int, ...]] | None = None) -> str:
    """Prove pure predicates universally. Natural case splits always retain the unbounded tail."""
    splits = cases or {}
    if not properties or len(set(properties)) != len(properties) or splits.keys() - set(properties):
        raise ValueError("expected distinct predicate names and matching case selections")
    module = gallina_module_name(checked.translation.module)
    declarations = {item.name.text: item for item in checked.module.declarations}
    definitions = re.findall(r"^Definition ([A-Za-z0-9_]+)\b", checked.translation.gallina, re.MULTILINE)
    unfold = " ".join(f"{module}.{item}" for item in definitions)
    lines = ["From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.",
             f"Require Import {_identifier(source_unit)}.", f"Module {_identifier(proof_module)}.",
             _PREDICATE_SOLVER]
    for name in properties:
        function = declarations.get(_identifier(name))
        if (not isinstance(function, ast.Function) or function.const_parameters or function.is_const
                or function.result != "bool" or len(function.parameters) > 24
                or any(kind not in ("bool", "Nat") for _, kind in function.parameters)):
            raise ValueError(f"expected a Boolean predicate on at most 24 natural or Boolean inputs: {name}")
        args = [f"hf_x{i}" for i in range(len(function.parameters))]
        depths = splits.get(name, (0,) * len(args))
        if len(depths) != len(args):
            raise ValueError(f"expected a case depth per argument: {name}")
        binders = []
        steps = []
        branches = 1
        for arg, (_, kind), depth in zip(args, function.parameters, depths, strict=True):
            if type(depth) is not int or not 0 <= depth <= 64 or (kind == "bool" and depth != 0):
                raise ValueError(f"invalid case depth for {arg} in {name}")
            binders.append(f"({arg} : {kind.lower()})")
            branches *= 2 if kind == "bool" else 1 + depth
            if kind == "bool":
                steps.append(f"destruct {arg}")
            elif depth:
                pattern = "[|" * depth + arg + "]" * depth
                steps.append(f"destruct {arg} as {pattern}")
        if branches > 4096:
            raise ValueError(f"too many explicit branches: {name}")
        quantifier = f"forall {' '.join(binders)}, " if args else ""
        goal = " ".join([f"{module}.f_{name}", *args])
        if args:
            steps.insert(0, f"intros {' '.join(args)}")
        steps.extend([f"cbv beta iota zeta delta [{unfold}]", "first [reflexivity | hf_decide]"])
        lines.extend([f"Theorem {name} : {quantifier}{goal} = true.",
                      "Proof. " + "; ".join(steps) + ". Qed."])
    return "\n".join([*lines, f"End {proof_module}.", ""])
