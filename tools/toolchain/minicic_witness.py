# SPDX-License-Identifier: Apache-2.0
"""Export [resident terms](../rocq/minicic_core.v#node) and [arithmetic events](../rocq/minicic_arithmetic.v#event)."""

from dataclasses import replace
from pathlib import Path

from toolchain import minicic_arithmetic as arithmetic
from toolchain import minicic_checker as checker
from toolchain.hashing import file_sha256, sha256_bytes


def _term(t: checker.Term, symbols: dict[str, int]) -> str:
    """Intern names once per trial and preserve every field of the executable syntax."""
    def name(s: str) -> int:
        return symbols.setdefault(s, len(symbols))

    def quote(value: checker.Term) -> str:
        return _term(value, symbols)

    match t:
        case checker.PropSort():
            return "Proposition"
        case checker.TypeSort(level):
            return f"(Universe {level})"
        case checker.Rel(idx):
            return f"(Local {idx})"
        case checker.Const(n):
            return f"(Constant {name(n)})"
        case checker.Ind(n):
            return f"(Family {name(n)})"
        case checker.Ctor(ind, index):
            return f"(Construct {name(ind)} {index})"
        case checker.Prod(binder, dom, body):
            return f"(Product {name(binder)} {quote(dom)} {quote(body)})"
        case checker.Lam(binder, dom, body):
            return f"(Lambda {name(binder)} {quote(dom)} {quote(body)})"
        case checker.App(fn, arg):
            return f"(Apply {quote(fn)} {quote(arg)})"
        case checker.LetIn(binder, val, ty, body):
            return f"(LetValue {name(binder)} {quote(val)} {quote(ty)} {quote(body)})"
        case checker.Match(ind, scrut, motive, branches, flag):
            arms = "Done"
            for branch in reversed(branches):
                arms = f"(Arm {branch.arity} {quote(branch.body)} {arms})"
            return f"(Inspect {name(ind)} {quote(scrut)} {quote(motive)} {arms} {str(flag).lower()})"
        case checker.Fix(n, arg, ty, body):
            return f"(Recursive {name(n)} {arg} {quote(ty)} {quote(body)})"


_RESERVED = (
    "MapKernel.mnat", "MapKernel.mbool", "MapKernel.mz", "MapKernel.ms", "MapKernel.yes", "MapKernel.no",
    "n", "a", "b", "_", "MapKernel.madd", "MapKernel.mleb", "MapKernel.mltb", "MapKernel.meqb",
)
_OPERATIONS = dict(zip(_RESERVED[10:], ("Add", "Le", "Lt", "Eq"), strict=True))


def _layout(env: checker.MiniCicEnv, index: int, symbols: dict[str, int]) -> str:
    """Preserve both declaration order and the reverse constructor index."""
    decl = env.inductives.get(_RESERVED[index])
    if decl is None:
        return "None"
    family = symbols.setdefault(decl.name, len(symbols))
    constructors = []
    for ctor in decl.ctors:
        name = symbols.setdefault(ctor.name, len(symbols))
        constructors.append(f"({name},{_term(ctor.ty, symbols)},{ctor.arg_count})")
    reverse = []
    for key in _RESERVED[2 + 2 * index:4 + 2 * index]:
        entry = env.ctor_to_ind.get(key)
        if entry is None:
            reverse.append("None")
        else:
            owner = symbols.setdefault(entry[0], len(symbols))
            reverse.append(f"Some ({owner},{entry[1]})")
    return (f"(Some ({family},{decl.param_count},{_term(decl.arity, symbols)},"
            f"[{';'.join(constructors)}],{','.join(reverse)}))")


def _prefix(env: checker.MiniCicEnv, symbols: dict[str, int]) -> str:
    """Only operators and definitions with type mnat can supply a successful fold."""
    layouts = [_layout(env, i, symbols) for i in range(2)]
    lines = [f"Prefix {layouts[0]} {layouts[1]} (fun key => match key with"]
    for key, decl in env.defs.items():
        if key not in _OPERATIONS and decl.ty != checker.Ind(_RESERVED[0]):
            continue
        slot = symbols.setdefault(key, len(symbols))
        name = symbols.setdefault(decl.name, len(symbols))
        lines.append(f"  | {slot} => Some ({name},{_term(decl.ty, symbols)},"
                     f"{_term(decl.body, symbols)},{str(decl.opaque).lower()})")
    lines.append("  | _ => None end)")
    return "\n".join(lines)


def _controls(kernel: bytes) -> list[tuple[str, checker.ArithmeticFold, bool]]:
    env = checker.MiniCicEnv(reference=True)
    checker._GallinaKernelModuleParser(kernel.decode("utf-8"), env, unit="MapKernel").parse_module()
    zero, succ = checker.Ctor(_RESERVED[0], 0), checker.Ctor(_RESERVED[0], 1)
    one = checker.App(succ, zero)
    alias = checker.Const("trial.one")
    env.add_definition(checker.DefDecl(alias.name, checker.Ind(_RESERVED[0]), one))
    plus = checker.App(checker.App(checker.Const(_RESERVED[10]), alias), one)
    hidden, stale, moved = (env._reference() for _ in range(3))
    hidden.defs[alias.name] = replace(env.defs[alias.name], opaque=True)
    le = env.defs[_RESERVED[11]]
    stale.defs[le.name] = replace(le, body=env.defs[_RESERVED[13]].body)
    moved.ctor_to_ind["MapKernel.ms"] = (_RESERVED[0], 0)
    rows = []
    reserve = 784
    for label, prefix, index, x, y, fuel, answer in (
        ("sum", env, 10, plus, alias, reserve + 2 * (reserve + 6), True),
        ("short", env, 10, plus, alias, reserve + 2 * (reserve + 6) - 1, False),
        ("le", env, 11, plus, alias, 3000, True),
        ("lt", env, 12, alias, plus, 3000, True),
        ("equal", env, 13, alias, one, 3000, True),
        ("open_term", env, 10, checker.Rel(0), alias, 3000, False),
        ("hidden", hidden, 11, plus, one, 3000, False),
        ("stale", stale, 12, one, alias, 3000, False),
        ("constructor", moved, 13, alias, alias, 3000, False),
    ):
        name = _RESERVED[index]
        actual = arithmetic.reduce_closed(prefix, name, x, y, fuel)
        if (actual is not None) != answer:
            raise ValueError(f"unexpected arithmetic decision at {label}")
        if actual is not None:
            call = checker.App(checker.App(checker.Const(name), x), y)
            if not checker.convertible(prefix, call, actual, fuel):
                raise ValueError(f"nonconvertible arithmetic result at {label}")
        row = checker.ArithmeticFold(prefix, label, name, x, y, fuel, actual if actual is not None else zero)
        rows.append((label, row, answer))
    return rows


def arithmetic_runs(
    kernel: bytes, passed: list[checker.ArithmeticFold], refused: list[checker.ArithmeticFold],
) -> tuple[str, list[str], dict[str, object]]:
    """Check every actual fold before the first refusal and preserve shared prefixes."""
    symbols = {name: i for i, name in enumerate(_RESERVED)}
    prefixes: dict[str, int] = {}
    terms: dict[checker.Term, int] = {}
    names = []
    lines = ["Module ArithmeticRuns.", "Import Fusion.Resident Arithmetic."]

    def term(t: checker.Term) -> str:
        return f"t{terms.setdefault(t, len(terms))}"

    def inputs(row: checker.ArithmeticFold) -> tuple[str, str, str]:
        text = _prefix(row.prefix, symbols)
        prefix = f"p{prefixes.setdefault(text, len(prefixes))}"
        if not 0 < row.fuel <= checker.MAX_CONV_FUEL:
            raise ValueError("invalid recorded reduction fuel")
        args = f"{_OPERATIONS[row.operation]} {term(row.a)} {term(row.b)}"
        gas = f"({row.fuel // 1000} * 1000 + {row.fuel % 1000})"
        return prefix, args, gas

    def events(rows: list[checker.ArithmeticFold]) -> list[str]:
        result = []
        for row in rows:
            prefix, args, gas = inputs(row)
            owner = symbols.setdefault(row.owner, len(symbols))
            result.append(f"Event {prefix} {owner} {args} {gas} {term(row.result)}")
        return result

    tests = []
    for label, control, success in _controls(kernel):
        prefix, args, gas = inputs(control)
        expected = f"Some {term(control.result)}" if success else "None"
        tests.append(f"Example run_{label} : reduce {prefix} {args} {gas} = {expected}.\nProof. reflexivity. Qed.")
        names.append(f"ArithmeticRuns.run_{label}")
    accepted = events(passed)
    rejected = events(refused)
    if accepted and (rejected[:len(accepted)] != accepted or len(rejected) <= len(accepted)):
        raise ValueError("false claim changed the arithmetic prefix or supplied no new events")
    lines.extend(f"Definition p{i} := {text}." for text, i in prefixes.items())
    lines.extend(f"Definition t{i} := {_term(t, symbols)}." for t, i in terms.items())
    lines.extend(tests)
    if accepted:
        tail = rejected[len(accepted):]
        lines.extend((
            "Definition accepted := [" + ";\n".join(accepted) + "].",
            "Definition extra := [" + ";\n".join(tail) + "].",
            "Example all_calls : forallb agrees (accepted ++ extra) = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            "Definition reduced : Forall Conversion.Converts (accepted ++ extra)",
            "  := Conversion.calls _ all_calls.",
            "Definition interpreted : Forall MapBridge.Calls.Interprets (accepted ++ extra)",
            "  := MapBridge.Calls.replay _ all_calls.",
        ))
        names.extend(("ArithmeticRuns.all_calls", "ArithmeticRuns.reduced", "ArithmeticRuns.interpreted"))
    lines.append("End ArithmeticRuns.")
    script = "\n".join(lines) + "\n"
    report: dict[str, object] = {
        "kernel_sha256": sha256_bytes(kernel), "checker_sha256": file_sha256(Path(checker.__file__)),
        "recognizer_sha256": file_sha256(Path(arithmetic.__file__)), "producer_sha256": file_sha256(Path(__file__)),
        "symbols": symbols, "witness_sha256": sha256_bytes(script.encode("utf-8")), "checks": names,
        "accepted_folds": len(accepted), "refused_folds": len(rejected), "prefixes": len(prefixes),
    }
    return script, names, report
