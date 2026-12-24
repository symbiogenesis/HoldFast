# SPDX-License-Identifier: Apache-2.0
"""Check the [map translation](../../docs/tooling/map-replay.md#translation-check) before conversion."""

import json
import re
from itertools import batched
from pathlib import Path

from toolchain.elaborate_types import (
    PROOF_PRELUDE,
    PROOF_PRELUDE_IMPORT,
    PROOF_PRELUDE_REQUIRE,
    CheckedElaboration,
    ProofUnit,
)
from toolchain.hashing import sha256_bytes
from toolchain.packages import Closure

type _Tree = str | tuple[_Tree, ...]

_TOKEN = re.compile(r"Type@\{holdfast_u0\}|@?[A-Za-z_]\w*(?:\.\w+)*|[0-9]+|:=|=>|\S", re.ASCII)


def _trees(text: str) -> list[_Tree]:
    """Keep application structure, binder annotations and every token except whitespace."""
    levels: list[list[_Tree]] = [[]]
    for spelling in _TOKEN.findall(text):
        if spelling == "(":
            if len(levels) > 128:
                raise ValueError("map term nesting limit")
            levels.append([])
        elif spelling == ")":
            if len(levels) == 1 or not levels[-1]:
                raise ValueError("unexpected closing parenthesis in map term")
            group = tuple(levels.pop())
            levels[-1].append(group)
        else:
            levels[-1].append(spelling)
    if len(levels) != 1:
        raise ValueError("unclosed map term")
    return levels[0]


def _definitions(terms: list[_Tree]) -> list[tuple[str, _Tree, _Tree]]:
    """Both emitters enclose a non-atomic signature or body in a single group."""
    entries: list[tuple[str, _Tree, _Tree]] = []
    for statement in batched(terms, 7, strict=True):
        match statement:
            case ("Definition", str(name), ":", signature, ":=", body, "."):
                entries.append((name, signature, body))
            case _:
                raise ValueError("unexpected map declaration syntax")
    return entries


def _nat(value: int) -> _Tree:
    if not 0 <= value <= 64:
        raise ValueError("unexpected map literal")
    return "mz" if value == 0 else ("ms", _nat(value - 1))


# Read the compact vocabulary back into the linked package vocabulary.
# The explicit application markers belong to the originating symbol.
_ORIGINS = {
    "munit": "Corelib.Init.Datatypes.unit", "mt": "Corelib.Init.Datatypes.tt",
    "mnat": "Corelib.Init.Datatypes.nat", "mz": "Corelib.Init.Datatypes.O",
    "ms": "Corelib.Init.Datatypes.S", "mbool": "Corelib.Init.Datatypes.bool",
    "yes": "Corelib.Init.Datatypes.true", "no": "Corelib.Init.Datatypes.false",
    "mprod": "@Corelib.Init.Datatypes.prod", "mpair": "@Corelib.Init.Datatypes.pair",
    "mfst": "@Corelib.Init.Datatypes.fst", "msnd": "@Corelib.Init.Datatypes.snd",
    "same": "@Corelib.Init.Logic.eq", "same_refl": "@Corelib.Init.Logic.eq_refl",
    "same_sym": "@Corelib.Init.Logic.eq_sym", "same_trans": "@Corelib.Init.Logic.eq_trans",
    "madd": "@Corelib.Init.Nat.add", "mleb": "@Corelib.Init.Nat.leb",
    "mltb": "@Corelib.Init.Nat.ltb", "meqb": "@Corelib.Init.Nat.eqb",
    "Type": "Type@{holdfast_u0}",
}


def _matches(linked: _Tree, compact: _Tree, origins: dict[str, str], domains: dict[str, _Tree]) -> bool:
    if isinstance(linked, str):
        if not isinstance(compact, str):
            return False
        if re.fullmatch(r"holdfast_v\d+", linked):
            if not re.fullmatch(r"v\d+", compact):
                return False
            if compact not in origins and linked in origins.values():
                return False
            return origins.setdefault(compact, linked) == linked
        if compact in {
            "holdfast_and", "holdfast_and_left", "holdfast_and_right", "holdfast_bool_contra",
            "holdfast_Congr", "holdfast_nat_eqb_of_eq", "holdfast_ne_nat", "holdfast_ne_nat_false",
            "holdfast_not", "holdfast_not_intro", "holdfast_not_true_to_false",
        }:
            return linked == "@" + compact
        if compact == "ms" and linked == "@Corelib.Init.Datatypes.S":
            return True
        if compact in origins:
            return linked == origins[compact]
        return linked == compact and compact in {
            "forall", "fun", ":", ",", "=>", "match", "as", "return", "with", "|", "end",
        }
    match linked:
        case (str(n), ":", "Corelib.Init.Datatypes.nat") if n.isdecimal():
            return compact == _nat(int(n))
        case ("if", test, "then", str(yes), "else", no):
            if yes not in domains:
                return False
            linked = (domains[yes], test, yes, no)
            if not isinstance(compact, tuple) or compact[0] != "choose":
                return False
            compact = compact[1:]
        case ("forall" | "fun", (str(variable), ":", domain), _, _):
            domains = {**domains, variable: domain}
        case _:
            pass
    return (isinstance(compact, tuple) and len(linked) == len(compact)
            and all(_matches(left, right, origins, domains) for left, right in zip(linked, compact, strict=True)))


def _closed(term: _Tree, scope: frozenset[str] = frozenset()) -> bool:
    """A variable's spelling in a different declaration or branch cannot bring it into scope."""
    def under(name: str, body: _Tree) -> bool:
        return bool(re.fullmatch(r"v\d+", name)) and name not in scope and _closed(body, scope | {name})

    match term:
        case str(name):
            return not re.fullmatch(r"v\d+", name) or name in scope
        case ("forall" | "fun", (str(name), ":", domain), _, body):
            return _closed(domain, scope) and under(name, body)
        case ("match", test, "as", str(name), "return", motive, "with", "|", "yes", "=>", yes,
              "|", "no", "=>", no, "end"):
            return _closed(test, scope) and under(name, motive) and _closed(yes, scope) and _closed(no, scope)
        case ("match", test, "as", str(name), "return", motive, "with", "|", "mz", "=>", zero,
              "|", "ms", str(pred), "=>", succ, "end"):
            return _closed(test, scope) and under(name, motive) and _closed(zero, scope) and under(pred, succ)
        case ("match" | "forall" | "fun", *_):
            return False
        case _:
            return all(_closed(child, scope) for child in term)


def _identity(closure: Closure, module: str) -> ProofUnit:
    key = f"{closure.scopes[module].instance}_{module.encode('ascii').hex()}"
    return ProofUnit("HoldFastUnit_" + sha256_bytes(key.encode("ascii")), "HoldFastPackage_" + key,
                     ("Math.Maps",) if module == "Roster.Shifts" else ())


def _linked(closure: Closure, checked: CheckedElaboration, proof: ProofUnit) -> list[_Tree]:
    """Bind each require, import and module name to the selected package instance."""
    if proof != _identity(closure, checked.module):
        raise ValueError(f"changed proof unit or dependencies in {checked.module}")
    requires = f"Require Import {PROOF_PRELUDE}.\n" + PROOF_PRELUDE_REQUIRE
    imports = f"Export {PROOF_PRELUDE}.\n" + PROOF_PRELUDE_IMPORT
    for dependency in proof.dependencies:
        target = _identity(closure, dependency)
        requires += f"Require {target.name}.\n"
        imports += f"Import {target.name}.{target.module}.\n"
    header = requires + f"Module {proof.module}.\n\n" + imports + "\n"
    lines = checked.gallina.split("\n", 2)
    if (len(lines) != 3 or not re.fullmatch(r"\(\* [^*]+ \*\)", lines[0])
            or not re.fullmatch(r"\(\* [^*]+ Source SHA256: " + re.escape(checked.source_sha256) + r" \*\)", lines[1])
            or not lines[2].startswith(header)):
        raise ValueError(f"changed linked map header in {checked.module}")
    terms = _trees(lines[2][len(header):])
    if terms[-3:] != ["End", proof.module, "."]:
        raise ValueError(f"unexpected end of linked module {checked.module}")
    return terms[:-3]


def _inventory(checked: CheckedElaboration, source: bytes,
               proof: ProofUnit) -> tuple[list[tuple[int, str]], dict[str, tuple[int, int]]]:
    """Count record projections and postconditions from the locked syntax, including private ones."""
    if checked.source_sha256 != sha256_bytes(source):
        raise ValueError("map source digest mismatch")
    names: list[tuple[int, str]] = []
    imports: list[str] = []
    boundaries: dict[str, tuple[int, int]] = {}
    previous_end = 0
    for node in json.loads(checked.syntax)["ast"]["declarations"]:
        name = node["name"]["text"]
        start, end = node["name"]["span"]
        if source[start:end] != name.encode():
            raise ValueError("map declaration differs from its source")
        if node["kind"] == "import":
            imports.append(name)
            continue
        ordinal = len(names)
        names.append((ordinal, name))
        if node["kind"] == "record":
            names.append((len(names), name + "_ctor"))
            for field in node["parameters"]:
                names.append((len(names), name + "_" + field["name"]["text"]))
        guarantees = [clause for clause in node["contracts"] if clause["role"] == "ensures"]
        for index, clause in enumerate(guarantees):
            symbol = name if index == 0 else f"{name}_ensures_{index}"
            if index:
                names.append((ordinal, symbol))
            if checked.module == "Roster.Shifts" and name == "ShiftBoundaries":
                start, end = clause["span"]
                match = re.fullmatch(rb"ensures Maps\.Read\(Tuesday\(\), (\d+)\) == (\d+)", source[start:end])
                if not match or start < previous_end:
                    raise ValueError("unsupported roster boundary clause")
                previous_end = end
                boundaries[symbol] = (int(match[1]), int(match[2]))
    if tuple(imports) != proof.dependencies:
        raise ValueError(f"changed source imports in {checked.module}")
    return names, boundaries


def _size_law(source: bytes, signature: _Tree) -> None:
    """Read the parameter order and the arguments to Fill independently of either emitter."""
    laws = re.findall(
        rb"^public lemma SizePreserved<(\w+)>\(Map<\1> (\w+), Nat (\w+), Nat (\w+), \1 (\w+)\)\s+"
        rb"ensures Fill\((\w+), (\w+), (\w+), (\w+)\)\.Size == (\w+)\.Size\s+proof\b",
        source, re.MULTILINE,
    )
    if len(laws) != 1 or len(set(laws[0][:5])) != 5:
        raise ValueError("unsupported source size law")
    parameters, arguments = laws[0][:5], laws[0][5:]
    binders: dict[bytes, str] = {}
    domains: list[_Tree] = []
    for parameter in parameters:
        match signature:
            case ("forall", (str(variable), ":", domain), ",", tail) if variable not in binders.values():
                binders[parameter] = variable
                domains.append(domain)
                signature = tail
            case _:
                raise ValueError("malformed size law binders")
    element = binders[parameters[0]]
    if (domains != ["Type", ("Provider_Map", element), "mnat", "mnat", element]
            or any(arg not in binders for arg in arguments)):
        raise ValueError("unexpected size law parameter types or arguments")
    fill = ("Provider_Fill", element, *(binders[arg] for arg in arguments[:4]))
    if signature != ("same", "mnat", ("Provider_Map_Size", element, fill),
                     ("Provider_Map_Size", element, binders[arguments[4]])):
        raise ValueError("Provider_SizePreserved differs from its source binders")


def verify(closure: Closure, modules: dict[str, CheckedElaboration],
           units: dict[str, bytes]) -> dict[str, object]:
    """Relate every generated signature and body to the locked elaboration without reducing terms."""
    generated = {"Math.Maps": "Provider", "Roster.Shifts": "Roster"}
    fixed = {"MapKernel", "MapReference", "MapClaims"}
    if (closure.sources.keys() != generated.keys() or closure.scopes.keys() != generated.keys()
            or modules.keys() != generated.keys()
            or units.keys() != fixed | set(generated.values())):
        raise ValueError("unexpected map translation closure")
    for unit in fixed:
        if units[unit] != Path(__file__).with_name(f"{unit}.v").read_bytes():
            raise ValueError(f"changed map replay input {unit}")
    declarations: list[str] = []
    observations: list[dict[str, int]] = []
    symbols = _ORIGINS.copy()
    for module, unit in generated.items():
        checked = modules[module]
        proof = checked.proof_unit
        if checked.module != module or proof is None:
            raise ValueError("missing map proof module")
        linked = _linked(closure, checked, proof)
        names, boundaries = _inventory(checked, closure.sources[module], proof)
        compact = _trees(units[unit].decode())
        imports = ["Require", "Import", "MapKernel"] + (["Provider"] if unit == "Roster" else []) + ["."]
        if compact[:len(imports)] != imports:
            raise ValueError(f"changed imports in {unit}")
        original = _definitions(linked)
        emitted = _definitions(compact[len(imports):])
        if len(original) != len(names) or len(emitted) != len(names):
            raise ValueError(f"incomplete or extra map declarations in {unit}")
        prefix = "holdfast_m" + proof.module.removeprefix("HoldFastPackage_")
        origins = symbols.copy()
        for (ordinal, name), left, right in zip(names, original, emitted, strict=True):
            symbol = f"{unit}_{name}"
            if left[0] != f"{prefix}_d{ordinal}_{name}" or right[0] != symbol or symbol in symbols:
                raise ValueError(f"expected map declaration {symbol}")
            for position, role in ((1, "signature"), (2, "body")):
                if not _matches(left[position], right[position], origins, {}):
                    raise ValueError(f"map translation changed {symbol} {role}")
                if not _closed(right[position]):
                    raise ValueError(f"unbound or shadowed map variable in {symbol} {role}")
            if symbol == "Provider_SizePreserved":
                _size_law(closure.sources[module], right[1])
            if name in boundaries:
                hour, value = boundaries[name]
                read = ("Provider_Read", "mnat", ("Roster_Tuesday", "mt"), _nat(hour))
                claim = ("same", "mnat", read, _nat(value))
                match right[1]:
                    case ("forall", (_, ":", "munit"), ",", proposition) if proposition == claim:
                        observations.append({"hour": hour, "value": value})
                    case _:
                        raise ValueError(f"{symbol} differs from its source boundary")
            origins[symbol] = symbols[symbol] = "@" + left[0]
            declarations.append(symbol)
    if "Provider_SizePreserved" not in declarations:
        raise ValueError("missing map size law")
    if len(observations) != 4:
        raise ValueError("expected all four roster boundaries")
    return {"declarations": declarations, "boundaries": observations}
