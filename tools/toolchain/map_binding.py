# SPDX-License-Identifier: Apache-2.0
"""Check the [map translation](../../docs/tooling/map-replay.md#translation-check) before conversion."""

import json
import re
from itertools import batched
from pathlib import Path

from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes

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
        if compact.startswith("holdfast_"):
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
    return (isinstance(compact, tuple) and len(linked) == len(compact)
            and all(_matches(left, right, origins, domains) for left, right in zip(linked, compact, strict=True)))


def _inventory(checked: CheckedElaboration, source: bytes) -> tuple[list[tuple[int, str]], dict[str, tuple[int, int]]]:
    """Count record projections and postconditions from the locked syntax, including private ones."""
    if checked.source_sha256 != sha256_bytes(source):
        raise ValueError("map source digest mismatch")
    names: list[tuple[int, str]] = []
    boundaries: dict[str, tuple[int, int]] = {}
    for node in json.loads(checked.syntax)["ast"]["declarations"]:
        name = node["name"]["text"]
        start, end = node["name"]["span"]
        if source[start:end] != name.encode():
            raise ValueError("map declaration differs from its source")
        if node["kind"] == "import":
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
                if not match:
                    raise ValueError("unsupported roster boundary clause")
                boundaries[symbol] = (int(match[1]), int(match[2]))
    return names, boundaries


def verify(sources: dict[str, bytes], modules: dict[str, CheckedElaboration],
           units: dict[str, bytes]) -> dict[str, object]:
    """Relate every generated signature and body to the locked elaboration without reducing terms."""
    generated = {"Math.Maps": "Provider", "Roster.Shifts": "Roster"}
    fixed = {"MapKernel", "MapReference", "MapClaims"}
    if (sources.keys() != generated.keys() or modules.keys() != generated.keys()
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
        names, boundaries = _inventory(checked, sources[module])
        header, start, body = checked.gallina.partition("\n\nDefinition ")
        if not start or f"Source SHA256: {checked.source_sha256} *)" not in header:
            raise ValueError("missing linked map source identity")
        linked = _trees("Definition " + body)
        if linked[-3:] != ["End", proof.module, "."]:
            raise ValueError(f"unexpected end of linked module {module}")
        compact = _trees(units[unit].decode())
        imports = ["Require", "Import", "MapKernel"] + (["Provider"] if unit == "Roster" else []) + ["."]
        if compact[:len(imports)] != imports:
            raise ValueError(f"changed imports in {unit}")
        original = _definitions(linked[:-3])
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
    if len(observations) != 4:
        raise ValueError("expected all four roster boundaries")
    return {"declarations": declarations, "boundaries": observations}
