# SPDX-License-Identifier: Apache-2.0
"""Independent bounded check and exclusive consumer for [arena layouts](../../docs/assurance/arena-placement.md)."""

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import cast

import toolchain as pure
from toolchain import arena_consumer, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.hashing import read_bounded, sha256_bytes

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/arena_placement.hf"
PROOFS = ROOT / "tools/rocq/arena_placement.v"
MAX_BYTES = 1024 * 1024
MAX_SLOTS = 64
MAX_VALUE = (1 << 63) - 1
THEOREMS = ("extent_spec", "alias_spec", "family_spec", "pair_spec", "no_shared_byte",
            "claim_spec", "current_spec", "address_spec", "release_and_reuse")


class Checker:
    """Elaborate once. Each call uses the checked body and its own evaluation budget."""

    def __init__(self) -> None:
        self.source = SOURCE.read_bytes()
        self.module = pure.parse_module(self.source)
        self.engine = pure._Elaborator()
        self.gallina = pure._translate(self.source, self.module, elaborator=self.engine).gallina
        self.proofs = PROOFS.read_bytes()

    def replay(self) -> None:
        for unit in (self.gallina, self.proofs.decode("utf-8")):
            solver_ledger.check_kernel_profile(unit)
            if solver_ledger.ledger(unit):
                raise ValueError("unexpected assumption in placement checker")
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("ArenaSource.v", self.gallina.encode()), ("ArenaProofs.v", self.proofs)],
            audit_imports=("ArenaProofs",),
            theorem_refs=[f"ArenaProof.{name}" for name in THEOREMS],
            module_name="ArenaProof", prefix="holdfast-arena-placement-",
        )
        if axioms:
            raise ValueError(f"unexpected assumptions: {axioms}")

    def call(self, name: str, *args: int | bool) -> int | bool:
        _, function = self.engine.functions[name]
        inputs = {}
        for (param, typ), value in zip(function.parameters, args, strict=True):
            if type(value) is not (bool if typ == "bool" else int) or value < 0:
                raise ValueError(f"invalid input for {name}.{param.text}")
            inputs[param.text] = pure._Static(typ, value)
        self.engine.static_work = pure.MAX_STATIC_WORK
        return self.engine._evaluate_block(function.body, inputs, 0).value


@dataclass(frozen=True)
class Slot:
    name: str
    offset: int
    size: int
    start: int
    limit: int
    alias_of: str | None
    delta: int

    @property
    def family(self) -> str:
        return self.alias_of or self.name


@dataclass(frozen=True)
class Layout:
    pool: str
    capacity: int
    slots: tuple[Slot, ...]
    assumptions: tuple[str, ...]


def _fields(raw: object, required: str, optional: str = "") -> dict[str, object]:
    if not isinstance(raw, dict) or not set(required.split()) <= raw.keys():
        raise ValueError(f"required fields: {required}")
    if extra := raw.keys() - set(required.split()) - set(optional.split()):
        raise ValueError(f"unsupported fields: {extra}")
    return cast("dict[str, object]", raw)


def _name(raw: object) -> str:
    if not isinstance(raw, str) or not raw.strip():
        raise ValueError("expected a nonempty string")
    raw.encode("utf-8")
    return raw


def _number(raw: object) -> int:
    if type(raw) is not int or not 0 <= raw <= MAX_VALUE:
        raise ValueError("expected integer from zero through 2^63 - 1")
    return raw


def _array(raw: object, size: int | None = None) -> list[object]:
    if not isinstance(raw, list) or (size is not None and len(raw) != size):
        raise ValueError("expected array" if size is None else f"expected {size} item(s)")
    return cast("list[object]", raw)


def check(engine: Checker, instance: object, placement: object) -> Layout:
    """Decode the supported instance and apply the HoldFast predicates to every slot and pair."""
    data = _fields(instance, "name pools buffers", "assumptions conflicts")
    _name(data["name"])
    assumptions = tuple(_name(x) for x in _array(data.get("assumptions", [])))
    pool = _fields(_array(data["pools"], 1)[0], "id capacity", "reserved")
    _array(pool.get("reserved", []), 0)
    pool_id, capacity = _name(pool["id"]), _number(pool["capacity"])
    buffers = _array(data["buffers"])
    if not 1 <= len(buffers) <= MAX_SLOTS:
        raise ValueError(f"expected between 1 and {MAX_SLOTS} buffers")
    offsets: dict[str, int] = {}
    for raw in _array(placement, len(buffers)):
        row = _fields(raw, "id pool offset")
        name = _name(row["id"])
        if name in offsets or row["pool"] != pool_id:
            raise ValueError(f"duplicate placement or wrong pool for {name}")
        offsets[name] = _number(row["offset"])

    slots: dict[str, Slot] = {}
    for raw in buffers:
        row = _fields(raw, "id size allowed_pools intervals",
                      "alignment alias_of alias_offset fixed_offset fixed_pool")
        name = _name(row["id"])
        if name in slots or name not in offsets:
            raise ValueError(f"duplicate buffer or missing placement for {name}")
        offset = offsets[name]
        if row["allowed_pools"] != [pool_id] or row.get("fixed_pool") not in (None, pool_id):
            raise ValueError(f"illegal pool for {name}")
        if row.get("fixed_offset") is not None and _number(row["fixed_offset"]) != offset:
            raise ValueError(f"fixed offset mismatch for {name}")
        start, limit = map(_number, _array(_array(row["intervals"], 1)[0], 2))
        size, align = _number(row["size"]), _number(row.get("alignment", 1))
        if not engine.call("Extent", capacity, offset, size, align, start, limit):
            raise ValueError(f"invalid extent, lifetime or alignment for {name}")
        parent = None if row.get("alias_of") is None else _name(row["alias_of"])
        slots[name] = Slot(name, offset, size, start, limit, parent, _number(row.get("alias_offset", 0)))

    for slot in slots.values():
        if slot.alias_of is None:
            if slot.delta:
                raise ValueError(f"alias offset without root for {slot.name}")
            continue
        root = slots.get(slot.alias_of)
        if root is None or root.alias_of is not None or not engine.call(
                "Alias", root.offset, root.size, slot.delta, slot.offset, slot.size):
            raise ValueError(f"invalid direct alias for {slot.name}")

    edges = set()
    for raw in _array(data.get("conflicts", [])):
        left, right = map(_name, _array(raw, 2))
        if left == right or left not in slots or right not in slots:
            raise ValueError("conflict needs two distinct known buffers")
        edges.add(frozenset((left, right)))
    for a, b in combinations(slots.values(), 2):
        conflict = frozenset((a.name, b.name)) in edges
        if not engine.call("Pair", a.family == b.family, conflict,
                           a.offset, a.size, a.start, a.limit, b.offset, b.size, b.start, b.limit):
            raise ValueError(f"placement conflict between {a.name} and {b.name}")
    return Layout(pool_id, capacity, tuple(slots.values()), assumptions)


def _unique(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON key")
    return result


def _read(path: Path) -> tuple[object, str]:
    with path.open("rb") as stream:
        data = read_bounded(stream, MAX_BYTES)
    if len(data) > MAX_BYTES:
        raise ValueError("JSON input exceeds 1 MiB")
    return json.loads(data.decode("utf-8"), object_pairs_hook=_unique), sha256_bytes(data)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check a bounded ArenaPlan layout using HoldFast and Rocq.")
    parser.add_argument("instance", type=Path)
    parser.add_argument("placement", type=Path, help="JSON array of id, pool and offset rows")
    parser.add_argument("--emit-header", type=Path, help="create a freestanding C11 consumer")
    args = parser.parse_args(argv)
    try:
        instance, instance_hash = _read(args.instance)
        placement, placement_hash = _read(args.placement)
        engine = Checker()
        layout = check(engine, instance, placement)
        engine.replay()
        report = {
            "status": "checked feasible", "pool": layout.pool, "capacity": layout.capacity,
            "slots": [s.name for s in layout.slots], "assumptions": layout.assumptions,
            "instance_sha256": instance_hash, "placement_sha256": placement_hash,
            "checker_sha256": sha256_bytes(engine.source), "proofs_sha256": sha256_bytes(engine.proofs),
            "theorems": THEOREMS,
        }
        if args.emit_header is not None:
            header = arena_consumer.emit(engine.module, layout).encode()
            with args.emit_header.open("xb") as out:
                out.write(header)
            report["header_sha256"] = sha256_bytes(header)
    except (HoldFastError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"placement refused: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(report, sort_keys=True))
    return 0
