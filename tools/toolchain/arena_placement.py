# SPDX-License-Identifier: Apache-2.0
"""Independent bounded check and exclusive consumer for [arena layouts](../../docs/assurance/arena-placement.md)."""

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
from typing import cast

import toolchain as pure
from toolchain import arena_consumer, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError, Module, Name, trivia_end
from toolchain.hashing import read_bounded, sha256_bytes

ROOT = Path(__file__).resolve().parents[2]
MAX_BYTES = 1024 * 1024
MAX_SLOTS = 64
MAX_POOLS = 64
MAX_INTERVALS = 64
MAX_RESERVED = 64
EXPANDED_PLACEMENT = True
MAX_VALUE = (1 << 63) - 1
THEOREMS = ("extent_spec", "reservation_spec", "available_spec", "alias_spec", "family_spec",
            "pair_spec", "no_shared_byte", "pool_pair_spec", "intervals_spec",
            "claim_spec", "current_spec", "address_spec", "release_and_reuse")


def _checker_module(source: bytes) -> Module:
    """Parse the library predicates with the [single-name grammar](../../docs/tooling/pure-prototype.md#source-fragment)."""
    start = trivia_end(source, 0)
    name = "Core.ArenaPlacement"
    header = f"module {name};".encode()
    if not source.startswith(header, start):
        raise ValueError(f"expected the {name} module declaration")
    # Keep byte positions and all declarations intact. Restore the qualified name before translation.
    local = source[:start] + header.replace(b".", b"_") + source[start + len(header):]
    parsed = pure.parse_module(local)
    return Module(Name(name, parsed.name.site), parsed.declarations)


class Checker:
    """Elaborate once. Each call uses the checked body and its own evaluation budget."""

    def __init__(self, root: Path = ROOT) -> None:
        self.source = (root / "stdlib/core/arena-placement/ArenaPlacement.hf").read_bytes()
        self.module = _checker_module(self.source)
        self.engine = pure._Elaborator()
        self.gallina = pure._translate(self.source, self.module, elaborator=self.engine).gallina
        self.proofs = (root / "tools/rocq/arena_placement.v").read_bytes()

    def replay(self) -> None:
        for unit in (self.gallina, self.proofs.decode("utf-8")):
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
            inputs[param.text] = pure._StaticValue(typ, value)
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

    def for_consumer(self) -> Layout:
        return self


@dataclass(frozen=True)
class Pool:
    name: str
    capacity: int
    reserved: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Allocation:
    name: str
    pool: str
    offset: int
    size: int
    intervals: tuple[tuple[int, int], ...]
    alias_of: str | None
    delta: int

    @property
    def family(self) -> str:
        return self.alias_of or self.name


@dataclass(frozen=True)
class ExpandedLayout:
    """Keep the complete placement separate from the single-array C representation."""

    pools: tuple[Pool, ...]
    slots: tuple[Allocation, ...]
    assumptions: tuple[str, ...]

    def for_consumer(self) -> Layout:
        raise ValueError("C emission requires one unreserved pool and one interval per buffer")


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


def _spans(raw: object, remaining: int) -> tuple[tuple[int, int], ...]:
    rows = _array(raw)
    if len(rows) > remaining:
        raise ValueError("too many lifetime intervals or reserved spans")
    spans = []
    for row in rows:
        first, limit = map(_number, _array(row, 2))
        spans.append((first, limit))
    return tuple(spans)


def _pools(engine: Checker, raw: object) -> dict[str, Pool]:
    rows = _array(raw)
    if not 1 <= len(rows) <= MAX_POOLS:
        raise ValueError(f"expected between 1 and {MAX_POOLS} pools")
    pools: dict[str, Pool] = {}
    remaining = MAX_RESERVED
    for item in rows:
        row = _fields(item, "id capacity", "reserved")
        name, capacity = _name(row["id"]), _number(row["capacity"])
        if name in pools:
            raise ValueError(f"duplicate pool {name}")
        reserved = _spans(row.get("reserved", []), remaining)
        remaining -= len(reserved)
        for first, limit in reserved:
            if not engine.call("Reservation", capacity, first, limit):
                raise ValueError(f"invalid reserved span in {name}")
        pools[name] = Pool(name, capacity, reserved)
    return pools


def check(engine: Checker, instance: object, placement: object) -> Layout | ExpandedLayout:
    """Decode the supported instance and apply the HoldFast predicates to every slot and pair."""
    data = _fields(instance, "name pools buffers", "assumptions conflicts")
    _name(data["name"])
    assumptions = tuple(_name(x) for x in _array(data.get("assumptions", [])))
    pools = _pools(engine, data["pools"])
    buffers = _array(data["buffers"])
    if not 1 <= len(buffers) <= MAX_SLOTS:
        raise ValueError(f"expected between 1 and {MAX_SLOTS} buffers")
    positions: dict[str, tuple[str, int]] = {}
    for raw in _array(placement, len(buffers)):
        row = _fields(raw, "id pool offset")
        name = _name(row["id"])
        pool_id = _name(row["pool"])
        if name in positions or pool_id not in pools:
            raise ValueError(f"duplicate placement or wrong pool for {name}")
        positions[name] = (pool_id, _number(row["offset"]))

    slots: dict[str, Allocation] = {}
    remaining = MAX_INTERVALS
    for raw in buffers:
        row = _fields(raw, "id size allowed_pools intervals",
                      "alignment alias_of alias_offset fixed_offset fixed_pool")
        name = _name(row["id"])
        if name in slots or name not in positions:
            raise ValueError(f"duplicate buffer or missing placement for {name}")
        pool_id, offset = positions[name]
        pool = pools[pool_id]
        allowed = [_name(item) for item in _array(row["allowed_pools"])]
        if len(set(allowed)) != len(allowed) or not set(allowed) <= pools.keys():
            raise ValueError(f"duplicate or unknown allowed pool for {name}")
        if pool_id not in allowed or row.get("fixed_pool") not in (None, pool_id):
            raise ValueError(f"illegal pool for {name}")
        if row.get("fixed_offset") is not None and _number(row["fixed_offset"]) != offset:
            raise ValueError(f"fixed offset mismatch for {name}")
        intervals = _spans(row["intervals"], remaining)
        remaining -= len(intervals)
        if not intervals:
            raise ValueError(f"missing lifetime for {name}")
        size, align = _number(row["size"]), _number(row.get("alignment", 1))
        for start, limit in intervals:
            if not engine.call("Extent", pool.capacity, offset, size, align, start, limit):
                raise ValueError(f"invalid extent, lifetime or alignment for {name}")
        for first, limit in pool.reserved:
            if not engine.call("Available", offset, size, first, limit):
                raise ValueError(f"reserved bytes overlap {name}")
        parent = None if row.get("alias_of") is None else _name(row["alias_of"])
        slots[name] = Allocation(name, pool_id, offset, size, intervals, parent,
                                 _number(row.get("alias_offset", 0)))

    for slot in slots.values():
        if slot.alias_of is None:
            if slot.delta:
                raise ValueError(f"alias offset without root for {slot.name}")
            continue
        root = slots.get(slot.alias_of)
        if root is None or root.alias_of is not None or root.pool != slot.pool or not engine.call(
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
        for (s, t), (u, v) in product(a.intervals, b.intervals):
            if not engine.call("PoolPair", a.pool == b.pool, a.family == b.family, conflict,
                               a.offset, a.size, s, t, b.offset, b.size, u, v):
                raise ValueError(f"placement conflict between {a.name} and {b.name}")
    single = next(iter(pools.values()))
    if len(pools) != 1 or single.reserved or any(len(s.intervals) != 1 for s in slots.values()):
        return ExpandedLayout(tuple(pools.values()), tuple(slots.values()), assumptions)
    rows = tuple(Slot(s.name, s.offset, s.size, *s.intervals[0], s.alias_of, s.delta)
                 for s in slots.values())
    return Layout(single.name, single.capacity, rows, assumptions)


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
        report: dict[str, object] = {
            "status": "checked feasible",
            "slots": [s.name for s in layout.slots], "assumptions": layout.assumptions,
            "instance_sha256": instance_hash, "placement_sha256": placement_hash,
            "checker_sha256": sha256_bytes(engine.source), "proofs_sha256": sha256_bytes(engine.proofs),
            "theorems": THEOREMS,
        }
        if isinstance(layout, Layout):
            report.update(pool=layout.pool, capacity=layout.capacity)
        else:
            report["pools"] = [{"id": p.name, "capacity": p.capacity, "reserved": p.reserved}
                               for p in layout.pools]
            report["slot_pools"] = {s.name: s.pool for s in layout.slots}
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
