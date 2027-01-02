# SPDX-License-Identifier: Apache-2.0
"""Check [arena layouts](../../docs/assurance/arena-placement.md) and exclusive byte access."""

import json
import os
import subprocess
from contextlib import nullcontext
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import arena_consumer, arena_lifetimes
from toolchain import arena_placement as ap
from toolchain.hashing import sha256_bytes


def _proofs() -> None:
    engine = ap.Checker()
    ensure(engine.module.name.text == "Core.ArenaPlacement" and sha256_bytes(engine.source) in engine.gallina,
           "placement proofs lost the library module or original source digest")
    with raises(ValueError):
        ap._checker_module(b"// module Core.ArenaPlacement;\n" + engine.source.replace(b"module Core.", b"module Other."))
    engine.replay()
    # Each weaker bound must invalidate the actual translation's proof.
    original = engine.gallina
    for old, new in (("Nat.ltb v_index v_size", "Nat.leb v_index v_size"),
                     ("Nat.leb v_limit v_offset", "Nat.leb v_first v_offset")):
        engine.gallina = original.replace(old, new)
        ensure(engine.gallina != original, f"missing bound {old}")
        with raises((ValueError, RuntimeError, subprocess.CalledProcessError)):
            engine.replay()


def _buffer(name: str, size: int, start: int, limit: int, **fields: object) -> dict[str, object]:
    return {"id": name, "size": size, "intervals": [[start, limit]], "allowed_pools": ["arena"], **fields}


def _instance(*buffers: dict[str, object], **fields: object) -> dict[str, object]:
    return {"name": "trial", "pools": [{"id": "arena", "capacity": 12}],
            "buffers": list(buffers), **fields}


def _rows(**offsets: int) -> list[dict[str, object]]:
    return [{"id": name, "offset": offset, "pool": "arena"} for name, offset in offsets.items()]


def _decisions() -> None:
    engine = ap.Checker()
    first = _buffer("a", 6, 0, 3, alignment=3)
    next_slot = _buffer("b", 4, 3, 5)
    alias = _buffer("c", 2, 1, 4, alias_of="a", alias_offset=2)
    ordinary = _instance(first, next_slot)
    aliases = _instance(alias, next_slot, first)
    conflict = _instance(first, next_slot, conflicts=[["b", "a"]])
    trials = (
        (ordinary, _rows(b=0, a=0), True),
        (ordinary, _rows(b=8, a=6), True),
        (ordinary, _rows(b=0, a=1), False),
        (ordinary, _rows(b=9, a=0), False),
        (ordinary, _rows(b=ap.MAX_VALUE, a=0), False),
        (ordinary, _rows(a=0), False),
        (ordinary, _rows(a=0) * 2, False),
        (ordinary, _rows(a=0, unknown=2), False),
        (conflict, _rows(a=0, b=0), False),
        (conflict, _rows(a=0, b=6), True),
        (aliases, _rows(a=0, b=4, c=2), True),
        (aliases, _rows(a=0, b=3, c=2), False),
        (aliases, _rows(a=0, b=5, c=1), False),
        (_instance(first, alias, conflicts=[["a", "c"]]), _rows(a=0, c=2), False),
        (_instance(first, {**alias, "alias_offset": 5}), _rows(a=0, c=5), False),
        (_instance(first, {**next_slot, "fixed_offset": 6}), _rows(a=0, b=5), False),
    )
    shared = json.loads((ap.ROOT / "tools/tests/fixtures/arena-placement-cases.json").read_bytes())
    expanded = [(group["instance"], rows, decision == "accepted")
                for group in shared for decision in ("accepted", "rejected")
                for rows in group[decision].values()]
    ensure(len(expanded) == 7 and sum(ok for _, _, ok in expanded) == 4,
           "missing shared arena placement decisions")
    for i, (instance, placement, expected) in enumerate((*trials, *expanded)):
        try:
            layout = ap.check(engine, instance, placement)
        except ValueError:
            accepted = False
        else:
            accepted = True
            if i >= len(trials):
                with raises(ValueError):
                    arena_consumer.emit(engine.module, layout)
        ensure(accepted == expected, f"unexpected placement decision in case {i}")


def _planner() -> None:
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "placement.json"
        checkout = os.environ.get("HOLDFAST_ARENAPLAN", "")
        args = [str(ap.ROOT / "examples/memory/ArenaLifetimes.hf"), "--plan", checkout or tmp, str(path)]
        for result in (None, (0,), (0, 0, 0), (1, 4, 0)):
            out = StringIO()
            with (patch.object(arena_lifetimes, "_place", return_value=result),
                  patch("sys.stdout", new=out), patch("sys.stderr", new=StringIO())):
                ensure(arena_lifetimes.main(args) == 1 and not out.getvalue() and not path.exists(),
                       f"published a rejected ArenaPlan result: {result}")

        out = StringIO()
        with (nullcontext() if checkout else patch.object(arena_lifetimes, "_place", return_value=(0, 4, 0)),
              patch("sys.stdout", new=out)):
            ensure(arena_lifetimes.main(args) == 0, "ArenaPlan example failed")
        rows = json.loads(path.read_bytes())
        ensure(rows == _rows(b0=0, b1=4, b2=0), "lost aligned reuse or input order")
        ap.check(ap.Checker(), json.loads(out.getvalue()), rows)
        with (patch.object(arena_lifetimes, "_place", return_value=(0, 4, 0)),
              patch("sys.stdout", new=StringIO()), patch("sys.stderr", new=StringIO())):
            ensure(arena_lifetimes.main(args) == 1 and json.loads(path.read_bytes()) == rows,
                   "replaced a prior placement")


def _controls() -> None:
    engine = ap.Checker()
    row = _buffer("a", 6, 0, 3)
    for item in (
        {**row, "alignment": False}, {**row, "alignment": 0},
        {**row, "size": 0}, {**row, "size": -1}, {**row, "size": ap.MAX_VALUE + 1},
        {**row, "intervals": []}, {**row, "intervals": [[0, 3], [4, 4]]},
        {**row, "ignored": 1}, {**row, "alias_of": "a"},
        {**row, "allowed_pools": ["outside"]},
    ):
        with raises(ValueError):
            ap.check(engine, _instance(item), _rows(a=0))

    slots = [_buffer(f"s{i}", 1, i, i + 1) for i in range(ap.MAX_SLOTS + 1)]
    rows = _rows(**{f"s{i}": 0 for i in range(len(slots))})
    ap.check(engine, _instance(*slots[:-1]), rows[:-1])
    with raises(ValueError):
        ap.check(engine, _instance(*slots), rows)
    for instance in (
        _instance(row, pools=[{"id": "arena", "capacity": 12, "reserved": [[1, 3]]}]),
        _instance(row, conflicts=[["a", "x"]]),
    ):
        with raises(ValueError):
            ap.check(engine, instance, _rows(a=0))
    with raises(ValueError):
        ap.check(engine, _instance(row), [{"id": "a", "pool": "arena", "offset": False}])


def _expanded() -> None:
    engine = ap.Checker()
    pools = [{"id": "arena", "capacity": 6, "reserved": [[2, 4]]}, {"id": "other", "capacity": 2}]
    a = _buffer("a", 2, 0, 1, intervals=[[0, 1], [3, 4]])
    b = _buffer("b", 2, 1, 3, intervals=[[1, 3], [4, 5]], allowed_pools=["arena", "other"])
    same = _rows(a=0, b=0)
    separate = [same[0], {**same[1], "pool": "other"}]
    layout = ap.check(engine, _instance(a, b, pools=pools), same)
    ensure(isinstance(layout, ap.ExpandedLayout), "expanded layout lost its constraints")
    with raises(ValueError):
        arena_consumer.emit(engine.module, layout)
    conflict = _instance(a, b, pools=pools, conflicts=[["a", "b"]])
    ap.check(engine, conflict, separate)
    with raises(ValueError):
        ap.check(engine, conflict, same)
    # The second lifetime of a intersects the first lifetime of b.
    with raises(ValueError):
        ap.check(engine, _instance(a, {**b, "intervals": [[1, 4], [4, 5]]}, pools=pools), same)
    alias = _instance(a, {**b, "alias_of": "a"}, pools=pools)
    ap.check(engine, alias, same)
    with raises(ValueError):
        ap.check(engine, alias, separate)
    for bad in ({"fixed_pool": "arena"}, {"fixed_offset": 1}, {"size": 3},
                {"allowed_pools": ["other", "other"]}, {"allowed_pools": ["other", "unknown"]}):
        with raises(ValueError):
            ap.check(engine, _instance(a, {**b, **bad}, pools=pools), separate)

    with temporary_directory() as tmp, patch("sys.stderr", new=StringIO()) as err:
        spec, candidate, header = (tmp / name for name in ("input.json", "rows.json", "plan.h"))
        spec.write_text(json.dumps(conflict), encoding="utf-8")
        candidate.write_text(json.dumps(separate), encoding="utf-8")
        args = [str(spec), str(candidate)]
        with patch("sys.stdout", new=StringIO()) as out:
            ensure(ap.main(args) == 0, "expanded CLI check failed")
            report = json.loads(out.getvalue())
            ensure(report["slot_pools"] == {"a": "arena", "b": "other"}, "lost slot pools")
            ensure(report["pools"][0] == pools[0], "lost reserved span")
        ensure(ap.main([*args, "--emit-header", str(header)]) == 1 and not header.exists()
               and "one unreserved pool" in err.getvalue(), "expanded C emission did not fail safely")


def _expanded_bounds() -> None:
    engine = ap.Checker()
    arena = {"id": "arena", "capacity": 2, "reserved": [[1, 2]]}
    other = {"id": "other", "capacity": 64}
    row = _buffer("a", 1, 0, 1)
    for pools in ([], [arena, arena], [arena, *({"id": str(i), "capacity": 0} for i in range(ap.MAX_POOLS))]):
        with raises(ValueError):
            ap.check(engine, _instance(row, pools=pools), _rows(a=0))
    for span in ([0, 0], [2, 1], [-1, 0], [0, 65], [False, 1]):
        with raises(ValueError):
            ap.check(engine, _instance(row, pools=[arena, {**other, "reserved": [span]}]), _rows(a=0))

    spans = [[i, i + 1] for i in range(64)]
    pools = [arena, {**other, "reserved": spans[1:]},
             *({"id": str(i), "capacity": 0} for i in range(ap.MAX_POOLS - 2))]
    many = _buffer("b", 1, 1, 2, intervals=spans[1:])
    ap.check(engine, _instance(row, many, pools=pools), _rows(a=0, b=0))
    with raises(ValueError):
        ap.check(engine, _instance(row, many, pools=[arena, {**other, "reserved": spans}]), _rows(a=0, b=0))
    with raises(ValueError):
        ap.check(engine, _instance(row, {**many, "intervals": [*spans[1:], [64, 65]]}), _rows(a=0, b=0))


_DRIVER = """
#include "plan.h"

static hf_arena arena = {0};
int main(void) {
    if (hf_arena_acquire(&arena, HF_AP_COUNT, 0) || hf_arena_acquire(&arena, 0, 5)) return 1;
    uint64_t first = hf_arena_acquire(&arena, 0, 1);
    if (!first || hf_arena_acquire(&arena, 1, 2) || hf_arena_release(&arena, 0)) return 2;
    if (!hf_arena_write(&arena, first, 3, 201) || hf_arena_write(&arena, first, 4, 1)) return 3;
    if (hf_arena_read(&arena, first, 3) != 201 || hf_arena_read(&arena, first, UINT64_MAX) != -1) return 4;
    if (!hf_arena_release(&arena, first) || hf_arena_release(&arena, first)) return 5;
    if (hf_arena_acquire(&arena, 0, 0) || hf_arena_write(&arena, first, 0, 0)) return 6;
    uint64_t second = hf_arena_acquire(&arena, 1, 2);
    if (second <= first || hf_arena_write(&arena, first, 0, 1) || hf_arena_release(&arena, first)) return 7;
    if (!hf_arena_write(&arena, second, 0, 88) || arena.bytes[4] != 88) return 8;
    if (!hf_arena_release(&arena, second)) return 9;
    uint64_t third = hf_arena_acquire(&arena, 2, 5);
    if (!third || hf_arena_read(&arena, first, 3) != -1 || !hf_arena_write(&arena, third, 3, 99)) return 10;
    if (arena.bytes[3] != 99 || arena.bytes[4] != 88 || !hf_arena_release(&arena, third)) return 11;
    arena.epoch = UINT64_MAX;
    if (hf_arena_acquire(&arena, 2, 5) || arena.holder != 0 || arena.epoch != UINT64_MAX) return 12;
    return 0;
}
"""


def _consumer() -> None:
    instance = _instance(_buffer("b0", 4, 0, 5, alignment=4), _buffer("b1", 3, 2, 4),
                         _buffer("b2", 4, 5, 6, alignment=4))
    with temporary_directory() as directory, patch("sys.stdout", new=StringIO()) as out, patch("sys.stderr", new=StringIO()):
        spec, header = directory / "input.json", directory / "plan.h"
        placement = ap.ROOT / "examples/memory/arena-placement.json"
        args = [str(spec), str(placement), "--emit-header", str(header)]
        spec.write_text('{"name":"bad","name":"bad"}', encoding="utf-8")
        ensure(ap.main(args) == 1 and not header.exists(), "duplicate JSON keys accepted")
        spec.write_text(json.dumps(instance), encoding="utf-8")
        ensure(ap.main(args) == 0, "header generation failed")
        report = json.loads(out.getvalue())
        ensure(report["slots"] == ["b0", "b1", "b2"], "wrong target ordering")
        ensure(ap.main(args) == 1, "overwrote existing consumer")
        driver = directory / "driver.c"
        driver.write_text(_DRIVER, encoding="utf-8")
        for opt in ("-O0", "-O2"):
            exe = directory / "check"
            subprocess.run(["cc", "-std=c11", "-ffreestanding", opt, "-Wall", "-Wextra", "-Werror",
                            str(driver), "-o", str(exe)], check=True, timeout=30)
            subprocess.run([str(exe)], check=True, timeout=30)


def cases() -> list[Case]:
    return [
        Case("placement and access proofs on emitted HoldFast", _proofs, lane="toolchain"),
        Case("independent decisions on simple and expanded layouts", _decisions, lane="toolchain"),
        Case("checked ArenaPlan offsets and refusal paths", _planner, lane="toolchain"),
        Case("bounded input, unsupported constraints and malformed rows", _controls, lane="toolchain"),
        Case("pool selection, lifetime unions and C refusal", _expanded, lane="toolchain"),
        Case("aggregate lifetime, reservation and pool limits", _expanded_bounds, lane="toolchain"),
        Case("generated C11 exclusive consumer and refusal paths", _consumer, lane="toolchain"),
    ]
