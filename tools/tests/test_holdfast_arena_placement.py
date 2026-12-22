# SPDX-License-Identifier: Apache-2.0
"""Check [arena layouts](../../docs/assurance/arena-placement.md) and exclusive byte access."""

import json
import os
import subprocess
import sys
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import arena_placement as ap


def _proofs() -> None:
    engine = ap.Checker()
    engine.replay()
    # A weaker bound must invalidate the actual translation's proof.
    engine.gallina = engine.gallina.replace("Nat.ltb v_index v_size", "Nat.leb v_index v_size")
    with raises((ValueError, RuntimeError, subprocess.CalledProcessError)):
        engine.replay()


def _buffer(name: str, size: int, start: int, limit: int, **fields: object) -> dict[str, object]:
    return {"id": name, "size": size, "intervals": [[start, limit]], "allowed_pools": ["arena"], **fields}


def _instance(*buffers: dict[str, object], **fields: object) -> dict[str, object]:
    return {"name": "trial", "pools": [{"id": "arena", "capacity": 12}],
            "buffers": list(buffers), **fields}


def _rows(**offsets: int) -> list[dict[str, object]]:
    return [{"id": name, "offset": offset, "pool": "arena"} for name, offset in offsets.items()]


def _differential() -> None:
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
    oracle = os.environ.get("HOLDFAST_ARENAPLAN")
    with TemporaryDirectory() as tmp:
        spec = Path(tmp) / "input.json"
        candidate = Path(tmp) / "candidate.json"
        for i, (instance, placement, expected) in enumerate(trials):
            try:
                ap.check(engine, instance, placement)
            except ValueError:
                accepted = False
            else:
                accepted = True
            ensure(accepted == expected, f"unexpected placement decision in case {i}")
            if oracle is not None:
                spec.write_text(json.dumps(instance), encoding="utf-8")
                candidate.write_text(json.dumps(placement), encoding="utf-8")
                run = subprocess.run(
                    [sys.executable, "-B", "-m", "arenaplan", "check", "--instance", str(spec),
                     "--candidate", str(candidate), "--json"],
                    cwd=oracle, capture_output=True, timeout=30, check=False,
                )
                evidence = json.loads(run.stdout)["evidence"]
                ensure(run.returncode in (0, 1, 2) and (run.returncode == 0) == accepted
                       and (evidence["status"] == "checked feasible") == accepted,
                       f"ArenaPlan disagreed on case {i}: {evidence}")


def _controls() -> None:
    engine = ap.Checker()
    row = _buffer("a", 6, 0, 3)
    for item in (
        {**row, "alignment": False}, {**row, "alignment": 0},
        {**row, "size": 0}, {**row, "size": -1}, {**row, "size": ap.MAX_VALUE + 1},
        {**row, "intervals": []}, {**row, "intervals": [[0, 3], [4, 5]]},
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
    with TemporaryDirectory() as tmp, patch("sys.stdout", new=StringIO()) as out, patch("sys.stderr", new=StringIO()):
        directory = Path(tmp)
        spec, header = directory / "input.json", directory / "plan.h"
        placement = ap.ROOT / "examples/arena_placement.json"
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
        Case("layout decisions with optional ArenaPlan differential", _differential, lane="toolchain"),
        Case("bounded input, unsupported constraints and malformed rows", _controls, lane="toolchain"),
        Case("generated C11 exclusive consumer and refusal paths", _consumer, lane="toolchain"),
    ]
