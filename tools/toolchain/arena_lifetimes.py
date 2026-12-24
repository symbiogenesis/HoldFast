# SPDX-License-Identifier: Apache-2.0
"""Export [bounded lifetime contracts](../../docs/assurance/arena-lifetimes.md) after kernel replay."""

import argparse
import json
import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import toolchain as pure
from toolchain import rocq_cache, solver_ledger, source_file
from toolchain.hashing import sha256_bytes

_MODEL = Path(__file__).resolve().parents[1] / "rocq" / "arena_lifetimes.v"
_MAX_BYTES = 4096  # Cap unary naturals used in the concrete kernel checks.
_EVENTS = ("Idle", "Access", "Submit", "Cancel", "Release")
_FREE, _PENDING, _CANCELLED = range(3)


@dataclass(frozen=True)
class _Row:
    size: int
    alignment: int
    first: int
    stop: int

    def buffer(self, slot: int) -> dict[str, object]:
        return {"id": f"b{slot}", "size": self.size, "alignment": self.alignment,
                "allowed_pools": ["arena"], "intervals": [[self.first, self.stop]]}


def _lifetime(event: Callable[[int, int], int], scenarios: int, ticks: int) -> tuple[int, int]:
    """Compute a conservative hull. The Rocq checker independently replays all scenarios."""
    first, stop = ticks, 0
    for scenario in range(scenarios):
        grant = _FREE
        for tick in range(ticks):
            action = event(scenario, tick)
            if action or grant != _FREE:
                first, stop = min(first, tick), max(stop, tick + 1)
            match action:
                case 0:
                    continue
                case 1 if grant == _FREE:
                    continue
                case 2 if grant == _FREE:
                    grant = _PENDING
                case 3 if grant == _PENDING:
                    grant = _CANCELLED
                case 4 if grant != _FREE:
                    grant = _FREE
                case _:
                    raise ValueError(f"scenario {scenario} tick {tick}: invalid event {action} for grant {grant}")
        if grant != _FREE:
            raise ValueError(f"scenario {scenario} exits with an outstanding device grant")
    if not stop:
        raise ValueError("unused buffer has no lifetime")
    return first, stop


def _bounded(name: str, value: int, limit: int) -> int:
    if not 1 <= value <= limit:
        raise ValueError(f"{name} must be in 1..{limit}")
    return value


def _project(source: bytes) -> tuple[pure.Translation, int, tuple[_Row, ...]]:
    """Share one static evaluation budget across every branch, tick and row."""
    compiler = pure._Elaborator()
    translation = pure._translate(source, pure.parse_module(source), elaborator=compiler)

    def constant(name: str) -> int:
        local = compiler.constants.get(name)
        if local is None or local.static is None or local.value_type != "Nat":
            raise ValueError(f"expected a Nat constant named {name}")
        return local.static.value

    def call(name: str, *arguments: int) -> int:
        entry = compiler.functions.get(name)
        if entry is None:
            raise ValueError(f"missing {name}")
        function = entry[1]
        if (function.result != "Nat" or len(function.parameters) != len(arguments)
                or any(kind != "Nat" for _, kind in function.parameters)):
            raise ValueError(f"{name} must take {len(arguments)} Nat arguments and return Nat")
        bindings = {param.text: pure._StaticValue("Nat", arg)
                    for (param, _), arg in zip(function.parameters, arguments, strict=True)}
        return compiler._evaluate_block(function.body, bindings, 0).value

    buffers = _bounded("Buffers", constant("Buffers"), 64)
    scenarios = _bounded("Scenarios", constant("Scenarios"), 64)
    ticks = _bounded("Ticks", constant("Ticks"), 256)
    capacity = _bounded("Capacity", constant("Capacity"), _MAX_BYTES)
    for code, name in enumerate(_EVENTS):
        if constant(name) != code:
            raise ValueError(f"{name} must equal {code}")

    def row(slot: int) -> _Row:
        size = _bounded("Size", call("Size", slot), capacity)
        alignment = _bounded("Alignment", call("Alignment", slot), _MAX_BYTES)
        start, end = _lifetime(lambda p, t: call("Event", slot, p, t), scenarios, ticks)
        return _Row(size, alignment, start, end)

    return translation, capacity, tuple(row(slot) for slot in range(buffers))


def _verify(translation: pure.Translation, capacity: int, rows: tuple[_Row, ...]) -> None:
    """Check the exact emitted event function against the rows used for JSON publication."""
    literals = "; ".join(f"row {r.size} {r.alignment} {r.first} {r.stop}" for r in rows)
    claim = f"""
Require Import arena_lifetimes.
From Stdlib Require Import Lists.List.
Import ListNotations ArenaCoverage {pure.gallina_module_name(translation.module)}.

Definition exported_rows := [{literals}].

Theorem exported_lifetimes :
  represents c_Buffers c_Scenarios c_Ticks c_Capacity
    f_Size f_Alignment f_Event {capacity} exported_rows /\\
  preserves_conflicts c_Buffers c_Scenarios c_Ticks f_Event exported_rows.
Proof. apply coverage_sound. reflexivity. Qed.
"""
    model = _MODEL.read_text(encoding="utf-8")
    witness = translation.gallina + claim
    for unit in (model, witness):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("arena lifetime checks require closed proofs")
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("arena_lifetimes.v", model.encode()), ("ArenaWitness.v", witness.encode())],
            audit_imports=("ArenaWitness",), theorem_refs=("exported_lifetimes",),
            module_name="ArenaWitness", prefix="holdfast-lifetimes-",
        )
    except subprocess.CalledProcessError as error:
        raise ValueError(f"lifetime replay failed: {error.stderr}") from error
    if axioms:
        raise ValueError("unexpected kernel assumptions in lifetime replay")


def extract(source: bytes) -> dict[str, object]:
    """Return an ordinary, single-pool ArenaPlan instance or refuse the entire export."""
    translation, capacity, rows = _project(source)
    _verify(translation, capacity, rows)
    return {"name": translation.module, "pools": [{"id": "arena", "capacity": capacity}],
            "buffers": [row.buffer(i) for i, row in enumerate(rows)],
            "assumptions": [f"HoldFast event contract SHA256 {sha256_bytes(source)}",
                            "The event contract covers every execution and release implies quiescence."]}


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args(argv)
    try:
        source = source_file.read_source(args.source)
        instance = extract(source.data)
        source_file.ensure_unchanged(source)
    except (OSError, ValueError, RuntimeError, pure.HoldFastError, subprocess.SubprocessError) as error:
        print(f"arena-lifetimes: {error}", file=sys.stderr)
        return 1
    print(json.dumps(instance, sort_keys=True, indent=2))
    return 0
