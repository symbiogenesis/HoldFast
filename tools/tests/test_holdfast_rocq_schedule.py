# SPDX-License-Identifier: Apache-2.0
"""Exercise the [Rocq support scheduler](../toolchain/rocq_cache.py#_schedule_units)."""

import subprocess
import tempfile
import threading
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import rocq_cache


def _priority() -> None:
    order = ("Short", "Root", "Left", "Right", "Join", "Busy")
    sizes = (12, 1, 5, 4, 10, 15)
    sources = {name: bytes(size) for name, size in zip(order, sizes, strict=True)}
    deps = {"Short": (), "Root": (), "Left": ("Root",), "Right": ("Root",),
            "Join": ("Left", "Right"), "Busy": ()}
    first = threading.Barrier(2, timeout=10)
    joined = threading.Event()
    calls: list[str] = []

    def run(name: str) -> None:
        calls.append(name)
        if name in ("Busy", "Root"):
            first.wait()
        if name == "Busy":
            ensure(joined.wait(10), "the other worker stalled while a child was ready")
        if name == "Join":
            joined.set()

    rocq_cache._schedule_units(order, sources, deps, run, 2)
    ensure(set(calls[:2]) == {"Root", "Busy"} and calls[2:] == ["Left", "Right", "Short", "Join"],
           f"ready units missed the critical path or joined too early: {calls}")


def _failure_order() -> None:
    units = [
        ("Child.v", b"Require Import Base.\n"),
        ("HeavyFail.v", b" " * 128),
        ("Heavy.v", b" " * 96),
        ("Medium.v", b" " * 64),
        ("Base.v", b"Definition base := 1.\n"),
        ("Blocked.v", b"Require Import HeavyFail.\n"),
    ]

    def check(workers: int) -> None:
        calls: list[str] = []
        overlap = threading.Barrier(2, timeout=10)

        def compile_unit(_compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
            calls.append(name)
            if workers > 1 and name in ("HeavyFail.v", "Heavy.v"):
                overlap.wait()
            if name == "Child.v":
                ensure((directory / "Base.vo").is_file(), "compiled child without its prerequisite")
            if name in ("Child.v", "HeavyFail.v"):
                return subprocess.CompletedProcess(["rocq"], 1, "", f"failed {name}")
            (directory / Path(name).with_suffix(".vo")).write_bytes(b"ok")
            return subprocess.CompletedProcess(["rocq"], 0, "", "")

        with (tempfile.TemporaryDirectory(prefix="holdfast-rocq-order-") as tmp,
              patch.object(rocq_cache, "inner_worker_budget", return_value=workers),
              raises(RuntimeError, msg="lost the first compile error") as failure):
            root = Path(tmp)
            rocq_cache.materialize_units(root, units, compiler=["rocq", "c"], cache_dir=root / "cache",
                                         compiler_digest="c" * 64, compile_fn=compile_unit)
        ensure(str(failure.exception) == "Rocq compilation of Child.v failed: failed Child.v" and "Blocked.v" not in calls,
               f"{workers} workers changed the serial refusal or ran a blocked unit: {calls}, {failure.exception}")

    for workers in (1, 2, 4):
        check(workers)


def _kernel_join() -> None:
    units = [
        ("First.v", b"Definition one := 1.\n"),
        ("Second.v", b"Definition two := 2.\n"),
        ("Total.v", b"Require Import First Second.\nTheorem sum_ok : one + two = 3. Proof. reflexivity. Qed.\n"),
    ]
    with (tempfile.TemporaryDirectory(prefix="holdfast-rocq-diamond-") as tmp,
          patch.object(rocq_cache, "support_cache_root", return_value=Path(tmp))):
        for workers in (2, 1):
            with patch.object(rocq_cache, "inner_worker_budget", return_value=workers):
                axioms, _, _ = rocq_cache.verify_gallina_units(
                    units, audit_imports=("Total",), theorem_refs=("Total.sum_ok",), module_name="Total",
                )
            ensure(not axioms, f"unexpected assumptions after the join: {axioms}")


def cases() -> list[Case]:
    return [
        Case("bounded support workers prioritize ready critical paths", _priority),
        Case("parallel support failures agree with serial dependency order", _failure_order),
        Case("cold parallel and warm serial proof joins pass the kernel", _kernel_join, lane="toolchain"),
    ]
