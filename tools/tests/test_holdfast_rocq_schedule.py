# SPDX-License-Identifier: Apache-2.0
"""Exercise the [Rocq support scheduler](../toolchain/rocq_cache.py#_schedule_units)."""

import subprocess
import threading
from collections.abc import Callable, Mapping
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from tests.test_holdfast_rocq_schedule_trial import _static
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
        ("Base.v", b"Definition base := 1.\n"),
        ("Child.v", b"Require Import Base.\n"),
        ("HeavyFail.v", b" " * 128),
        ("Heavy.v", b" " * 96),
        ("Medium.v", b" " * 64),
        ("Blocked.v", b"Require Import HeavyFail.\n"),
    ]

    def check(workers: int, *, static: bool = False) -> None:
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

        with (temporary_directory(prefix="holdfast-rocq-order-") as root,
              patch.object(rocq_cache, "inner_worker_budget", return_value=workers),
              patch.object(rocq_cache, "_schedule_units", _static if static else rocq_cache._schedule_units)):
            (root / "Base.vo").write_bytes(b"previous")
            with raises(RuntimeError, msg="lost the first compile error") as failure:
                rocq_cache.materialize_units(root, units, compiler=["rocq", "c"], cache_dir=root / "cache",
                                             compiler_digest="c" * 64, compile_fn=compile_unit)
            ensure({p.name: p.read_bytes() for p in root.glob("*.v*")} == {"Base.vo": b"previous"},
                   "failed closure published partial results")
        ensure(str(failure.exception) == "Rocq compilation of Child.v failed: failed Child.v" and "Blocked.v" not in calls,
               f"{workers} workers changed the serial refusal or ran a blocked unit: {calls}, {failure.exception}")

    for workers in (1, 2, 4):
        check(workers)
    check(2, static=True)
    with rocq_cache.bypass_cache():
        check(1)


def _publication() -> None:
    units = [("A.v", b"Require Import Prior."), ("B.v", b"Require Import A.")]

    def check(fault: str, *, serial: bool = False) -> None:
        with (temporary_directory(prefix="holdfast-rocq-publication-") as root,
              rocq_cache.bypass_cache() if serial else nullcontext()):
            external = root / "Prior.vo"
            external.write_bytes(b"initial")
            (root / "B.vo").write_bytes(b"old")

            def compile_one(compiler: list[str], stage: Path, name: str) -> subprocess.CompletedProcess[str]:
                ensure((stage / "Prior.vo").read_bytes() == b"initial", f"{name} missed transitive input")
                ensure(not (root / "A.vo").exists(), "published prerequisite before join")
                if name == "B.v" and fault == "external":
                    external.write_bytes(b"edited")
                if name != "B.v" or fault != "object":
                    (stage / Path(name).with_suffix(".vo")).write_bytes(b"ok")
                return subprocess.CompletedProcess(compiler, 0, "", "")

            def schedule(order: tuple[str, ...], _sources: Mapping[str, bytes],
                         _deps: Mapping[str, tuple[str, ...]], run: Callable[[str], None], _workers: int) -> None:
                first, second = order
                if fault == "early":
                    run(second)
                run(first)
                if fault == "duplicate":
                    run(first)
                if fault != "omit":
                    run(second)

            messages = {"early": "unfinished Rocq prerequisite", "duplicate": "duplicate Rocq completion",
                        "omit": "incomplete Rocq support build", "object": "produced no object",
                        "external": "changed Rocq prerequisite"}
            with patch.object(rocq_cache, "_schedule_units", schedule), raises(RuntimeError) as failure:
                rocq_cache.materialize_units(root, units, compiler=["rocq", "c"], cache_dir=root / "cache",
                                             compiler_digest="c" * 64, compile_fn=compile_one)
            ensure(messages[fault] in str(failure.exception), f"wrong {fault} refusal: {failure.exception}")
            ensure(not (root / "A.vo").exists() and (root / "B.vo").read_bytes() == b"old",
                   "failed assembly corrupted prior results")

    for fault in ("object", "external"):
        check(fault)
        check(fault, serial=True)
    if not rocq_cache.cache_disabled():
        for fault in ("early", "duplicate", "omit"):
            check(fault)


def _warm_join() -> None:
    if rocq_cache.cache_disabled():
        return
    units = [("Child.v", b"Require Import Base."), ("Base.v", b"Require Import Prior.")]
    calls: list[str] = []

    def compile_one(compiler: list[str], stage: Path, name: str) -> subprocess.CompletedProcess[str]:
        calls.append(name)
        src = "Prior.vo" if name == "Base.v" else "Base.vo"
        (stage / Path(name).with_suffix(".vo")).write_bytes((stage / src).read_bytes())
        (stage / Path(name).with_suffix(".glob")).write_bytes(b"symbols")
        (stage / src).write_bytes(b"modified private copy")
        return subprocess.CompletedProcess(compiler, 0, "", "")

    with temporary_directory(prefix="holdfast-rocq-warm-") as root:
        def build(step: str, external: bytes) -> None:
            dest = root / step
            dest.mkdir()
            (dest / "Prior.vo").write_bytes(external)
            hashes = rocq_cache.materialize_units(dest, units, compiler=["rocq", "c"], cache_dir=root / "cache",
                                                  compiler_digest="c" * 64, compile_fn=compile_one)
            ensure(list(hashes) == ["Child.v", "Base.v"] and (dest / "Child.vo").read_bytes() == external,
                   "changed order or stale transitive dependency")
            ensure((dest / "Base.vo").read_bytes() == external and (dest / "Child.glob").read_bytes() == b"symbols",
                   "private build changed another unit or dropped compiler artifacts")
            for receipt in (root / "cache").glob("*/receipt.json"):
                files = {f.name for f in receipt.parent.iterdir()}
                ensure(any(files == {"receipt.json", f"{stem}.v", f"{stem}.vo", f"{stem}.glob"}
                           for stem in ("Child", "Base")), f"cache retained build inputs: {files}")

        build("cold", b"before")
        with patch.object(rocq_cache, "_schedule_units", side_effect=AssertionError("scheduled a warm closure")):
            build("warm", b"before")
        build("edited", b"after")
        ensure(calls == ["Base.v", "Child.v"] * 2, f"wrong incremental work: {calls}")


def _kernel_join() -> None:
    units = [
        ("First.v", b"Definition one := 1.\n"),
        ("Second.v", b"Definition two := 2.\n"),
        ("Total.v", b"Require Import First Second.\nTheorem sum_ok : one + two = 3. Proof. reflexivity. Qed.\n"),
    ]
    with (temporary_directory(prefix="holdfast-rocq-diamond-") as tmp,
          patch.object(rocq_cache, "support_cache_root", return_value=tmp)):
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
        Case("missing, stale and unfinished support cannot publish a closure", _publication),
        Case("a warm support join skips workers until an external import changes", _warm_join),
        Case("cold parallel and warm serial proof joins pass the kernel", _kernel_join, lane="toolchain"),
    ]
