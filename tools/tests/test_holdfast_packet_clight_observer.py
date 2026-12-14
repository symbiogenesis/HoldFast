# SPDX-License-Identifier: Apache-2.0
"""Refusal and source isolation checks for the [Q39 observer](../toolchain/packet_clight_observer.py)."""

import os
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import packet_clight_observer as observer
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

_GRAPH = (
    b"driver/Driver.cmx : driver/TypedScalarDriver.cmx\n"
    b"driver/TypedScalarDriver.cmx : \\\n  lib/Expr.cmx lib/Expr.cmi\n"
    b"lib/Expr.cmx : lib/Expr.cmi\n"
    b"lib/Expr.cmi :\n"
)
_DRIVER = b"let compile p = Compiler.print_Clight p.ir; lower p.ir\n"
_PILOT = b"let observe (_ : Clight.program) = ()\n"


def _private_sources() -> None:
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        work = root / "private"
        work.mkdir()
        inputs = {"lib/Expr.ml": b"implementation", "lib/Expr.mli": b"interface",
                  "driver/TypedScalarDriver.ml": _DRIVER, "driver/Driver.ml": b"main", "compcert.ini": b"config"}
        for name, raw in inputs.items():
            (root / name).parent.mkdir(exist_ok=True)
            (root / name).write_bytes(raw)
        closure = json_digest({name: sha256_bytes(raw) for name, raw in inputs.items()})
        (root / ".depend.extr").write_bytes(_GRAPH)
        (root / "Makefile").write_bytes(b"unreviewed")
        (root / "lib/Expr.cmi").write_bytes(b"stale")
        with (patch.object(observer, "_DEPEND", sha256_bytes(_GRAPH)), patch.object(observer, "_SOURCES", closure)):
            order, digest = observer._stage(work, root, _PILOT)
            ensure(order == ["lib/Expr.mli", "lib/Expr.ml", "driver/PacketObserver.ml",
                             "driver/TypedScalarDriver.ml", "driver/Driver.ml"], "wrong bytecode compilation order")
            expected = b"let compile p = PacketObserver.observe p.ir;\n  Compiler.print_Clight p.ir; lower p.ir\n"
            ensure((work / "driver/TypedScalarDriver.ml").read_bytes() == expected
                   and digest == sha256_bytes(expected), "observer did not see the exact printed program")
            ensure((root / "driver/TypedScalarDriver.ml").read_bytes() == _DRIVER, "modified the producer")
            ensure((work / "driver/PacketObserver.ml").read_bytes() == _PILOT, "changed observer")
            ensure({p.relative_to(work).as_posix() for p in work.rglob("*") if p.is_file()}
                   == {*order, "compcert.ini"}, "staged a stale build input")
            for name, data in inputs.items():
                (root / name).write_bytes(data + b"!")
                with raises(ValueError, msg=f"modified pinned {name}"):
                    observer._stage(work, root, _PILOT)
                (root / name).write_bytes(data)
            (root / ".depend.extr").write_bytes(_GRAPH.replace(b"lib/Expr.cmx", b"../other.cmx"))
            with raises(ValueError, msg="unreviewed build dependency"):
                observer._stage(work, root, _PILOT)


def _reject_unreviewed_tools() -> None:
    with tempfile.TemporaryDirectory() as temp, patch.object(observer.subprocess, "run") as launch:
        root = Path(temp)
        work = root / "private"
        work.mkdir()
        (root / "ccomp").write_bytes(b"other compiler")
        with raises(ValueError, msg="substituted Q39 executable"):
            observer.build(work, root / "ccomp", _PILOT)
        with (patch.object(observer.packet_clight, "_CCOMP", sha256_bytes(b"other compiler")),
              patch.object(observer, "_stage") as stage):
            (work / "Clight.cmi").write_bytes(b"stale")
            with raises(ValueError, msg="stale object in build directory"):
                observer.build(work, root / "ccomp", _PILOT)
            stage.assert_not_called()
        launch.assert_not_called()


def _switch() -> None:
    with tempfile.TemporaryDirectory() as temp, patch.dict(os.environ, {"HOLDFAST_Q39_SWITCH": temp}):
        root = Path(temp)
        work = root / "private"
        inputs = {"bin/ocamlc.opt": b"compiler", "lib/ocaml/unix.cma": b"library", "lib/menhirLib/X.cmi": b"interface"}
        for name, raw in inputs.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(raw)
        digest = json_digest({name: sha256_bytes(data) for name, data in inputs.items()})
        (root / "lib/menhirLib/unix.cma").write_bytes(b"shadow")
        with (patch.object(observer, "_TOOL_FILES", tuple(inputs)[:2]), patch.object(observer, "_TOOLS", digest)):
            ensure(observer._switch(work) == root.resolve(), "wrong OCaml switch")
            ensure((work / "ocaml/unix.cma").read_bytes() == b"library", "unexpected archive shadowed a library")
            for name, data in inputs.items():
                (root / name).write_bytes(data + b"!")
                with raises(ValueError, msg=f"unreviewed switch input {name}"):
                    observer._switch(work)
                (root / name).write_bytes(data)


def cases() -> list[Case]:
    return [
        Case("Clight observer stages the sealed sources and keeps the original driver intact", _private_sources),
        Case("Clight observer refuses an unreviewed compiler or dirty build directory", _reject_unreviewed_tools),
        Case("Clight observer checks tool identities and excludes shadow archives", _switch),
    ]
