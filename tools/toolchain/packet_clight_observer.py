# SPDX-License-Identifier: Apache-2.0
"""Privately rebuild the [Q39 packet compiler](../README.md#packet-clight-additions) with a Clight observer."""

import os
import subprocess
from pathlib import Path
from typing import Final

from toolchain import packet_bundle, packet_clight, proofenv
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest

_DEPEND: Final = "3165e713345bba66bc23d68c2a2174e7e8f9ed7468239530ba6660a121c8860c"
_SOURCES: Final = "e591ad3529bc4dc7fa0ac1fdf4b7e7d3efa28bd0860bcf5a51acc229a5bca0bf"
_TOOLS: Final = "78352a1ad74a26caf8081a32efcea4db7309673835e363d823b548e9fbdb7a79"
_SWITCH: Final = "verifiedos-contained-compiler-9.3.0-ocaml-4.14.4"
_TOOL_FILES: Final = (
    "bin/ocamlc.opt", "bin/ocamlrun", "lib/ocaml/camlheader_ur", "lib/ocaml/stdlib.cma",
    "lib/ocaml/std_exit.cmo", "lib/ocaml/str.cma", "lib/ocaml/unix.cma",
    "lib/ocaml/stublibs/dllcamlstr.so", "lib/ocaml/stublibs/dllunix.so", "lib/menhirLib/menhirLib.cma",
)
_DRIVER: Final = "driver/TypedScalarDriver.ml"
_OBSERVER: Final = "driver/PacketObserver.ml"
_PRINT: Final = b"Compiler.print_Clight p.ir;"


def _read(root: Path, name: str, limit: int = 2 * 1024 * 1024) -> bytes:
    with packet_bundle.subject(root, name).open("rb") as stream:
        raw = read_bounded(stream, limit)
    if len(raw) > limit:
        raise ValueError(f"oversized Q39 compiler input {name}")
    return raw


def _order(root: Path) -> list[str]:
    """Use only the sealed dependency data. Follow implementation edges even for modules with interfaces."""
    raw = _read(root, ".depend.extr")
    if sha256_bytes(raw) != _DEPEND:
        raise ValueError("Q39 compiler dependency graph differs from the reviewed build")
    graph = {}
    for line in raw.decode("ascii").replace("\\\n", " ").splitlines():
        target, _, dependencies = line.partition(":")
        graph[target.strip()] = dependencies.split()
    sources: dict[str, None] = {}

    def visit(target: str) -> None:
        unit = Path(target)
        if unit.suffix == ".cmo":
            unit = unit.with_suffix(".cmx")
        source = unit.with_suffix(".mli" if unit.suffix == ".cmi" else ".ml").as_posix()
        if source not in sources:
            for dependency in graph[unit.as_posix()]:
                visit(dependency)
            sources[source] = None

    visit("driver/Driver.cmx")
    return list(sources)


def _stage(work: Path, root: Path, observer: bytes) -> tuple[list[str], str]:
    sources = _order(root)
    inputs = {name: _read(root, name) for name in [*sources, "compcert.ini"]}
    if json_digest({name: sha256_bytes(data) for name, data in inputs.items()}) != _SOURCES:
        raise ValueError("Q39 compiler sources or configuration differ from the reviewed build")
    driver = inputs[_DRIVER]
    if driver.count(_PRINT) != 1:
        raise ValueError("Q39 typed Clight print site is not unique")
    inputs[_DRIVER] = driver.replace(_PRINT, b"PacketObserver.observe p.ir;\n  " + _PRINT)
    inputs[_OBSERVER] = observer
    sources.insert(sources.index(_DRIVER), _OBSERVER)
    for name, data in inputs.items():
        path = work / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
    return sources, sha256_bytes(inputs[_DRIVER])


def _switch(work: Path) -> Path:
    """Require the reviewed Q39 OCaml binaries, bytecode libraries, interfaces and runtime stubs."""
    default = proofenv.build_root() / "q39-opam-root" / _SWITCH
    root = Path(os.environ.get("HOLDFAST_Q39_SWITCH", default)).resolve(strict=True)
    files = list(_TOOL_FILES)
    for folder in ("lib/ocaml", "lib/menhirLib"):
        files.extend(f"{folder}/{path.name}" for path in (root / folder).glob("*.cmi"))
    inputs = {}
    remaining = 32 * 1024 * 1024
    for name in files:
        inputs[name] = _read(root, name, remaining)
        remaining -= len(inputs[name])
    if json_digest({name: sha256_bytes(data) for name, data in inputs.items()}) != _TOOLS:
        raise ValueError("Q39 observer requires the reviewed OCaml switch")
    # Limit the include search to the selected archives and interfaces, even
    # if an unrelated archive shadows a standard library in another directory.
    library = work / "ocaml"
    library.mkdir(parents=True)
    for name, data in inputs.items():
        if name.startswith("lib/") and not name.endswith(".so"):
            (library / Path(name).name).write_bytes(data)
    return root


def build(work: Path, compiler: Path, observer: bytes) -> tuple[Path, dict[str, object]]:
    """Build from pinned source snapshots in an empty directory without running the supplied build system."""
    if any(work.iterdir()):
        raise ValueError("Q39 observer needs an empty build directory")
    if file_sha256(compiler) != packet_clight._CCOMP:
        raise ValueError("Q39 observer requires the reviewed compiler")
    sources, driver_sha = _stage(work, compiler.parent, observer)
    switch = _switch(work)
    if os.pathsep in str(switch) or any(char.isspace() for char in str(switch)):
        raise ValueError("Q39 switch needs a single runtime path without whitespace")
    stubs = str(switch / "lib/ocaml/stublibs")
    includes = [arg for folder in sorted({Path(name).parent.name for name in sources}) for arg in ("-I", folder)]
    command = [
        str(switch / "bin/ocamlc.opt"), "-strict-sequence", "-safe-string", "-w", "-a", *includes,
        "-use-runtime", str(switch / "bin/ocamlrun"), "-dllpath", stubs,
        "-o", "ccomp", "str.cma", "unix.cma", "menhirLib.cma", *sources,
    ]
    environment = {"LC_ALL": "C", "CAMLLIB": "ocaml", "CAML_LD_LIBRARY_PATH": stubs}
    result = subprocess.run(command, cwd=work, env=environment, timeout=180, capture_output=True, check=False)
    if result.returncode:
        raise ValueError(f"Q39 observer compilation failed: {result.stderr[-1800:].decode(errors='replace')}")
    binary = packet_bundle.subject(work, "ccomp")
    return binary, {
        "compiler_sha256": packet_clight._CCOMP, "dependency_graph_sha256": _DEPEND,
        "source_closure_sha256": _SOURCES, "ocaml_switch_sha256": _TOOLS,
        "observer_sha256": sha256_bytes(observer), "instrumented_driver_sha256": driver_sha,
        "command_sha256": json_digest(command), "instrumented_compiler_sha256": file_sha256(binary),
    }
