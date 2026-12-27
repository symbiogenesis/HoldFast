# SPDX-License-Identifier: Apache-2.0
"""Reconstruct the selected Linux compiler and prover's user-space runtime."""

import os
import re
import shutil
import sys
from pathlib import Path

from toolchain import native_runtime, packet_trace, proofenv, trace_runtime
from toolchain.native_runtime import resolve_native_dependencies

MAX_ROOTS = 512


def _bytecode_interpreter(executable: Path) -> Path:
    with executable.open("rb") as stream:
        line = stream.readline(4096)
    if not line.startswith(b"#!/") or not line.endswith(b"\n"):
        raise ValueError("missing bytecode interpreter")
    return Path(os.fsdecode(line[2:-1]))


def identity(parser: Path, prover_files: dict[str, str], proof_directory: Path) -> str:
    """Bind Python, the actual switch lookup and every selected native dependency."""
    if sys.platform != "linux":
        raise ValueError("packet runtime identity requires Linux")
    opam = shutil.which("opam")
    if opam is None:
        raise ValueError("packet proof switch is unavailable")
    raw = native_runtime.run([opam, "exec", "--switch", proofenv.ROCQ_SWITCH, "--", "/usr/bin/env", "-0"],
                             directory=proof_directory)
    environment = dict(os.fsdecode(item).split("=", 1) for item in raw.split(b"\0") if item)
    prefix = Path(environment.get("OPAM_SWITCH_PREFIX", ""))
    if not prefix.is_absolute():
        raise ValueError("packet proof switch has no absolute prefix")
    rocq = prefix / "bin" / "rocq"
    checker = prefix / "bin" / "rocqchk"
    for executable in (rocq, checker):
        actual = shutil.which(executable.name, path=environment.get("PATH"))
        if actual is None or not executable.samefile(actual):
            raise ValueError("packet prover dispatch escaped the proof switch")
    worker_dir = prefix / "lib/rocq-runtime"
    bytecode = {worker_dir / "rocqworker_with_drop", worker_dir / "rocqworker.byte"}
    roots = {rocq, checker, worker_dir / "rocqworker"}
    roots.update(_bytecode_interpreter(path) for path in bytecode)
    libraries = {prefix / "lib"}
    libraries.update(Path(entry) for entry in environment.get("CAML_LD_LIBRARY_PATH", "").split(":") if entry)
    for library_root in libraries:
        if not library_root.is_absolute() or not library_root.is_dir():
            raise ValueError("unavailable native plugin library directory")
        for candidate in library_root.rglob("*"):
            if candidate.is_symlink() and candidate.is_dir():
                raise ValueError("native plugin search contains a directory alias")
            if candidate.suffix == ".cmxs" or re.search(r"\.so(?:\.[0-9]+)*$", candidate.name):
                roots.add(candidate)
    roots.update(Path(name) for name in prover_files if name.endswith(".cmxs") or re.search(r"\.so(?:\.[0-9]+)*$", name))
    if len(roots) > MAX_ROOTS:
        raise ValueError("packet runtime native roots exceed the inventory limit")
    _, default_loader = native_runtime.read_elf_loader_info(rocq)
    if default_loader is None:
        raise ValueError("packet prover has no selected native loader")
    files = {str(path): path for path in bytecode}
    files["/etc/ld.so.cache"] = Path("/etc/ld.so.cache")
    host = resolve_native_dependencies({parser}, default_loader, dict(os.environ), files, directory=parser.parent)
    dispatch = resolve_native_dependencies({Path(opam)}, default_loader, dict(os.environ), files, directory=proof_directory)
    switch = resolve_native_dependencies(roots, default_loader, environment, files, directory=proof_directory)
    lookup_inputs = {key: value for key, value in environment.items()
                     if key.startswith(("LD_", "OCAML", "CAML_", "COQ", "ROCQ"))}
    descriptor = {"python": trace_runtime.identity(), "flags": str(sys.flags), "sys_path": sys.path,
                  "kernel": os.uname().release, "native": trace_runtime.file_identity(files),
                  "host_images": host, "dispatch_images": dispatch, "switch_images": switch, "lookup": lookup_inputs}
    return packet_trace.digest(descriptor)
