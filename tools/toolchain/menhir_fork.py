# SPDX-License-Identifier: Apache-2.0
"""Acquire and build the pinned [Menhir fork](../../THIRD-PARTY.md#development-parser-generator)."""

import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

from . import proofenv
from .atomic import atomic_path, write_report
from .hashing import file_sha256, read_bounded, sha256_bytes

SOURCE_REVISION = "48584ba907991fedd139fe450b2ca3b15e4d132c"
SOURCE_URL = "https://github.com/symbiogenesis/Menhir.git"
SOURCE_DIRECTORY = f"Menhir-{SOURCE_REVISION}"
ARCHIVE_SHA512 = (
    "9042564a1deb390e7814632e0eb723cbde2794bdb07c5d5732f08bb30d8f7c4245"
    "c150bad8c6e896942329709307d2e989c7a509f896fa23551482cf71fd7ea9"
)
MAX_ARCHIVE_BYTES = 8 * 1024 * 1024
GENERATOR_VERSION = "unreleased"
GENERATOR_TARGET = "executable/stage2/main.exe"
GENERATOR_BINARY = Path(SOURCE_DIRECTORY) / "_build/default" / GENERATOR_TARGET

_TIMEOUT = 600
_LOCK_PATH = "tools/opam/menhir.lock"
_BUILD_TOOLS = ("dune", "ocamlc", "ocamllex", "ocamlopt", "ocamlrun")
_ARCHIVE_EXCLUSIONS = ("releases", "benchmarks", "test", "www")


def locked_versions(root: Path) -> dict[str, str]:
    """Identify the Dune and OCaml versions in the generator build switch."""
    lock = (root / _LOCK_PATH).read_text(encoding="utf-8")
    dune = set(re.findall(r'"dune\.([^"\s]+)"', lock))
    ocaml = set(re.findall(r'"ocaml-base-compiler\.([^"\s]+)"', lock))
    if len(dune) != 1:
        raise ValueError("Menhir lock must pin one Dune version")
    if ocaml != {proofenv.MENHIR_OCAML_VERSION}:
        raise ValueError(f"Menhir lock must pin ocaml-base-compiler {proofenv.MENHIR_OCAML_VERSION}")
    return {"dune": dune.pop(), "ocaml-base-compiler": proofenv.MENHIR_OCAML_VERSION}


def _cache_root() -> Path:
    directory = proofenv.build_root() / "holdfast-menhir-fork"
    kind = proofenv.filesystem(directory)
    if kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS or not kind:
        raise ValueError(f"Menhir fork cache needs a persistent native filesystem: {directory} ({kind})")
    directory.mkdir(parents=True, exist_ok=True)
    if directory.is_symlink():
        raise ValueError(f"Menhir fork cache directory cannot be a symlink: {directory}")
    return directory


def _read_verified(path: Path) -> bytes:
    with path.open("rb") as stream:
        data = read_bounded(stream, MAX_ARCHIVE_BYTES)
    if len(data) > MAX_ARCHIVE_BYTES or hashlib.sha512(data).hexdigest() != ARCHIVE_SHA512:
        raise ValueError(f"Menhir archive digest differs from the pinned fork archive: {path}")
    return data


def _run(arguments: list[str], directory: Path, *, environ: dict[str, str] | None = None) -> str:
    try:
        result = subprocess.run(arguments, cwd=directory, env=environ, capture_output=True,
                                encoding="utf-8", errors="replace", timeout=_TIMEOUT, check=False)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"{arguments[0]} exceeded {_TIMEOUT} seconds") from error
    if result.returncode:
        detail = (result.stderr or result.stdout).strip()
        raise RuntimeError(f"{arguments[0]} exited {result.returncode}: {detail[-3000:]}")
    return result.stdout.strip()


def _fetch_archive(cache: Path) -> bytes:
    with tempfile.TemporaryDirectory(prefix="source-", dir=cache) as directory:
        checkout = Path(directory)
        archive = checkout / "menhir.tar"
        _run(["git", "init", "--bare", "--quiet"], checkout)
        credentials = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "never"}
        try:
            _run(["git", "fetch", "--depth=1", "--no-tags", SOURCE_URL, SOURCE_REVISION],
                 checkout, environ=credentials)
        except RuntimeError as error:
            raise RuntimeError("could not fetch pinned Menhir fork. Configure Git access or supply --archive") from error
        _run(["git", "-c", "tar.umask=0000", "-c", "core.autocrlf=false", "-c", "core.eol=lf",
              "archive", "--format=tar", "--output", str(archive), "--prefix", f"{SOURCE_DIRECTORY}/",
              SOURCE_REVISION, "--", ".", *(f":(exclude){name}" for name in _ARCHIVE_EXCLUSIONS)], checkout)
        return _read_verified(archive)


def read_archive(path: Path | None = None) -> bytes:
    """Authenticate an explicit tar and cache it, or acquire the pinned tar on demand."""
    from filelock import FileLock

    supplied = _read_verified(path) if path is not None else None
    cache = _cache_root()
    cached = cache / f"{SOURCE_DIRECTORY}.tar"
    if supplied is None and cached.is_file():
        return _read_verified(cached)
    with FileLock(cache / "source.lock", timeout=_TIMEOUT):
        if supplied is None and cached.is_file():
            return _read_verified(cached)
        source = supplied if supplied is not None else _fetch_archive(cache)
        with atomic_path(cached) as pending:
            pending.write_bytes(source)
        return source


def _build_inputs(root: Path, bin_dir: Path) -> dict[str, str]:
    return {
        "source_revision": SOURCE_REVISION,
        "source_url": SOURCE_URL,
        "archive_sha512": ARCHIVE_SHA512,
        "build_recipe_sha256": file_sha256(Path(__file__)),
        "lock_sha256": file_sha256(root / _LOCK_PATH),
        "switch": proofenv.MENHIR_SWITCH,
        "switch_bin": str(bin_dir),
        **{f"{tool}_sha256": file_sha256(bin_dir / tool) for tool in _BUILD_TOOLS},
    }


def _cached_generator(directory: Path, inputs: dict[str, str]) -> Path:
    executable = directory / "menhir"
    report = directory / "receipt.json"
    if (directory.is_symlink() or report.is_symlink() or executable.is_symlink()
            or not executable.is_file() or not os.access(executable, os.X_OK)):
        raise ValueError(f"Menhir generator cache entry is incomplete: {directory}")
    try:
        with report.open("rb") as stream:
            data = read_bounded(stream, 16_384)
        receipt = json.loads(data) if len(data) <= 16_384 else None
    except (OSError, ValueError) as error:
        raise ValueError(f"Menhir generator cache receipt is unreadable: {report}") from error
    expected = {"inputs": inputs, "generator_sha256": file_sha256(executable)}
    if receipt != expected:
        raise ValueError(f"Menhir generator cache receipt differs from its inputs or executable: {directory}")
    return executable


def ensure_generator(root: Path) -> Path:
    """Return the authenticated fork generator for the locked native switch."""
    from filelock import FileLock

    versions = locked_versions(root)
    bin_dir = proofenv.switch_bin(proofenv.MENHIR_SWITCH)
    if bin_dir is None:
        install = proofenv.install_line(proofenv.MENHIR_SWITCH, "menhir.lock")
        raise RuntimeError(f"the locked Menhir build switch is missing. Install it with {install}")
    inputs = _build_inputs(root, bin_dir)
    key = sha256_bytes(json.dumps(inputs, sort_keys=True).encode("utf-8"))
    cache = _cache_root()
    directory = cache / key
    if directory.exists() or directory.is_symlink():
        return _cached_generator(directory, inputs)
    with FileLock(cache / f"{key}.lock", timeout=_TIMEOUT):
        if directory.exists() or directory.is_symlink():
            return _cached_generator(directory, inputs)
        _build_generator(root, bin_dir, versions, inputs, cache, directory)
    return _cached_generator(directory, inputs)


def _build_generator(root: Path, bin_dir: Path, versions: dict[str, str], inputs: dict[str, str],
                     cache: Path, directory: Path) -> None:
    archive = read_archive()
    opam = ["opam", "exec", "--switch", proofenv.MENHIR_SWITCH, "--"]
    if (_run([*opam, str(bin_dir / "dune"), "--version"], root) != versions["dune"]
            or _run([*opam, str(bin_dir / "ocamlc"), "-version"], root) != versions["ocaml-base-compiler"]):
        raise ValueError("Menhir fork build tools differ from the locked versions")
    with tempfile.TemporaryDirectory(prefix="build-", dir=cache) as temporary:
        stage = Path(temporary)
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as bundle:
            bundle.extractall(stage, filter="data")
        source = stage / SOURCE_DIRECTORY
        _run([*opam, str(bin_dir / "dune"), "build", "--profile", "release", "--display", "quiet",
              GENERATOR_TARGET], source)
        generator = stage / GENERATOR_BINARY
        if _run([str(generator), "--version"], source) != f"menhir, version {GENERATOR_VERSION}":
            raise ValueError("Menhir fork generator has the wrong version")
        if _build_inputs(root, bin_dir) != inputs:
            raise ValueError("Menhir fork build inputs changed during the build")
        product = stage / "product"
        product.mkdir()
        executable = product / "menhir"
        shutil.copy2(generator, executable)
        shutil.copyfile(source / "LICENSE", product / "LICENSE.generator")
        write_report(product / "receipt.json", {"inputs": inputs, "generator_sha256": file_sha256(executable)})
        product.rename(directory)
