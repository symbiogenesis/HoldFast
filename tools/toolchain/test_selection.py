# SPDX-License-Identifier: Apache-2.0
"""Reuse a complete local behavioral run for tests with reviewed input closures."""

import json
import os
import re
import stat
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from cheriasm import pin
from toolchain import corpus, hashing, markguard_pin, trace_runtime
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256_many, read_bounded
from toolchain.jsonutil import exceeds_nesting, json_digest, unique_object

_FORMAT = "holdfast-test-baseline-v1"
_DIGEST = re.compile(r"[0-9a-f]{64}\Z")
TOOL_PACKAGES = ("toolchain", "cheriasm")
FANOUT_DATA = ("tools/gitfanout-pin.json", "tools/gitfanout_bootstrap.py")
ASSEMBLY_DATA = ("tools/cheriasm-pin.json", "tools/generated/dialect-table.json")
LICENSING_DATA = (markguard_pin.MANIFEST, "licensing.toml", "REUSE.toml", "COPYRIGHT.md")
PYTHON_PACKAGES = (*TOOL_PACKAGES, "tests")
SHARED_FILES = (
    "tools/run.py", "tools/pyproject.toml", "tools/uv.lock",
    "tools/tests/__init__.py", "tools/tests/harness.py",
)
# Every listed module is deterministic and uses no live host tools. List other
# test modules it imports here. Compiler sources are conservatively shared.
_MODULE_INPUTS: dict[str, tuple[str, ...]] = {
    "test_estimates": (),
    "test_holdfast_elaborate": (),
    "test_holdfast_elaboration_protocol": ("tools/tests/test_holdfast_elaborate.py",),
    "test_holdfast_lsp_safety": (),
    "test_validate": (),
}


@dataclass(frozen=True)
class Inputs:
    """One checkout and Python inventory, shared only within one side of a test run."""

    root: Path
    index: corpus.Index
    runtime_files: str
    assembler_files: frozenset[str]


@dataclass(frozen=True)
class Snapshot:
    context: str
    modules: dict[str, str]


@dataclass(frozen=True)
class Decision:
    name: str
    run: bool
    reason: str


def baseline_path(root: Path, *, slow: bool, require_toolchain: bool) -> Path:
    profile = "slow" if slow else "default"
    required = "-required" if require_toolchain else ""
    return root / "out" / "test-baselines" / f"{sys.platform}-{profile}{required}.json"


def _runtime_files() -> str:
    files = trace_runtime.installation_files()
    files["python-executable"] = Path(sys.executable)
    return trace_runtime.file_identity(files)


def _scan_py_files(directory: Path) -> list[str]:
    if not directory.is_dir():
        return []
    found: list[str] = []
    pending = [directory]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    pending.append(Path(entry.path))
                elif entry.name.endswith(".py"):
                    found.append(entry.path)
    return found


def observe(root: Path) -> Inputs | None:
    """Accept only tracked or pin-verified Python modules for both reuse policies."""
    if os.environ.get("PYTHONPATH", ""):
        return None
    try:
        root = root.resolve()
        index = corpus.read_index(root)
        prefix_len = len(f"{root}{os.sep}")
        assembler_files: frozenset[str] = frozenset()
        for package in PYTHON_PACKAGES:
            if package == "cheriasm" and "tools/cheriasm-pin.json" in index.indexed:
                assembler_files = frozenset(path.relative_to(root).as_posix()
                                            for path in pin.verified_paths(root / "tools"))
                continue
            for path in _scan_py_files(root / "tools" / package):
                if path[prefix_len:].replace(os.sep, "/") not in index.indexed:
                    return None
        return Inputs(root, index, _runtime_files(), assembler_files)
    except (OSError, RuntimeError, ValueError):
        return None


def _is_regular_file(path: Path) -> bool:
    try:
        return stat.S_ISREG(os.lstat(path).st_mode)
    except OSError:
        return False


def _regular_tracked_set(root: Path, names: Iterable[str], tracked: frozenset[str]) -> set[str]:
    candidates = [name for name in dict.fromkeys(names) if name in tracked]
    parents = hashing.probe_many(
        ((root / name).parent for name in candidates), lambda path: path.is_dir() and path.resolve() == path)
    checking = (name for name in candidates if parents[(root / name).parent])
    files = hashing.probe_many(checking, lambda name: _is_regular_file(root / name))
    return {name for name, ok in files.items() if ok}


def capture(inputs: Inputs | None, names: list[str], lanes: frozenset[str], profile: str) -> Snapshot | None:
    """Read current working-tree bytes, refusing unresolved or untracked shared inputs."""
    if inputs is None:
        return None
    root, index = inputs.root, inputs.index
    try:
        source = set(SHARED_FILES + FANOUT_DATA)
        prefixes = tuple(f"tools/{package}/" for package in TOOL_PACKAGES)
        source.update(path for path in index.files
                      if path.startswith(prefixes) or path in ASSEMBLY_DATA or path in LICENSING_DATA)
        with os.scandir(root / "tools") as entries:
            source.update(f"tools/{entry.name}" for entry in entries if entry.name.endswith(".py") and entry.is_file())
        candidate_modules = {name: (f"tools/tests/{name}.py", *_MODULE_INPUTS[name])
                             for name in names if name in _MODULE_INPUTS}
        all_candidates = set(source).union(*candidate_modules.values())
        valid = _regular_tracked_set(root, all_candidates, index.indexed)
        if not source <= valid:
            return None
        modules = {name: paths for name, paths in candidate_modules.items() if all(path in valid for path in paths)}
        digests = file_sha256_many([root / path for path in sorted(source.union(*modules.values()))])
        runtime = json_digest({
            "files": inputs.runtime_files,
            "version": sys.version,
            "flags": repr(sys.flags),
            "path": sys.path,
            "cwd": str(Path.cwd()),
            "python_env": {name: value for name, value in os.environ.items() if name.startswith("PYTHON")},
        })
        return Snapshot(
            json_digest({"runtime": runtime, "lanes": sorted(lanes), "profile": profile,
                         "files": {path: digests[root / path] for path in source}}),
            {name: json_digest({path: digests[root / path] for path in paths}) for name, paths in modules.items()},
        )
    except (OSError, RuntimeError, ValueError):
        return None


def load(path: Path) -> Snapshot | None:
    """Reject malformed or incomplete local baseline records."""
    try:
        with path.open("rb") as file:
            raw = read_bounded(file, 65_536)
        if len(raw) > 65_536 or exceeds_nesting(raw, 8):
            return None
        record: object = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (OSError, ValueError, RecursionError):
        return None
    if not isinstance(record, dict) or set(record) != {"format", "context", "modules"}:
        return None
    context, modules = record["context"], record["modules"]
    if (record["format"] != _FORMAT or not isinstance(context, str) or not _DIGEST.fullmatch(context)
            or not isinstance(modules, dict) or any(name not in _MODULE_INPUTS or not isinstance(digest, str)
                                                   or not _DIGEST.fullmatch(digest) for name, digest in modules.items())):
        return None
    return Snapshot(context, modules)


def save(path: Path, snapshot: Snapshot, passed: set[str]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    publish_report(path, {"format": _FORMAT, "context": snapshot.context,
                          "modules": {name: digest for name, digest in snapshot.modules.items() if name in passed}})


def select(names: list[str], current: Snapshot | None, baseline: Snapshot | None) -> list[Decision]:
    if baseline is None:
        reason = "no usable complete passing baseline"
    elif current is None:
        reason = "current inputs could not be bound"
    elif current.context != baseline.context:
        reason = "shared inputs or execution context changed"
    else:
        decisions: list[Decision] = []
        for name in names:
            if name not in current.modules:
                decisions.append(Decision(name, True, "no tracked deterministic input closure"))
            elif current.modules[name] != baseline.modules.get(name):
                decisions.append(Decision(name, True, "module inputs changed or had no passing baseline"))
            else:
                decisions.append(Decision(name, False, "tracked inputs match the passing baseline"))
        return decisions
    return [Decision(name, True, reason) for name in names]
