# SPDX-License-Identifier: Apache-2.0
"""Reuse a complete local behavioral run for tests with reviewed input closures."""

import json
import os
import re
import sys
from dataclasses import dataclass
from pathlib import Path

from toolchain import corpus, trace_runtime
from toolchain.atomic import publish_report
from toolchain.hashing import file_sha256_many, read_bounded
from toolchain.jsonutil import exceeds_nesting, json_digest, unique_object

_FORMAT = "holdfast-test-baseline-v1"
_DIGEST = re.compile(r"[0-9a-f]{64}\Z")
_SHARED = (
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


def _runtime_identity() -> str:
    if bool(os.environ.get("PYTHONPATH")):
        raise ValueError("additional Python import paths are outside the locked environment")
    files = trace_runtime.installation_files()
    files["python-executable"] = Path(sys.executable)
    return json_digest({
        "files": trace_runtime.file_identity(files),
        "version": sys.version,
        "flags": repr(sys.flags),
        "path": sys.path,
        "cwd": str(Path.cwd()),
        "python_env": {name: value for name, value in os.environ.items() if name.startswith("PYTHON")},
    })


def _regular_tracked(root: Path, name: str, tracked: frozenset[str]) -> bool:
    path = root / name
    return name in tracked and path.is_file() and path.resolve() == path


def capture(root: Path, names: list[str], lanes: frozenset[str], profile: str) -> Snapshot | None:
    """Read current working-tree bytes, refusing unresolved or untracked shared inputs."""
    try:
        root = root.resolve()
        index = corpus.read_index(root)
        source = set(_SHARED)
        source.update(path for path in index.files if path.startswith("tools/toolchain/"))
        source.update(path.relative_to(root).as_posix() for path in (root / "tools").glob("*.py"))
        for directory in (root / "tools" / "toolchain", root / "tools" / "tests"):
            if any(path.relative_to(root).as_posix() not in index.indexed for path in directory.rglob("*.py")):
                return None
        if not all(_regular_tracked(root, path, index.indexed) for path in source):
            return None
        modules: dict[str, tuple[str, ...]] = {}
        for name in names:
            if name in _MODULE_INPUTS:
                paths = (f"tools/tests/{name}.py", *_MODULE_INPUTS[name])
                if all(_regular_tracked(root, path, index.indexed) for path in paths):
                    modules[name] = paths
        digests = file_sha256_many([root / path for path in sorted(source.union(*modules.values()))])
        return Snapshot(
            json_digest({"runtime": _runtime_identity(), "lanes": sorted(lanes), "profile": profile,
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
