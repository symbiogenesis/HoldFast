# SPDX-License-Identifier: Apache-2.0
"""Install the offline HoldFast tools and create a working copy of the lookup lesson."""

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LAUNCHER = "tools/starter.py"
RECEIPT = "manifest.json"
COMMANDS = ("holdfast", "build-package", "lock-package", "packet-example", "lsp")
GUIDE = "examples/lookup/README.md"
TEMPLATE = "examples/lookup/holdfast.tests.template.toml"
ASSETS = (GUIDE, TEMPLATE, "examples/lookup/lookup.c")
LOCK = "examples/settings.lock.json"


def _unique(pairs: list[tuple[str, object]]) -> dict[str, object]:
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate entry in release manifest")
    return data


def _check_relative_path(name: str) -> None:
    if ("\\" in name or ":" in name or any(part in ("", ".", "..") for part in name.split("/"))
            or Path(name).anchor):
        raise ValueError(f"invalid release path: {name}")


def _inventory(raw: bytes, expected: str) -> tuple[dict[str, str], dict[str, str]]:
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError("release manifest differs from the supplied SHA-256")
    manifest = json.loads(raw, object_pairs_hook=_unique)
    if (manifest["format"] != "holdfast-release-closure-v2" or manifest["schema"] != 2
            or manifest["rocq_and_tcb"]["replay_rocq"] is not True):
        raise ValueError("installation requires a proof-replayed release bundle")
    files: dict[str, str] = {}
    for key, value in manifest["artifact_sha256"].items():
        if not isinstance(key, str) or not isinstance(value, str):
            raise TypeError("invalid release artifact entry")
        files[key] = value
    required = {LAUNCHER, "tools/run.py", "tools/pyproject.toml", "tools/uv.lock", "reference/index.html", LOCK}
    if not required.issubset(files):
        raise ValueError("incomplete starter inventory")
    for name in files:
        _check_relative_path(name)
    sources = manifest["categories"]["starter_sources"]
    if (not isinstance(sources, list) or not all(isinstance(path, str) and path in files for path in sources)
            or not {"holdfast-workspace.toml", *ASSETS}.issubset(sources)):
        raise ValueError("incomplete starter sources")
    return files, {name: files[name] for name in (*sources, LOCK)}


def _checked(source: Path, name: str, digest: str) -> bytes:
    path = source / name
    if path.resolve() != path or not path.is_file():
        raise ValueError(f"missing or aliased artifact: {name}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"artifact digest mismatch: {name}")
    return data


def project_path(name: str) -> str:
    """Place the verified suite beside the workspace manifest so all inputs are local."""
    return "holdfast.tests.toml" if name == TEMPLATE else name


def create_workspace_roots(folder: Path) -> None:
    """Create every root bound by the lesson lock, including those without lesson packages."""
    roots = tomllib.loads((folder / "holdfast-workspace.toml").read_text(encoding="utf-8")).get("roots")
    if not isinstance(roots, list) or not roots or not all(isinstance(root, str) for root in roots):
        raise ValueError("invalid lesson workspace roots")
    for root in roots:
        _check_relative_path(root)
        (folder / root).mkdir(parents=True, exist_ok=True)


def _publish(source: Path, destination: Path, files: dict[str, str], *, receipt: bytes | None = None) -> None:
    """Publish only the selected bytes into a fresh directory."""
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination already exists: {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        staged = Path(temporary) / "new"
        for name, digest in files.items():
            data = _checked(source, name, digest)
            path = staged / (name if receipt is not None else project_path(name))
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(data)
        if receipt is not None:
            with (staged / RECEIPT).open("xb") as output:
                output.write(receipt)
            (staged / "manifest.sha256").write_text(hashlib.sha256(receipt).hexdigest(), encoding="ascii")
        else:
            create_workspace_roots(staged)
        staged.rename(destination)


def _run(args: list[str]) -> int:
    if Path.cwd().resolve() != ROOT:
        raise ValueError("run the installed tools from the installation directory")
    if sys.platform == "win32":
        return subprocess.run(["wsl", "-u", "root", "-e", "python3", "-I", "-B", LAUNCHER, *args],
                              cwd=ROOT, check=False).returncode
    sys.path.insert(0, str(ROOT / "tools"))
    from toolchain import toolenv

    os.environ["UV_OFFLINE"] = "1"
    os.environ["GIT_ALLOW_PROTOCOL"] = ""
    os.environ.pop("PYTHONPATH", None)
    os.environ["PYTHONNOUSERSITE"] = "1"
    handler = "holdfast_parser"
    if args[0] == "holdfast":
        handler = "holdfast"
        args = args[1:]
        if not args or args[0] not in ("test", "verify"):
            raise ValueError("the installed holdfast command supports test and verify")
    elif args[0] == "lsp":
        handler = "holdfast_lsp"
        args = args[1:]
        if len(args) != 2:
            raise ValueError("lsp needs a workspace and its lock file")
        args = ["--package-diagnostics", "--package-definition", *args]
    probe = ("import sys; sys.path.insert(0, 'tools'); "
             f"from toolchain.cli import {handler}; raise SystemExit({handler}.main(sys.argv[1:]))")
    return toolenv.bootstrap(ROOT, args, probe=probe) or 0


def main(args: list[str]) -> int:
    project = tomllib.loads((ROOT / "tools/pyproject.toml").read_text(encoding="utf-8"))
    required = project["project"]["requires-python"]
    if required != f"=={platform.python_version()}":
        raise ValueError(f"this installation requires Python {required}")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("install", "verify", "new", *COMMANDS))
    parser.add_argument("arguments", nargs=argparse.REMAINDER)
    options = parser.parse_args(args)
    command, extra = options.command, options.arguments
    if command == "install":
        if len(extra) != 2:
            parser.error("install needs a new directory and the producer's manifest SHA-256")
        raw = (ROOT.parent / RECEIPT).read_bytes()
        files, _ = _inventory(raw, extra[1])
        _publish(ROOT, Path(extra[0]), files, receipt=raw)
        print(f"Installed {len(files)} verified artifacts in {extra[0]}")
        return 0
    raw = (ROOT / RECEIPT).read_bytes()
    files, lesson = _inventory(raw, (ROOT / "manifest.sha256").read_text(encoding="ascii"))
    if command == "verify":
        if extra:
            parser.error("verify takes no arguments")
        for path, digest in files.items():
            _checked(ROOT, path, digest)
        print(f"Verified {len(files)} installed artifacts")
    elif command == "new":
        if len(extra) != 1:
            parser.error("new needs a fresh directory")
        _publish(ROOT, Path(extra[0]), lesson)
        print(f"Open {extra[0]}/{GUIDE}")
    else:
        return _run(args)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"HoldFast starter: {error}")
