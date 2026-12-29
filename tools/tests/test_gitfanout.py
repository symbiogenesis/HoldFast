# SPDX-License-Identifier: Apache-2.0
"""Check the GitFanout pin, offline provisioning and cache integrity."""

import hashlib
import json
import tempfile
from pathlib import Path
from unittest.mock import patch

import gitfanout_bootstrap as bootstrap
from tests.fanout_fixture import committed_sandbox, refuses
from tests.harness import TOOLS, Case, ensure
from toolchain.checks import gitfanout_findings
from toolchain.fanout_api import manager
from toolchain.test_selection import FANOUT_DATA


def _dependency() -> None:
    cache = bootstrap.prepare(TOOLS.parent, offline=True)
    ensure(Path(manager.__file__) == cache / "gitfanout" / "manager.py",
           "fanout bypassed the verified cache")
    indexed = frozenset(FANOUT_DATA)
    ensure(not gitfanout_findings(TOOLS.parent, indexed), "reviewed GitFanout pin refused")
    for path in indexed:
        ensure(bool(gitfanout_findings(TOOLS.parent, indexed - {path})), f"missing {path} accepted")
    ensure(bool(gitfanout_findings(TOOLS.parent, indexed | {"tools/gitfanout/manager.py"})),
           "tracked package copy accepted")


def _provision() -> None:
    original = "VALUE = 1\n"
    source = "src/gitfanout/__init__.py"
    tracked = {source: original, "src/gitfanout/py.typed": "", ".gitattributes": "*.py text eol=lf\n"}
    with committed_sandbox(tracked) as (repo, revision), tempfile.TemporaryDirectory() as folder:
        root = Path(folder).resolve()
        pin = root / "tools" / "gitfanout-pin.json"
        pin.parent.mkdir()
        data = {
            "repository": "https://github.com/symbiogenesis/GitFanout",
            "revision": revision,
            "files": {"__init__.py": hashlib.sha256(original.encode()).hexdigest()},
        }
        pin.write_text(json.dumps(data), encoding="utf-8")
        (repo / source).write_text("uncommitted\n", encoding="utf-8")
        directory = bootstrap.prepare(root, repo, offline=True)
        module = directory / "gitfanout" / "__init__.py"
        ensure(module.read_bytes() == original.encode(), "loader used uncommitted bytes")
        with patch.object(bootstrap, "_git", side_effect=AssertionError("cache hit called Git")):
            ensure(bootstrap.prepare(root, offline=True) == directory, "cache was not reused")
            module.write_bytes(b"changed\n")
            refuses(lambda: bootstrap.prepare(root, offline=True), "differs")
            module.write_bytes(original.encode())
            (module.parent / "extra.py").touch()
            refuses(lambda: bootstrap.verify(root), "unexpected")
            pin.write_text(json.dumps({**data, "revision": "main"}), encoding="utf-8")
            refuses(lambda: bootstrap.prepare(root), "full GitFanout commit")


def cases() -> list[Case]:
    return [
        Case("GitFanout dependency and tracked inputs", _dependency),
        Case("GitFanout committed blobs, offline reuse and tamper refusal", _provision),
    ]
