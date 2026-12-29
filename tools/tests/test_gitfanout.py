# SPDX-License-Identifier: Apache-2.0
"""Check the GitFanout pin, offline provisioning and cache integrity."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

import gitfanout_bootstrap as bootstrap
from tests.fanout_fixture import commit, committed_sandbox, git, refuses
from tests.harness import TOOLS, Case, ensure
from toolchain import git_source
from toolchain.checks import gitfanout_findings
from toolchain.fanout_api import manager
from toolchain.hashing import sha256_bytes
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


def _worktree_imports() -> None:
    probe = (
        "import sys; sys.path.insert(0, 'tools'); "
        "import toolchain.cli.worktree; "
        "print(*(name for name in sys.modules if name.startswith('gitfanout.')))"
    )
    result = subprocess.run(
        [sys.executable, "-I", "-S", "-B", "-c", probe], cwd=TOOLS.parent,
        env={**os.environ, "GITFANOUT_OFFLINE": "1"}, capture_output=True, text=True, check=True, timeout=30,
    )
    loaded = set(result.stdout.split())
    ensure("gitfanout.worktree" in loaded, "worktree did not load the shared command")
    ensure(loaded.isdisjoint({"gitfanout.manager", "gitfanout.native", "gitfanout.retire"}),
           f"worktree loaded batch modules: {loaded}")


def _exact_clone() -> None:
    with committed_sandbox({"subject": "fixture"}, configured=True) as (repo, _), tempfile.TemporaryDirectory() as tmp:
        revision = commit(repo, "pin")
        git(repo, "tag", "unwanted")
        commit(repo, "later")
        source = git_source.repository(repo.as_uri(), revision, Path(tmp))
        ensure(git(source, "rev-parse", "HEAD") == revision, "clone followed the current branch")
        ensure(git(source, "rev-parse", "--is-bare-repository") == "true", "clone made a checkout")
        ensure(git(source, "rev-list", "--count", "HEAD") == "1", "clone retained history")
        ensure(not git(source, "for-each-ref"), "clone retained unrelated refs")


def _provision() -> None:
    code = Path(manager.__file__).with_name("bootstrap.py").read_bytes()
    tracked = {
        ".gitattributes": "*.py text eol=lf\n",
        "src/gitfanout/__init__.py": "",
        "src/gitfanout/bootstrap.py": code.decode(),
    }
    with committed_sandbox(tracked) as (repo, revision), tempfile.TemporaryDirectory() as folder:
        root = Path(folder).resolve() / "consumer"
        pin = root / "tools" / "gitfanout-pin.json"
        pin.parent.mkdir(parents=True)
        data = {
            "repository": "https://github.com/symbiogenesis/GitFanout",
            "revision": revision,
            "files": {"__init__.py": sha256_bytes(b""), "bootstrap.py": sha256_bytes(code)},
        }
        pin.write_text(json.dumps(data), encoding="utf-8")
        changed = b"raise AssertionError('ran unverified code')\n"
        (repo / "src/gitfanout/bootstrap.py").write_bytes(changed)
        with patch.dict(os.environ, GITFANOUT_OFFLINE="1", GITFANOUT_REPO=""):
            refuses(lambda: bootstrap.prepare(root), "GITFANOUT_REPO")
            with patch.dict(os.environ, GITFANOUT_REPO=str(repo)):
                directory = bootstrap.prepare(root)
            shutil.copytree(repo, root.parent / "GitFanout")
            worker = root / ".worktrees" / "lane"
            (worker / "tools").mkdir(parents=True)
            shutil.copyfile(pin, worker / "tools" / pin.name)
            ensure(bootstrap.prepare(worker) == worker / "out" / "gitfanout" / revision,
                   "offline worker did not use the primary checkout's sibling clone")
        loader = directory / "gitfanout" / "bootstrap.py"
        ensure(loader.read_bytes() == code, "loader used uncommitted bytes")
        with patch("subprocess.run", side_effect=AssertionError("cache hit called Git")):
            ensure(bootstrap.prepare(root, offline=True) == directory, "cache was not reused")
            loader.write_bytes(changed)
            refuses(lambda: bootstrap.prepare(root), "loader differs")
            loader.write_bytes(code)
            (loader.parent / "__init__.py").write_bytes(changed)
            refuses(lambda: bootstrap.prepare(root), "package differs")
            pin.write_text(json.dumps({**data, "revision": "main"}), encoding="utf-8")
            refuses(lambda: bootstrap.prepare(root), "full GitFanout commit")


def cases() -> list[Case]:
    return [
        Case("GitFanout dependency and tracked inputs", _dependency),
        Case("GitFanout worktree imports only provisioning modules", _worktree_imports),
        Case("GitFanout shallow clone of the pinned commit", _exact_clone),
        Case("GitFanout committed blobs, offline reuse and tamper refusal", _provision),
    ]
