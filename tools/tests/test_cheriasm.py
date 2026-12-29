# SPDX-License-Identifier: Apache-2.0
"""Exercise the shared assembler in an isolated offline starter directory."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import checks, cheriasm_pin, release_closure

_PROBE = r"""
import sys
from pathlib import Path
sys.path.insert(0, "tools")
from toolchain import cheriasm_pin
cheriasm_pin.prepare(Path("tools"))
from toolchain import compiler_diff
refusals, elf, _, _ = compiler_diff.assemble_bytes(".text\nmain: ret\n", "starter")
if refusals or not elf.startswith(b"\x7fELF"):
    raise ValueError(f"starter did not assemble main: {refusals}")
"""


def _bootstrap() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-cheriasm-git-") as folder:
        root = Path(folder)
        source = root / "upstream"
        tools = root / "consumer/tools"
        (tools / "cheriasm/__pycache__").mkdir(parents=True)
        package = source / "src/cheriasm"
        shutil.copytree(TOOLS / "cheriasm", package, ignore=shutil.ignore_patterns("__pycache__"))

        def git(*args: str) -> str:
            return subprocess.check_output(["git", "-C", str(source), *args], text=True, timeout=30).strip()

        git("init", "--quiet")
        git("-c", "core.autocrlf=false", "add", "--chmod=-x", "src/cheriasm")
        git("-c", "user.name=HoldFast Test", "-c", "user.email=test@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "fixture")
        pin = json.loads((TOOLS / "cheriasm-pin.json").read_bytes())
        pin["revision"] = git("rev-parse", "HEAD")
        (tools / "cheriasm-pin.json").write_text(json.dumps(pin), encoding="utf-8")
        (package / "asm.py").write_bytes(b"dirty worktree\n")
        with patch.dict(os.environ, CHERIASM_REPO=str(source), CHERIASM_OFFLINE="1", GIT_DIR=str(tools / ".git")):
            ensure(cheriasm_pin.prepare(tools) == pin["revision"], "did not use the pinned Git blobs")
            with patch.object(cheriasm_pin, "_repository", side_effect=AssertionError("unexpected fetch")):
                ensure(cheriasm_pin.prepare(tools) == pin["revision"], "offline cache was not reusable")
                extra = tools / "cheriasm/unreviewed.py"
                extra.write_bytes(b"pass\n")
                with raises(ValueError, msg="accepted an extra assembler module"):
                    cheriasm_pin.prepare(tools)
                extra.unlink()
                (tools / "cheriasm/image.py").unlink()
                with raises(ValueError, msg="accepted a partial assembler"):
                    cheriasm_pin.prepare(tools)


def _starter() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-cheriasm-") as folder:
        root = Path(folder)
        starter = frozenset(release_closure._starter_paths(TOOLS.parent))
        for name in starter:
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(TOOLS.parent / name, target)
        indexed = frozenset({"tools/cheriasm-pin.json"})
        ensure(not checks.snapshot_findings(root, indexed, "CheriAsm"), "pin-only index rejected")
        ensure(bool(checks.snapshot_findings(root, frozenset(), "CheriAsm")), "untracked pin accepted")
        ensure(bool(checks.snapshot_findings(root, starter, "CheriAsm")), "vendored package accepted")
        subprocess.run([sys.executable, "-I", "-B", "-c", _PROBE], cwd=root, check=True, timeout=30,
                       env={**os.environ, "CHERIASM_OFFLINE": "1"})
        for name in ("tools/cheriasm/image.py", "tools/cheriasm/py.typed"):
            ensure(name in starter, f"starter omitted {name}")
            (root / name).write_bytes(b"# local edit\n")
            ensure(bool(checks.snapshot_findings(root, indexed, "CheriAsm")), f"changed {name} accepted")
            with raises(ValueError, msg=f"starter selected unpinned {name}"):
                release_closure._starter_paths(root)
            shutil.copyfile(TOOLS.parent / name, root / name)


def cases() -> list[Case]:
    return [Case("CheriAsm Git bootstrap and cache integrity", _bootstrap),
            Case("CheriAsm source pin, index and offline starter", _starter)]
