# SPDX-License-Identifier: Apache-2.0
"""Exercise candidate promotion evidence in a real linked Git checkout."""

import json
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from tests.harness import Case, ensure, raises
from toolchain.cli import validate


def _linked_checkout() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-landing-") as temporary:
        root = Path(temporary) / "primary"
        root.mkdir()
        worktree = root.parent / "integration"
        (root / "subject").write_bytes(b"original\n")
        (root / ".gitignore").write_bytes(b"/out/\n")
        for args in (
                ("init", "--quiet"),
                ("-c", "core.autocrlf=false", "add", "--", "subject", ".gitignore"),
                ("-c", "user.name=HoldFast Test", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "fixture"),
                ("-c", "core.autocrlf=false", "worktree", "add", "--detach", str(worktree), "HEAD")):
            subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

        def step(code: str) -> validate.ValidationStep:
            return validate.ValidationStep("consumer", (sys.executable, "-c", code), 30)

        command = step("from pathlib import Path; print(Path('subject').read_text())")
        output = StringIO()
        with redirect_stdout(output):
            ensure(validate.run(worktree, (command,), "default", candidate=True) == 0, "candidate failed")
        manifests = list((root / "out/validation").glob("*/candidate.json"))
        ensure(len(manifests) == 1, "landing evidence did not survive outside the linked checkout")
        manifest = json.loads(manifests[0].read_bytes())
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip()
        evidence = manifest["steps"][0]
        ensure(manifest["commit"] == revision and manifest["platform"] == sys.platform
               and manifest["profile"] == "default" and evidence["command"] == list(command.command)
               and evidence["elapsed_seconds"] >= 0 and f"git merge --ff-only {revision}" in output.getvalue(),
               "candidate output omitted its revision, lane or actual command")
        ensure("original" in (manifests[0].parent / evidence["log"]).read_text(), "candidate log lost step output")

        for mutator in ("from pathlib import Path; Path('subject').write_bytes(b'changed')",
                        "from pathlib import Path; Path('additional').touch()"):
            with redirect_stdout(StringIO()), raises(ValueError, msg="candidate changed during validation"):
                validate.run(worktree, (step(mutator),), "default", candidate=True)
            (worktree / "subject").write_bytes(b"original\n")
            (worktree / "additional").unlink(missing_ok=True)
        with redirect_stdout(StringIO()):
            ensure(validate.run(worktree, (step("raise SystemExit(1)"),), "default", candidate=True) == 1,
                   "failing qualification returned success")
        ensure(list((root / "out/validation").glob("*/candidate.json")) == manifests,
               "a failed or changed candidate published a passing report")


def cases() -> list[Case]:
    return [Case("landing-binds-the-clean-validated-commit-and-retains-its-logs", _linked_checkout)]
