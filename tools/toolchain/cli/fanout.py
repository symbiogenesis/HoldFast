# SPDX-License-Identifier: Apache-2.0
"""HoldFast repair and candidate validation policy for local GitFanout batches."""

import argparse
import subprocess
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import override

from toolchain import corpus, fanout_retire
from toolchain.cli import validate as candidate
from toolchain.cli.worktree import worktree
from toolchain.fanout_api import manager as shared
from toolchain.fanout_api import retire


class Batch(shared.Batch):
    """HoldFast options retained in the shared integration journal."""

    profile: str
    guest_validate: bool
    jobs: int | None
    qualify: list[str]


def _validation_commands(root: Path, state: Batch) -> list[tuple[str, list[str]]]:
    host_cmd = [sys.executable, str(root / "tools" / "run.py"), "validate", "--candidate"]
    if state["profile"] == "full":
        host_cmd.append("--full")
    if state["jobs"] is not None:
        host_cmd.extend(["--jobs", str(state["jobs"])])
    for command in state["qualify"]:
        host_cmd.extend(["--qualify", command])
    commands: list[tuple[str, list[str]]] = [("candidate validation", host_cmd)]
    if state["guest_validate"] and state["profile"] != "full" and sys.platform == "win32":
        guest_cmd = [
            "wsl",
            "-u",
            "root",
            "-e",
            "python3",
            "-B",
            "tools/run.py",
            "validate",
            "--candidate",
        ]
        if state["jobs"] is not None:
            guest_cmd.extend(["--jobs", str(state["jobs"])])
        commands.append(("guest candidate validation", guest_cmd))
    return commands


class HoldFast(shared.Manager[Batch]):
    policy = "holdfast"
    completion = "Local batch complete. Remote pushes and hosted CI remain user-owned."

    @override
    def add_options(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "--full",
            action="store_true",
            help="run validate --candidate --full (includes WSL guest suite on Windows)",
        )
        parser.add_argument(
            "--guest",
            action="store_true",
            help="on Windows, also run default validate --candidate inside WSL after host validation",
        )
        parser.add_argument(
            "--qualify",
            action="append",
            default=[],
            metavar="COMMAND",
            help="append a quoted tools/run.py command to validate --candidate (repeatable)",
        )
        parser.add_argument(
            "--jobs",
            type=int,
            default=None,
            help="behavioral-test worker processes passed to validate --candidate",
        )

    @override
    def options(self, _root: Path, args: argparse.Namespace, /) -> dict[str, object]:
        return {
            "profile": "full" if args.full else "default",
            "guest_validate": args.guest,
            "jobs": args.jobs,
            "qualify": list(args.qualify),
        }

    @override
    def validate_options(self, state: Batch) -> None:
        raw: Mapping[str, object] = state
        if raw.get("profile") not in ("default", "full"):
            raise ValueError("invalid validation profile")
        if type(raw.get("guest_validate")) is not bool:
            raise ValueError("invalid guest validation flag")
        if state["profile"] == "full" and state["guest_validate"]:
            raise ValueError("--full already includes guest validation on Windows. Omit --guest")
        jobs = raw.get("jobs")
        if "jobs" not in raw or (jobs is not None and (type(jobs) is not int or jobs < 1)):
            raise ValueError("invalid validation job count. --jobs must be positive")
        qualify = raw.get("qualify")
        if not isinstance(qualify, list) or not all(isinstance(item, str) for item in qualify):
            raise ValueError("invalid qualification commands")
        for command in state["qualify"]:
            candidate._qualification(command)

    @override
    def repair(self, root: Path) -> None:
        # GitFanout stages explicit edits before repair. The committed candidate always runs the full gate.
        staged = corpus._git(root, "diff", "--cached", "--name-only", "-z")
        command = ["check", "--fix"] if staged else ["prepare", "plan"]
        result = subprocess.run(
            [sys.executable, str(root / "tools" / "run.py"), *command],
            cwd=root,
            check=False,
            timeout=300,
        )
        if result.returncode:
            raise ValueError("repair/check reported findings. Resolve them before finish")

    @override
    def validate(self, root: Path, state: Batch) -> None:
        for label, command in _validation_commands(root, state):
            print(f"Running {label}: {' '.join(command)}", flush=True)
            result = subprocess.run(command, cwd=root, check=False)
            if result.returncode:
                raise ValueError(f"{label} exited {result.returncode}. Lanes remain available.")


retire.configure(guest=fanout_retire._guest, log_root=None)
manager = HoldFast()


def main(argv: list[str] | None = None) -> int:
    return manager.main(
        argv, find_root=worktree.find_root, prog="run.py fanout", resume="tools/run.py fanout"
    )
