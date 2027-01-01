# SPDX-License-Identifier: Apache-2.0
"""Run the HoldFast repository tools.

Without a command, run the behavioral test suite. Use --help to list commands
or COMMAND --help for command options.
"""

# Keep this file parseable before the interpreter version check. Help needs
# the command registry alone, without the environment and dispatch helpers.
__lazy_modules__ = ("shlex", "subprocess", "toolchain")

import io
import os
import shlex
import subprocess
import sys
from collections.abc import Callable
from importlib import import_module
from pathlib import Path
from typing import cast

sys.path.insert(0, str(Path(__file__).resolve().parent))

from toolchain import pyversion

if __name__ == "__main__":
    try:
        pyversion.require_supported(Path(__file__).resolve().parents[1])
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error

from toolchain import cheriasm_pin, corpus, toolenv
from toolchain.commands import BY_NAME, COMMANDS, Command

type CommandHandler = Callable[[list[str]], int]

# `-B` keeps the outer pre-bootstrap WSL interpreter from writing `.pyc` files back across `/mnt/`.
WSL_RUNNER = ("wsl", "-u", "root", "-e", "python3", "-B", "tools/run.py")


def _configure_utf8_output() -> None:
    """Make redirected output obey UTF-8 encoding, on either lane."""
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            stream.reconfigure(encoding="utf-8")


def _usage() -> str:
    """List commands, their purpose, and which require WSL on Windows."""
    width = max(len(command.name) for command in COMMANDS)
    lines = [__doc__.split("\n\n")[0], "", "commands:"]
    for command in COMMANDS:
        lane_marker = "" if command.default_lane == "host" else "  [wsl]"
        lines.append(f"  {command.name:<{width}}  {command.description}{lane_marker}")
    lines += ["",
              "`run.py <command> --help` is that command's own help.",
              "A [wsl] command asked for here is re-launched in the guest."]
    return "\n".join(lines)


def _guest_env() -> dict[str, str] | None:
    """Propagate clean-room cache bypass settings across the Windows-to-WSL boundary."""
    if not os.environ.get("HOLDFAST_NO_CACHE", ""):
        return None
    env = dict(os.environ)
    forwarded_variables = [entry for entry in env.get("WSLENV", "").split(":") if entry]
    if not any(entry.split("/", 1)[0] == "HOLDFAST_NO_CACHE" for entry in forwarded_variables):
        forwarded_variables.append("HOLDFAST_NO_CACHE")
    env["WSLENV"] = ":".join(forwarded_variables)
    return env


def _run_in_wsl(root: Path, command: Command, argv: list[str]) -> int:
    """Re-launch a guest command through WSL, from the repository root."""
    print(f"== {command.name} runs in WSL; re-launching there", file=sys.stderr, flush=True)
    guest_env = _guest_env()
    try:
        return subprocess.run([*WSL_RUNNER, command.name, *argv],
                              cwd=root, env=guest_env, check=False).returncode
    except OSError as err:
        retry = shlex.join(["python3", "tools/run.py", command.name, *argv])
        print(f"the guest lane could not be reached: {err}\n"
              f"run it inside WSL as: {retry}", file=sys.stderr)
        return 1


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_output()
    args = list(sys.argv[1:] if argv is None else argv)

    if args and args[0] in ("help", "--help", "-h"):
        print(_usage())
        return 0

    command_name, command_args = ("test", args) if not args or args[0].startswith("-") else (args[0], args[1:])

    command = BY_NAME.get(command_name)
    if command is None:
        print(f"no such command: {command_name}\n\n{_usage()}", file=sys.stderr)
        return 2

    root = corpus.find_root()
    if command.environment != "stdlib":
        try:
            cheriasm_pin.prepare(root / "tools")
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            print(f"cannot prepare pinned CheriAsm: {error}", file=sys.stderr)
            return 1
    if command.guest_only(command_args) and sys.platform == "win32":
        return _run_in_wsl(root, command, command_args)

    if command.environment != "stdlib":
        exit_code = toolenv.bootstrap(root, args, runtime=command.environment == "runtime")
        if exit_code is not None:
            return exit_code

    try:
        module = import_module(command.handler_module)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        if command.name not in {"worktree", "fanout"}:
            raise
        print(f"cannot prepare pinned GitFanout: {error}", file=sys.stderr)
        return 1
    return cast("CommandHandler", module.main)(command_args)


if __name__ == "__main__":
    sys.exit(main())
