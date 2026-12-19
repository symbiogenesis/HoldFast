# SPDX-License-Identifier: Apache-2.0
"""Run the HoldFast repository tools.

Without a command, run the behavioral test suite. Use --help to list commands
or COMMAND --help for command options.
"""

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

from toolchain import corpus as corpus_mod
from toolchain import toolenv
from toolchain.commands import BY_NAME, COMMANDS, Command

type Main = Callable[[list[str]], int]

# `-B` keeps the outer pre-bootstrap WSL interpreter from writing `.pyc` files back across `/mnt/`.
GUEST = ("wsl", "-u", "root", "-e", "python3", "-B", "tools/run.py")


def _utf8_output() -> None:
    """Make redirected output obey UTF-8 encoding, on either lane."""
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            stream.reconfigure(encoding="utf-8")


def _usage() -> str:
    """List commands, their purpose, and which require WSL on Windows."""
    width = max(len(command.name) for command in COMMANDS)
    lines = [__doc__.split("\n\n")[0], "", "commands:"]
    for command in COMMANDS:
        lane = "" if command.lane == "host" else "  [wsl]"
        lines.append(f"  {command.name:<{width}}  {command.description}{lane}")
    lines += ["",
              "`run.py <command> --help` is that command's own help.",
              "A [wsl] command asked for here is re-launched in the guest."]
    return "\n".join(lines)


def _guest_env() -> dict[str, str] | None:
    """Propagate clean-room cache bypass settings across the Windows-to-WSL boundary."""
    if not os.environ.get("HOLDFAST_NO_CACHE", ""):
        return None
    env = dict(os.environ)
    existing = [entry for entry in env.get("WSLENV", "").split(":") if entry]
    if not any(entry.split("/", 1)[0] == "HOLDFAST_NO_CACHE" for entry in existing):
        existing.append("HOLDFAST_NO_CACHE")
    env["WSLENV"] = ":".join(existing)
    return env


def _in_guest(root: Path, command: Command, argv: list[str]) -> int:
    """Re-launch a guest command through WSL, from the repository root."""
    print(f"== {command.name} runs in WSL; re-launching there", file=sys.stderr, flush=True)
    guest_env = _guest_env()
    try:
        return subprocess.run([*GUEST, command.name, *argv],
                              cwd=root, env=guest_env, check=False).returncode
    except OSError as err:
        retry = shlex.join(["python3", "tools/run.py", command.name, *argv])
        print(f"the guest lane could not be reached: {err}\n"
              f"run it inside WSL as: {retry}", file=sys.stderr)
        return 1


def main(argv: list[str] | None = None) -> int:
    _utf8_output()
    args = list(sys.argv[1:] if argv is None else argv)

    if args and args[0] in ("help", "--help", "-h"):
        print(_usage())
        return 0

    name, rest = ("test", args) if not args or args[0].startswith("-") else (args[0], args[1:])

    command = BY_NAME.get(name)
    if command is None:
        print(f"no such command: {name}\n\n{_usage()}", file=sys.stderr)
        return 2

    root = corpus_mod.find_root()
    if command.guest_only(rest) and sys.platform == "win32":
        return _in_guest(root, command, rest)

    if command.bootstrap and (code := toolenv.bootstrap(root, args)) is not None:
        return code

    module = import_module(command.module)
    return cast("Main", module.main)(rest)


if __name__ == "__main__":
    sys.exit(main())
