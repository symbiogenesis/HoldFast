# SPDX-License-Identifier: Apache-2.0
"""Share proof paths, filesystem checks and Git overlays with [env.py](env.py) and
[corpus.py](corpus.py) independently of model builds.
"""

import os
import re
import shlex
import shutil
import subprocess
import sys
from functools import lru_cache
from pathlib import Path, PurePosixPath

# Default guest build root for all worktree lanes.
BUILD_ROOT = Path("/root/build")

# Filesystem types that cross the host/guest OS boundary or network mounts.
CROSS_OS_FILESYSTEMS: frozenset[str] = frozenset({"9p", "drvfs", "virtiofs", "cifs", "smb3"})

# In-memory filesystems that do not persist across WSL instance restarts.
VOLATILE_FILESYSTEMS: frozenset[str] = frozenset({"tmpfs", "ramfs"})

# Linux mount table read by `filesystem()`.
MOUNTINFO = Path("/proc/self/mountinfo")

MENHIR_OCAML_VERSION = "5.5.2"
ROCQ_OCAML_VERSION = "5.5.2"
OPAM_LOCKS = Path(__file__).resolve().parents[1] / "opam"

ROCQ_VERSION = "9.3.1"
PATH_TIMEOUT = 10
MENHIR_SWITCH = f"holdfast-menhir-ocaml-{MENHIR_OCAML_VERSION}"
ROCQ_SWITCH = f"holdfast-rocq-{ROCQ_VERSION}-ocaml-{ROCQ_OCAML_VERSION}"

SWITCH_TOOLS = {
    MENHIR_SWITCH: ("dune", "ocamlc", "ocamlopt", "ocamllex", "ocamlrun"),
    ROCQ_SWITCH: ("rocq", "rocqchk", "ocamlc", "ocamlopt", "ocamllex"),
}


def install_line(switch: str, lock: str) -> str:
    """Give the commands to create and import a locked switch on a fresh opam root."""
    steps = (
        ("opam", "switch", "create", switch, "--repos=default", "--empty", "--no-switch", "-y"),
        ("opam", "switch", "import", str(OPAM_LOCKS / lock), f"--switch={switch}", "-y"),
    )
    return " && ".join(shlex.join(step) for step in steps)


def _env_path(name: str, default: Path) -> Path:
    return Path(os.environ[name]) if bool(os.environ.get(name)) else default


def _gitdir_pointer(root: Path) -> str | None:
    """Return the raw `gitdir:` target from a linked worktree's `.git` file, or `None`."""
    dot_git = root / ".git"
    if not dot_git.is_file():
        return None
    try:
        pointer = dot_git.read_text(encoding="utf-8").strip()
    except OSError:
        return None
    if not pointer.startswith("gitdir:"):
        return None
    return pointer.removeprefix("gitdir:").strip()


def lane_of(root: Path, *, declared: bool = True) -> str:
    """Resolve a lowercase worktree lane or return "" for the primary checkout.
    With declared=True, honor VOS_LANE. Otherwise recognize .git/worktrees/<name> pointers.
    Submodule pointers use .git/modules.
    """
    if declared:
        override = os.environ.get("VOS_LANE")
        if override is not None:
            return override.strip().lower()
    target = _gitdir_pointer(root)
    if target is None:
        return ""
    admin = PurePosixPath(target.replace("\\", "/"))
    return admin.name.lower() if admin.parent.name == "worktrees" else ""


def build_root() -> Path:
    """Keep the Windows guest and root layout, and give ordinary Linux users a private cache."""
    if override := os.environ.get("VOS_BUILD_ROOT", ""):
        return Path(override)
    if sys.platform == "linux" and os.geteuid() != 0:
        return Path.home() / ".cache" / "holdfast"
    return BUILD_ROOT


def lane_dir(root: Path, lane: str) -> Path:
    """Use lane-<lane> under root for a linked worktree, or root for the primary."""
    return root / f"lane-{lane}" if lane else root


def lane_root(lane: str) -> Path:
    """Where the named lane's guest outputs land, under this machine's build root."""
    return lane_dir(build_root(), lane)


def mount_type(mountinfo: str, path: PurePosixPath | str) -> str:
    """Filesystem type at the longest mountinfo path prefix, or ""."""
    wanted = PurePosixPath(path).as_posix()
    best, kind = -1, ""
    for line in mountinfo.splitlines():
        head, sep, tail = line.partition(" - ")
        fields = head.split()
        if not sep or len(fields) < 5:
            continue
        point = re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), fields[4])
        holds = (wanted == point or (point == "/" and wanted.startswith("/"))
                 or wanted.startswith(point.rstrip("/") + "/"))
        if holds and len(point) > best:
            kinds = tail.split()
            best, kind = len(point), kinds[0] if kinds else ""
    return kind


@lru_cache(maxsize=1)
def _proc_mountinfo() -> str:
    return Path("/proc/self/mountinfo").read_text(encoding="utf-8")


@lru_cache(maxsize=256)
def _cached_proc_filesystem(posix_path: str) -> str:
    return mount_type(_proc_mountinfo(), posix_path)


def filesystem(path: Path | str) -> str:
    """Return the filesystem type for `path` from `/proc/self/mountinfo`, or `""` when unavailable."""
    posix_path = Path(path).as_posix()
    try:
        if MOUNTINFO.as_posix() == "/proc/self/mountinfo":
            return _cached_proc_filesystem(posix_path)
        text = MOUNTINFO.read_text(encoding="utf-8")
    except OSError:
        return ""
    return mount_type(text, posix_path)


def opam_root() -> Path:
    """Return the opam root directory (`OPAMROOT` or `~/.opam`)."""
    return _env_path("OPAMROOT", Path.home() / ".opam")


def switch_bin(switch: str) -> Path | None:
    """Resolve the switch's tool directory when its required executables are ready."""
    candidate = opam_root() / switch / "bin"
    if all((candidate / name).is_file() and os.access(candidate / name, os.X_OK) for name in SWITCH_TOOLS[switch]):
        return candidate
    return None


def toolchain_findings() -> list[str]:
    """List missing prerequisites for the native parser and proof test lane."""
    missing = [f"{tool} on PATH" for tool in ("opam", "make", "cc", "readelf") if shutil.which(tool) is None]
    missing.extend(f"ready opam switch {switch} ({', '.join(tools)})"
                   for switch, tools in SWITCH_TOOLS.items() if switch_bin(switch) is None)
    stdlib = opam_root() / ROCQ_SWITCH / "lib" / "rocq-stdlib"
    if not (stdlib / "rocq.d/Lists/List.vo").is_file():
        missing.append(f"installed Rocq Stdlib at {stdlib}")
    return missing


def rocq_command() -> list[str]:
    """Resolve the Rocq compiler command (`[rocq, "c"]`) from `VOS_ROCQ`, `ROCQ_SWITCH`, or `PATH`."""
    override = os.environ.get("VOS_ROCQ")
    if bool(override):
        return [override, "c"]
    pinned = opam_root() / ROCQ_SWITCH / "bin" / "rocq"
    if pinned.is_file():
        return [str(pinned), "c"]
    found = shutil.which("rocq")
    if bool(found):
        return [found, "c"]
    raise SystemExit(f"no prover: neither $VOS_ROCQ, nor {pinned}, nor rocq on PATH. "
                     f"{install_line(ROCQ_SWITCH, 'rocq.lock')}")


def rocqchk_command() -> list[str]:
    """Resolve the Rocq kernel checker command (`[rocqchk]`) from `VOS_ROCQCHK`, `ROCQ_SWITCH`, or `PATH`."""
    override = os.environ.get("VOS_ROCQCHK")
    if bool(override):
        return [override]
    pinned = opam_root() / ROCQ_SWITCH / "bin" / "rocqchk"
    if pinned.is_file():
        return [str(pinned)]
    found = shutil.which("rocqchk")
    if bool(found):
        return [found]
    raise SystemExit(f"no kernel checker: neither $VOS_ROCQCHK, nor {pinned}, nor rocqchk on PATH. "
                     f"{install_line(ROCQ_SWITCH, 'rocq.lock')}")


@lru_cache(maxsize=4)
def _windows_git(launcher: Path) -> str:
    """Use the native Git behind a recognized Git for Windows launcher in a test worker."""
    if not launcher.is_absolute() or launcher.parent.name.lower() != "cmd" or launcher.name.lower() != "git.exe":
        return "git"
    try:
        prefix = launcher.resolve(strict=True).parent.parent
        raw = subprocess.check_output(
            [str(launcher), "--exec-path"], stdin=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=PATH_TIMEOUT,
        )
        libexec = Path(raw.decode("utf-8").strip())
        native = libexec.parent.parent
        binary = native / "bin" / "git.exe"
        if (
            native.parent == prefix and native.name in {"clangarm64", "mingw64", "mingw32"}
            and libexec == native / "libexec" / "git-core"
            and binary.resolve(strict=True) == binary and binary.is_file()
        ):
            return str(binary)
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    return "git"


def git_executable() -> str:
    """Skip a second process per Git call for Windows test workers only."""
    if sys.platform == "win32" and "GIT_EXEC_PATH" not in os.environ:
        from toolchain.hashing import TEST_WORKERS_ENV

        if bool(os.environ.get(TEST_WORKERS_ENV)) and (launcher := shutil.which("git")) is not None:
            return _windows_git(Path(launcher))
    return "git"


def git_dir(root: Path) -> Path | None:
    """Use VOS_GIT_DIR if set, or translate a Windows drive .git pointer via wslpath in WSL.
    Return None when translation is unnecessary.
    """
    override = os.environ.get("VOS_GIT_DIR")
    if bool(override):
        return Path(override)
    target = _gitdir_pointer(root)
    if target is None:
        return None
    if Path(target).is_dir():
        return None
    if not re.match(r"^[A-Za-z]:[/\\]", target):
        return None
    tool = shutil.which("wslpath")
    if tool is None:
        return None
    try:
        done = subprocess.run([tool, "-u", target], capture_output=True, text=True, check=False,
                              stdin=subprocess.DEVNULL, timeout=PATH_TIMEOUT)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"WSL Git worktree path translation exceeded {PATH_TIMEOUT} seconds") from error
    translated = Path(done.stdout.strip())
    return translated if done.returncode == 0 and translated.is_dir() else None


def git_overlay(admin: Path, root: Path) -> dict[str, str]:
    """Return `GIT_DIR` and `GIT_WORK_TREE` environment bindings for a translated worktree."""
    return {"GIT_DIR": str(admin), "GIT_WORK_TREE": str(root)}


def git_env(root: Path) -> dict[str, str]:
    """Return the `GIT_DIR`/`GIT_WORK_TREE` environment overlay for `root`, or `{}` if none is needed."""
    admin = git_dir(root)
    return {} if admin is None else git_overlay(admin, root)
