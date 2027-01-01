# SPDX-License-Identifier: Apache-2.0
"""Locked Python dependencies and a separate environment for each checkout and OS."""

import contextlib
import hashlib
import os
import platform
import shutil
import subprocess
import sys
import sysconfig
import tomllib
from collections.abc import Generator
from pathlib import Path

from toolchain import env, pyversion
from toolchain.commands import Environment

READY = "_VOS_TOOL_ENV"
PROJECT = "tools/pyproject.toml"
LOCK = "tools/uv.lock"
REQUIRED_DEV_PINS = frozenset({"ruff", "rumdl", "ty"})


def checker_pins(root: Path) -> dict[str, str]:
    project = tomllib.loads((root / PROJECT).read_text(encoding="utf-8"))
    dependencies = project["dependency-groups"]["dev"]
    if not isinstance(dependencies, list):
        raise TypeError("dependency-groups.dev must be a list of exact checker pins")
    pins: dict[str, str] = {}
    for dependency in dependencies:
        if not isinstance(dependency, str):
            raise TypeError("every checker dependency must be an exact pin")
        spec, _, _marker = dependency.partition(";")
        name, separator, version = spec.strip().partition("==")
        if (not separator or not name or not version
                or any(ch.isspace() for ch in name + version) or name in pins):
            raise ValueError(f"invalid or duplicate checker pin: {dependency}")
        pins[name] = version
    if set(pins) != REQUIRED_DEV_PINS:
        raise ValueError(
            "dependency-groups.dev must pin " + ", ".join(sorted(REQUIRED_DEV_PINS)))
    return pins


def _locked_wheel_hash(root: Path, package_name: str, version: str, suffix: str) -> str:
    lock = tomllib.loads((root / LOCK).read_text(encoding="utf-8"))
    packages = lock.get("package")
    if not isinstance(packages, list):
        raise TypeError(f"{LOCK} has no package list")
    for pkg in packages:
        if not isinstance(pkg, dict):
            continue
        if pkg.get("name") == package_name and pkg.get("version") == version:
            wheels = pkg.get("wheels")
            if not isinstance(wheels, list):
                break
            for wheel in wheels:
                if isinstance(wheel, dict):
                    url = wheel.get("url")
                    digest = wheel.get("hash")
                    if isinstance(url, str) and url.endswith(suffix) and isinstance(digest, str):
                        return digest
    raise ValueError(f"{LOCK} does not record a {suffix} wheel for {package_name}=={version}")


def ensure_rumdl(root: Path) -> Path | None:
    """Resolve the pinned rumdl binary, provisioning the x86_64 wheel on win_arm64."""
    scripts = Path(sysconfig.get_path("scripts"))
    candidate = scripts / ("rumdl.exe" if sys.platform == "win32" else "rumdl")
    if candidate.is_file():
        return candidate
    if sys.platform != "win32" or platform.machine().upper() != "ARM64":
        return None
    pin = checker_pins(root)["rumdl"]
    wheel_hash = _locked_wheel_hash(root, "rumdl", pin, "win_amd64.whl")
    target = root / "out" / "rumdl-win32"
    binary = target / "bin" / "rumdl.exe"
    stamp = target / ".lock-hash"
    if binary.is_file() and stamp.is_file() and stamp.read_text(encoding="utf-8").strip() == wheel_hash:
        return binary
    uv = shutil.which("uv")
    if uv is None:
        return None
    target.mkdir(parents=True, exist_ok=True)
    requirement = f"rumdl=={pin} --hash={wheel_hash}\n"
    done = subprocess.run(
        [uv, "pip", "install", "--no-build", "--require-hashes", "--no-deps",
         "--python-platform", "x86_64-pc-windows-msvc", "--target", str(target), "-r", "-"],
        input=requirement, text=True, capture_output=True, check=False, timeout=60)
    if done.returncode != 0 or not binary.is_file():
        return None
    stamp.write_text(wheel_hash + "\n", encoding="utf-8", newline="\n")
    return binary


def _lock_digest(root: Path) -> bytes:
    """Bind the ordered project and lock contents, including the boundary between them."""
    digest = hashlib.sha256()
    for name in (PROJECT, LOCK):
        data = (root / name).read_bytes()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    return digest.digest()


def _require_persistent_native(root: Path, target: Path, label: str) -> Path:
    resolved = root.resolve()
    if (target.is_relative_to(resolved)
            # These are refused locations, never temporary-file destinations.
            or target.is_relative_to(Path("/tmp"))  # noqa: S108
            or target.is_relative_to(Path("/var/tmp"))  # noqa: S108
            or env.filesystem(target) in env.CROSS_OS_FILESYSTEMS | env.VOLATILE_FILESYSTEMS):
        raise ValueError(f"the guest {label} needs persistent native storage: {target}")
    return target


def pycache_prefix(root: Path, platform_name: str) -> Path | None:
    """Return a persistent native bytecode directory when the checkout crosses OS boundaries."""
    if platform_name == "linux" and env.filesystem(root.resolve()) in env.CROSS_OS_FILESYSTEMS:
        return _require_persistent_native(root, env.build_root().resolve() / "pycache", "Python bytecode cache")
    return None


def environment_dir(root: Path, platform_name: str, *, lock_digest: bytes | None = None,
                    environment: Environment = "dev") -> Path:
    suffix = "" if environment == "dev" else f"-{environment}"
    if platform_name == "linux" and env.filesystem(root.resolve()) in env.CROSS_OS_FILESYSTEMS:
        base = env.build_root().resolve()
        if lock_digest is None:
            lock_digest = _lock_digest(root)
        target = base / "venvs" / (lock_digest.hex() + suffix)
        return _require_persistent_native(root, target, "Python environment")
    return root / "out" / f"venv-{platform_name}{suffix}"


def _environment_identity(root: Path, platform_name: str, *, environment: Environment) -> tuple[Path, str]:
    """Use the same fixed-width lock digest for directory selection and the path-bound token."""
    lock_digest = _lock_digest(root)
    target = environment_dir(root, platform_name, lock_digest=lock_digest, environment=environment)
    return target, hashlib.sha256(lock_digest + str(target).encode("utf-8")).hexdigest()


def environment_token(root: Path, platform_name: str, *, environment: Environment = "dev") -> str:
    return _environment_identity(root, platform_name, environment=environment)[1]


@contextlib.contextmanager
def _sync_lock(target: Path) -> Generator[None]:
    if sys.platform == "win32":
        yield
        return
    import fcntl

    lock_path = target.parent / f".{target.name}.sync.lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open("a+b") as handle:
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


def _venv_python(target: Path) -> Path:
    return target / ("Scripts" if sys.platform == "win32" else "bin") / ("python.exe" if sys.platform == "win32" else "python")


def _environment_is_current(target: Path, token: str) -> bool:
    stamp = target / ".holdfast-env-token"
    try:
        return _venv_python(target).is_file() and stamp.read_text(encoding="utf-8").strip() == token
    except OSError, UnicodeDecodeError:
        return False


@contextlib.contextmanager
def _sync_project_dir(root: Path, target: Path) -> Generator[Path]:
    """Stage ``pyproject.toml`` and ``uv.lock`` onto native storage for cross-OS Linux syncs."""
    if sys.platform != "win32" and env.filesystem(root.resolve()) in env.CROSS_OS_FILESYSTEMS:
        stage = target.parent / f".{target.name}.project.{os.getpid()}"
        stage.mkdir(parents=True, exist_ok=True)
        try:
            shutil.copyfile(root / PROJECT, stage / "pyproject.toml")
            shutil.copyfile(root / LOCK, stage / "uv.lock")
            yield stage
        finally:
            shutil.rmtree(stage, ignore_errors=True)
        return
    yield (root / PROJECT).parent


def _sync_environment(root: Path, target: Path, token: str, child_env: dict[str, str], *, environment: Environment) -> int:
    uv = shutil.which("uv")
    if uv is None:
        print(f"uv is required; install the version in {PROJECT}'s "
              "tool.uv.required-version, then rerun this command", file=sys.stderr)
        return 1
    with _sync_lock(target):
        if _environment_is_current(target, token):
            return 0
        with _sync_project_dir(root, target) as project_dir:
            base_cmd = [
                uv, "sync", "--project", str(project_dir), "--locked", "--exact",
                "--no-python-downloads", "--python", sys.executable,
            ]
            if environment != "dev":
                base_cmd.append("--no-default-groups")
                if environment != "runtime":
                    base_cmd.extend(("--group", environment))
            offline = subprocess.run(
                [*base_cmd, "--offline"],
                cwd=project_dir,
                env=child_env,
                capture_output=True,
                check=False,
            )
            if offline.returncode != 0:
                sync = subprocess.run(base_cmd, cwd=project_dir, env=child_env, check=False)
                if sync.returncode != 0:
                    return sync.returncode
        stamp = target / ".holdfast-env-token"
        pending = target / f".holdfast-env-token.{os.getpid()}"
        pending.write_text(token + "\n", encoding="utf-8", newline="\n")
        pending.replace(stamp)
    return 0


def _dispatch(python_exe: Path, script: Path | str, argv: list[str], child_env: dict[str, str]) -> int:
    command = [str(python_exe), str(script), *argv]
    if sys.platform != "win32":
        os.execve(str(python_exe), command, child_env)  # noqa: S606
    return subprocess.run(command, env=child_env, check=False).returncode


def wsl_python_command(probe: str, *args: str) -> list[str]:
    """Run a checkout-relative probe with the guest's locked Python environment."""
    setup = "import sys; sys.path.insert(0, 'tools'); "
    entry = (setup + "from pathlib import Path; from toolchain import toolenv; "
             "raise SystemExit(toolenv.bootstrap(Path.cwd(), sys.argv[2:], probe=sys.argv[1]))")
    return ["wsl", "-u", "root", "-e", "/usr/bin/env", "OPAMROOT=/root/.opam",
            "python3", "-B", "-c", entry, setup + probe, *args]


def bootstrap(root: Path, argv: list[str], *, environment: Environment = "dev", probe: str | None = None) -> int | None:
    """Synchronize before dispatch; children inherit the settled environment."""
    try:
        pyversion.require_supported(root)
    except (OSError, ValueError) as err:
        print(str(err), file=sys.stderr)
        return 1
    try:
        if probe is not None:
            environment = "runtime"
        target, token = _environment_identity(root, sys.platform, environment=environment)
        pycache = pycache_prefix(root, sys.platform)
    except (OSError, ValueError) as err:
        print(f"the tools require {PROJECT} and {LOCK}: {err}", file=sys.stderr)
        return 1
    if pycache is not None:
        os.environ.setdefault("PYTHONPYCACHEPREFIX", str(pycache))
        if sys.pycache_prefix is None:
            sys.pycache_prefix = str(pycache)
    if probe is None and Path(sys.prefix) == target and os.environ.get(READY) == token:
        return None
    child_env = os.environ.copy()
    child_env.pop("VIRTUAL_ENV", None)
    child_env["UV_PROJECT_ENVIRONMENT"] = str(target)
    child_env["PYTHONUTF8"] = "1"
    if pycache is not None:
        pycache.mkdir(parents=True, exist_ok=True)
        child_env.setdefault("PYTHONPYCACHEPREFIX", str(pycache))
    child_env[READY] = token
    try:
        if not _environment_is_current(target, token) and (code := _sync_environment(
                root, target, token, child_env, environment=environment)) != 0:
            return code
        if probe is not None:
            return _dispatch(_venv_python(target), "-c", [probe, *argv], child_env)
        return _dispatch(_venv_python(target), root / "tools" / "run.py", argv, child_env)
    except OSError as err:
        print(f"the tools environment could not be started: {err}", file=sys.stderr)
        return 1
