# SPDX-License-Identifier: Apache-2.0
"""The locked resolver refuses stale input before running a tool command."""

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import call, patch

from tests.harness import Case, ensure
from toolchain import commands, corpus, pyversion, toolenv

INDEPENDENT_CASES = True


def _locked_resolution() -> None:
    uv = shutil.which("uv")
    ensure(uv is not None, "the public tool bootstrap requires uv")
    version = pyversion.supported_version(corpus.find_root())
    with tempfile.TemporaryDirectory(prefix="holdfast-locked-resolution-") as directory:
        root = Path(directory)
        project = root / "pyproject.toml"
        declaration = ('[project]\nname = "holdfast-lock-fixture"\nversion = "0"\n'
                       f'requires-python = "=={version}"\n'
                       '[tool.uv]\npackage = false\npython-downloads = "never"\n')
        project.write_text(declaration, encoding="utf-8")
        environment = {**os.environ, "UV_PROJECT_ENVIRONMENT": str(root / "venv")}
        environment.pop("VIRTUAL_ENV", None)
        command = [str(uv), "run", "--project", str(root), "--offline", "--exact",
                   "--no-python-downloads", "--python", sys.executable, "python", "-c",
                   "from pathlib import Path; Path('dispatched').write_text('yes')"]
        first = subprocess.run(command, cwd=root, env=environment, capture_output=True,
                               text=True, check=False, timeout=30)
        ensure(first.returncode == 0 and (root / "dispatched").is_file(),
               f"a coherent fixture must dispatch: {first.stderr}")
        locked = (root / "uv.lock").read_bytes()
        (root / "dispatched").unlink()
        project.write_text(declaration.replace('version = "0"', 'version = "1"'),
                           encoding="utf-8")
        stale = subprocess.run([*command[:2], "--locked", *command[2:]], cwd=root,
                               env=environment, capture_output=True, text=True,
                               check=False, timeout=30)
        ensure(stale.returncode != 0 and "lockfile" in stale.stderr.lower(),
               f"uv must refuse the stale lock: {stale.stderr}")
        ensure(not (root / "dispatched").exists(), "stale input reached command dispatch")
        ensure((root / "uv.lock").read_bytes() == locked,
               "locked validation must not repair dependency decisions")


def _exact_checker_pins() -> None:
    repo_root = corpus.find_root()
    live_pins = toolenv.checker_pins(repo_root)
    ensure(set(live_pins) == toolenv.REQUIRED_DEV_PINS,
           f"live checker pins must match REQUIRED_DEV_PINS: {live_pins!r}")
    with tempfile.TemporaryDirectory(prefix="holdfast-checker-pins-") as directory:
        root = Path(directory)
        (root / "tools").mkdir()
        path = root / toolenv.PROJECT
        for dependencies in ('["ty>=1", "ruff==2"]',
                             '["ty==1", "ty==1", "ruff==2"]',
                             '["ty==1", "ruff==2"]',
                             '"invalid"'):
            path.write_text(f"[dependency-groups]\ndev = {dependencies}\n", encoding="utf-8")
            try:
                toolenv.checker_pins(root)
            except (TypeError, ValueError):
                continue
            raise AssertionError(f"invalid exact checker pin policy accepted: {dependencies}")


def _command_environments() -> None:
    for name in ("worktree", "fanout"):
        ensure(commands.BY_NAME[name].environment == "stdlib", f"{name} must run before sync")
    for name in ("holdfast", "holdfast-lsp", "arena-lifetimes", "arena-placement"):
        ensure(commands.BY_NAME[name].environment == "runtime", f"{name} installs extra packages")
    for name in ("holdfast-site", "holdfast-playground"):
        ensure(commands.BY_NAME[name].environment == "site", f"{name} needs the site renderer")
    ensure(commands.BY_NAME["holdfast-parser"].environment == "inspection", "missing inspection tools")
    for name in ("gate", "prepare", "test", "validate"):
        ensure(commands.BY_NAME[name].environment == "dev", f"{name} lost its development checkers")
    root = corpus.find_root()
    probes = (
        (("worktree", "list", "--json"), '"worktrees"'),
        (("fanout", "status", "--help"), "--json"),
    )
    for args, expected in probes:
        done = subprocess.run([sys.executable, "-I", "-S", "tools/run.py", *args],
                              cwd=root, capture_output=True, text=True, check=False, timeout=30)
        ensure(done.returncode == 0 and expected in done.stdout,
               f"{args} failed without site packages: {done.stderr}")


def _startup_imports() -> None:
    probe = (
        "import atexit, runpy, sys; sys.argv = ['tools/run.py', '--help']; "
        "atexit.register(lambda: print(*sys.modules, file=sys.stderr)); "
    )
    cli = "sys.path.insert(0, 'tools'); from toolchain.cli.{} import main; main()"
    for entry, deferred in (
        ("runpy.run_path(sys.argv[0], run_name='__main__')",
         {"cheriasm_pin", "compiler_trace", "corpus", "hashing", "toolenv"}),
        (cli.format("holdfast"), {"generated_tests", "inspection", "lsp", "sarif", "trace_viewer"}),
        (cli.format("holdfast_lsp"), {"lsp", "lsp_clients", "parser_checked"}),
        ("sys.path.insert(0, 'tools'); from toolchain.cli.holdfast_lsp import main; print(main([]))",
         {"lsp_clients", "parser_checked"}),
        (cli.format("holdfast_site"), {"site", "site_monaco", "playground_browser"}),
        (cli.format("holdfast_playground"), {"parser", "playground"}),
        (cli.format("holdfast_parser"),
         {"parser", "elaboration_check", "first_slice", "mathematical", "migration", "syntax_campaigns"}),
    ):
        done = subprocess.run(
            [sys.executable, "-I", "-B", "-c", probe + entry],
            cwd=corpus.find_root(), stdin=subprocess.DEVNULL, capture_output=True, text=True, check=True, timeout=30,
        )
        loaded = set(done.stderr.split())
        ensure(bool(done.stdout) and "toolchain" in loaded, f"missing output or import inventory for {entry}")
        unexpected = loaded & {f"toolchain.{name}" for name in deferred}
        ensure(not unexpected, f"{entry} loaded unused dependencies at startup: {unexpected}")


def _guest_native_cache_and_warm_bootstrap() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-guest-env-") as directory:
        base = Path(directory)
        repo = base / "mnt-repo"
        (repo / "tools").mkdir(parents=True)
        project = b'[project]\nname = "fixture"\n'
        lock = b"version = 1\n"
        (repo / toolenv.PROJECT).write_bytes(project)
        (repo / toolenv.LOCK).write_bytes(lock)
        native_root = Path("/var/cache/holdfast-fixture-build")

        def fake_fs(path: Path | str) -> str:
            p = Path(path).resolve()
            return "9p" if p.is_relative_to(repo.resolve()) else "ext4"

        with (patch.object(toolenv.env, "filesystem", side_effect=fake_fs),
              patch.object(toolenv.env, "build_root", return_value=native_root)):
            ensure(toolenv.pycache_prefix(repo, "linux") == native_root.resolve() / "pycache",
                   "cross-OS guest run did not direct bytecode to persistent native storage")
            ensure(toolenv.pycache_prefix(repo, "win32") is None,
                   "Windows host run unexpectedly redirected pycache")
            with patch.object(toolenv.env, "lane_of", return_value=""):
                primary = toolenv.environment_dir(repo, "linux")
            with patch.object(toolenv.env, "lane_of", return_value="feature-a"):
                linked_a = toolenv.environment_dir(repo, "linux")
            with patch.object(toolenv.env, "lane_of", return_value="feature-b"):
                linked_b = toolenv.environment_dir(repo, "linux")
            ensure(primary == linked_a == linked_b and primary.parent == native_root.resolve() / "venvs",
                   "primary and linked worktrees with identical lockfiles did not share one lock-keyed venv")
            framed = len(project).to_bytes(8, "big") + project + len(lock).to_bytes(8, "big") + lock
            expected = hashlib.sha256(framed).digest()
            ensure(primary.name == expected.hex(), "guest venv key lost the full framed SHA-256")
            token = toolenv.environment_token(repo, "linux")
            environments: tuple[commands.Environment, ...] = ("dev", "runtime", "inspection", "site")
            for platform in ("linux", "win32"):
                for lookup in (toolenv.environment_dir, toolenv.environment_token):
                    ensure(len({lookup(repo, platform, environment=e) for e in environments}) == len(environments),
                           f"{platform} environments share a directory or readiness token")
            ensure(token == hashlib.sha256(expected + str(primary).encode()).hexdigest(),
                   "guest token did not bind the selected environment and complete lock digest")
            with (patch.object(toolenv.pyversion, "require_supported"),
                  patch.object(toolenv.sys, "platform", "linux"),
                  patch.object(toolenv.sys, "prefix", str(primary)),
                  patch.dict(os.environ, {toolenv.READY: token}),
                  patch.object(toolenv, "pycache_prefix", return_value=None),
                  patch.object(toolenv, "_sync_environment", return_value=1),
                  patch.object(Path, "read_bytes", autospec=True, side_effect=Path.read_bytes) as reads):
                ensure(toolenv.bootstrap(repo, ["gate"]) is None, "settled guest did not reuse its environment")
                ensure(reads.call_args_list == [call(repo / toolenv.PROJECT), call(repo / toolenv.LOCK)],
                       f"unexpected bootstrap digest reads: {reads.call_args_list!r}")

            host_token = toolenv.environment_token(repo, "win32")
            (repo / toolenv.PROJECT).write_bytes(project[:-1])
            (repo / toolenv.LOCK).write_bytes(b"\n" + lock)
            ensure(toolenv.environment_dir(repo, "linux") != primary
                   and toolenv.environment_token(repo, "win32") != host_token,
                   "moving a newline across the project/lock boundary preserved an environment identity")
            (repo / toolenv.PROJECT).write_bytes(project)
            (repo / toolenv.LOCK).write_text("version = 2\n", encoding="utf-8")
            with patch.object(toolenv.env, "lane_of", return_value=""):
                primary_updated = toolenv.environment_dir(repo, "linux")
            with patch.object(toolenv.env, "lane_of", return_value="feature-b"):
                linked_updated = toolenv.environment_dir(repo, "linux")
            ensure(primary_updated == linked_updated and linked_updated != linked_b
                   and linked_updated.parent == native_root.resolve() / "venvs",
                   "changing uv.lock reused the previous lock-keyed venv")

        venv = repo / "out" / f"venv-{sys.platform}"
        py_exe = toolenv._venv_python(venv)
        runtime = toolenv._venv_python(venv.with_name(venv.name + "-runtime"))
        for environment in environments:
            executable = toolenv._venv_python(toolenv.environment_dir(repo, sys.platform, environment=environment))
            executable.parent.mkdir(parents=True)
            executable.touch()
        with (patch.object(toolenv.sys, "platform", "linux"),
              patch.object(toolenv.env, "filesystem", side_effect=fake_fs)):
            with toolenv._sync_project_dir(repo, venv) as staged:
                staged_dir = staged
                ensure(staged_dir.parent == venv.parent and staged_dir.name.startswith(f".{venv.name}.project."),
                       f"cross-OS sync did not stage next to target venv: {staged_dir}")
                ensure((staged_dir / "pyproject.toml").read_text(encoding="utf-8")
                       == (repo / toolenv.PROJECT).read_text(encoding="utf-8"),
                       "staged pyproject.toml mismatch")
                ensure((staged_dir / "uv.lock").read_text(encoding="utf-8")
                       == (repo / toolenv.LOCK).read_text(encoding="utf-8"),
                       "staged uv.lock mismatch")
            ensure(not staged_dir.exists(), "cross-OS sync did not clean up staging directory")

        sync_calls: list[list[str]] = []
        dispatch_calls: list[tuple[Path, Path | str, list[str], str]] = []
        fail_offline = False

        def fake_sync(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[bytes]:
            sync_calls.append(cmd)
            if fail_offline and "--offline" in cmd:
                return subprocess.CompletedProcess(cmd, 1)
            return subprocess.CompletedProcess(cmd, 0)

        def fake_dispatch(exe: Path, script: Path | str, argv: list[str], env_map: dict[str, str]) -> int:
            dispatch_calls.append((exe, script, argv, env_map[toolenv.READY]))
            return 0

        with (patch.object(toolenv.pyversion, "require_supported"),
              patch.object(toolenv.env, "filesystem", return_value="ext4"),
              patch.object(toolenv, "pycache_prefix", return_value=None),
              patch.object(toolenv.shutil, "which", return_value="uv"),
              patch.object(toolenv.subprocess, "run", side_effect=fake_sync),
              patch.object(toolenv, "_dispatch", side_effect=fake_dispatch)):
            ensure(toolenv.bootstrap(repo, ["gate"]) == 0, "cold bootstrap failed")
            ensure(len(sync_calls) == 1
                   and {"sync", "--offline", "--locked", "--exact", "--no-python-downloads", "--python"} <= set(sync_calls[0])
                   and sys.executable in sync_calls[0] and "--no-default-groups" not in sync_calls[0],
                   f"cold bootstrap did not use offline explicit-python sync: {sync_calls!r}")
            ensure(toolenv.bootstrap(repo, ["gate"]) == 0, "warm bootstrap failed")
            ensure(len(sync_calls) == 1 and len(dispatch_calls) == 2,
                   "warm bootstrap re-ran uv sync when environment token matched")
            (repo / toolenv.LOCK).write_text("version = 3\n", encoding="utf-8")
            ensure(toolenv.bootstrap(repo, ["gate"]) == 0, "re-sync bootstrap failed")
            ensure(len(sync_calls) == 2, "lockfile edit did not invalidate warm environment token")
            fail_offline = True
            (repo / toolenv.LOCK).write_text("version = 4\n", encoding="utf-8")
            ensure(toolenv.bootstrap(repo, ["gate"]) == 0, "online fallback bootstrap failed")
            ensure(len(sync_calls) == 4 and "--offline" in sync_calls[2] and "--offline" not in sync_calls[3],
                   f"offline sync failure did not fall back to online sync: {sync_calls!r}")
            ensure(toolenv.bootstrap(repo, ["holdfast"], environment="runtime") == 0, "runtime bootstrap failed")
            ensure(len(sync_calls) == 6 and all("--no-default-groups" in cmd and "--group" not in cmd for cmd in sync_calls[4:])
                   and dispatch_calls[-1][0] == runtime, "runtime sync lost its group selection on fallback")
            for group in ("inspection", "site"):
                ensure(toolenv.bootstrap(repo, [], environment=group) == 0, f"{group} bootstrap failed")
                expected_args = ["--no-default-groups", "--group", group]
                ensure(sync_calls[-2][-4:] == [*expected_args, "--offline"] and sync_calls[-1][-3:] == expected_args
                       and dispatch_calls[-1][0] == toolenv._venv_python(venv.with_name(f"{venv.name}-{group}")),
                       f"{group} sync lost its group selection on fallback")
            ensure(toolenv.bootstrap(repo, ["arg"], probe="pass") == 0, "locked probe failed to dispatch")
            ensure(dispatch_calls[-1][:3] == (runtime, "-c", ["pass", "arg"]) and len(sync_calls) == 10,
                   "locked probe did not reuse the runtime interpreter")
            ensure(toolenv.bootstrap(repo, ["gate"]) == 0 and len(sync_calls) == 10
                   and dispatch_calls[-1][0] == py_exe, "runtime sync displaced the development environment")


def cases() -> list[Case]:
    return [Case("locked resolver refuses stale input before dispatch", _locked_resolution),
            Case("command environments and stdlib worktree listing", _command_environments),
            Case("help and LSP startup defer unused dependencies", _startup_imports),
            Case("checker dependencies remain exact and unique", _exact_checker_pins),
            Case("guest native pycache, shared venvs, and warm bootstrap", _guest_native_cache_and_warm_bootstrap)]
