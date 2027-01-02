# SPDX-License-Identifier: Apache-2.0
"""Clean-room Rocq cache bypass controls (`HOLDFAST_NO_CACHE` and `--no-cache`)."""

import io
import os
import subprocess
from contextlib import ExitStack, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import proof_harness, rocq_cache
from toolchain.cli import holdfast, holdfast_parser, validate

INDEPENDENT_CASES = True


def _env_and_context_bypass() -> None:
    sample_gallina = "Module M.\nEnd M.\n"
    with patch.dict(os.environ, {rocq_cache.NO_CACHE_ENV: "1"}, clear=False):
        ensure(rocq_cache.cache_disabled(), "HOLDFAST_NO_CACHE=1 must disable Rocq caches")
        ensure(rocq_cache.support_cache_root() is None, "support_cache_root must be None when bypassed")
        ensure(rocq_cache.rocqchk_cache_root() is None, "rocqchk_cache_root must be None when bypassed")
        ensure(rocq_cache.compile_cache_root() is None, "compile_cache_root must be None when bypassed")
        ensure(rocq_cache.graded_replay_cache_root() is None, "graded_replay_cache_root must be None when bypassed")
        with temporary_directory(prefix="holdfast-bypass-prelude-") as tmp:
            rewritten, used = rocq_cache.use_cached_prelude(sample_gallina, tmp)
            ensure(rewritten == sample_gallina and not used, "use_cached_prelude must bypass cache")

    env_without = {k: v for k, v in os.environ.items() if k != rocq_cache.NO_CACHE_ENV}
    with patch.dict(os.environ, env_without, clear=True):
        ensure(not rocq_cache.cache_disabled(), "cache should be enabled by default")
        with rocq_cache.bypass_cache():
            ensure(rocq_cache.cache_disabled(), "bypass_cache() must disable caches")
            ensure(os.environ.get(rocq_cache.NO_CACHE_ENV) == "1", "bypass_cache() must export env var")
            ensure(rocq_cache.support_cache_root() is None, "support_cache_root must be None inside bypass_cache()")
            with rocq_cache.bypass_cache():
                ensure(rocq_cache.cache_disabled(), "nested bypass_cache() must stay active")
            ensure(rocq_cache.cache_disabled(), "exiting inner bypass_cache() must keep outer bypass active")
        ensure(not rocq_cache.cache_disabled(), "exiting outer bypass_cache() must restore default")
        ensure(rocq_cache.NO_CACHE_ENV not in os.environ, "exiting bypass_cache() must clear env var")


def _overlapping_bypasses() -> None:
    # Two callers can leave their scopes in the same order they entered.
    for original in (None, "off", "yes"):
        with patch.dict(os.environ):
            if original is None:
                os.environ.pop(rocq_cache.NO_CACHE_ENV, None)
            else:
                os.environ[rocq_cache.NO_CACHE_ENV] = original
            with ExitStack() as first, ExitStack() as second:
                first.enter_context(rocq_cache.bypass_cache())
                second.enter_context(rocq_cache.bypass_cache())
                first.close()
                ensure(rocq_cache.cache_disabled() and os.environ.get(rocq_cache.NO_CACHE_ENV) == "1",
                       "the remaining caller and its child processes still need cache bypass")
            ensure(os.environ.get(rocq_cache.NO_CACHE_ENV) == original,
                   f"overlapping cache bypass did not restore {original!r}")


def _explicit_cache_dir_bypassed() -> None:
    with temporary_directory(prefix="holdfast-bypass-dir-") as root:
        work = root / "work"
        work.mkdir()
        cache_dir = root / "explicit-cache"
        cache_dir.mkdir()
        unit_src = b"Definition ok : nat := 0.\n"
        (work / "Unit.v").write_bytes(unit_src)
        (work / "Unit.vo").write_bytes(b"vo")

        calls: list[list[str]] = []

        def fake_compile(compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
            calls.append([*compiler, name])
            (directory / f"{Path(name).stem}.vo").write_bytes(b"vo")
            return subprocess.CompletedProcess([*compiler, name], 0, "", "")

        def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            calls.append(list(cmd))
            if cmd and "rocqchk" in cmd[0]:
                return subprocess.CompletedProcess(
                    cmd,
                    0,
                    (
                        "CONTEXT SUMMARY\n"
                        "===============\n\n"
                        "* Theory: Set is predicative\n"
                        "* Theory: Rewrite rules are not allowed\n"
                        "* Constants/Inductives relying on type-in-type: <none>\n"
                        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
                        "* Inductives whose positivity is assumed: <none>\n"
                        "* Axioms: <none>\n"
                    ),
                    "",
                )
            if cmd and cmd[-1].endswith(".v"):
                cwd = Path(str(kwargs.get("cwd", work)))
                (cwd / f"{Path(cmd[-1]).stem}.vo").write_bytes(b"vo")
            return subprocess.CompletedProcess(cmd, 0, "", "")

        with (
            rocq_cache.bypass_cache(),
            patch.object(rocq_cache, "compiler_sha256", return_value="a" * 64),
            patch.object(rocq_cache.proofenv, "rocqchk_command", return_value=["fake-rocqchk"]),
            patch.object(rocq_cache.subprocess, "run", side_effect=fake_run),
            patch.object(rocq_cache, "_ORIG_SUBPROCESS_RUN", side_effect=fake_run),
        ):
            rocq_cache.materialize_units(
                work,
                [("Unit.v", unit_src)],
                compiler=["fake-rocq"],
                cache_dir=cache_dir,
                compiler_digest="a" * 64,
                compile_fn=fake_compile,
                use_default_cache=True,
            )
            rocq_cache.compile_cached_unit(
                work,
                "Unit.v",
                unit_src,
                compiler=["fake-rocq"],
                cache_dir=cache_dir,
                use_default_cache=True,
            )
            rocq_cache.check_kernel(
                work,
                ["Unit"],
                use_cache=True,
                cache_dir=cache_dir,
            )
        ensure(not any(cache_dir.iterdir()), "bypass_cache() must not populate explicit cache_dir")
        ensure(len(calls) == 3, f"expected 3 live uncached calls, got {len(calls)}: {calls!r}")


def _law_measurement() -> None:
    def measure(*, enabled: bool = True) -> tuple[bool, list[str], float, float]:
        return rocq_cache.measure_law_replay(Path("laws.v"), b"laws", "Laws", ("one",), replay_rocq=enabled)

    complete = subprocess.CompletedProcess(["rocq"], 0, "Closed under the global context\n", "")
    with (
        patch.object(rocq_cache.proofenv, "rocq_command", return_value=["rocq"]),
        patch.object(rocq_cache, "compile_cached_unit", return_value=complete) as compile_unit,
        patch.object(rocq_cache, "check_kernel", return_value=[]) as kernel,
        patch.object(rocq_cache, "verify_gallina_units", return_value=([], 0, 0)) as warm,
    ):
        ensure(measure(enabled=False) == (False, [], 0.0, 0.0), "skipped replay reported measurements")
        ensure(not (compile_unit.called or kernel.called or warm.called), "skipped replay ran Rocq")
        ensure(measure()[:2] == (True, []), "law replay failed")
        ensure([call.args[1:] for call in compile_unit.call_args_list] == [
            ("laws.v", b"laws"), ("AuditLaws.v", b"Require Import laws.\nPrint Assumptions Laws.one.\n"),
        ] and all(call.kwargs["use_default_cache"] is False for call in compile_unit.call_args_list),
               "cold law or assumption audit used a cache")
        ensure(kernel.call_args.args[1] == ("laws", "AuditLaws") and kernel.call_args.kwargs["use_cache"] is False,
               "cold kernel measurement must check both law and audit units without a cached verdict")
        ensure(warm.call_count == 2 and warm.call_args_list[0] == warm.call_args_list[1],
               "incremental replay must be primed with the same inputs")
        compile_unit.return_value = subprocess.CompletedProcess(["rocq"], 0, "", "")
        with raises(ValueError) as refused:
            measure()
        ensure("expected 1 assumption reports" in str(refused.exception) and kernel.call_count == 1,
               "missing assumption report reached kernel check")


def _validate_and_cli_flags() -> None:
    with temporary_directory(prefix="holdfast-bypass-validate-") as tmp:
        seen_envs: list[dict[str, str] | None] = []

        def fake_run(command: tuple[str, ...], **kwargs: object) -> subprocess.CompletedProcess[bytes]:
            env = kwargs.get("env")
            seen_envs.append(dict(env) if isinstance(env, dict) else None)
            return subprocess.CompletedProcess(command, 0)

        with (patch.dict(os.environ, {"WSLENV": "FOO/u:HOLDFAST_NO_CACHE/w"}),
              patch.object(validate.subprocess, "run", side_effect=fake_run), redirect_stdout(io.StringIO())):
            code = validate.run(tmp, (validate.ValidationStep("step", ("ok",), 5),), "test", no_cache=True)
        seen_env = seen_envs[0] if len(seen_envs) == 1 else None
        ensure(code == 0 and seen_env is not None, "validate.run failed")
        if seen_env is None:
            raise AssertionError("expected captured subprocess environment")
        ensure(seen_env.get(rocq_cache.NO_CACHE_ENV) == "1", "validate --no-cache must export HOLDFAST_NO_CACHE=1")
        if os.name == "nt":
            wslenv = seen_env.get("WSLENV", "")
            ensure(
                wslenv == "FOO/u:HOLDFAST_NO_CACHE",
                f"Windows validate --no-cache must forward HOLDFAST_NO_CACHE via WSLENV, got {wslenv!r}",
            )

    observed_parser_bypass: list[bool] = []
    with (
        patch("toolchain.packages.build_package", side_effect=lambda *_a, **_kw: observed_parser_bypass.append(rocq_cache.cache_disabled()) or {}),
        redirect_stdout(io.StringIO()),
    ):
        status = holdfast_parser.main([
            "--no-cache", "build-package", "ws", "lock", "--output", "out",
        ])
    ensure(status == 0 and observed_parser_bypass == [True], f"holdfast-parser --no-cache did not activate bypass: {observed_parser_bypass!r}")

    observed_audit_bypass: list[bool] = []

    def fake_audit(*_args: object, **_kwargs: object) -> int:
        observed_audit_bypass.append(rocq_cache.cache_disabled())
        return 0

    with patch("toolchain.contract_audit.run", side_effect=fake_audit):
        audit_status = holdfast.main(["audit", "--no-cache", "sample.hf"])
    ensure(audit_status == 0 and observed_audit_bypass == [True], f"holdfast audit --no-cache did not activate bypass: {observed_audit_bypass!r}")


def _guest_env_forwarding() -> None:
    import run as run_mod

    for setting, original, expected in (
        ("", "FOO/u", "FOO/u"),
        ("1", "FOO/u", "FOO/u:HOLDFAST_NO_CACHE"),
        ("1", "FOO/u:HOLDFAST_NO_CACHE/w:BAR/p", "FOO/u:BAR/p:HOLDFAST_NO_CACHE"),
        ("yes", "HOLDFAST_NO_CACHE/p:HOLDFAST_NO_CACHE", "HOLDFAST_NO_CACHE"),
    ):
        with (patch.dict(os.environ, {rocq_cache.NO_CACHE_ENV: setting, "WSLENV": original}),
              patch.object(run_mod.sys, "platform", "win32"),
              patch.object(run_mod.cheriasm_pin, "prepare"),
              patch.object(run_mod, "_run_in_wsl", return_value=0) as launch):
            ensure(run_mod.main(["holdfast-parser", "--help"]) == 0 and launch.called, "missing WSL dispatch")
            ensure(os.environ["WSLENV"] == expected, f"unexpected WSLENV for {original!r}")


def _proof_harness_reports_bypass() -> None:
    with temporary_directory(prefix="holdfast-bypass-harness-") as root:
        with rocq_cache.bypass_cache():
            rep_bypassed = proof_harness.query_rocq_cache(root)
        ensure(rep_bypassed.get("cache_bypassed") is True, f"expected cache_bypassed=True: {rep_bypassed!r}")
        env_without = {k: v for k, v in os.environ.items() if k != rocq_cache.NO_CACHE_ENV}
        with patch.dict(os.environ, env_without, clear=True):
            rep_default = proof_harness.query_rocq_cache(root)
        ensure(rep_default.get("cache_bypassed") is False, f"expected cache_bypassed=False: {rep_default!r}")


def cases() -> list[Case]:
    return [
        Case("HOLDFAST_NO_CACHE and bypass_cache disable all Rocq cache roots", _env_and_context_bypass),
        Case("overlapping cache bypass scopes restore the original environment", _overlapping_bypasses),
        Case("bypass_cache skips explicit cache_dir on materialize/compile/check_kernel", _explicit_cache_dir_bypassed),
        Case("law replay measures a cold kernel and a primed incremental replay", _law_measurement),
        Case("validate, holdfast-parser, and holdfast audit propagate --no-cache", _validate_and_cli_flags),
        Case("tools/run.py forwards HOLDFAST_NO_CACHE through WSLENV", _guest_env_forwarding),
        Case("proof_harness query_rocq_cache reports cache_bypassed state", _proof_harness_reports_bypass),
    ]
