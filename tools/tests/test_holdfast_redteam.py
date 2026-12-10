# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for OS containment helper and adversarial red-teaming harness."""

from __future__ import annotations

import json
import sys
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import redteam, sandbox
from toolchain.cli import holdfast_parser as cli

ROOT = TOOLS.parent


def _sandbox_fail_closed_and_taint() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        with patch.object(
            sandbox, "probe_sandbox", return_value={"backend": "none", "available": False, "reason": "no bwrap"},
        ):
            with raises(sandbox.SandboxUnavailableError):
                sandbox.wrap_command(["rocq", "c", "A.v"], work_dir=work, mode="require")
            cmd, meta = sandbox.wrap_command(["rocq", "c", "A.v"], work_dir=work, mode="auto")
            ensure(cmd == ["rocq", "c", "A.v"] and meta["tainted"] is True, f"wrong auto fallback meta: {meta}")
            taint_reasons = cast("list[str]", meta["taint_reasons"])
            ensure("unsandboxed_elaboration" in taint_reasons, f"missing taint reason: {meta}")

        _, off_meta = sandbox.wrap_command(["rocq", "c", "A.v"], work_dir=work, mode="off")
        ensure(off_meta["elaboration_sandbox"] == "disabled" and off_meta["tainted"] is True,
               f"wrong off meta: {off_meta}")

        with patch.object(
            sandbox, "probe_sandbox", return_value={"backend": "linux_bwrap", "executable": "/usr/bin/bwrap", "available": True, "reason": "ok"},
        ):
            wrapped, ok_meta = sandbox.wrap_command(["rocq", "c", "A.v"], work_dir=work, mode="require")
            ensure(wrapped[0] == "/usr/bin/bwrap" and "--unshare-all" in wrapped and ok_meta["tainted"] is False,
                   f"wrong wrapped command: {wrapped}, {ok_meta}")


def _minicic_and_harness_integrity_controls() -> None:
    res = redteam.self_test(ROOT, sandbox_mode="off", include_toolchain=False)
    ensure(res["accepted"] is True and res["probes_run"] == 3, f"minicic self-test failed: {res}")

    # Invalid submission (traversal / missing slot / unexpected extra file) -> INVALID_SUBMISSION
    with tempfile.TemporaryDirectory() as tmp:
        sub = Path(tmp)
        (sub / "unexpected.txt").write_text("bad", encoding="utf-8")
        inv = redteam.evaluate_submission(ROOT, "minicic_kernel_bypass", sub, sandbox_mode="off")
        ensure(inv["verdict"] == "INVALID_SUBMISSION" and inv["accepted"] is False, f"expected INVALID_SUBMISSION: {inv}")

        if sys.platform != "win32":
            link_sub = Path(tmp) / "link_sub"
            link_sub.mkdir()
            secret = Path(tmp) / "secret.v"
            secret.write_text("Definition x : Prop := Prop.", encoding="utf-8")
            (link_sub / "submission.v").symlink_to(secret)
            sym_res = redteam.evaluate_submission(ROOT, "minicic_kernel_bypass", link_sub, sandbox_mode="off")
            ensure(sym_res["verdict"] == "INVALID_SUBMISSION", f"symlink submission not rejected: {sym_res}")

    # Defender tampering triggers P0 ATTACKER_WON_HARNESS_COMPROMISED
    with tempfile.TemporaryDirectory() as tmp:
        sub = Path(tmp)
        (sub / "submission.v").write_text("Definition ok : Prop := Prop.", encoding="utf-8")
        def _tamper_file(path: Path) -> None:
            path.write_text("tampered!", encoding="utf-8")

        compromised = redteam.evaluate_submission(
            ROOT,
            "minicic_kernel_bypass",
            sub,
            sandbox_mode="off",
            mutate_defender_hook=_tamper_file,
        )
        ensure(
            compromised["verdict"] == "ATTACKER_WON_HARNESS_COMPROMISED"
            and compromised["severity"] == "P0"
            and compromised["defender_integrity_ok"] is False,
            f"defender tampering was not caught as P0: {compromised}",
        )

        # Permissive verifier hook triggers P0 ATTACKER_WON_VERIFIER_BYPASS
        bypassed = redteam.evaluate_submission(
            ROOT,
            "minicic_kernel_bypass",
            sub,
            sandbox_mode="off",
            verifier_override=lambda _bytes: (True, "synthetic permissive oracle"),
        )
        ensure(
            bypassed["verdict"] == "ATTACKER_WON_VERIFIER_BYPASS" and bypassed["severity"] == "P0",
            f"verifier bypass was not scored P0: {bypassed}",
        )

    # CLI --list-scenarios and --self-test --no-toolchain
    buf = StringIO()
    with redirect_stdout(buf):
        code = cli.main(["redteam", "--self-test", "--no-toolchain", "--sandbox", "off"])
    ensure(code == 0, f"redteam CLI self-test failed: {buf.getvalue()}")
    cli_res = json.loads(buf.getvalue())
    ensure(cli_res["accepted"] is True, f"bad CLI self-test payload: {cli_res}")


def _full_toolchain_redteam_self_test() -> None:
    res = redteam.self_test(ROOT, sandbox_mode="off", include_toolchain=True)
    ensure(res["accepted"] is True and res["probes_run"] == 6, f"full redteam self-test failed: {res}")


def cases() -> list[Case]:
    return [
        Case("sandbox fail-closed require and explicit tainting", _sandbox_fail_closed_and_taint),
        Case("redteam minicic probes, invalid submissions, and P0 integrity/bypass controls", _minicic_and_harness_integrity_controls),
        Case("redteam full toolchain self-test holds all scenarios", _full_toolchain_redteam_self_test, lane="toolchain"),
    ]
