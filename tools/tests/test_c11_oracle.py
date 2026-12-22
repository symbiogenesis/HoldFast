# SPDX-License-Identifier: Apache-2.0
"""Exercise the C11 replay refusals independently of the native toolchain."""

import subprocess
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import c11_oracle


def _refusals() -> None:
    compiled = subprocess.CompletedProcess(["cc"], 0, "", "")
    failed = subprocess.CompletedProcess(["cc"], 1, "", "compile error")
    passed = subprocess.CompletedProcess(["oracle"], 0, "ok\n", "")
    wrong = subprocess.CompletedProcess(["oracle"], 0, "wrong\n", "")
    fault = subprocess.CompletedProcess(["oracle"], 7, "", "")
    positive = (compiled, compiled, passed, compiled, passed)
    for results, error, message in (
        ((failed,), RuntimeError, "freestanding C11 compilation failed"),
        ((compiled, failed), RuntimeError, "C11 compilation failed at -O0"),
        ((compiled, compiled, fault), RuntimeError, "C11 oracle exited 7 at -O0"),
        ((*positive[:-1], wrong), ValueError, "C11 stdout mismatch at -O2"),
        ((*positive, failed), RuntimeError, "fault control first compile failed"),
        ((*positive, compiled, passed), ValueError, "expected exit 7, got 0"),
        ((*positive, compiled, fault, compiled, fault), ValueError, "duplicate fault exit code 7 for second"),
    ):
        with patch.object(subprocess, "run", side_effect=results), raises(error) as refusal:
            c11_oracle.replay(
                label="trial", stem="trial", prefix="holdfast-trial-",
                oracle="", positive_driver="", expected_stdout="ok\n",
                controls=(("first", "ONE", 7), ("second", "TWO", 7)),
                fault_body=lambda macro: f"return {macro};",
                ccomp=None, ccomp_driver="",
            )
        ensure(message in str(refusal.exception), f"unexpected refusal for {message}: {refusal.exception}")


def cases() -> list[Case]:
    return [Case("C11 replay rejects failed builds, wrong observations and invalid fault exits", _refusals)]
