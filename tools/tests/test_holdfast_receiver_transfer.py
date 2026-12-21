# SPDX-License-Identifier: Apache-2.0
"""Replay [receiver transfer](../../docs/language/loan-analysis.md#two-phase-receiver-trial)."""

from dataclasses import replace
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, receiver_transfer, sync_lowering
from toolchain.hashing import sha256_bytes


def _check() -> None:
    source = (TOOLS / "tests/fixtures/two-phase-transfer.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        tree = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, tree)
    lowered = sync_lowering.lower_module(source, tree, checked=checked)
    receiver_transfer.check_calls(source, lowered)
    calls = cast("list[dict[str, object]]", lowered.receipt["two_phase_calls"])
    for changed in (calls[:-1], [*calls[:-1], {**calls[-1], "field_path": ["Audit"]}]):
        with raises(ValueError):
            receiver_transfer.check_calls(
                source, replace(lowered, receipt={**lowered.receipt, "two_phase_calls": changed})
            )

    redeem = "Redeem(&hf_tmp_0, item, log, choice);"
    for before, after in (
        (redeem, redeem + " " + redeem),
        ("if (!hf_tmp_1.is_ok)", "if (hf_tmp_1.is_ok)"),
        ("= (*serial);", "= 0;"),
    ):
        bad = lowered.c_source.replace(before, after)
        ensure(bad != lowered.c_source, f"missing receiver lowering site {before}")
        receipt = {**lowered.receipt, "lowered_c_sha256": sha256_bytes(bad.encode())}
        with raises(ValueError):
            receiver_transfer.check_calls(source, replace(lowered, c_source=bad, receipt=receipt))


def cases() -> list[Case]:
    return [Case("receiver transfer rejects altered C and call receipts", _check, lane="toolchain")]
