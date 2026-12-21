# SPDX-License-Identifier: Apache-2.0
"""Qualify the [rain gauge binding](../../docs/language/application-profile.md#rain-gauge-application)."""

from pathlib import Path

from toolchain import elaborate, parser, rocq_cache, solver_ledger, sync_lowering

TOOLS = Path(__file__).resolve().parents[1]
FIXTURES = TOOLS / "tests" / "fixtures"
THEOREMS = (
    "HoldFast_Rain.holdfast_d3_ValidRain_ensures_0",
    "HoldFast_Rain.holdfast_d5_RainBand_ensures_0",
    "RainQueue.close_during_call",
    "RainQueue.expired_after_reuse",
    "RainQueue.allocation_failure",
    "RainQueue.rejected_result",
    "RainQueue.full_queue",
    "RainQueue.publish_preserves",
    "RainQueue.fifo_append",
)


def checked_source() -> sync_lowering.LoweredModule:
    source = (FIXTURES / "rain.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiler:
        tree = parser.parse_source(compiler, source, surface=True)
    checked = elaborate.elaborate(source, tree)
    model = (TOOLS / "rocq" / "rain_binding.v").read_text(encoding="utf-8")
    for unit in (checked.gallina, model):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("rain gauge source contains a trusted solver obligation")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("Rain.v", checked.gallina.encode()), ("RainBinding.v", model.encode())],
        audit_imports=("Rain", "RainBinding"), theorem_refs=THEOREMS,
        module_name="HoldFast_Rain", prefix="holdfast-rain-",
    )
    if axioms:
        raise ValueError(f"unapproved assumptions in rain gauge proof: {axioms}")
    lowered = sync_lowering.lower_module(source, tree, checked=checked)
    if any(name in lowered.c_source for name in ("Nat", "BigInt", "bigint")):
        raise ValueError("mathematical representation leaked into the native ABI")
    return lowered


def run_bounded(lowered: sync_lowering.LoweredModule) -> str:
    report = sync_lowering.verify_lowered_c(
        lowered, (FIXTURES / "rain_abi.c").read_text(encoding="utf-8"),
    )
    if report["stdout"] != "65536 inputs, 9 widths\n":
        raise ValueError("unexpected outcome from the bounded rain gauge driver")
    return str(report["stdout"]).strip()
