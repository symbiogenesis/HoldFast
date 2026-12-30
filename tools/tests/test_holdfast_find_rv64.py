# SPDX-License-Identifier: Apache-2.0
"""Mutation controls for [scalar search](../../docs/language/systems-profile.md#cheri-risc-v-search-replay)."""

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import find_rv64 as rv


def _maps() -> None:
    image, symbols = rv.build(rv.program())
    region = rv.locate(image)
    ensure(region.start == symbols["hf_find"][1], "linker and ELF disagree")
    ensure(region.code == rv.WORDS, "linked search changed")
    ensure(rv.audit(image, region)["verdict"] == "passed", "incomplete audit")
    for pc, targets in ((1, (2, 12)), (3, (4, 9)), (5, (6, 9)), (8, (3,)), (11, ()), (14, ())):
        ensure(rv.edges(pc, region.code[pc]) == targets, f"wrong branch targets at {pc}")
    for old in (replace(region, start=region.start+4), replace(region, offset=region.offset+4)):
        with raises(ValueError):
            rv.audit(image, old)
    for pc, word, diagnostic in (
        (4, 0x00052283, "widened load"), (1, rv.WORDS[1] ^ 0x200, "inconclusive"),
        (12, 0xFF010113, "stack allocation"), (13, 0x000280E7, "indirect call"), (14, 0, "inconclusive"),
    ):
        mutated = rv.changed(image, region, pc, word)
        with raises(ValueError) as stale:
            rv.audit(mutated, region)
        ensure("stale" in str(stale.exception), "changed artifact accepted the old region")
        with raises(ValueError) as fault:
            rv.audit(mutated, rv.locate(mutated))
        ensure(f"{diagnostic} at leaf word {pc}" in str(fault.exception), "wrong site or diagnostic")


def _proof() -> None:
    image, _ = rv.build(rv.program())
    region = rv.locate(image)
    checked = rv.proof(TOOLS.parent, region.code)
    ensure(checked["rocqchk_axioms"] == [], "unexpected RV64 search assumption")
    stale = rv.locate(rv.changed(image, region, 4, 0x00154283))
    with raises(RuntimeError) as err:
        rv.proof(TOOLS.parent, stale.code)
    ensure("RVSearchImage.v failed" in str(err.exception), "overread escaped image witness")


def cases() -> list[Case]:
    return [
        Case("RV64 search checks both edges and rejects stale or corrupted code", _maps),
        Case("RV64 search binds the scalar and denied paths to linked words", _proof, lane="toolchain"),
    ]
