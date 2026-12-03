# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25at/Q25em/Q25bb checked arithmetic replay on guarded compound word expressions."""

from __future__ import annotations

import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    elaboration_check,
    parser,
    solver_ledger,
)

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
COPY_SERVICE_HF = ROOT / "examples" / "copy_service.hf"


def _copy_service_check_arithmetic() -> None:
    source = parser.read_source(COPY_SERVICE_HF)
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed, require_word_proofs=True)
    solver_ledger.check_kernel_profile(checked.gallina)
    ensure(not solver_ledger.ledger(checked.gallina), "examples/copy_service.hf must declare zero solver axioms")
    word_exports = solver_ledger.word_exports(checked.gallina)
    ensure(len(word_exports) == 23, f"expected 23 word-equation lemmas on copy_service.hf, got {len(word_exports)}")

    receipt = elaboration_check.check_arithmetic(ROOT, COPY_SERVICE_HF)
    ensure(receipt["status"] == "kernel-checked", f"unexpected check-arithmetic status: {receipt}")
    ensure(
        cast("int", receipt["word_operation_checks"]) == 23,
        f"expected 23 kernel-checked word operations, got {receipt['word_operation_checks']}",
    )


def _guarded_compound_word_replay() -> None:
    source = b"""module GuardedCompoundWordReplay;

private usize Identity(usize v) effects none => v;

public usize GuardedOffsets(u32 x, bool pickSecond)
    effects none
{
    let off = usize.From(x) * 16usize;
    let other = usize.From(x) * 4096usize;
    if (off > 1008usize || other > 258048usize) {
        return 0usize;
    }
    let first = Identity(off + 4usize);
    let second = Identity(off + 8usize);
    if (pickSecond) {
        return second;
    }
    return first;
}
"""
    with (
        parser.cached_build(ROOT) as compiled,
        tempfile.TemporaryDirectory(prefix="holdfast-copy-word-") as tmp,
        tempfile.TemporaryDirectory(prefix="holdfast-copy-word-prelude-") as prelude_tmp,
    ):
        directory = Path(tmp)
        prelude_dir = Path(prelude_tmp)
        steps: list[dict[str, object]] = []
        fixture = elaboration_check.Fixture("guarded-compound-word-replay", source, word_proofs=True)
        row = elaboration_check._case(compiled, fixture, directory, 0, steps, prelude_dir=prelude_dir)
        ensure(row["category"] == "accepted", f"unexpected fixture outcome: {row}")
        ensure(
            cast("int", row["word_operation_checks"]) == 4,
            f"expected 4 word operations (2 products + 2 guarded additions), got {row['word_operation_checks']}",
        )
        gallina = Path(str(row["gallina"])).read_text(encoding="utf-8")
        ensure(not solver_ledger.ledger(gallina), "guarded compound fixture must declare zero solver axioms")
        ensure(
            gallina.count("holdfast_int_le (4 : Corelib.Init.Datatypes.nat)") >= 2,
            "expected abstracted <= 1008usize guard premises on both + 4usize and + 8usize lemmas",
        )
        chk_flags = ["-Q", prelude_tmp, "", "-R", tmp, "HoldFastElaboration"]
        kernel_out = elaboration_check._run(
            elaboration_check._opam(["rocqchk", "-silent", "-o", *chk_flags, "HoldFastPrelude", str(row["library"])]),
            directory,
            directory / "kernel.log",
            steps,
            combined_output=True,
        )
        solver_ledger.audit_rocqchk_context(kernel_out)


def _negative_compound_word_controls() -> None:
    overflowing_guard = b"""module OverflowingCompoundGuard;

public usize BadOverflowingGuard(u32 x)
    effects none
{
    let off = usize.From(x) * 4294967297usize;
    if (off > 18446744073709551612usize) {
        return 0usize;
    }
    return off + 4usize;
}
"""
    unguarded_addition = b"""module UnguardedCompoundAdd;

public usize BadUnguarded(u32 x)
    effects none
{
    let off = usize.From(x) * 4294967297usize;
    return off + 4usize;
}
"""
    insufficient_abstract_guard = b"""module InsufficientAbstractGuard;

public usize BadAbstractGuard(u32 x)
    effects none
{
    let off = usize.From(x) * 16usize;
    if (off > 18446744073709551612usize) {
        return 0usize;
    }
    return off + 4usize;
}
"""
    with parser.cached_build(ROOT) as compiled:
        for label, source in (
            ("overflowing guard", overflowing_guard),
            ("unguarded compound addition", unguarded_addition),
        ):
            parsed = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"{label} must be refused") as raised:
                elaborate.elaborate(source, parsed, require_word_proofs=True)
            ensure(
                raised.exception.kind == "type" and "may overflow" in raised.exception.message,
                f"unexpected refusal for {label}: {raised.exception}",
            )

    with tempfile.TemporaryDirectory(prefix="holdfast-copy-word-neg-") as tmp:
        bad_path = Path(tmp) / "InsufficientAbstractGuard.hf"
        bad_path.write_bytes(insufficient_abstract_guard)
        with raises(RuntimeError, msg="Rocq replay must refuse overflowing abstract guard"):
            elaboration_check.check_arithmetic(ROOT, bad_path)


def cases() -> list[Case]:
    return [
        Case(
            "Q25bb full check-arithmetic replay on examples/copy_service.hf",
            _copy_service_check_arithmetic,
            lane="toolchain",
        ),
        Case(
            "Guarded compound let-bound word expression replay",
            _guarded_compound_word_replay,
            lane="toolchain",
        ),
        Case(
            "Negative controls refuse overflowing guard and unguarded compound addition",
            _negative_compound_word_controls,
            lane="toolchain",
        ),
    ]
