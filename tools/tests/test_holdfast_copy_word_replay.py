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
    gallina_module_name,
    parser,
    rocq_cache,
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

    receipt = elaboration_check.check_arithmetic(ROOT, COPY_SERVICE_HF, portable=True)
    checks = cast("list[dict[str, object]]", receipt["widths"])
    ensure([(c["usize_bits"], c["word_operation_checks"], c["status"]) for c in checks]
           == [(32, 23, "kernel-checked"), (64, 23, "kernel-checked")], str(receipt))


def _guarded_compound_word_replay() -> None:
    source = b"""module GuardedCompoundWordReplay;

private usize Identity(usize v) ~> none => v;

public usize GuardedOffsets(u32 x, bool pickSecond)
    ~> none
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
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed, require_word_proofs=True)
    word_checks = solver_ledger.word_exports(checked.gallina)
    ensure(
        len(word_checks) == 4,
        f"expected 4 word operations (2 products + 2 guarded additions), got {len(word_checks)}",
    )
    ensure(not solver_ledger.ledger(checked.gallina), "guarded compound fixture must declare zero solver axioms")
    ensure(
        checked.gallina.count("holdfast_int_le (4 : Corelib.Init.Datatypes.nat)") >= 2,
        "expected abstracted <= 1008usize guard premises on both + 4usize and + 8usize lemmas",
    )
    rocq_mod = gallina_module_name(checked.module)
    exports = [*solver_ledger.math_exports(checked.gallina), *word_checks]
    audit_body = "".join(f"Print Assumptions {rocq_mod}.{name}.\n" for name in exports)
    rocq_cache.replay_gallina(
        "GuardedCompoundWordReplay",
        checked.gallina,
        audit_body,
        expected_reports=len(exports),
        audit_module=rocq_mod,
        entries=(),
    )


def _negative_compound_word_controls() -> None:
    overflowing_guard = b"""module OverflowingCompoundGuard;

public usize BadOverflowingGuard(u32 x)
    ~> none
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
    ~> none
{
    let off = usize.From(x) * 4294967297usize;
    return off + 4usize;
}
"""
    insufficient_abstract_guard = b"""module InsufficientAbstractGuard;

public usize BadAbstractGuard(u32 x)
    ~> none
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


def _portable_offsets() -> None:
    guarded = b"""module Offsets;
definition usize Offset(u32 slot) requires slot <= 268435455u32 => usize.From(slot) * 16usize;
definition usize Reversed(u32 slot) requires slot < 268435456u32 => 16usize * usize.From(slot);
definition usize HighBits(usize x) => ShiftRight(x, 31usize);
"""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Offsets.hf"
        path.write_bytes(guarded)
        result = elaboration_check.check_arithmetic(ROOT, path, portable=True)
        checks = cast("list[dict[str, object]]", result["widths"])
        ensure([c["usize_bits"] for c in checks] == [32, 64], str(result))
        ensure(len({c["gallina_sha256"] for c in checks}) == 2, "width replays shared the same proof")
        ensure(all(c["source_sha256"] == result["source_sha256"] and c["word_operation_checks"] == 3
                   and c["status"] == "kernel-checked" for c in checks), str(result))
        for guard in (b"", b" requires slot <= 268435456u32"):
            path.write_bytes(guarded.replace(b" requires slot <= 268435455u32", guard))
            with raises(HoldFastError) as raised:
                elaboration_check.check_arithmetic(ROOT, path, portable=True)
            ensure("32-bit usize: integer multiplication" in raised.exception.message
                   and raised.exception.line == 2, str(raised.exception))
        path.write_bytes(guarded.replace(b"31usize", b"32usize"))
        with raises(HoldFastError) as shift:
            elaboration_check.check_arithmetic(ROOT, path, portable=True)
        ensure("32-bit usize" in shift.exception.message and "shift count < 32" in shift.exception.message
               and shift.exception.line == 4, str(shift.exception))
        ensure(elaboration_check.check_arithmetic(ROOT, path)["status"] == "kernel-checked",
               "failed 32-bit replay changed the default width")


def cases() -> list[Case]:
    return [
        Case("replay guarded offsets at both usize widths and reject the first overflow", _portable_offsets,
             lane="toolchain"),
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
