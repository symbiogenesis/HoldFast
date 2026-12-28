# SPDX-License-Identifier: Apache-2.0
"""Check zero and repeated demand on a represented span with conditional failure."""

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, elaborate, graded_exchange, parser, sync_lowering

ROOT = TOOLS.parent


def _grades() -> None:
    source = (ROOT / graded_exchange.FIXTURE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        for site, changed, kind in (
            (b"repeated + repeated + last", b"repeated + repeated + unused + last", "exact"),
            (b"NatBound(3)", b"NatBound(1)", "bounded"),
        ):
            mutant = source.replace(site, changed, 1)
            parsed = parser.parse_source(compiled, mutant, surface=True)
            with raises(HoldFastError) as refused:
                elaborate.elaborate(mutant, parsed)
            ensure(f"fails {kind} computation demand" in str(refused.exception), str(refused.exception))


def _controls() -> None:
    source = (ROOT / graded_exchange.FIXTURE).read_bytes()
    middle = b"Exchange(ref dst, y);"
    with parser.cached_build(ROOT) as compiled:
        for site, changed, code in (
            (b"let repeated =", b"Exchange(ref dst, x); let repeated =", 4),
            (b"return Err(Cancelled);", b"Exchange(ref dst, z); return Err(Cancelled);", 3),
            (middle, middle + b" " + middle, 6),
        ):
            mutant = source.replace(site, changed)
            parsed = parser.parse_source(compiled, mutant, surface=True)
            lowered = sync_lowering.lower_module(mutant, parsed)
            if code == 6:
                sync_lowering.verify_lowered_c(lowered, graded_exchange._DRIVER)
                lowered = graded_exchange._instrument(lowered)
            with raises(RuntimeError) as refused:
                sync_lowering.verify_lowered_c(lowered, graded_exchange._DRIVER)
            ensure(f"C11 execution exited {code} at -O0:" in str(refused.exception),
                   f"exchange control failed at the wrong observation: {refused.exception}")


def _invisible_accesses() -> None:
    source = (ROOT / graded_exchange.FIXTURE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        clean = sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))
    for site, change in (
        ("prior = holdfast_span_read", "(void)holdfast_span_read(backing, &window, 0UL);\n    prior = holdfast_span_read"),
        ("&window, dst, 1UL, 2UL", "&window, dst, 1UL, 3UL"),
    ):
        mutated = clean.c_source.replace(site, change)
        ensure(mutated != clean.c_source, f"missing exchange site {site}")
        fault = replace(clean, c_source=mutated)
        sync_lowering.verify_lowered_c(fault, graded_exchange._DRIVER)
        with raises(RuntimeError) as refused:
            sync_lowering.verify_lowered_c(graded_exchange._instrument(fault), graded_exchange._DRIVER)
        ensure("C11 execution exited 6 at -O0:" in str(refused.exception), str(refused.exception))


def cases() -> list[Case]:
    return [
        Case("exchange refuses stale zero and repeated demand", _grades, lane="toolchain"),
        Case("exchange distinguishes duplicate writes and continued evaluation", _controls, lane="toolchain"),
        Case("exchange distinguishes extra reads and wider slices", _invisible_accesses, lane="toolchain"),
    ]
