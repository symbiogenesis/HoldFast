# SPDX-License-Identifier: Apache-2.0
"""Replay [loops that lend values](../../docs/language/loan-analysis.md#lending-filtering-loops-with-borrowed-returns)
in Rocq and C11, including loans carried across iterations.
"""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    HoldFastError,
    elaborate,
    env,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
LENDING_LOOP_LOWERING_V: Final = TOOLS_DIR / "rocq" / "lending_loop_lowering.v"
RESOURCE_UNITS: Final = (
    "sync_core", "source_safety_resources", "source_safety", "source_safety_steps",
    "source_safety_calls", "source_safety_execution", "source_safety_chain",
    "source_safety_ranges", "source_safety_protected", "source_safety_range_call",
    "lending_loop_resources",
)
RESOURCE_THEOREMS: Final = (
    "LendingResources.correspondence", "LendingResources.resume", "LendingResources.budget",
    "LendingResources.Trial.inhabited", "LendingResources.Trial.handoff_and_controls",
)

LENDING_LOOP_LOWERING_THEOREMS: Final[tuple[str, ...]] = (
    "lending_filter_hit_exit_preserves_writeback_frame_and_restores",
    "lending_filter_break_exit_preserves_writeback_and_restores",
    "lending_filter_exhaustion_exit_preserves_writeback_and_restores",
    "lending_filter_empty_range_exit_unchanged",
    "conditional_continue_carries_writeback_and_decreases_measure",
    "out_init_sound_on_all_returning_exits",
    "missing_out_init_refused_on_any_exit",
    "carried_nested_field_while_writeback_frame_and_reuse",
    "shared_input_borrow_while_preserves_region_and_frame",
    "refuse_carried_place_rebinding",
    "refuse_overlapping_loan_surviving_back_edge",
    "refuse_missing_restoration_on_early_exit",
    "lowered_c_lending_loops_agree_with_source",
)

QUALIFICATION_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module LendingLoopLoweringTrial;

public record ByteView<region 'owner>(in<'owner> Span<byte> Bytes);

public record InnerBox(byte Leaf, byte Tag);
public record OuterBox(InnerBox Inner, byte Flag);
public record PairBox(byte Count, byte Frame);

public Result<ByteView<'owner>, bool> FilterRangeWithOut<region 'owner>(
    ref<'owner> Span<byte> buf,
    usize start,
    bool accept,
    out usize selectedIndex
)
    ~> writes(buf, selectedIndex)
    requires buf.CanRead && buf.CanWrite && start <= buf.Length
    ensures buf.CanRead && buf.CanWrite && buf.Length == old(buf.Length)
{
    let len = buf.Length;
    var exitPos = len;
    foreach (let i in start .. len)
        invariant buf.CanRead
        invariant buf.CanWrite
        invariant buf.Length == len
        invariant i <= len
        invariant exitPos <= len
        decreases len - i
    {
        if (buf[i] == 0u8) {
            buf[i] = 9u8;
            continue;
        }
        if (!accept) {
            exitPos = i;
            break;
        }
        let selected = buf.Slice(i, 1usize).ReadOnly();
        selectedIndex = i;
        return Ok(ByteView(in selected));
    }
    selectedIndex = exitPos;
    return Err(false);
}

public byte ReuseAfterFilter(
    ref Span<byte> buf,
    usize start,
    out usize selectedIndex
)
    ~> writes(buf, selectedIndex)
    requires buf.CanRead && buf.CanWrite && buf.Length >= 1usize && start <= buf.Length
{
    let outcome = FilterRangeWithOut(ref buf, start, true, out selectedIndex);
    match (outcome) {
        Ok(found) => {
            let _view = found;
            let firstByte = buf[0usize];
            buf[0usize] = 55u8;
            return firstByte;
        },
        Err(_) => {
            buf[0usize] = 66u8;
            return 0u8;
        }
    }
}

public byte WalkMutableCursor(ref OuterBox cur, usize steps, bool stop)
    ~> writes(cur)
{
    var cursor = ref cur.Inner.Leaf;
    var i = 0usize;
    while (i < steps)
        invariant i <= steps
        decreases steps - i
    {
        cursor = cursor.WrappingAdd(1u8);
        i = i + 1usize;
        if (stop) {
            return cursor;
        }
    }
    return cur.Inner.Leaf;
}

public byte WriteAfterWalk(ref OuterBox cur, usize steps, bool stop)
    ~> writes(cur)
{
    let observed = WalkMutableCursor(ref cur, steps, stop);
    cur.Inner = InnerBox(cur.Inner.Leaf, 72u8);
    return observed;
}

public in<'a> byte SelectFirstShared<region 'a, region 'b>(
    in<'a> byte first,
    in<'b> byte second,
    ref PairBox state,
    usize steps,
    bool early
)
    ~> reads(first, second), writes(state)
{
    let _unused = second;
    var i = 0usize;
    while (i < steps)
        invariant i <= steps
        decreases steps - i
    {
        state.Count = state.Count.WrappingAdd(1u8);
        i = i + 1usize;
        if (early) {
            return first;
        }
    }
    return first;
}
"""

NEGATIVE_SOURCE_CONTROLS: Final[tuple[tuple[str, bytes, bytes, bytes, str, str], ...]] = (
    (
        "missing_out_init_on_hit",
        b"        selectedIndex = i;\n",
        b"",
        b"return Ok(ByteView(in selected));",
        "type",
        "cannot return before 'out' parameter 'selectedIndex' is initialized",
    ),
    (
        "missing_out_init_on_fallthrough",
        b"    selectedIndex = exitPos;\n",
        b"",
        b"return Err(false);",
        "type",
        "cannot return before 'out' parameter 'selectedIndex' is initialized",
    ),
    (
        "overlapping_back_edge_view_write",
        b"        return Ok(ByteView(in selected));",
        b"        buf[i] = 8u8;\n        return Ok(ByteView(in selected));",
        b"foreach (let i in start .. len)",
        "type",
        "cannot prove returned slice is disjoint from an update to 'buf'",
    ),
    (
        "overlapping_back_edge_carried_write",
        b"        cursor = cursor.WrappingAdd(1u8);",
        b"        cur.Inner = InnerBox(42u8, 71u8);\n        cursor = cursor.WrappingAdd(1u8);",
        b"cur.Inner = InnerBox(42u8, 71u8);",
        "type",
        "suspended-parent",
    ),
    (
        "carried_place_rebinding",
        b"        cursor = cursor.WrappingAdd(1u8);\n        i = i + 1usize;",
        b"        cursor = cursor.WrappingAdd(1u8);\n        cursor = ref cur.Inner.Tag;\n        i = i + 1usize;",
        b"cursor = ref cur.Inner.Tag;",
        "unsupported",
        "rebinding enclosing borrow 'cursor' across a loop",
    ),
    (
        "unrelated_region_shared_return",
        b"        if (early) {\n            return first;\n        }",
        b"        if (early) {\n            return second;\n        }",
        b"return second;",
        "type",
        "region ''b' does not outlive required region ''a'",
    ),
)

_SHARED_C_TEST_BODY: Final[str] = """\
    unsigned char backing_hit[8] = {44U, 0U, 0U, 7U, 31U, 61U, 99U, 123U};
    struct holdfast_span_byte buf_hit = {0UL, 100UL, 5UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool res_hit = {0};
    unsigned long idx_hit = 999UL;
    FilterRangeWithOut(backing_hit, &res_hit, &buf_hit, 1UL, 1, &idx_hit);

    unsigned char backing_brk[8] = {44U, 0U, 7U, 31U, 61U, 99U, 123U, 77U};
    struct holdfast_span_byte buf_brk = {0UL, 200UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool res_brk = {0};
    unsigned long idx_brk = 999UL;
    FilterRangeWithOut(backing_brk, &res_brk, &buf_brk, 1UL, 0, &idx_brk);

    unsigned char backing_exh[8] = {44U, 0U, 0U, 0U, 61U, 99U, 123U, 77U};
    struct holdfast_span_byte buf_exh = {0UL, 300UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool res_exh = {0};
    unsigned long idx_exh = 999UL;
    FilterRangeWithOut(backing_exh, &res_exh, &buf_exh, 1UL, 1, &idx_exh);

    unsigned char backing_emp[8] = {44U, 0U, 7U, 31U, 61U, 99U, 123U, 77U};
    struct holdfast_span_byte buf_emp = {0UL, 400UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool res_emp = {0};
    unsigned long idx_emp = 999UL;
    FilterRangeWithOut(backing_emp, &res_emp, &buf_emp, 4UL, 1, &idx_emp);

    unsigned char backing_reuse[8] = {44U, 0U, 19U, 31U, 61U, 99U, 123U, 77U};
    struct holdfast_span_byte buf_reuse = {0UL, 500UL, 4UL, 1, 1, 1};
    unsigned long idx_reuse = 999UL;
    unsigned char reuse_byte = ReuseAfterFilter(backing_reuse, &buf_reuse, 1UL, &idx_reuse);

    struct holdfast_OuterBox ob_emp = {{254U, 71U}, 42U};
    unsigned char w_emp = WriteAfterWalk(&ob_emp, 0UL, 0);
    struct holdfast_OuterBox ob_ear = {{254U, 71U}, 42U};
    unsigned char w_ear = WriteAfterWalk(&ob_ear, 3UL, 1);
    struct holdfast_OuterBox ob_ord = {{254U, 71U}, 42U};
    unsigned char w_ord = WriteAfterWalk(&ob_ord, 3UL, 0);

    struct holdfast_PairBox pb_emp = {254U, 61U};
    unsigned char s_emp = SelectFirstShared(5U, 9U, &pb_emp, 0UL, 0);
    struct holdfast_PairBox pb_ear = {254U, 61U};
    unsigned char s_ear = SelectFirstShared(5U, 9U, &pb_ear, 3UL, 1);
    struct holdfast_PairBox pb_ord = {254U, 61U};
    unsigned char s_ord = SelectFirstShared(5U, 9U, &pb_ord, 3UL, 0);
"""

_C_ORACLE_CHECKS: Final[str] = """\
    int oracle_rc = 0;
    if (!res_hit.is_ok || idx_hit != 3UL
        || res_hit.ok.Bytes.base != 103UL || res_hit.ok.Bytes.length != 1UL
        || !res_hit.ok.Bytes.tag || !res_hit.ok.Bytes.perm_read || res_hit.ok.Bytes.perm_write
        || backing_hit[res_hit.ok.Bytes.cursor] != 7U
        || backing_hit[0] != 44U || backing_hit[1] != 9U || backing_hit[2] != 9U
        || backing_hit[3] != 7U || backing_hit[4] != 31U || backing_hit[5] != 61U
        || backing_hit[6] != 99U || backing_hit[7] != 123U
        || buf_hit.base != 100UL || buf_hit.length != 5UL
        || !buf_hit.tag || !buf_hit.perm_read || !buf_hit.perm_write) {
        oracle_rc = 1;
    } else if (res_brk.is_ok || idx_brk != 2UL
               || backing_brk[0] != 44U || backing_brk[1] != 9U || backing_brk[2] != 7U
               || backing_brk[3] != 31U || backing_brk[4] != 61U || backing_brk[5] != 99U
               || buf_brk.base != 200UL || buf_brk.length != 4UL
               || !buf_brk.tag || !buf_brk.perm_read || !buf_brk.perm_write) {
        oracle_rc = 2;
    } else if (res_exh.is_ok || idx_exh != 4UL
               || backing_exh[0] != 44U || backing_exh[1] != 9U || backing_exh[2] != 9U
               || backing_exh[3] != 9U || backing_exh[4] != 61U || backing_exh[5] != 99U
               || buf_exh.base != 300UL || buf_exh.length != 4UL
               || !buf_exh.tag || !buf_exh.perm_read || !buf_exh.perm_write) {
        oracle_rc = 3;
    } else if (res_emp.is_ok || idx_emp != 4UL
               || backing_emp[0] != 44U || backing_emp[1] != 0U || backing_emp[2] != 7U
               || backing_emp[3] != 31U || backing_emp[4] != 61U || backing_emp[5] != 99U
               || buf_emp.base != 400UL || buf_emp.length != 4UL
               || !buf_emp.tag || !buf_emp.perm_read || !buf_emp.perm_write) {
        oracle_rc = 4;
    } else if (reuse_byte != 44U || idx_reuse != 2UL
               || backing_reuse[0] != 55U || backing_reuse[1] != 9U
               || backing_reuse[2] != 19U || backing_reuse[4] != 61U) {
        oracle_rc = 5;
    } else if (w_emp != 254U || ob_emp.Inner.Leaf != 254U || ob_emp.Inner.Tag != 72U || ob_emp.Flag != 42U) {
        oracle_rc = 6;
    } else if (w_ear != 255U || ob_ear.Inner.Leaf != 255U || ob_ear.Inner.Tag != 72U || ob_ear.Flag != 42U) {
        oracle_rc = 7;
    } else if (w_ord != 1U || ob_ord.Inner.Leaf != 1U || ob_ord.Inner.Tag != 72U || ob_ord.Flag != 42U) {
        oracle_rc = 8;
    } else if (s_emp != 5U || pb_emp.Count != 254U || pb_emp.Frame != 61U) {
        oracle_rc = 9;
    } else if (s_ear != 5U || pb_ear.Count != 255U || pb_ear.Frame != 61U) {
        oracle_rc = 10;
    } else if (s_ord != 5U || pb_ord.Count != 1U || pb_ord.Frame != 61U) {
        oracle_rc = 11;
    }
"""

_QUALIFICATION_DRIVER_C: Final[str] = f"""\
#include <stdio.h>
int main(void) {{
{_SHARED_C_TEST_BODY}
    printf("hit=%d:%lu:%u:%lu,%lu,%d,%d,%d:%u,%u,%u,%u,%u,%u,%u,%u:%lu,%lu,%d,%d,%d\\n",
           res_hit.is_ok, idx_hit,
           backing_hit[res_hit.ok.Bytes.cursor],
           res_hit.ok.Bytes.base, res_hit.ok.Bytes.length,
           res_hit.ok.Bytes.tag, res_hit.ok.Bytes.perm_read, res_hit.ok.Bytes.perm_write,
           backing_hit[0], backing_hit[1], backing_hit[2], backing_hit[3],
           backing_hit[4], backing_hit[5], backing_hit[6], backing_hit[7],
           buf_hit.base, buf_hit.length, buf_hit.tag, buf_hit.perm_read, buf_hit.perm_write);
    printf("brk=%d:%lu:%u,%u,%u,%u,%u,%u:%lu,%lu,%d,%d,%d\\n",
           res_brk.is_ok, idx_brk,
           backing_brk[0], backing_brk[1], backing_brk[2],
           backing_brk[3], backing_brk[4], backing_brk[5],
           buf_brk.base, buf_brk.length, buf_brk.tag, buf_brk.perm_read, buf_brk.perm_write);
    printf("exh=%d:%lu:%u,%u,%u,%u,%u,%u:%lu,%lu,%d,%d,%d\\n",
           res_exh.is_ok, idx_exh,
           backing_exh[0], backing_exh[1], backing_exh[2],
           backing_exh[3], backing_exh[4], backing_exh[5],
           buf_exh.base, buf_exh.length, buf_exh.tag, buf_exh.perm_read, buf_exh.perm_write);
    printf("emp=%d:%lu:%u,%u,%u,%u,%u,%u:%lu,%lu,%d,%d,%d\\n",
           res_emp.is_ok, idx_emp,
           backing_emp[0], backing_emp[1], backing_emp[2],
           backing_emp[3], backing_emp[4], backing_emp[5],
           buf_emp.base, buf_emp.length, buf_emp.tag, buf_emp.perm_read, buf_emp.perm_write);
    printf("reuse=%u:%lu:%u,%u,%u,%u\\n",
           reuse_byte, idx_reuse,
           backing_reuse[0], backing_reuse[1], backing_reuse[2], backing_reuse[4]);
    printf("walk=%u:%u,%u,%u|%u:%u,%u,%u|%u:%u,%u,%u\\n",
           w_emp, ob_emp.Inner.Leaf, ob_emp.Inner.Tag, ob_emp.Flag,
           w_ear, ob_ear.Inner.Leaf, ob_ear.Inner.Tag, ob_ear.Flag,
           w_ord, ob_ord.Inner.Leaf, ob_ord.Inner.Tag, ob_ord.Flag);
    printf("shared=%u:%u,%u|%u:%u,%u|%u:%u,%u\\n",
           s_emp, pb_emp.Count, pb_emp.Frame,
           s_ear, pb_ear.Count, pb_ear.Frame,
           s_ord, pb_ord.Count, pb_ord.Frame);
{_C_ORACLE_CHECKS}
    return oracle_rc;
}}
"""

_CCOMP_QUALIFICATION_DRIVER_C: Final[str] = f"""\
int main(void) {{
{_SHARED_C_TEST_BODY}
{_C_ORACLE_CHECKS}
    return oracle_rc;
}}
"""


def _oracle_filter_range(
    backing: list[int],
    base: int,
    length: int,
    start: int,
    accept: bool,
) -> tuple[bool, int, tuple[int, int, int, int, int] | None, list[int], tuple[int, int, int, int, int]]:
    """Independent Python reference oracle for ``FilterRangeWithOut`` across all 4 exits."""
    post = list(backing)
    exit_pos = length
    for i in range(start, length):
        if post[i] == 0:
            post[i] = 9
            continue
        if not accept:
            exit_pos = i
            break
        view_desc = (base + i, 1, 1, 1, 0)
        owner_desc = (base, length, 1, 1, 1)
        return (True, i, view_desc, post, owner_desc)
    owner_desc = (base, length, 1, 1, 1)
    return (False, exit_pos, None, post, owner_desc)


def _oracle_walk_after(leaf: int, tag: int, flag: int, steps: int, stop: bool) -> tuple[int, int, int, int]:
    """Independent Python reference oracle for ``WriteAfterWalk``."""
    cur_leaf = leaf
    for _ in range(steps):
        cur_leaf = (cur_leaf + 1) & 0xFF
        if stop:
            break
    _ = tag
    return (cur_leaf, cur_leaf, 72, flag)


def _oracle_shared_view(first: int, count: int, frame: int, steps: int, early: bool) -> tuple[int, int, int]:
    """Independent Python reference oracle for ``SelectFirstShared``."""
    cur_count = count
    for _ in range(steps):
        cur_count = (cur_count + 1) & 0xFF
        if early:
            break
    return (first, cur_count, frame)


def _expected_oracle_stdout() -> str:
    hit_ok, hit_idx, hit_vdesc, hit_post, hit_odesc = _oracle_filter_range(
        [44, 0, 0, 7, 31, 61, 99, 123], 100, 5, 1, True,
    )
    if not hit_ok or hit_vdesc is None:
        raise ValueError("expected hit oracle outcome")
    brk_ok, brk_idx, _, brk_post, brk_odesc = _oracle_filter_range(
        [44, 0, 7, 31, 61, 99, 123, 77], 200, 4, 1, False,
    )
    exh_ok, exh_idx, _, exh_post, exh_odesc = _oracle_filter_range(
        [44, 0, 0, 0, 61, 99, 123, 77], 300, 4, 1, True,
    )
    emp_ok, emp_idx, _, emp_post, emp_odesc = _oracle_filter_range(
        [44, 0, 7, 31, 61, 99, 123, 77], 400, 4, 4, True,
    )
    _, reuse_idx, _, reuse_post, _ = _oracle_filter_range(
        [44, 0, 19, 31, 61, 99, 123, 77], 500, 4, 1, True,
    )
    reuse_byte = reuse_post[0]
    reuse_post[0] = 55

    w_emp = _oracle_walk_after(254, 71, 42, 0, False)
    w_ear = _oracle_walk_after(254, 71, 42, 3, True)
    w_ord = _oracle_walk_after(254, 71, 42, 3, False)

    s_emp = _oracle_shared_view(5, 254, 61, 0, False)
    s_ear = _oracle_shared_view(5, 254, 61, 3, True)
    s_ord = _oracle_shared_view(5, 254, 61, 3, False)

    return (
        f"hit={int(hit_ok)}:{hit_idx}:{hit_post[hit_idx]}:"
        f"{hit_vdesc[0]},{hit_vdesc[1]},{hit_vdesc[2]},{hit_vdesc[3]},{hit_vdesc[4]}:"
        f"{','.join(str(b) for b in hit_post[:8])}:"
        f"{hit_odesc[0]},{hit_odesc[1]},{hit_odesc[2]},{hit_odesc[3]},{hit_odesc[4]}\n"
        f"brk={int(brk_ok)}:{brk_idx}:{','.join(str(b) for b in brk_post[:6])}:"
        f"{brk_odesc[0]},{brk_odesc[1]},{brk_odesc[2]},{brk_odesc[3]},{brk_odesc[4]}\n"
        f"exh={int(exh_ok)}:{exh_idx}:{','.join(str(b) for b in exh_post[:6])}:"
        f"{exh_odesc[0]},{exh_odesc[1]},{exh_odesc[2]},{exh_odesc[3]},{exh_odesc[4]}\n"
        f"emp={int(emp_ok)}:{emp_idx}:{','.join(str(b) for b in emp_post[:6])}:"
        f"{emp_odesc[0]},{emp_odesc[1]},{emp_odesc[2]},{emp_odesc[3]},{emp_odesc[4]}\n"
        f"reuse={reuse_byte}:{reuse_idx}:{reuse_post[0]},{reuse_post[1]},{reuse_post[2]},{reuse_post[4]}\n"
        f"walk={w_emp[0]}:{w_emp[1]},{w_emp[2]},{w_emp[3]}|"
        f"{w_ear[0]}:{w_ear[1]},{w_ear[2]},{w_ear[3]}|"
        f"{w_ord[0]}:{w_ord[1]},{w_ord[2]},{w_ord[3]}\n"
        f"shared={s_emp[0]}:{s_emp[1]},{s_emp[2]}|"
        f"{s_ear[0]}:{s_ear[1]},{s_ear[2]}|"
        f"{s_ord[0]}:{s_ord[1]},{s_ord[2]}\n"
    )


def _check_negative_source_controls(compiled: parser.Build) -> list[dict[str, object]]:
    results: list[dict[str, object]] = []
    for name, anchor, replacement, column_needle, expected_kind, expected_msg in NEGATIVE_SOURCE_CONTROLS:
        if QUALIFICATION_SOURCE.count(anchor) != 1:
            raise ValueError(f"expected unique anchor for negative control {name!r}")
        invalid = QUALIFICATION_SOURCE.replace(anchor, replacement)
        parsed = parser.parse_source(compiled, invalid, surface=True)
        try:
            elaborate.elaborate(invalid, parsed)
        except HoldFastError as error:
            target_line = next(
                num for num, line in enumerate(invalid.splitlines(), 1) if column_needle in line
            )
            target_col = invalid.splitlines()[target_line - 1].index(column_needle) + 1
            if (
                error.kind != expected_kind
                or (error.line, error.column) != (target_line, target_col)
                or expected_msg not in error.message
            ):
                raise ValueError(
                    f"negative control {name!r} rejected with wrong error: "
                    f"{error.kind}:{error.line}:{error.column}: {error.message}"
                ) from error
            results.append({
                "name": name,
                "kind": error.kind,
                "line": error.line,
                "column": error.column,
                "message": error.message,
            })
        else:
            raise AssertionError(f"negative control {name!r} unexpectedly passed elaboration")
    return results


def _inject_fault(c_source: str, fault_name: str) -> str:
    """Mutate lowered C11 source to simulate a broken lowering pass for fault injection."""
    if fault_name == "dropped_restoration":
        marker = "    FilterRangeWithOut(backing_hit, &res_hit, &buf_hit, 1UL, 1, &idx_hit);"
        if marker not in c_source:
            raise ValueError("dropped_restoration fault site not found")
        return c_source.replace(
            marker,
            f"{marker}\n    buf_hit.perm_write = 0;",
            1,
        )
    if fault_name == "skipped_out_init":
        marker = "(*selectedIndex) = i;"
        if marker not in c_source:
            raise ValueError("skipped_out_init fault site not found")
        return c_source.replace(marker, "/* fault: skipped (*selectedIndex) = i */", 1)
    if fault_name == "corrupted_frame_byte":
        marker = "    FilterRangeWithOut(backing_hit, &res_hit, &buf_hit, 1UL, 1, &idx_hit);"
        if marker not in c_source:
            raise ValueError("corrupted_frame_byte fault site not found")
        return c_source.replace(
            marker,
            f"{marker}\n    backing_hit[5] ^= 0x01U;",
            1,
        )
    raise ValueError(f"unknown fault control: {fault_name!r}")


def _run_fault_injection_controls(
    lowered: sync_lowering.LoweredModule,
    expected_stdout: str,
) -> list[dict[str, object]]:
    fault_names = ("dropped_restoration", "skipped_out_init", "corrupted_frame_byte")
    combined_base = f"{lowered.c_source}\n{_QUALIFICATION_DRIVER_C}\n"
    results: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="holdfast-lending-faults-") as tmp:
        tmp_dir = Path(tmp)
        for name in fault_names:
            mutated = _inject_fault(combined_base, name)
            c_path = tmp_dir / f"fault_{name}.c"
            exe_path = tmp_dir / f"fault_{name}"
            c_path.write_text(mutated, encoding="utf-8", newline="")
            comp = subprocess.run(
                ["cc", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(exe_path)],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"fault injection {name!r} failed to compile cleanly:\n{comp.stderr.strip()}")
            run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, text=True, check=False, timeout=60)
            detected = run.returncode != 0 and run.stdout != expected_stdout
            if not detected:
                raise AssertionError(
                    f"fault injection {name!r} escaped detection "
                    f"(rc={run.returncode}, stdout={run.stdout!r})"
                )
            results.append({
                "name": name,
                "detected": True,
                "returncode": run.returncode,
                "stdout_changed": run.stdout != expected_stdout,
            })
    return results


def _verify_lowering_receipts(lowered: sync_lowering.LoweredModule) -> dict[str, object]:
    sigs = cast("list[dict[str, object]]", lowered.receipt["executable_signatures"])
    sig_names = {cast("str", entry["name"]) for entry in sigs}
    expected_fns = {
        "FilterRangeWithOut",
        "ReuseAfterFilter",
        "WalkMutableCursor",
        "WriteAfterWalk",
        "SelectFirstShared",
    }
    if not expected_fns <= sig_names:
        raise ValueError(f"missing lowered functions: {expected_fns - sig_names!r}")

    loop_entries = [
        entry for entry in lowered.source_map
        if entry.get("rule_family") == "loop" and entry.get("declaration") in expected_fns
    ]
    if len(loop_entries) < 3:
        raise ValueError(f"expected at least 3 loop source_map entries, got {len(loop_entries)}")

    ops = cast("list[dict[str, object]]", lowered.receipt["operation_receipts"])
    if not any(op.get("holdfast_op") == "IBoundedIterable.Step" for op in ops):
        raise ValueError("operation_receipts missing IBoundedIterable.Step")
    if not any(op.get("holdfast_op") == "PacketSpanLayout.represented_backing_byte" for op in ops):
        raise ValueError("operation_receipts missing PacketSpanLayout.represented_backing_byte")

    return {
        "functions": sorted(expected_fns),
        "loop_source_map_entries": len(loop_entries),
        "erased_proof_sites": len(cast("list[object]", lowered.receipt["erased_proof_sites"])),
    }


def _instrument_filter(source: str) -> str:
    for statement, probe in (
        ("return backing[s->cursor + idx];", "observe_read(s->cursor + idx);"),
        ("backing[s->cursor + idx] = val;", "observe_write(s->cursor + idx);"),
        ("(*selectedIndex) = i;", "observe_write(8);"),
        ("(*selectedIndex) = exitPos;", "observe_write(8);"),
    ):
        if source.count(statement) != 1:
            raise ValueError(f"ambiguous or missing filter probe: {statement}")
        source = source.replace(statement, f"{probe} {statement}")
    return source


def _expected_rows() -> list[list[int]]:
    rows: list[list[int]] = []
    for length in range(5):
        for mask in range(1 << length):
            values = [12 + j if mask & (1 << j) else 0 for j in range(length)]
            for start in range(length + 1):
                for accept in (False, True):
                    ok, k, view, post, owner = _oracle_filter_range(values, 40, length, start, accept)
                    result = [2 + k, *view, post[k]] if view else [0] * 7
                    reads = range(2 + start, 2 + min(length, k + 1))
                    rows.append([
                        length, mask, start, int(accept), k, 2, *owner, int(ok), 0, *result,
                        17, 19, *post, *([31] * (5 - length)),
                        len(reads), *reads, *range(2 + start, 2 + k), 8,
                    ])
    return rows


def _filter_rows(source: str) -> tuple[bytes, dict[str, object]]:
    expected = _expected_rows()
    with tempfile.TemporaryDirectory(prefix="holdfast-lending-trace-") as tmp:
        driver = Path(tmp) / "trial.c"
        driver.write_bytes(Path(__file__).with_name("lending_loop_trace.c").read_bytes())
        (driver.parent / "filter.c").write_text(_instrument_filter(source), encoding="utf-8", newline="")
        for opt in ("-O0", "-O2"):
            run = sync_lowering.run_c11(driver, opt)
            rows = [[int(cell) for cell in line.split()] for line in run.stdout.splitlines()]
            if len(rows) != len(expected):
                raise ValueError(f"filter schedule at {opt}: {len(rows)} rows, expected {len(expected)}")
            for recorded, oracle in zip(rows, expected, strict=True):
                if recorded != oracle:
                    raise ValueError(f"filter trace at {opt}: got {recorded}, expected {oracle}")

    # Encode the checked observations using only integer literals.
    table = ";\n".join("[" + ";".join(map(str, row)) + "]" for row in rows)
    unit = (
        "From Stdlib Require Import Lists.List.\nImport ListNotations.\n"
        f"Definition lending_rows : list (list nat) := [\n{table}\n].\n"
    ).encode()
    return unit, {"calls_per_build": len(rows), "optimizations": ["-O0", "-O2"], "rows_sha256": sha256_bytes(unit)}


def qualify_lending_loop_lowering(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Check loans across loop iterations and exits in Rocq and C11."""
    resolved_ccomp = env.resolve_ccomp(ccomp_path)
    rocq_text = LENDING_LOOP_LOWERING_V.read_text(encoding="utf-8")
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"lending_loop_lowering.v must declare zero axioms, found {ledger}")

    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, QUALIFICATION_SOURCE, surface=True)
        negative_controls = _check_negative_source_controls(compiled)

    checked = elaborate.elaborate(QUALIFICATION_SOURCE, parsed)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"lending-loop qualification module relies on solver axioms: {ledger}")

    lowered = sync_lowering.lower_module(QUALIFICATION_SOURCE, parsed, checked=checked)
    receipt_summary = _verify_lowering_receipts(lowered)
    observations, trace = _filter_rows(lowered.c_source)
    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [
                ("lending_loop_lowering.v", rocq_text.encode("utf-8")),
                *((f"{unit}.v", (TOOLS_DIR / "rocq" / f"{unit}.v").read_bytes()) for unit in RESOURCE_UNITS),
                ("LendingTrial.v", checked.gallina.encode()),
                ("LendingRows.v", observations),
                ("lending_loop_replay.v", (TOOLS_DIR / "rocq" / "lending_loop_replay.v").read_bytes()),
            ],
            audit_imports=("lending_loop_lowering", "lending_loop_resources", "lending_loop_replay"),
            theorem_refs=[
                *(f"LendingLoopLowering.{name}" for name in LENDING_LOOP_LOWERING_THEOREMS),
                *RESOURCE_THEOREMS,
                "LendingReplay.executions",
            ],
            module_name="LendingLoopLowering",
            audit_filename="AuditLendingLoopLowering.v",
            prefix="holdfast-lending-loop-lowering-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in LendingLoopLowering: {axioms}")
        rocq_verified = True

    expected_stdout = _expected_oracle_stdout()
    exec_report = sync_lowering.verify_lowered_c(
        lowered,
        _QUALIFICATION_DRIVER_C,
        ccomp_path=resolved_ccomp,
        ccomp_driver_c=_CCOMP_QUALIFICATION_DRIVER_C,
    )
    if exec_report["stdout"] != expected_stdout:
        raise ValueError(
            f"lending-loop qualification C11 output mismatch:\n"
            f"expected: {expected_stdout!r}\ngot:      {exec_report['stdout']!r}"
        )

    fault_controls = _run_fault_injection_controls(lowered, expected_stdout)

    return {
        "schema": 1,
        "item": "Q25fa",
        "accepted": True,
        "module": lowered.module_name,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(LENDING_LOOP_LOWERING_THEOREMS),
        "resource_theorems": list(RESOURCE_THEOREMS) if rocq_verified else [],
        "filter_trace": {
            **trace,
            "gallina_sha256": sha256_bytes(checked.gallina.encode()),
            "kernel_theorem": "LendingReplay.executions" if rocq_verified else None,
        },
        "receipt_summary": receipt_summary,
        "execution": exec_report,
        "negative_source_controls": negative_controls,
        "fault_injection_controls": fault_controls,
        "receipt": lowered.receipt,
        "pending_external_producers": dict(sync_lowering.PENDING_EXTERNAL_PRODUCERS),
    }
