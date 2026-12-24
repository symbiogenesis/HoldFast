# SPDX-License-Identifier: Apache-2.0
"""Generate the [freestanding plan consumer](../../docs/assurance/arena-placement.md) from checked syntax."""

from typing import TYPE_CHECKING

from toolchain import ast

if TYPE_CHECKING:
    from toolchain.arena_placement import ExpandedLayout, Layout


def _expr(expr: ast.Expression) -> str:
    """Only the integer and comparison operations used in the three guarded access functions."""
    value = expr.value
    if expr.kind == "name":
        return f"v_{value}"
    if expr.kind == "nat" and value in ("0", "1"):
        return f"UINT64_C({value})"
    if expr.kind == "binary" and value in ("==", "!=", "<", "<=", "&&", "+"):
        left, right = expr.children
        return f"({_expr(left)} {value} {_expr(right)})"
    if expr.kind == "call" and value == "Current":
        return "hf_ap_Current(" + ", ".join(map(_expr, expr.children)) + ")"
    raise ValueError(f"unsupported consumer expression: {expr.kind} {value}")


def _body(block: ast.Block) -> str:
    if block.bindings:
        raise ValueError("consumer must be a pure return or conditional")
    exit_node = block.terminal
    if isinstance(exit_node, ast.Return):
        return _expr(exit_node.value)
    return f"({_expr(exit_node.condition)} ? {_body(exit_node.then_branch)} : {_body(exit_node.else_branch)})"


def _functions(module: ast.Module) -> str:
    source = []
    for name in ("Claim", "Current", "Address"):
        fn = next((d for d in module.declarations if d.name.text == name), None)
        if not isinstance(fn, ast.Function) or any(typ != "Nat" for _, typ in fn.parameters):
            raise ValueError(f"missing or unsupported consumer function {name}")
        args = ", ".join(f"uint64_t v_{key.text}" for key, _ in fn.parameters)
        result = "uint64_t" if fn.result == "Nat" else "bool"
        source.append(f"static inline {result} hf_ap_{name}({args})\n{{\n    return {_body(fn.body)};\n}}\n")
    return "\n".join(source)


def emit(module: ast.Module, layout: Layout | ExpandedLayout) -> str:
    """Emit only normalized numbers. Slot order follows the instance, independent of placement order."""
    layout = layout.for_consumer()
    rows = []
    for slot in layout.slots:
        values = (slot.offset, slot.size, slot.start, slot.limit)
        rows.append("    { " + ", ".join(f"UINT64_C({n})" for n in values) + " },")
    table = "\n".join(rows)
    # REUSE-IgnoreStart
    return f"""/* SPDX-License-Identifier: Apache-2.0 */
/* One zero-initialized context per arena. Do not copy, reset, share or edit its fields. */
#ifndef HOLDFAST_ARENA_PLAN_H
#define HOLDFAST_ARENA_PLAN_H
#include <stdbool.h>
#include <stdint.h>

#define HF_AP_CAPACITY UINT64_C({layout.capacity})
#define HF_AP_COUNT UINT64_C({len(layout.slots)})
_Static_assert(HF_AP_CAPACITY <= SIZE_MAX, "arena exceeds target size_t");

typedef struct {{
    uint64_t holder, epoch, tick;
    uint8_t bytes[HF_AP_CAPACITY];
}} hf_arena;

typedef struct {{ uint64_t offset, size, start, limit; }} hf_ap_extent;
static const hf_ap_extent hf_ap_slots[HF_AP_COUNT] = {{
{table}
}};

{_functions(module)}
""" + _ACCESS
    # REUSE-IgnoreEnd


_ACCESS = """static inline uint64_t hf_arena_acquire(hf_arena *arena, uint64_t slot, uint64_t tick)
{
    if (!arena || slot >= HF_AP_COUNT) return 0;
    const hf_ap_extent *row = &hf_ap_slots[slot];
    uint64_t ticket = hf_ap_Claim(arena->holder, arena->epoch, UINT64_MAX,
                                  arena->tick, tick, row->start, row->limit);
    if (ticket) {
        arena->holder = slot + 1;
        arena->epoch = ticket;
        arena->tick = tick;
    }
    return ticket;
}

static inline bool hf_arena_release(hf_arena *arena, uint64_t ticket)
{
    if (!arena || !hf_ap_Current(arena->holder, arena->epoch, ticket)) return false;
    arena->holder = 0;
    return true;
}

static inline uint64_t hf_ap_position(const hf_arena *arena, uint64_t ticket, uint64_t index)
{
    if (!arena || !arena->holder || arena->holder > HF_AP_COUNT) return HF_AP_CAPACITY;
    const hf_ap_extent *row = &hf_ap_slots[arena->holder - 1];
    return hf_ap_Address(arena->holder, arena->epoch, ticket, HF_AP_CAPACITY,
                         row->offset, row->size, index);
}

static inline int hf_arena_read(const hf_arena *arena, uint64_t ticket, uint64_t index)
{
    uint64_t pos = hf_ap_position(arena, ticket, index);
    return pos < HF_AP_CAPACITY ? arena->bytes[pos] : -1;
}

static inline bool hf_arena_write(hf_arena *arena, uint64_t ticket, uint64_t index, uint8_t byte)
{
    uint64_t pos = hf_ap_position(arena, ticket, index);
    if (pos >= HF_AP_CAPACITY) return false;
    arena->bytes[pos] = byte;
    return true;
}
#endif
"""
