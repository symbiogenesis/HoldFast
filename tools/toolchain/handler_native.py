# SPDX-License-Identifier: Apache-2.0
"""Replay [lowered snapshot choices](../../docs/extensions/handlers-async.md#lowered-snapshot-choices)
against the full tree of expected observations at every cut.
"""

from pathlib import Path

from toolchain import c11_oracle, first_slice
from toolchain.hashing import sha256_bytes

_DRIVER = """\
int hf_trial(unsigned fault) {
    unsigned cut, i;
    unsigned char code[HF_LENGTH];
    struct hf_observation observed[HF_LENGTH];
    for (i = 0u; i < HF_LENGTH; ++i) code[i] = hf_code[i];
    if (fault == 11u) code[2] = 2u;
    if (fault == 12u) code[HF_LENGTH - 1u] = 3u;
    for (cut = 0u; cut <= HF_LENGTH; ++cut) {
        struct hf_registers before = {0};
        struct hf_registers saved;
        int rc = hf_until(&before, cut, code, observed);
        if (rc != 0) return rc;
        saved = before;
        if (fault == 13u && cut == 1u) saved.slots[0].identity = 1u;
        if (fault == 14u && cut == HF_LENGTH - 1u) saved.calls = 0u;
        if (fault == 15u && cut == 1u) saved.next = HF_LAST + 1u;
        rc = hf_until(&saved, HF_LENGTH, code, observed);
        if (rc != 0) return rc;
        if (saved.pc != HF_LENGTH || saved.depth != 0u || saved.next != HF_LAST + 1u) return 12;
        for (i = 0u; i < HF_LENGTH; ++i) {
            const struct hf_observation *a = &observed[i];
            const struct hf_observation *b = &hf_expected[i];
            if (a->path != b->path || a->op != b->op) return 11;
            if (a->identity != b->identity || a->slot != b->slot) return 13;
            if (a->calls != b->calls || a->total != b->total) return 14;
        }
    }
    return 0;
}
"""


def _rows(arity: int, answer: int) -> list[str]:
    """Number a complete binary tree in preorder, independently of the bytecode."""
    calls = 0
    rows: list[str] = []

    def visit(depth: int, identity: int, history: int) -> None:
        nonlocal calls

        def emit(op: int) -> None:
            rows.append(f"{{{op}, {depth}, {identity}, {history}, {calls}, {calls * answer}}}")

        emit(0 if depth == 0 else 1 + history % 2)
        if arity == depth:
            calls += 1
            emit(4)
        else:
            emit(3)
            visit(depth + 1, identity + 1, 2 * history)
            visit(depth + 1, identity + 2 ** (arity - depth), 2 * history + 1)
        emit(6)

    visit(0, 0, 1)
    return rows


def replay(root: Path, arity: int, snapshot: list[int], code: list[int]) -> dict[str, object]:
    if (not 1 <= arity <= 4 or len(snapshot) != 2 or len(code) != 3 * (2 ** (arity + 1) - 1)
            or any(type(x) is not int or not 0 <= x <= 255 for x in (*snapshot, *code))):
        raise ValueError("invalid closed choice image")
    instructions = ", ".join(map(str, code))
    interpreter = (root / "tools" / "toolchain" / "handler_machine.c").read_text(encoding="utf-8")
    image = f"""/* SPDX-License-Identifier: Apache-2.0 */
#define HF_LENGTH {len(code)}u
#define HF_DEPTH {arity + 1}u
#define HF_LAST {2 ** (arity + 1) - 2}u
static const unsigned char hf_code[HF_LENGTH] = {{{instructions}}};
static const unsigned char hf_snapshot[2] = {{{snapshot[0]}, {snapshot[1]}}};
{interpreter}"""
    rows = ",\n    ".join(_rows(arity, sum(snapshot)))
    oracle = image + f"""
static const struct hf_observation hf_expected[HF_LENGTH] = {{
    {rows}
}};
{_DRIVER}"""
    positive = "int main(void) { return hf_trial(0u); }"
    ccomp = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
    result = c11_oracle.replay(
        label="snapshot choice", stem="handler_choice", prefix="holdfast-choice-c11-",
        oracle=oracle, positive_driver=positive, expected_stdout="",
        controls=(
            ("wrong_reply", "11", 11), ("lost_release", "12", 12),
            ("changed_owner", "13", 13), ("lost_calls", "14", 14), ("exhaustion", "15", 3),
        ),
        fault_body=lambda fault: f"return hf_trial({fault}u);", include_macro=False,
        ccomp=ccomp if ccomp.is_file() else None, ccomp_driver=positive, trace_events=len(code),
    )
    return result | {
        "cuts": len(code) + 1, "image_sha256": sha256_bytes(image.encode()),
        "oracle_sha256": sha256_bytes(oracle.encode()),
    }
