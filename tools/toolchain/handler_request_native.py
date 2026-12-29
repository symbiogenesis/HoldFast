# SPDX-License-Identifier: Apache-2.0
"""Independent outcome oracle for every assignment of the twelve request decisions."""

from dataclasses import dataclass
from pathlib import Path

from toolchain import c11_oracle, first_slice
from toolchain.hashing import sha256_bytes

# Each row records the event, cumulative cost, two live reservations, two
# initialized operands, the commit receipt and the release gate.
type Observation = tuple[int, int, bool, bool, bool, bool, bool, bool]


@dataclass(frozen=True)
class Trial:
    status: int
    ticks: int
    steps: tuple[Observation, ...]


def _trial(mask: int) -> Trial:
    log: list[Observation] = []
    ticks = 0
    helper = child = first = second = published = reusable = False

    def note(event: int, cost: int = 1) -> None:
        nonlocal ticks
        ticks += cost
        log.append((event, ticks, helper, child, first, second, published, reusable))

    def check(site: int) -> bool:
        answer = bool(mask & (1 << site))
        note(16 + 2 * site + int(answer))
        return answer

    # The parent always observes a completed child before acting on its own
    # cancellation. A failure takes precedence over an unstarted child.
    cancelled = check(0)
    full = failed = False
    if not cancelled:
        helper = True
        note(0)
        if check(1):
            note(1, 5)
            cancelled = check(2)
    helper = False
    if cancelled:
        note(3)
    else:
        first = True
        note(2)
        full = check(3)
        if full:
            first = False
            note(4)
        else:
            child = True
            note(5)
            pending = check(4)
            if pending:
                note(6, 7)
            cancelled = check(5)
            failed = check(6)
            child = False
            if failed or (pending and cancelled):
                first = False
                note(8 if failed else 9)
            else:
                second = True
                note(7)
                cancelled = cancelled or check(8)

    if cancelled:
        first = second = False
        note(10)
    if cancelled or failed:
        status = 1 if cancelled else 2
        note(13, 3)
        if check(7):
            note(14)
        fault = check(10)
    elif full:
        status = 3
        fault = False
    else:
        first = second = False
        published = True
        note(11, 2)
        if check(9):
            note(12)
        status = 0
        fault = False
    if fault or check(11):
        status = 4
    else:
        reusable = True
        note(15)
    note(40 + status)
    return Trial(status, ticks, tuple(log))


def trials() -> list[Trial]:
    return [_trial(mask) for mask in range(1 << 12)]


_DRIVER = """\
static int hf_compare(const struct hf_request *s, unsigned event, const unsigned char *row) {
    const struct hf_frame *d = &s->data;
    if (event != row[0]) return 15;
    if (s->ticks != row[1]) return 16;
    if (d->helper != row[2]) return 11;
    if (d->child != row[3]) return 12;
    if (d->left != row[4] * HF_X || d->right != row[5] * HF_Y) return 7;
    if (d->published != row[6]) return 13;
    if (d->reusable != row[7]) return 14;
    if (d->result != row[6] * (HF_X + HF_Y)) return 17;
    return 0;
}

static int hf_pairs(unsigned fault) {
    unsigned mask, round, i, j, event;
    for (mask = 0u; mask < 4096u; ++mask) {
        struct hf_request slots[2] = {0};
        for (round = 0u; round < 22u; ++round) {
            for (i = 0u; i < 2u; ++i) {
                const struct hf_expected *expected;
                struct hf_request *s;
                unsigned answers = i ? 4095u - mask : mask;
                expected = &hf_paths[hf_cases[answers]];
                j = fault == 18u ? 0u : i;
                s = &slots[j];
                if (round >= expected->length) {
                    if (!s->done || s->status != expected->status) return 18;
                    continue;
                }
                if (hf_visit(s, answers, &event)) return 18;
                if (hf_compare(s, event, expected->steps[round])) return 18;
            }
        }
        if (!slots[0].done || !slots[1].done) return 18;
    }
    return 0;
}

int hf_trial(unsigned fault) {
    unsigned mask, cut, i, event;
    for (mask = 0u; mask < 4096u; ++mask) {
        const struct hf_expected *expected = &hf_paths[hf_cases[mask]];
        for (cut = 0u; cut <= expected->length; ++cut) {
            struct hf_request current = {0};
            struct hf_request saved;
            for (i = 0u; i <= expected->length; ++i) {
                int rc;
                if (i == cut) {
                    saved = current;
                    if (fault == 11u && saved.data.helper) saved.data.helper = 0u;
                    if (fault == 12u && saved.data.child) saved.data.child = 0u;
                    if (fault == 13u && saved.data.published) saved.data.published = 0u;
                    if (fault == 14u && saved.status == 4u) saved.data.reusable = 1u;
                    if (fault == 15u && i == 0u) saved.pc = 1u;
                    if (fault == 16u && i != 0u) ++saved.ticks;
                    if (fault == 17u && saved.data.published) ++saved.data.result;
                }
                if (i == expected->length) break;
                if (i < cut) {
                    if (hf_visit(&current, mask, &event)) return 5;
                    continue;
                }
                if (hf_visit(&saved, mask, &event)) return 6;
                rc = hf_compare(&saved, event, expected->steps[i]);
                if (rc) return rc;
            }
            if (!saved.done || saved.status != expected->status) return 8;
            if (saved.data.reusable != (saved.status != 4u)) return 14;
            if (saved.ticks != expected->ticks) return 16;
            if (hf_visit(&saved, mask, &event) != 1) return 9;
        }
    }
    return hf_pairs(fault);
}
"""


def replay(root: Path, code: list[tuple[int, int, int]], cases: list[Trial], x: int, y: int) -> dict[str, object]:
    if not all(type(n) is int and 0 <= n <= 255 for n in (x, y)):
        raise ValueError("request inputs must be bytes")
    if not code or len(code) > 1024 or any(
        type(n) is not int or not 0 <= n <= 1024 for instr in code for n in instr
    ):
        raise ValueError("invalid request table")
    table = ",\n    ".join(f"{{{op}, {arg}, {delta}}}" for op, arg, delta in code)
    interpreter = (root / "tools" / "toolchain" / "handler_request.c").read_text(encoding="utf-8")
    image = f"""/* SPDX-License-Identifier: Apache-2.0 */
#define HF_X {x}u
#define HF_Y {y}u
#define HF_ROWS {len(code)}u
static const unsigned short hf_code[HF_ROWS][3] = {{
    {table}
}};
{interpreter}"""
    # Distinct decision assignments often produce the same path. Share the
    # rows but exercise all inputs so a newly consulted bit is observable.
    indices: dict[Trial, int] = {}
    selectors = [str(indices.setdefault(case, len(indices))) for case in cases]
    paths: list[str] = []
    for case in indices:
        rows = ", ".join("{" + ", ".join(str(int(n)) for n in step) + "}" for step in case.steps)
        paths.append(f"{{{case.status}, {case.ticks}, {len(case.steps)}, {{{rows}}}}}")
    selector_table = ",\n    ".join(", ".join(selectors[i:i + 64]) for i in range(0, len(selectors), 64))
    path_table = ",\n    ".join(paths)
    oracle = image + f"""
struct hf_expected {{
    unsigned status, ticks, length;
    unsigned char steps[{max(len(case.steps) for case in cases)}][8];
}};
static const unsigned short hf_cases[4096] = {{
    {selector_table}
}};
static const struct hf_expected hf_paths[] = {{
    {path_table}
}};
{_DRIVER}"""
    driver = "int main(void) { return hf_trial(0u); }"
    ccomp = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
    controls = ("helper", "child", "commit", "gate", "checkpoint", "elapsed", "result", "alias")
    result = c11_oracle.replay(
        label="structured request", stem="request", prefix="holdfast-request-",
        oracle=oracle, positive_driver=driver, expected_stdout="",
        controls=tuple((name, str(i), i) for i, name in enumerate(controls, 11)),
        fault_body=lambda fault: f"return hf_trial({fault}u);", include_macro=False,
        ccomp=ccomp if ccomp.is_file() else None, ccomp_driver=driver,
    )
    return result | {
        "image_sha256": sha256_bytes(image.encode()), "oracle_sha256": sha256_bytes(oracle.encode()),
        "paired_rotations": len(cases), "visits": max(len(c.steps) for c in cases),
        "assignments": len(cases), "paths": len(indices), "cuts": sum(1 + len(c.steps) for c in cases),
        "exits": [sum(c.status == i for c in cases) for i in range(5)],
    }
