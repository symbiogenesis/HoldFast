# SPDX-License-Identifier: Apache-2.0
"""Independent outcome oracle for every assignment of the twelve request decisions."""

from dataclasses import dataclass
from pathlib import Path

from toolchain import c11_oracle, env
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

/* Vary all unobserved answers between visits. The expected path is
   independent of the code table and determines only the sampled bit. */
static unsigned hf_answers(unsigned mask, unsigned round, unsigned event) {
    unsigned unrelated = round % 2u ? 4095u : 0u;
    if (event >= 16u && event < 40u) unrelated &= ~(1u << ((event - 16u) / 2u));
    return mask ^ unrelated;
}

static int hf_pair(unsigned a, unsigned b, unsigned fault) {
    struct hf_pool pool = {0};
    struct hf_ticket tickets[2];
    struct hf_ticket refused = {9, 9};
    struct hf_receipt receipt = {9, 9, 9};
    unsigned round, i, event = 0u, elapsed = 0u;
    unsigned answers[2] = {a, b};
    if (hf_bind(&pool, 2u, &refused) != HF_CAPACITY) return 28;
    for (i = 0u; i < 2u; ++i) {
        if (hf_bind(&pool, i, &tickets[i]) != HF_ISSUED) return 28;
        if (tickets[i].index != i || tickets[i].generation != 0u) return 28;
    }
    for (round = 0u; round < 22u; ++round) {
        for (i = 0u; i < 2u; ++i) {
            const struct hf_expected *path = &hf_paths[hf_cases[answers[i]]];
            struct hf_request *s = &pool.slots[fault == 18u ? 0u : i].request;
            unsigned prior = s->ticks;
            if (fault != 23u) elapsed += 3u;
            if (hf_bind(&pool, i, &refused) != HF_CAPACITY) return 28;
            if (refused.index != 9u || refused.generation != 9u) return 28;
            if (round >= path->length) {
                if (hf_poll(&pool, i, &tickets[i], 0u, &event) != HF_COMPLETE) return 28;
                continue;
            }
            if (fault == 20u && s->data.reusable) s->done = 1u;
            if (hf_take(&pool, i, &tickets[i], &receipt) != HF_PENDING) return 20;
            if (receipt.status != 9u || receipt.published != 9u || receipt.result != 9u) return 20;
            if (hf_poll(&pool, i, &tickets[fault == 25u ? i : 1u-i], 0u, &event) != HF_STALE) return 25;
            if (hf_poll(&pool, i, &tickets[i],
                        hf_answers(answers[i], round, path->steps[round][0]), &event) != HF_VISITED) return 28;
            if (hf_compare(s, event, path->steps[round])) return 18;
            elapsed += s->ticks - prior;
        }
    }
    if (elapsed != 132u + hf_paths[hf_cases[a]].ticks + hf_paths[hf_cases[b]].ticks) return 23;
    if (elapsed > 200u || (a == 402u && b == 402u && elapsed != 200u)) return 23;
    for (i = 0u; i < 2u; ++i) {
        const struct hf_expected *path = &hf_paths[hf_cases[answers[i]]];
        const struct hf_slot *s = &pool.slots[i];
        unsigned committed = path->steps[path->length - 1u][6];
        if (hf_take(&pool, i, &tickets[i], &receipt) != HF_RECEIPT) return 28;
        if (fault == 24u && committed) receipt.published = 0u;
        if (receipt.status != path->status || receipt.published != committed ||
            receipt.result != committed * (HF_X + HF_Y)) return 24;
        if (hf_take(&pool, i, &tickets[i], &receipt) != HF_STALE) return 19;
        if (path->status == 4u) {
            if (fault == 21u) pool.slots[i].locked = 0u;
            if (hf_bind(&pool, i, &refused) != HF_CAPACITY) return 21;
            if (!s->locked || s->request.status != 4u ||
                hf_compare(&s->request, 44u, path->steps[path->length - 1u])) return 21;
        } else {
            struct hf_ticket next;
            if (hf_bind(&pool, i, &next) != HF_ISSUED || next.generation != 1u) return 28;
            if (s->request.pc || s->request.ticks || s->request.done || s->request.status ||
                s->request.data.reusable || s->request.data.published || s->request.data.result) return 28;
            if (fault == 19u) tickets[i].generation = 1u;
            if (hf_poll(&pool, i, &tickets[i], 0u, &event) != HF_STALE) return 19;
            if (hf_take(&pool, i, &tickets[i], &receipt) != HF_STALE) return 19;
        }
    }
    return 0;
}

static int hf_exhaust(unsigned fault) {
    struct hf_pool pool = {0};
    struct hf_ticket h;
    struct hf_receipt receipt;
    unsigned n, step, event;
    for (n = 0u; n < 256u; ++n) {
        if (hf_bind(&pool, 1u, &h) != HF_ISSUED || h.generation != n) return 22;
        for (step = 0u; step < 16u; ++step) {
            if (hf_poll(&pool, 1u, &h, 0u, &event) != HF_VISITED) return 22;
        }
        if (hf_take(&pool, 1u, &h, &receipt) != HF_RECEIPT) return 22;
        if (receipt.status || !receipt.published || receipt.result != HF_X + HF_Y) return 22;
    }
    if (fault == 22u) pool.slots[1].next = 0u;
    if (hf_bind(&pool, 1u, &h) != HF_EXHAUSTED || h.generation != 255u) return 22;
    if (pool.slots[1].next != 256u || pool.slots[1].active) return 22;
    return 0;
}

/* Each exit reaches both its row and charge ceiling. Hold comes last
   because no later incarnation can follow quarantine. */
static int hf_mixed(unsigned fault) {
    struct hf_pool pool = {0};
    struct hf_ticket h;
    struct hf_receipt receipt;
    static const unsigned masks[5] = {530u, 402u, 210u, 10u, 2450u};
    static const unsigned costs[5] = {31u, 34u, 32u, 15u, 33u};
    static const unsigned lengths[5] = {20u, 22u, 20u, 11u, 21u};
    unsigned n, step, event, work = 0u, rows = 0u;
    for (n = 0u; n < 5u; ++n) {
        const struct hf_expected *path = &hf_paths[hf_cases[masks[n]]];
        const struct hf_request *r = &pool.slots[0].request;
        if (hf_bind(&pool, 0u, &h) != HF_ISSUED || h.generation != n) return 28;
        for (step = 0u; step < 22u; ++step) {
            enum hf_reply reply = hf_poll(&pool, 0u, &h, masks[n], &event);
            if (step >= path->length) {
                if (reply != HF_COMPLETE) return 28;
                continue;
            }
            if (reply != HF_VISITED || hf_compare(r, event, path->steps[step])) return 28;
            ++rows;
        }
        if (r->ticks != costs[n] || path->length != lengths[n]) return 28;
        if (fault != 26u || n != 4u) work += r->ticks;
        if (hf_take(&pool, 0u, &h, &receipt) != HF_RECEIPT || receipt.status != n) return 28;
    }
    if (hf_bind(&pool, 0u, &h) != HF_CAPACITY || rows != 94u || work != 145u) return 26;
    return 0;
}

static int hf_pairs(unsigned fault) {
    unsigned mask;
    int rc;
    for (mask = 0u; mask < 4096u; ++mask) {
        rc = hf_pair(mask, 4095u - mask, fault);
        if (rc) return rc;
    }
    rc = hf_pair(402u, 402u, fault);
    if (rc) return rc;
    rc = hf_exhaust(fault);
    if (rc) return rc;
    return hf_mixed(fault);
}

"""

_TRIAL = """\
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
    if (fault == 0u || fault >= 31u) {
        int rc = hf_dispatch_trial(fault);
        if (rc || fault) return rc;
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
    src = root / "tools" / "toolchain"
    interpreter = (src / "handler_request.c").read_text(encoding="utf-8")
    dispatcher = (src / "handler_dispatch.c").read_text(encoding="utf-8")
    check_dispatch = (src / "handler_dispatch_oracle.c").read_text(encoding="utf-8")
    image = f"""/* SPDX-License-Identifier: Apache-2.0 */
#define HF_X {x}u
#define HF_Y {y}u
#define HF_ROWS {len(code)}u
static const unsigned short hf_code[HF_ROWS][3] = {{
    {table}
}};
{interpreter}
{dispatcher}"""
    # Distinct decision assignments often produce the same path. Share the
    # rows but exercise all inputs so a newly consulted bit is observable.
    indices: dict[Trial, int] = {}
    representatives: list[int] = []
    for mask, case in enumerate(cases):
        if case not in indices:
            representatives.append(mask)
            indices[case] = len(indices)
    selectors = [str(indices[case]) for case in cases]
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
#define HF_PATHS {len(indices)}u
static const unsigned short hf_representatives[HF_PATHS] = {{
    {", ".join(map(str, representatives))}
}};
static const struct hf_expected hf_paths[] = {{
    {path_table}
}};
{_DRIVER}
{check_dispatch}
{_TRIAL}"""
    driver = "int main(void) { return hf_trial(0u); }"
    controls = ("helper", "child", "commit", "gate", "checkpoint", "elapsed", "result", "alias",
                "stale", "pending", "held", "exhausted", "gap", "receipt", "index", "mixed")
    control_plane = ("epoch", "late", "repeated", "burst", "price",
                     "unread", "quarantine", "reincarnation", "wrap", "occupancy", "lifetime",
                     "partial_bind", "stale_output", "partial_take", "receipt_order", "peer_generation",
                     "rollover", "restart_price", "lost_quarantine",
                     "stale_drain", "drain_charge", "drain_commit", "drain_hold",
                     "drain_epoch", "idle_gap", "drain_quarantine")
    faults = (*enumerate(controls, 11), *enumerate(control_plane, 31))
    result = c11_oracle.replay(
        label="structured request", stem="request", prefix="holdfast-request-",
        oracle=oracle, positive_driver=driver, expected_stdout="",
        controls=tuple((name, str(i), i) for i, name in faults),
        fault_body=lambda fault: f"return hf_trial({fault}u);", include_macro=False,
        ccomp=env.resolve_ccomp(), ccomp_driver=driver,
    )
    return result | {
        "image_sha256": sha256_bytes(image.encode()), "oracle_sha256": sha256_bytes(oracle.encode()),
        "dispatch": {
            "assignments": len(cases), "turns": 5, "max_rows": 9, "max_ticks": 14,
            "paired_paths": len(indices) ** 2, "paired_exits": len({case.status for case in indices}) ** 2,
            "drain": {"paired_cuts": 6 * len(indices) ** 2, "turns": 2, "slot_ticks": 13,
                      "gap": 3, "readout": 3, "pair_ticks": 44, "batches": 256 * 256,
                      "latched_ticks": 78, "held_cuts": [254, 255, 256]},
            "mixed_batches": 256 * 256, "held_cuts": [254, 255, 256],
            "epochs": 256, "lifetime_calls": 2 * 256 * 256, "pair_ticks": 98, "gap": 3,
            "manifest": {
                "owner": "Request.Submit", "slots": 2, "low": 1, "exhausted": 0,
                "slot_bytes": 56, "service_bytes": 116, "table_bytes": 6 * len(code),
                "key_bytes": 12, "offer_bytes": 20, "activity_bytes": 48, "receipt_bytes": 12,
                "occupancy_bytes": 16,
                "measurement": "serialized C11 objects", "occupancy": "owner only",
            },
        },
        "paired_rotations": len(cases), "visits": max(len(c.steps) for c in cases),
        "incarnations": 256, "gap": 3, "tight_pair_ticks": 200, "mixed_ticks": 145, "mixed_rows": 94,
        "assignments": len(cases), "paths": len(indices), "cuts": sum(1 + len(c.steps) for c in cases),
        "exits": [sum(c.status == i for c in cases) for i in range(5)],
    }
