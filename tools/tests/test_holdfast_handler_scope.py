# SPDX-License-Identifier: Apache-2.0
"""Ordered child completion, fixed frames and independently replayed request schedules."""

from collections import Counter
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import handler_certificate, handler_request, handler_request_native, parser
from toolchain.ast import HoldFastError

_FIXTURE = TOOLS / "tests" / "fixtures" / "handler-request.hf"


def _decisions() -> None:
    runs = handler_request_native.trials()
    ensure(len(set(runs)) == 128 and len(runs) == 4096, "incomplete control paths")
    counts = Counter(row.status for row in runs)
    ensure(counts == {0: 48, 1: 760, 2: 48, 3: 384, 4: 2856}, f"wrong exits {counts}")

    def events(*bits: int) -> list[int]:
        row = runs[sum(1 << bit for bit in bits)]
        return [step[0] for step in row.steps if step[0] < 16]

    ensure(events(0) == [3, 10, 13, 15], "cancelled helper began work")
    ensure(events(1, 2, 7, 10) == [0, 1, 3, 10, 13, 14], "failed cleanup released or restarted")
    ensure(events(3) == [0, 2, 4, 15], "exhaustion registered a child")
    ensure(events(5) == [0, 2, 5, 7, 10, 13, 15], "cancellation lost the ready result")
    ensure(events(4, 5, 6) == [0, 2, 5, 6, 8, 10, 13, 15], "cancellation hid the failure")
    ensure(events(4, 5) == [0, 2, 5, 6, 9, 10, 13, 15], "pending child continued")
    ensure(events(9, 11) == [0, 2, 5, 7, 11, 12], "late request lost the commit or released storage")
    longest = runs[sum(1 << bit for bit in (1, 4, 7, 8))]
    ensure(longest.ticks == max(row.ticks for row in runs) == 34, "wrong pending and cleanup costs")


def _drain() -> None:
    runs = handler_request_native.trials()
    controls = {0, 2, 5, 7, 8, 9}
    pending = {16 + 2 * site + bit for site in controls for bit in (0, 1)}
    worst = latched = 0
    exits: set[int] = set()
    for mask, run in enumerate(runs):
        unseen = sum(1 << site for site in controls)
        prior = 0
        for cut, step in enumerate(run.steps):
            if step[0] not in pending:
                continue
            stopped = runs[mask | unseen]
            before = run.steps[cut - 1][1] if cut else 0
            ensure(stopped.steps[:cut] == run.steps[:cut], "delivery changed the completed prefix")
            suffix = stopped.steps[cut:]
            replies = [row[0] for row in suffix if row[0] in pending]
            ensure(replies in ([17, 31], [21, 31], [27, 31], [33, 31], [31], [35]), "unbounded drain")
            ensure(11 not in [row[0] for row in suffix], "drain committed new work")
            ensure(stopped.steps[-1][6] == step[6], "drain lost publication")
            if len(replies) == 2:
                ensure(stopped.status in (1, 4), "accepted cancellation changed exit")
            exits.add(stopped.status)
            worst = max(worst, stopped.ticks - before)
            if cut:
                latched = max(latched, stopped.ticks - prior)
            prior = before
            unseen &= ~(1 << ((step[0] - 16) // 2))
    ensure((worst, latched, exits) == (13, 27, {0, 1, 2, 4}), "changed cancellation bounds or outcomes")


def _replay() -> None:
    source = _FIXTURE.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        report = handler_request.qualify(TOOLS.parent, compiled, source)
        ensure(report["rocqchk_axioms"] == [] and report["max_ticks"] == 34, "missing checked bound")
        ensure((report["rows"], report["committed_result"]) == (387, 42), "changed request image")
        origins = cast("dict[str, list[int]]", report["origins"])
        texts = {key: source[a:b] for key, (a, b) in origins.items()}
        ensure(texts["helper"] == b"await Read(17)" and texts["join"] == b"await work"
               and texts["commit"] == b"commit (first + second)", f"wrong source sites {texts}")
        native = cast("dict[str, object]", report["native"])
        ensure(native["cuts"] == 47560 and native["freestanding_c11_checked"] is True, "missing states")
        ensure(set(cast("dict[str, object]", native["optimizations"])) == {"-O0", "-O2"}, "missing build")
        ensure(native["paired_rotations"] == 4096 and native["visits"] == 22, "missing paired visits")
        ensure((native["incarnations"], native["gap"], native["tight_pair_ticks"]) == (256, 3, 200),
               "wrong exhaustion or cadence bound")
        ensure((native["mixed_rows"], native["mixed_ticks"]) == (94, 145), "lost mixed exit work")
        dispatch = cast("dict[str, object]", native["dispatch"])
        ensure((dispatch["turns"], dispatch["max_rows"], dispatch["max_ticks"]) == (5, 9, 14),
               "changed activation envelope")
        ensure((dispatch["pair_ticks"], dispatch["epochs"], dispatch["gap"]) == (98, 256, 3),
               "wrong paired deadline or epoch budget")
        ensure(dispatch["lifetime_calls"] == 131072, "wrong maximum successful bindings")
        ensure((dispatch["paired_paths"], dispatch["paired_exits"]) == (16384, 25),
               "missing ordered pairs of paths or exit statuses")
        ensure((dispatch["mixed_batches"], dispatch["held_cuts"]) == (65536, [254, 255, 256]),
               "missing paired campaign through rollover and quarantine")
        ensure(dispatch["drain"] == {"paired_cuts": 98304, "turns": 2, "slot_ticks": 13,
                                     "gap": 3, "readout": 3, "pair_ticks": 44, "batches": 65536,
                                     "latched_ticks": 78, "held_cuts": [254, 255, 256]},
               "missing boundary cancellation or paired collection charges")
        manifest = cast("dict[str, object]", dispatch["manifest"])
        ensure((manifest["slot_bytes"], manifest["service_bytes"], manifest["table_bytes"]) == (56, 116, 2322),
               "missing serialized service storage")
        units = cast("dict[str, str]", report["units"])
        ensure({"handler_visitor.v", "handler_cadence.v", "handler_lease.v", "handler_budget.v",
                "handler_dispatch.v", "handler_restart.v", "handler_service.v",
                "handler_batch.v", "handler_campaign.v", "handler_drain.v", "handler_turnover.v"} <= units.keys(),
               "missing runtime units")
        audited = cast("list[str]", report["theorems"])
        ensure({"HandlerWitness.machine", "HandlerWitness.schedule", "HandlerWitness.lease",
                "HandlerWitness.protected", "HandlerLease.exhausted", "HandlerWitness.service",
                "HandlerWitness.restart", "HandlerWitness.pair", "HandlerWitness.lifetime", "HandlerService.cancellation",
                "HandlerService.isolation", "HandlerService.tight", "HandlerDispatch.masked", "HandlerRestart.across_collection",
                "HandlerRestart.across_restart", "HandlerRestart.held", "HandlerWitness.batch",
                "HandlerBatch.admission", "HandlerBatch.refusal", "HandlerBatch.collection",
                "HandlerBatch.stale_pair", "HandlerBatch.recovery_gate", "HandlerBatch.overhead",
                "HandlerBatch.encoded_admission", "HandlerBatch.encoded_collection",
                "HandlerBatch.encoded_restart", "HandlerBatch.increment_bound", "HandlerCampaign.advance",
                "HandlerCampaign.execute_pair", "HandlerWitness.paired_campaign", "HandlerDrain.certificate",
                "HandlerDrain.boundaries", "HandlerDrain.gate", "HandlerDrain.drain",
                "HandlerDrain.tight", "HandlerWitness.drain_pair", "HandlerTurnover.charged",
                "HandlerTurnover.latched", "HandlerTurnover.peak", "HandlerWitness.cancel_campaign"} <= set(audited),
               "missing runtime audit")
        faults = cast("list[dict[str, object]]", native["fault_controls"])
        ensure([f["exit_code"] for f in faults] == [*range(11, 27), *range(31, 57)],
               "wrong native refusal")
        boundary = source.replace(b"17", b"0").replace(b"25", b"255")
        ensure(handler_request.project(compiled, boundary)[:2] == (0, 255), "wrong byte inputs")
        for before, after, reason in (
            (b"17", b"256", "up to 255"),
            (b"spawn Check", b"await Check", "'spawn'"),
            (b"await work", b"await first", "'work'"),
            (b"commit (", b"await (", "'commit'"),
            (b"first + second", b"first + first", "'second'"),
            (b"return ();", b"spawn Check(0); return ();", "expected 1 entries"),
        ):
            with raises(HoldFastError) as rejected:
                handler_request.project(compiled, source.replace(before, after))
            error = rejected.exception
            ensure(error.kind == "type" and error.line > 1 and reason in error.message, f"{before}: {error}")


def _altered_image() -> None:
    code = handler_request.lower()
    # Alter the displacement of a branch that the ordinary ready path skips.
    pc = next(i for i, row in enumerate(code) if row[:2] == (0, 2))
    code[pc] = (0, 2, code[pc][2] - 1)
    with raises(RuntimeError) as rejected:
        handler_certificate.audit(
            TOOLS.parent, handler_request.UNITS, ("HandlerWitness.image",),
            handler_request.witness(code, 17, 25, 34), "",
        )
    ensure("HandlerWitness.v failed" in str(rejected.exception), f"wrong image refusal {rejected.exception}")


def cases() -> list[Case]:
    return [
        Case("all request decisions preserve simultaneous outcomes and cleanup duties", _decisions),
        Case("a latched cancellation drains in two more rotations without changing publication", _drain),
        Case("ordered child collection, frame layouts and every native request cut", _replay, lane="toolchain"),
        Case("Rocq rejects a changed pending-only displacement", _altered_image, lane="toolchain"),
    ]
