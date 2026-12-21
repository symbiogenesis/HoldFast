# SPDX-License-Identifier: Apache-2.0
"""Check the [rain gauge qualification](../../docs/language/application-profile.md#rain-gauge-application)."""

from tests.harness import Case, ensure, raises
from toolchain import hosted_rain, rain_maintenance, rain_measurement
from toolchain.jsonutil import canonical_bytes


def _receipt() -> None:
    current: dict[str, object] = {
        "trust": hosted_rain.TRUST, "sources": {"rain_host.mts": "a"},
        "products": {"application.node": "b"}, "accepted": True, "kernel_assumptions": [],
    }
    retained = canonical_bytes(current)
    hosted_rain.check_receipt(retained, current)
    for field, value in (
        ("products", {"application.node": "c"}),
        ("sources", {"rain_host.mts": "d"}),
        ("accepted", 1),
        ("kernel_assumptions", ["unchecked"]),
    ):
        with raises(ValueError) as stale:
            hosted_rain.check_receipt(retained, {**current, field: value})
        ensure("stale" in str(stale.exception), f"missing stale {field} refusal")
    with raises(ValueError) as trust:
        hosted_rain.check_receipt(canonical_bytes({
            **current, "trust": {**hosted_rain.TRUST, "callback": "always valid"},
        }), current)
    ensure("unapproved" in str(trust.exception), "unapproved callback premise accepted")
    with raises(ValueError) as duplicate:
        hosted_rain.check_receipt(b'{"trust":{},"trust":{}}', current)
    ensure("duplicate" in str(duplicate.exception), "ambiguous binding premise")


def _samples() -> None:
    samples = [
        rain_measurement.Sample(
            pair=pair, server=server, latency_ns=[10 if server == "reference" else 20] * 256,
            peak_kib=40 if server == "reference" else 80, rows=256,
        )
        for pair in range(30) for server in rain_measurement.order(pair)
    ]
    ensure(rain_measurement.summarize(samples)["within_limits"] is True, "threshold equality refused")
    samples[1]["peak_kib"] = 81
    ensure(rain_measurement.summarize(samples)["within_limits"] is False, "missed peak regression")
    samples[1]["peak_kib"] = 80
    for sample in samples:
        if sample["server"] == "hosted":
            sample["latency_ns"] = [21] * 256
    ensure(rain_measurement.summarize(samples)["within_limits"] is False, "missed latency regression")
    invalid_batches: tuple[list[rain_measurement.Sample], ...] = (
        samples[:-1], [samples[1], samples[0], *samples[2:]],
        [{**samples[0], "rows": 255}, *samples[1:]],
        [{**samples[0], "latency_ns": [1] * 255}, *samples[1:]],
        [{**samples[0], "latency_ns": [-1] * 256}, *samples[1:]],
    )
    for invalid in invalid_batches:
        with raises(ValueError):
            rain_measurement.summarize(invalid)


def _changes() -> None:
    for side, path in (
        ("reference", hosted_rain.FIXTURES / "rain_reference.mts"),
        ("hosted", hosted_rain.TOOLS / "toolchain/rain_host.mts"),
    ):
        source = path.read_bytes()
        edits = rain_maintenance.variants(source, side)
        ensure(tuple(edits) == rain_maintenance.STAGES, "missing repair")
        ensure(edits["helper"] == edits["stale"], "library-only edit changed the caller")
        ensure("await persist(" in edits["helper"], "missing sequential helper")
        ensure("return append(statement, {key, rain, band})" in edits["upgrade"], "upgrade absent")
        with raises(ValueError) as stale:
            rain_maintenance.variants(source + b" ", side)
        ensure("frozen" in str(stale.exception), "modified application entered the comparison")


def _maintenance_sample(pair: int, side: str, stage: str, rows: int) -> rain_maintenance.Sample:
    prefix = stage[0] + "-"
    events = []
    for key in ("queued", "writing", "committed", "abort", "live"):
        events.extend((prefix + key + "/queued", prefix + key + "/writing"))
        if key != "abort":
            events.append(prefix + key + "/committed")
    events.append("database closed")
    diagnostics: dict[str, dict[str, object]] = {
        "broken": {"diagnostic": "key is not defined", "line": 5},
        "stale": {"diagnostic": "obsolete store import", "line": 1},
    }
    failed = stage in diagnostics
    hosted = side == "hosted"
    return rain_maintenance.Sample(
        pair=pair, side=side, stage=stage, started="2026-12-21T00:00:00+00:00",
        install_or_edit_ns=100, feedback_ns=2_000_000_000, batch_ns=3_000_000_000,
        feedback=diagnostics.get(stage, {"status": 201}),
        interruption=None if failed else {
            "events": events, "timeout": "writing", "rollback": True, "calibration": hosted,
            "transfers": {
                "callbacks": 6 if hosted else 0, "submittedBytes": 65 if hosted else 0,
                "returnedBytes": 61 if hosted else 0, "records": 5 if hosted else 0,
            },
        },
        restart=None if failed else {"reconciled": 3, "conflict": True, "reuse": True}, rows=rows,
    )


def _maintenance_samples() -> None:
    samples = [
        _maintenance_sample(pair, side, stage, rows)
        for pair in range(5) for side in rain_measurement.order(pair)
        for stage, rows in (("base", 6), ("broken", 6), ("helper", 12), ("stale", 12), ("upgrade", 18))
    ]
    ensure(rain_maintenance.summarize(samples)["within_limits"] is True, "diagnostic equality refused")
    samples[3]["feedback_ns"] += 1
    ensure(rain_maintenance.summarize(samples)["within_limits"] is False, "slow stale import missed")
    current = samples[0]["interruption"] or {}
    invalid: tuple[list[rain_maintenance.Sample], ...] = (
        samples[:-1], [*samples[5:10], *samples[:5], *samples[10:]],
        [{**samples[0], "restart": None}, *samples[1:]],
        [{**samples[0], "interruption": {**current, "rollback": 1}}, *samples[1:]],
        [{**samples[0], "interruption": {**current, "events": ["database closed"]}}, *samples[1:]],
        [{**samples[0], "rows": 7}, *samples[1:]],
        [samples[0], {**samples[1], "feedback": {"diagnostic": "key is not defined"}}, *samples[2:]],
    )
    for batch in invalid:
        with raises(ValueError):
            rain_maintenance.summarize(batch)


def cases() -> list[Case]:
    return [
        Case("rain gauge stale implementation and unapproved premise refusals", _receipt),
        Case("rain gauge paired measurement bounds and incomplete runs", _samples),
        Case("rain maintenance keeps the two server sources frozen", _changes),
        Case("rain maintenance refuses a missing checkpoint, effect or diagnostic", _maintenance_samples),
    ]
