# SPDX-License-Identifier: Apache-2.0
"""Check the [rain gauge qualification](../../docs/language/application-profile.md#rain-gauge-application)."""

from tests.harness import Case, ensure, raises
from toolchain import hosted_rain, rain_measurement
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


def cases() -> list[Case]:
    return [
        Case("rain gauge stale implementation and unapproved premise refusals", _receipt),
        Case("rain gauge paired measurement bounds and incomplete runs", _samples),
    ]
