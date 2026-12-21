# SPDX-License-Identifier: Apache-2.0
"""Check the [rain gauge qualification](../../docs/language/application-profile.md#rain-gauge-application)."""

from tests.harness import Case, ensure, raises
from toolchain import hosted_rain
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


def cases() -> list[Case]:
    return [
        Case("rain gauge stale implementation and unapproved premise refusals", _receipt),
    ]
