# SPDX-License-Identifier: Apache-2.0
"""Independent controls for [streaming schedules](../toolchain/streaming_schedule.py)."""

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import streaming_schedule as scan


def _geometry() -> None:
    for lanes in range(1, 9):
        for count in range(257):
            widths = tuple((i * 7 + lanes) % 13 for i in range(count))
            plan = scan.schedule(widths, lanes)
            ensure(tuple(n for _, n in plan.chunks) == widths, "changed prefix boundaries")
            for rows, length in ((plan.chunks, sum(widths)), (plan.workers, count)):
                addresses = [i for base, n in rows for i in range(base, base + n)]
                ensure(addresses == list(range(length)), "duplicate, missing or reordered access")
            sizes = [n for _, n in plan.workers]
            ensure(len(sizes) == lanes and max(sizes) - min(sizes) <= 1, "unbalanced jobs")
    for widths, lanes in (((), 0), ((), 9), ((-1,), 1), ((0,) * 257, 1), ((2**24, 1), 8)):
        with raises(ValueError):
            scan.schedule(widths, lanes)
    source = (TOOLS.parent / scan.SOURCE).read_bytes()
    scan.subject(source)
    with raises(ValueError):
        scan.subject(source.replace(b"31u8", b"30u8", 1))


def _observations() -> None:
    # The first input byte is 11. Preserve the leading and trailing empty chunks.
    plans = [scan.schedule((0, 1, 0), 2)]
    a = bytes([0, 11, 11, 11])
    scalar = bytes([1, 0, 0]) + a
    threaded = bytes([2, 3, 3]) + a
    refused = bytes([0xa5]) * 4
    record = (scalar + scalar + bytes(3) + refused + threaded + scalar + threaded
              + bytes([0, 1, 0]) + refused + bytes([0, 3, 1]) + refused
              + bytes([4, 0, 0]) + a + bytes([5, 3, 3]) + a + bytes(3) + refused)
    scan._compare(plans, record, True)
    for i, b in enumerate(record):
        with raises(ValueError):
            scan._compare(plans, record[:i] + bytes([b ^ 1]) + record[i+1:], True)
    for altered in (record[:-1], record + b"\0"):
        with raises(ValueError):
            scan._compare(plans, altered, True)
    logs = [f"0 {step} {route} {7 - step}" for step in (0, 2, 3, 4, 5, 6) for route in range(1, 6)]
    row = scan._samples(plans, logs)[0]
    ensure((row["initial_ns"], row["median_ns"], row["p95_ns"]) == (7, 3, 5), "miscounted warm-up")
    for changed in (logs[:-1], [*logs, logs[-1]], [*logs[:-1], "0 6 3 0"]):
        with raises(ValueError):
            scan._samples(plans, changed)


def _replay() -> None:
    report = scan.qualify(TOOLS.parent)
    proof = cast("dict[str, object]", report["proof"])
    ensure(proof["rocqchk_axioms"] == [], "schedule introduced a trusted premise")
    replay = cast("dict[str, object]", report["replay"])
    builds = cast("dict[str, dict[str, object]]", replay["builds"])
    ensure(set(builds) == {"-O0", "-O2"}, "need both optimization levels")
    for build in builds.values():
        row = cast("dict[str, object]", build["observations"])
        ensure((row["scalar"], row["threaded"], row["refused"], row["prefixes"]) ==
               (6144, 4096, 8192, 82432), "incomplete native replay")
        ensure(row["packed_scalar"] == row["packed_threaded"] == 2048, "missing packed paths")
    ensure(scan._witness(scan.corpus(False)).count(b"= false.") == 3, "missing schedule refusals")


def cases() -> list[Case]:
    return [
        Case("generated scans cover both address spaces within fixed limits", _geometry),
        Case("detect wrong route, missing joins, partial publication and timing drift", _observations),
        Case("audit generated scan tables and replay joined workers with C11", _replay, lane="toolchain"),
    ]
