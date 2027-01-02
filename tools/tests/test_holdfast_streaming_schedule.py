# SPDX-License-Identifier: Apache-2.0
"""Independent controls for [streaming schedules](../toolchain/streaming_schedule.py)."""

from typing import cast
from unittest.mock import patch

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

    def observed(seed: int) -> bytes:
        end = (31 * seed + 11) % 256
        answer = bytes([seed, end, end, end])
        scalar = bytes([1, 0, 0]) + answer
        threaded = bytes([2, 3, 3]) + answer
        refused = bytes([0xa5]) * 4
        return (scalar + scalar + bytes(3) + refused + threaded + scalar + threaded
                + bytes([0, 1, 0]) + refused + bytes([0, 3, 1]) + refused
                + bytes([4, 0, 0]) + answer + bytes([5, 3, 3]) + answer + bytes(3) + refused
                + bytes([3, 0, 0]) + answer)

    record = observed(0)
    answers = [scan._oracle(plans[0].widths, 0)]
    counts = scan._compare(plans, record, peer=True, timed_answers=answers)
    ensure(counts["peer"] == 1 and counts["prefixes"] == 24, "C++ prefixes escaped the oracle")
    for i, b in enumerate(record):
        with raises(ValueError):
            scan._compare(plans, record[:i] + bytes([b ^ 1]) + record[i+1:], peer=True, timed_answers=answers)
    for altered in (record[:-1], record + b"\0"):
        with raises(ValueError):
            scan._compare(plans, altered, peer=True, timed_answers=answers)
    # A peer that forgets its initial state agrees on the timed seed alone.
    all_seeds = b"".join(observed(seed) for seed in range(256))
    ensure(scan._compare(plans, all_seeds, peer=True)["peer"] == 256, "missing C++ replay")
    with raises(ValueError) as wrong_seed:
        scan._compare(plans, all_seeds[:-4] + record[-4:], peer=True)
    ensure("seed 255, C++ striped" in str(wrong_seed.exception), str(wrong_seed.exception))


def _timings() -> None:
    with patch.object(scan.host_link, "output", side_effect=["aarch64-linux-gnu\n", "x86_64-linux-gnu\n"]), raises(ValueError):
        scan._target(TOOLS.parent, "gcc", "g++")
    plans = [scan.schedule((0, 1, 0), 2)]
    # The warm-up rotates too, but does not contribute a sample.
    logs = [f"0 {step} {route} {7 - step}" for step, order in (
        (0, "12345"), (2, "34512"), (3, "45123"), (4, "51234"), (5, "12345"), (6, "23451")
    ) for route in order]
    rows = scan._samples(plans, logs)
    row = rows[0]
    ensure((row["initial_ns"], row["median_ns"], row["p95_ns"]) == (7, 3, 5), "miscounted warm-up")
    ensure([item["workers"] for item in rows] == [1, 2, 1, 1, 2], "confused schedule width with actual workers")
    for changed in (logs[:-1], [*logs, logs[-1]], [*logs[:-1], "0 6 1 0"],
                    [*logs[:5], logs[6], logs[5], *logs[7:]]):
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
        ensure(row["peer"] == 0 and replay["peer"] is None, "ordinary replay needs a C++ compiler")
    ensure(scan._witness(scan.corpus(False)).count(b"= false.") == 3, "missing schedule refusals")


def cases() -> list[Case]:
    return [
        Case("generated scans cover both address spaces within fixed limits", _geometry),
        Case("detect wrong routes, missing joins, partial publication and C++ seed drift", _observations),
        Case("match scan compiler targets, worker counts and timing order", _timings),
        Case("audit generated scan tables and replay joined workers with C11", _replay, lane="toolchain"),
    ]
