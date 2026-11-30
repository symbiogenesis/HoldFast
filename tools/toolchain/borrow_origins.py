# SPDX-License-Identifier: Apache-2.0
"""Source-bound return-origin observations from checked loan analysis."""

from collections.abc import Mapping
from dataclasses import asdict, dataclass
from typing import Literal

from toolchain.loans import LoweredFunction, Report

type ResultOutcome = Literal["Ok", "Err"]


@dataclass(frozen=True)
class ReturnPath:
    span: tuple[int, int]
    outcome: ResultOutcome | None
    observed_inputs: tuple[str, ...]


@dataclass(frozen=True)
class ReturnOrigins:
    callable: str
    paths: tuple[ReturnPath, ...]


def observe(
    lowered: LoweredFunction, report: Report, *, result: bool,
    constructors: Mapping[int, ResultOutcome],
    span_roots: Mapping[int, set[str]],
) -> ReturnOrigins | None:
    inputs = {owner.name for owner in lowered.owners if owner.borrowed}
    paths: set[ReturnPath] = set()
    for path in report.paths:
        site = lowered.node_sites.get(path.nodes[-1], {})
        raw_span = site.get("span")
        if not isinstance(raw_span, list) or len(raw_span) != 2:
            continue
        start, end = raw_span
        if not isinstance(start, int) or not isinstance(end, int):
            continue
        outcome = None
        if result and site.get("kind") == "return":
            value = site.get("value")
            while isinstance(value, dict) and value.get("kind") == "group":
                value = value.get("value")
            if isinstance(value, dict) and value.get("kind") == "call":
                call_span = value.get("span")
                if isinstance(call_span, list) and call_span and isinstance(call_span[0], int):
                    outcome = constructors.get(call_span[0])
        cfg_roots = {
            obligation.resources[1]
            for obligation in path.obligations
            if obligation.kind == "returned-loan-lifetime" and len(obligation.resources) == 2
        }
        roots = tuple(sorted(inputs & (cfg_roots | span_roots.get(start, set()))))
        paths.add(ReturnPath((start, end), outcome, roots))
    if not any(path.observed_inputs for path in paths):
        return None
    return ReturnOrigins(lowered.name, tuple(sorted(
        paths, key=lambda path: (path.span, path.outcome or "", path.observed_inputs),
    )))


def report(origins: tuple[ReturnOrigins, ...]) -> list[dict[str, object]]:
    return [asdict(origin) for origin in origins]
