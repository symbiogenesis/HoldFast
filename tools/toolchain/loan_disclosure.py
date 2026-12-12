# SPDX-License-Identifier: Apache-2.0
"""Synthesize outcome-indexed close orders for a finite opaque loan interface.

[Model and proofs](../../docs/language/loan-disclosure.md)
"""

import json
from collections.abc import Iterator, Mapping
from dataclasses import asdict, dataclass
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

type Route = tuple[tuple[str, str], ...]
MAX_ROUTES = 12


def ring_batch_tag(width: int, children: tuple[int, ...]) -> int:
    """Select one cut shared by independently routed rings in a single return."""
    if not 1 <= len(children) < width:
        raise ValueError("a batch needs at least one ring and more positions than rings")
    occupied = bytearray(len(children) + 1)
    for child in children:
        if not 0 <= child < width:
            raise ValueError("each child must be a position in its ring")
        if child < len(occupied):
            occupied[child] = 1
    return occupied.index(0)


def ring_close_order(width: int, cut: int) -> Iterator[int]:
    """Decode the public cut into the same local close order for each ring."""
    if not 0 <= cut < width:
        raise ValueError("the cut must be a position in the ring")
    yield from range(cut + 1, width)
    yield from range(cut + 1)


def batch_report(arguments: list[int]) -> dict[str, object]:
    if not arguments:
        raise ValueError("expected the ring width followed by the child position in each ring")
    width, *children = arguments
    cut = ring_batch_tag(width, tuple(children))
    return {"endpoint": "independent-ring-restoration", "rings": len(children), "width": width,
            "minimum_joint_tags": len(children) + 1, "joint_tag_bits": len(children).bit_length(),
            "bits_after_local_tagging": len(children), "tag": cut, "first_handle": (cut + 1) % width}


@dataclass(frozen=True)
class Disclosure:
    tags: dict[str, int]
    schedules: tuple[tuple[str, ...], ...]
    obstructions: tuple[tuple[str, ...], ...]


def _members(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _validate(handles: tuple[str, ...], routes: Mapping[str, Route]) -> None:
    if not 1 <= len(routes) <= MAX_ROUTES:
        raise ValueError(f"the trial requires 1 to {MAX_ROUTES} private routes")
    inventory = set(handles)
    if len(inventory) != len(handles) or not all(handles) or not all(routes):
        raise ValueError("the inventory needs unique handles and all names must be nonempty")
    for name, edges in routes.items():
        if any(child not in inventory or parent not in inventory for child, parent in edges):
            raise ValueError(f"unknown handle on route {name!r}")


def _order(handles: tuple[str, ...], routes: tuple[Route, ...], mask: int) -> tuple[str, ...] | None:
    graph = TopologicalSorter[str]()
    for handle in handles:
        graph.add(handle)
    for index in _members(mask):
        for child, parent in routes[index]:
            graph.add(parent, child)
    try:
        return tuple(graph.static_order())
    except CycleError:
        return None


def synthesize(handles: tuple[str, ...], routes: Mapping[str, Route]) -> Disclosure:
    _validate(handles, routes)
    names, graphs = tuple(routes), tuple(routes.values())
    limit = 1 << len(names)
    if (shared_order := _order(handles, graphs, limit - 1)) is not None:
        return Disclosure(dict.fromkeys(names, 0), (shared_order,), ())

    # A class is feasible only if deleting any one route leaves a feasible class.
    feasible = [True] * limit
    obstructions = []
    for group in range(1, limit):
        if any(not feasible[group ^ (1 << i)] for i in _members(group)):
            feasible[group] = False
        elif _order(handles, graphs, group) is None:
            if group.bit_count() == 1:
                raise ValueError(f"cyclic private route {names[group.bit_length() - 1]!r}")
            feasible[group] = False
            obstructions.append(tuple(names[i] for i in _members(group)))

    # Every partition has exactly one block containing the least remaining bit.
    cost = [0] * limit
    first = [0] * limit
    for group in range(1, limit):
        if feasible[group]:
            cost[group], first[group] = 1, group
            continue
        anchor = group & -group
        rest = group ^ anchor
        subset = rest
        cost[group] = group.bit_count() + 1
        while True:
            block = subset | anchor
            if feasible[block] and cost[group ^ block] + 1 < cost[group]:
                cost[group], first[group] = cost[group ^ block] + 1, block
            # A cyclic group cannot use fewer than two schedules.
            if cost[group] == 2 or not subset:
                break
            subset = (subset - 1) & rest

    tags: dict[str, int] = {}
    schedules = []
    remaining = limit - 1
    while remaining:
        block = first[remaining]
        schedule = _order(handles, graphs, block)
        if schedule is None:
            raise AssertionError("partition contains a cyclic class")
        tags.update((names[i], len(schedules)) for i in _members(block))
        schedules.append(schedule)
        remaining ^= block
    return Disclosure(tags, tuple(schedules), tuple(obstructions))


def _can_close(handles: tuple[str, ...], graphs: tuple[Route, ...], group: int) -> bool:
    # Operational replay closes every currently eligible handle in a round.
    remaining = set(handles)
    edges = {edge for i in _members(group) for edge in graphs[i]}
    while remaining:
        blocked = {parent for child, parent in edges if child in remaining}
        ready = remaining - blocked
        if not ready:
            return False
        remaining -= ready
    return True


def _colorable(route_count: int, tag_count: int, forbidden: set[int]) -> bool:
    blocks: list[int] = []

    def assign(index: int) -> bool:
        if index == route_count:
            return True
        bit = 1 << index
        for tag, group in enumerate(blocks):
            candidate = group | bit
            if any(candidate & core == core for core in forbidden):
                continue
            blocks[tag] = candidate
            if assign(index + 1):
                return True
            blocks[tag] = group
        if len(blocks) < tag_count:
            blocks.append(bit)
            if assign(index + 1):
                return True
            blocks.pop()
        return False

    return assign(0)


def replay(handles: tuple[str, ...], routes: Mapping[str, Route], disclosure: Disclosure) -> None:
    """Check the caller, the reported minimal obstructions and the lower bound."""
    _validate(handles, routes)
    names, graphs = tuple(routes), tuple(routes.values())
    tags, schedules = disclosure.tags, disclosure.schedules
    if tags.keys() != routes.keys() or set(tags.values()) != set(range(len(schedules))):
        raise ValueError("tags must cover every route and use exactly the public schedules")
    for schedule in schedules:
        if len(schedule) != len(handles) or set(schedule) != set(handles):
            raise ValueError("each schedule must close the complete inventory exactly once")
    for name, edges in routes.items():
        positions = {handle: i for i, handle in enumerate(schedules[tags[name]])}
        if any(positions[child] >= positions[parent] for child, parent in edges):
            raise ValueError(f"unsafe close order on route {name!r}")

    # One checked order witnesses every subset, and a nonempty family needs a tag.
    if len(schedules) == 1 and not disclosure.obstructions:
        return

    bits = {name: 1 << i for i, name in enumerate(names)}
    forbidden: set[int] = set()
    for members in disclosure.obstructions:
        if not members or len(set(members)) != len(members) or not set(members) <= routes.keys():
            raise ValueError("invalid route names in obstruction")
        mask = sum(bits[name] for name in members)
        if mask in forbidden:
            raise ValueError("duplicate obstruction")
        forbidden.add(mask)
    for group in range(1, 1 << len(names)):
        contains_core = any(group & core == core for core in forbidden)
        if contains_core == _can_close(handles, graphs, group):
            raise ValueError("obstructions disagree with close eligibility")
        if group in forbidden and any(core != group and group & core == core for core in forbidden):
            raise ValueError("nonminimal obstruction")
    if _colorable(len(names), len(schedules) - 1, forbidden):
        raise ValueError("a smaller public tag alphabet suffices")


def _unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate key in loan interface")
    return result


def report(path: Path) -> dict[str, object]:
    spec = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object)
    if not isinstance(spec, dict) or set(spec) != {"handles", "routes"}:
        raise ValueError("expected an object with handles and routes")
    inventory, definitions = spec["handles"], spec["routes"]
    if not isinstance(inventory, list) or not all(isinstance(h, str) for h in inventory):
        raise ValueError("handles must be a list of names")
    if not isinstance(definitions, dict) or not definitions:
        raise ValueError("routes must be a nonempty mapping from names to lists of [child, parent] pairs")
    routes: dict[str, Route] = {}
    for name, edges in definitions.items():
        if not isinstance(edges, list) or not all(
            isinstance(edge, list) and len(edge) == 2 and all(isinstance(h, str) for h in edge)
            for edge in edges
        ):
            raise ValueError(f"expected [child, parent] pairs on route {name!r}")
        routes[name] = tuple((child, parent) for child, parent in edges)
    handles = tuple(inventory)
    answer = synthesize(handles, routes)
    replay(handles, routes, answer)
    return {"endpoint": "finite-loan-restoration", "minimum_tags": len(answer.schedules),
            "fixed_width_bits": (len(answer.schedules) - 1).bit_length(), **asdict(answer)}
