# SPDX-License-Identifier: Apache-2.0
"""Run synthesized cleanup orders against staged C11 counter writeback."""

import subprocess
import tempfile
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain.loan_disclosure import ring_batch_tag, ring_close_order, synthesize


def _initializer(row: tuple[int, ...]) -> str:
    return "{" + ",".join(map(str, row)) + "}"


def _compile_object(directory: Path, unit: str, definitions: list[str], name: str, rings: int, width: int) -> Path:
    obj = directory / f"{name}.o"
    source = TOOLS / "tests" / "fixtures" / f"loan-disclosure-{unit}.c"
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic",
                    f"-DRING_COUNT={rings}", f"-DRING_WIDTH={width}", *definitions, "-c", str(source),
                    "-o", str(obj)], check=True, timeout=30)
    return obj


def _caller(directory: Path, rows: tuple[tuple[tuple[int, ...], ...], ...], name: str) -> Path:
    table = "{" + ",".join("{" + ",".join(map(_initializer, row)) + "}" for row in rows) + "}"
    return _compile_object(directory, "client", [f"-DDISCLOSURE_SCHEDULES={table}"],
                           name, len(rows[0]), len(rows[0][0]))


def _provider(directory: Path, rings: int, width: int, tags: tuple[int, ...], name: str) -> Path:
    return _compile_object(directory, "provider", [f"-DDISCLOSURE_TAGS={_initializer(tags)}"], name, rings, width)


@dataclass(frozen=True)
class _Replay:
    size: int
    alignment: int
    tag_offset: int
    tag_bytes: int
    dispatch_bytes: int
    tags: tuple[int, ...]
    counters: tuple[tuple[int, ...], ...]


def _execute(provider: Path, client: Path) -> _Replay:
    binary = client.parent / "trial"
    subprocess.run(["cc", str(provider), str(client), "-o", str(binary)], check=True, timeout=30)
    output = subprocess.check_output([str(binary)], text=True, timeout=5)
    layout, *rows = [tuple(map(int, line.split())) for line in output.splitlines()]
    size, alignment, tag_offset, tag_bytes, dispatch_bytes = layout
    return _Replay(size, alignment, tag_offset, tag_bytes, dispatch_bytes,
                   tuple(row[0] for row in rows), tuple(row[1:] for row in rows))


def _counter_writeback() -> None:
    handles = ("a", "b", "c")
    routes = {"ab": (("a", "b"),), "bc": (("b", "c"),), "ca": (("c", "a"),)}
    answer = synthesize(handles, routes)
    ensure(len(answer.schedules) == 2, "three cyclic routes should need two public tags")

    restored = ((10, 23, 33), (11, 20, 35), (14, 22, 30))
    lost_child = ((10, 22, 33), (11, 20, 33), (11, 22, 30))
    tags = tuple(answer.tags[name] for name in routes)
    orders = tuple(tuple(handles.index(h) for h in row) for row in answer.schedules)

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        provider = _provider(directory, 1, 3, tags, "provider")
        client = _caller(directory, tuple((order,) for order in orders), "client")
        ensure(_execute(provider, client).counters == restored, "correct tags lost a nested counter write")

        # Find a feasible route for which the opposite tag closes its parent first.
        wrong = next(i for i, tag in enumerate(tags)
                     if orders[1 - tag].index((i + 1) % 3) < orders[1 - tag].index(i))
        corrupted = list(tags)
        corrupted[wrong] = 1 - tags[wrong]
        mutant = _provider(directory, 1, 3, tuple(corrupted), "wrong_tag")
        expected = list(restored)
        expected[wrong] = lost_child[wrong]
        ensure(_execute(mutant, client).counters == tuple(expected), "mislabelled result hid the expected lost write")

        reversed_client = _caller(directory, tuple((order[::-1],) for order in orders), "reversed")
        ensure(_execute(provider, reversed_client).counters == lost_child, "reversed cleanup hid a lost nested write")


def _restored_counters(width: int, children: tuple[int, ...]) -> tuple[int, ...]:
    owners = []
    for ring, child in enumerate(children):
        for i in range(width):
            value = 100 * ring + 10 * (i + 1)
            if i != child:
                value += i + 1
            if i == (child + 1) % width:
                value += child + 1
            owners.append(value)
    return tuple(owners)


def _joint_writeback() -> None:
    width, rings = 4, 3
    routes = tuple(children[::-1] for children in product(range(width), repeat=rings))
    expected = tuple(_restored_counters(width, children) for children in routes)
    orders = tuple(tuple(ring_close_order(width, cut)) for cut in range(width))
    joint_schedules = tuple((order,) * rings for order in orders)
    local_schedules = tuple(tuple(orders[tag >> ring & 1] for ring in range(rings))
                            for tag in range(1 << rings))
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        joint = _compile_object(directory, "provider", [], "joint_provider", rings, width)
        local = _compile_object(directory, "provider", ["-DDISCLOSURE_LOCAL"], "local_provider", rings, width)
        joint_client = _caller(directory, joint_schedules, "joint_client")
        joint_replay = _execute(joint, joint_client)
        local_replay = _execute(local, _caller(directory, local_schedules, "local_client"))
        ensure(joint_replay.counters == local_replay.counters == expected, "a dispatch lost a nested write")
        ensure(joint_replay.tags == tuple(ring_batch_tag(width, children) for children in routes)
               and set(joint_replay.tags) == set(range(4)), "joint dispatch disagreed with the common-cut oracle")
        ensure(local_replay.tags == tuple(sum(1 << i for i, child in enumerate(children) if child == 0)
                                         for children in routes)
               and set(local_replay.tags) == set(range(8)), "local dispatch disagreed with the local-cut oracle")
        for actual, table_bytes in ((joint_replay, 48), (local_replay, 96)):
            ensure(actual.tag_bytes == 1 and actual.tag_offset == rings * width * actual.alignment
                   and actual.size == actual.tag_offset + actual.alignment, "unexpected native batch layout")
            ensure(actual.dispatch_bytes == table_bytes, "the measured dispatch table has unexpected size")
        ensure((joint_replay.size, joint_replay.alignment, joint_replay.tag_offset)
               == (local_replay.size, local_replay.alignment, local_replay.tag_offset), "the public ABI changed")

        mutated = _compile_object(directory, "provider", ["-DDISCLOSURE_DROP_CHOICE"],
                                  "lost_choice_provider", rings, width)
        lost_choice = _execute(mutated, joint_client)
        lost_choice_tags = tuple(ring_batch_tag(width, children[:-1]) for children in routes)
        ensure(lost_choice.tags == lost_choice_tags, "the control did not use the reduced private input")
        expected_mutation = []
        exposed_losses = 0
        for children, owners, tag in zip(routes, expected, lost_choice_tags, strict=True):
            if tag == children[-1]:
                changed = list(owners)
                parent_index = (rings - 1) * width + (tag + 1) % width
                changed[parent_index] -= tag + 1
                owners = tuple(changed)
                exposed_losses += 1
            expected_mutation.append(owners)
        ensure(exposed_losses == 16 and lost_choice.counters == tuple(expected_mutation),
               "the frozen joint caller missed counter losses when the encoder omitted a private choice")
        print(f"{len(routes)} routes, batch {joint_replay.size} bytes, tag at {joint_replay.tag_offset}, "
              f"dispatch tables {joint_replay.dispatch_bytes}/{local_replay.dispatch_bytes} bytes, "
              f"{exposed_losses} detected writeback losses")


def cases() -> list[Case]:
    return [
        Case("separate C11 clients flush private counter loans with synthesized tags", _counter_writeback,
             lane="guest"),
        Case("native joint and local cleanup tags preserve the fixed batch ABI", _joint_writeback, lane="guest"),
    ]
