# SPDX-License-Identifier: Apache-2.0
"""Run synthesized cleanup orders against staged C11 counter writeback."""

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain.loan_disclosure import ring_batch_tag, ring_close_order, synthesize


def _initializer(row: tuple[int, ...]) -> str:
    return "{" + ",".join(map(str, row)) + "}"


def _compile_object(directory: Path, unit: str, definition: str, name: str, rings: int, width: int) -> Path:
    obj = directory / f"{name}.o"
    source = TOOLS / "tests" / "fixtures" / f"loan-disclosure-{unit}.c"
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic",
                    f"-DRING_COUNT={rings}", f"-DRING_WIDTH={width}", definition, "-c", str(source),
                    "-o", str(obj)], check=True, timeout=30)
    return obj


def _caller(directory: Path, rings: int, rows: tuple[tuple[int, ...], ...], name: str) -> Path:
    table = "{" + ",".join(map(_initializer, rows)) + "}"
    return _compile_object(directory, "client", f"-DDISCLOSURE_SCHEDULES={table}", name, rings, len(rows[0]))


def _provider(directory: Path, rings: int, width: int, tags: tuple[int, ...], name: str) -> Path:
    return _compile_object(directory, "provider", f"-DDISCLOSURE_TAGS={_initializer(tags)}", name, rings, width)


def _execute(provider: Path, client: Path) -> tuple[tuple[int, ...], ...]:
    binary = client.parent / "trial"
    subprocess.run(["cc", str(provider), str(client), "-o", str(binary)], check=True, timeout=30)
    output = subprocess.check_output([str(binary)], text=True, timeout=5)
    return tuple(tuple(map(int, line.split())) for line in output.splitlines())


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
        client = _caller(directory, 1, orders, "client")
        ensure(_execute(provider, client) == restored, "correct tags lost a nested counter write")

        # Find a feasible route for which the opposite tag closes its parent first.
        wrong = next(i for i, tag in enumerate(tags)
                     if orders[1 - tag].index((i + 1) % 3) < orders[1 - tag].index(i))
        corrupted = list(tags)
        corrupted[wrong] = 1 - tags[wrong]
        mutant = _provider(directory, 1, 3, tuple(corrupted), "wrong_tag")
        expected = list(restored)
        expected[wrong] = lost_child[wrong]
        ensure(_execute(mutant, client) == tuple(expected), "mislabelled result hid the expected lost write")

        reversed_client = _caller(directory, 1, tuple(row[::-1] for row in orders), "reversed")
        ensure(_execute(provider, reversed_client) == lost_child, "reversed cleanup hid a lost nested write")


def _joint_writeback() -> None:
    width, rings = 4, 3
    tags = []
    expected = []
    for route in range(width ** rings):
        children = tuple(route // width ** i % width for i in range(rings))
        tags.append(ring_batch_tag(width, children))
        owners = []
        for ring, child in enumerate(children):
            for i in range(width):
                value = 100 * ring + 10 * (i + 1)
                if i != child:
                    value += i + 1
                if i == (child + 1) % width:
                    value += child + 1
                owners.append(value)
        expected.append(tuple(owners))
    orders = tuple(tuple(ring_close_order(width, cut)) for cut in range(rings + 1))
    ensure(set(tags) == set(range(4)), "the four-tag batch should use every tag")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        provider = _provider(directory, rings, width, tuple(tags), "provider")
        caller = _caller(directory, rings, orders, "caller")
        ensure(_execute(provider, caller) == tuple(expected), "joint tag lost a routed write")


def cases() -> list[Case]:
    return [
        Case("separate C11 clients flush private counter loans with synthesized tags", _counter_writeback,
             lane="guest"),
        Case("four joint tags restore all 64 private counter batches", _joint_writeback, lane="guest"),
    ]
