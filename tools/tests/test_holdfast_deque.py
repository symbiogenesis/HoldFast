# SPDX-License-Identifier: Apache-2.0
"""Check the bounded deque's generated C11 against a linear sequence."""

from dataclasses import replace

from tests.harness import TOOLS, Case, ensure
from toolchain import parser, sync_lowering


def _native() -> None:
    source = (TOOLS.parent / "stdlib/collections/Deque.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        unit = sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))
    code = "extern void abort(void);\nstatic unsigned reads, writes;\n" + unit.c_source
    for site, counter in (("return backing[s->cursor + idx];", "reads"), ("backing[s->cursor + idx] = val;", "writes")):
        ensure(code.count(site) == 1, f"missing span access: {site}")
        code = code.replace(site, f"if (idx >= s->length) {{ abort(); }} ++{counter}; {site}")
    sync_lowering.verify_lowered_c(
        replace(unit, c_source=code), (TOOLS / "tests/fixtures/deque.c").read_text(encoding="utf-8"),
        expected_stdout="deque passed at 257 capacities and every starting head\n",
    )


def cases() -> list[Case]:
    return [Case("byte deque order, wraparound, refusal and access bounds", _native, lane="toolchain")]
