# SPDX-License-Identifier: Apache-2.0
"""Contextual literal spelling preserves the dependent example's checked meaning."""

from tests.harness import TOOLS, Case, ensure
from toolchain import elaborate, parser

ROOT = TOOLS.parent


def _literal_context() -> None:
    inferred = (ROOT / "examples/proofs/DependentTypes.hf").read_bytes()
    explicit = inferred.replace(b"requires limit <= 8\n", b"requires limit <= 8usize\n").replace(
        b"i += 1;", b"i += 1usize;",
    )
    ensure(explicit != inferred, "contextual-literal example drifted")
    with parser.cached_build(ROOT) as compiled:
        inferred_result = elaborate.elaborate(inferred, parser.parse_source(compiled, inferred, surface=True))
        explicit_result = elaborate.elaborate(explicit, parser.parse_source(compiled, explicit, surface=True))
        ensure(inferred_result.gallina.split("\n", 2)[2] == explicit_result.gallina.split("\n", 2)[2],
               "inferred usize literals changed mathematical interpretation")


def cases() -> list[Case]:
    return [Case("contextual literal spelling in the dependent example", _literal_context, lane="toolchain")]
