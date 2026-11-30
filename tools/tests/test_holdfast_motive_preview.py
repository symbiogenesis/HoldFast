# SPDX-License-Identifier: Apache-2.0
"""Native replay and stale-edit controls for Boolean match motive previews."""

from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import HoldFastError, mathematical_preview, parser, rocq_cache
from toolchain.hashing import sha256_bytes

SOURCE = """module Motive;
// Unicode comment π before the match edit.
lemma Check(bool flag) ensures 0 == 0 proof {
    let motiveValue = match (flag) { true => 0, false => false, };
    assert 0 == 0;
}
""".encode()


def _preview_motive() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        report = mathematical_preview.preview_motive(compiled, SOURCE, 4, 23)
        ensure(report["kernel_checked"] is True and report["source_sha256"] == sha256_bytes(SOURCE),
               f"preview lost its replay or source binding: {report}")
        expected = SOURCE.replace(
            b"match (flag) {", b"match (flag) as motiveValue_ : type[match (motiveValue_)"
            b" { true => type Nat, false => type bool, }] {",
        )
        ensure(mathematical_preview.validate(report, compiled, SOURCE) == expected, "preview changed another byte")

        for changed in (SOURCE.replace(b"true => 0", b"true when flag => 0"),
                        SOURCE.replace(b"false => false", b"false => 1"), expected):
            try:
                mathematical_preview.preview_motive(compiled, changed, 4, 23)
            except ValueError:
                pass
            else:
                raise AssertionError("preview accepted a guard, shared type, or existing motive")
        try:
            mathematical_preview.validate(report, compiled, SOURCE + b" ")
        except ValueError as error:
            ensure("stale" in str(error), f"changed source did not fail the identity check: {error}")
        else:
            raise AssertionError("preview applied to a different source snapshot")
        with patch.object(rocq_cache, "replay_gallina", side_effect=AssertionError("test replay failure")):
            try:
                mathematical_preview.preview_motive(compiled, SOURCE, 4, 23)
            except HoldFastError as error:
                ensure((error.kind, error.line, error.column) == ("motive-preview", 4, 23), "unlocated kernel refusal")
            else:
                raise AssertionError("preview published an edit after failing kernel replay")


def cases() -> list[Case]:
    return [Case("replayed Boolean motives preserve exact edit spans and refuse stale source", _preview_motive,
                 lane="toolchain")]
