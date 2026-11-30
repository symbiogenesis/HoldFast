# SPDX-License-Identifier: Apache-2.0
"""Check the projection and forward-invalidation comparison entry point."""

import contextlib
import io
import json

from tests.harness import Case, ensure
from toolchain.cli import holdfast_borrow_compare


def _research_oracle() -> None:
    with contextlib.redirect_stdout(io.StringIO()) as stream:
        status = holdfast_borrow_compare.main(["--research-origins"])
    ensure(status == 0, "diagnostic comparison refused")
    report = json.loads(stream.getvalue())
    ensure(report["endpoint"] == "diagnostic-comparison", "wrong comparison endpoint")
    ensure(
        [row["overlap"] for row in report["projection_derivatives"]["cases"]] == [True, True, True, False, False],
        "field derivative verdicts disagreed with the unrolled controls",
    )
    ensure(
        [row["invalidating_points"] for row in report["lazy_forward_origins"]] == [[], ["overwrite"]],
        "forward invalidation lost its branch or write witness",
    )


def cases() -> list[Case]:
    return [Case("structural derivatives and lazy forward-loan comparison", _research_oracle)]
