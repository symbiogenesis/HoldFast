# SPDX-License-Identifier: Apache-2.0
"""Run MarkGuard at the current HoldFast checkout with the repository profile."""

import sys

from toolchain import corpus, licensing, markguard_pin


def main(argv: list[str]) -> int:
    if any(arg.partition("=")[0] == "--root" for arg in argv):
        raise SystemExit("licensing always uses the HoldFast checkout")
    try:
        markguard_pin.activate()
    except (OSError, ValueError) as error:
        print(f"MarkGuard: {error}", file=sys.stderr)
        return 2
    from markguard import __main__ as cli

    return cli.main(["--root", str(corpus.find_root()), *argv], validate=licensing.validate)
