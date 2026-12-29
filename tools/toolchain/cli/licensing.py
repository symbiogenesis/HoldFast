# SPDX-License-Identifier: Apache-2.0
"""Run MarkGuard at the current HoldFast checkout with the repository profile."""

from markguard import __main__ as cli
from toolchain import corpus, licensing


def main(argv: list[str]) -> int:
    if any(arg.partition("=")[0] == "--root" for arg in argv):
        raise SystemExit("licensing always uses the HoldFast checkout")
    return cli.main(["--root", str(corpus.find_root()), *argv], validate=licensing.validate)
