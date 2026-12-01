# SPDX-License-Identifier: Apache-2.0
"""Unified static gate combining check, markdown, and typecheck."""

import sys

from toolchain import checks, corpus


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args and args[0] in ("-h", "--help"):
        print(
            "usage: run.py gate [--portable]\n\n"
            "Run repository, Markdown, and Python checks in one verdict.\n"
            "--portable runs the checks that can run without the native HoldFast parser."
        )
        return 0
    if args not in ([], ["--portable"]):
        print(f"unsupported run.py gate arguments: {' '.join(args)}", file=sys.stderr)
        return 2
    rep = checks.run_gate(corpus.find_root(), native_examples=not args)
    if rep.findings:
        rep.line(f"{rep.findings} finding(s).")
    else:
        rep.line("the selected repository, Markdown, and Python checks passed.")
    print("\n".join(rep.out))
    return 1 if rep.findings else 0
