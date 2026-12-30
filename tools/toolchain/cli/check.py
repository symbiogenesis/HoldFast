# SPDX-License-Identifier: Apache-2.0
"""Repository hygiene, licensing, source-reference, and plan-summary gate."""

import sys

from toolchain import checks, corpus, estimates


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args and args[0] in ("-h", "--help"):
        print(
            "usage: run.py check [--fix]\n\n"
            "Enforce repository hygiene, licensing, source-comment links, and the plan summary.\n"
            "--fix refreshes only the generated plan-summary table before checking."
        )
        return 0
    if args not in ([], ["--fix"]):
        print(f"unsupported run.py check arguments: {' '.join(args)}", file=sys.stderr)
        return 2
    root = corpus.find_root()
    if args == ["--fix"]:
        try:
            if estimates.refresh_summary(root):
                print("Updated PLAN.md's generated estimate summary.")
        except (OSError, ValueError) as error:
            print(f"FAIL estimates: {error}", file=sys.stderr)
            return 1
    reporter = checks.run(root)
    if reporter.findings:
        reporter.line(f"{reporter.findings} finding(s).")
    else:
        reporter.line("the repository holds to its hygiene, licensing, and plan-summary contracts.")
    print("\n".join(reporter.lines))
    return 1 if reporter.findings else 0
