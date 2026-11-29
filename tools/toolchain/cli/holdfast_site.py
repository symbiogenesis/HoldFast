# SPDX-License-Identifier: Apache-2.0
"""Build the HoldFast documentation and Playground site into a new directory."""

import argparse
import sys
from pathlib import Path

from toolchain.corpus import find_root
from toolchain.site import build_site, write_site


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new site output directory")
    args = parser.parse_args(argv)
    try:
        files = build_site(find_root())
        write_site(files, args.output)
    except (OSError, RuntimeError, ValueError) as error:
        print(f"HoldFast site build failed: {error}", file=sys.stderr)
        return 1
    pages = sum(name.endswith("index.html") for name in files)
    print(f"Built {pages} HoldFast pages in {args.output}")
    return 0
