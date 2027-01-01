# SPDX-License-Identifier: Apache-2.0
"""Build the HoldFast documentation and Playground site into a new directory."""

import argparse
import json
import subprocess
import sys
import tarfile
from pathlib import Path

lazy from toolchain import playground_browser, site_monaco
lazy from toolchain.corpus import find_root
lazy from toolchain.site import build_site, source_modified_dates, write_site


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new site output directory")
    mode.add_argument("--prepare-monaco", action="store_true", help="download and verify the Monaco editor bundle")
    mode.add_argument("--smoke-browser", type=Path, help="run the playground smoke check with Chromium or Edge")
    parser.add_argument("--require-monaco", action="store_true", help="require the verified editor bundle in the site")
    parser.add_argument("--minify", action="store_true", help="minify the published HTML, app module and stylesheets")
    parser.add_argument("--browser-sha256", help="SHA-256 of the executable selected for the smoke check")
    args = parser.parse_args(argv)
    if args.require_monaco and args.output is None:
        parser.error("--require-monaco requires --output")
    if args.minify and args.output is None:
        parser.error("--minify requires --output")
    if (args.smoke_browser is None) != (args.browser_sha256 is None):
        parser.error("--smoke-browser and --browser-sha256 must be used together")
    try:
        root = find_root()
        if args.prepare_monaco:
            print(f"Verified Monaco editor bundle at {site_monaco.prepare(root)}")
            return 0
        if args.smoke_browser is not None:
            print(json.dumps(playground_browser.smoke(root, args.smoke_browser, args.browser_sha256), sort_keys=True))
            return 0
        files = build_site(root, require_monaco=args.require_monaco, minify=args.minify,
                           modified=source_modified_dates(root))
        write_site(files, args.output)
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError, tarfile.TarError) as error:
        print(f"HoldFast site build failed: {error}", file=sys.stderr)
        return 1
    pages = sum(name.endswith("index.html") for name in files)
    print(f"Built {pages} HoldFast pages in {args.output}")
    return 0
