# SPDX-License-Identifier: Apache-2.0
"""Command line and CI reporting for HoldFast tests and proof verification."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import cast
from xml.etree import ElementTree

from filelock import Timeout

from toolchain import HoldFastError

type Record = dict[str, object]

KINDS = {
    "unit": "execute individual examples",
    "integration": "link and run native harnesses",
    "property": "enumerate or sample a property and shrink failures",
    "reject": "require exact compiler diagnostics",
    "proof": "cold replay checked claims",
    "mutation": "edit checked bodies and rerun proofs and observations",
}


def register(commands: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    test = commands.add_parser("test", allow_abbrev=False,
                               help="run package tests and proofs (mutation is opt-in)")
    verify = commands.add_parser("verify", allow_abbrev=False,
                                 help="cold replay package proofs or audit a single .hf source")
    for command in (test, verify):
        command.add_argument("target", nargs="?", type=Path, default=Path(),
                             help="manifest, package directory (holdfast.tests.toml), or standalone .hf")
        command.add_argument("--case", action="append", default=[], metavar="NAME",
                             help="select an exact case name (repeatable)")
        command.add_argument("--list", action="store_true", help="list cases without executing them")
        command.add_argument("--format", choices=("text", "json", "junit"), default="text",
                             help="write human-readable results, structured evidence or JUnit XML to stdout")
        command.add_argument("--fail-fast", action="store_true", help="stop after the first failure")
    for kind, description in KINDS.items():
        test.add_argument("--" + kind, dest="kinds", action="append_const", const=kind, help=description)
    test.add_argument("--all", action="store_true", help="include all kinds, including mutations")
    options = test.add_mutually_exclusive_group()
    options.add_argument("--seed", type=int, help="override the seed for selected properties")
    options.add_argument("--replay", metavar="JSON", help="replay a single property argument array")
    options.add_argument("--save-baseline", type=Path, metavar="FILE", help="save a complete passing default run")
    options.add_argument("--affected", type=Path, metavar="FILE", help="select affected cases from a local baseline")
    verify.set_defaults(kinds=["proof"], all=False, seed=None, replay=None, save_baseline=None, affected=None)


def _lines(row: Record) -> list[str]:
    lines = []
    if row.get("detail"):
        lines.append(str(row["detail"]))
    if "actual" in row and "expected" in row and row.get("passed"):
        lines.append(f"{row['function']}({json.dumps(row['args'])[1:-1]}) returned {json.dumps(row['actual'])}")
    elif "examples" in row and row["kind"] == "property":
        count = row["examples"]
        lines.append(f"{count} example{'s' if count != 1 else ''} ({row['strategy']})")
    if "counterexample" in row and row["kind"] == "property":
        lines.append(f"replay with --case {row['name']} --replay '{json.dumps(row['counterexample'])}'")
    if "diagnostic" in row:
        diag = cast("Record", row["diagnostic"])
        lines.append(f"{diag['line']}:{diag['column']} {diag.get('rule', diag['kind'])}")
    if "checked_claims" in row:
        lines.append(f"{row['checked_claims']} checked exports")
    if "claim_sha256" in row:
        lines.extend(f"verified {name}" for name in cast("Record", row["claim_sha256"]))
    if "audit" in row:
        ledger = cast("Record", cast("Record", row["audit"])["ledger"])
        lines.extend(f"{item['id']}  {item['tier']}" for item in cast("list[Record]", ledger["items"]))
    lines.extend(f"{m['line']}:{m['column']} {m['before']} -> {m['after']} {m['status']} "
                 f"{m.get('detection', '')}  {m['detail']}"
                 for m in cast("list[Record]", row.get("mutants", [])))
    return lines


def _junit(report: Record, rows: list[Record]) -> str:
    suite = ElementTree.Element("testsuite", name="HoldFast", tests=str(len(rows)),
                                failures=str(report["failed"]), skipped=str(report["skipped"]))
    for row in rows:
        case = ElementTree.SubElement(suite, "testcase", name=str(row["name"]), classname=f"holdfast.{row['kind']}",
                                     time=f"{int(str(row.get('elapsed_ns', 0))) / 1e9:.6f}")
        text = "\n".join(_lines(row))
        if row["status"] == "skipped":
            ElementTree.SubElement(case, "skipped", message=text)
        elif row["status"] == "failed":
            ElementTree.SubElement(case, "failure", message=text.split("\n")[0]).text = text
        elif text:
            ElementTree.SubElement(case, "system-out").text = text
    # Native diagnostics may contain terminal escape sequences.
    return re.sub(r"[^\x09\x0a\x0d\x20-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]", "\ufffd",
                  ElementTree.tostring(suite, encoding="unicode"))


def _print(report: Record, style: str) -> None:
    if style == "json":
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
        return
    rows = cast("list[Record]", report["cases"])
    if style == "junit":
        print(_junit(report, rows))
        return
    print(f"HoldFast  {report['target']}")
    for row in rows:
        print(f"{str(row['status']).upper():7} {row['kind']:<12} {row['name']}"
              + (f"  [{row['endpoint']}]" if "endpoint" in row else ""))
        for line in _lines(row):
            print(f"        {line}")
    if report["listed"]:
        print(f"{len(rows)} selected")
    else:
        print(f"{report['passed']} passed, {report['failed']} failed, {report['skipped']} skipped")


def _execute(root: Path, args: argparse.Namespace) -> Record:
    from toolchain import testing

    if args.list and args.format == "junit":
        raise ValueError("JUnit output requires execution")
    if args.replay is not None and len(args.replay) > 1024:
        raise ValueError("--replay expects at most 1024 characters")
    vector = json.loads(args.replay) if args.replay is not None else None
    if args.replay is not None and (not isinstance(vector, list)
                                    or any(type(v) not in (int, bool) for v in vector)):
        raise ValueError("--replay expects a JSON array of integers and Booleans")
    options = testing.Options(
        names=tuple(args.case), kinds=tuple(args.kinds or ()), include_all=args.all,
        list_only=args.list, fail_fast=args.fail_fast, seed=args.seed, replay=vector,
        save_baseline=args.save_baseline, affected=args.affected,
    )
    return testing.run(root, args.target, options, verify=args.command == "verify")


def run(root: Path, args: argparse.Namespace) -> int:
    try:
        report = _execute(root, args)
    except (HoldFastError, OSError, RuntimeError, TypeError, ValueError, Timeout, subprocess.SubprocessError) as exc:
        print(f"holdfast {args.command}: {exc}", file=sys.stderr)
        return 2
    _print(report, args.format)
    return 1 if report["failed"] else 0
