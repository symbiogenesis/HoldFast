# SPDX-License-Identifier: Apache-2.0
"""Exercise the bounded import rule with independently specified package facts."""

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from itertools import pairwise
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import math_inspection, package_fact_analysis, packages
from toolchain.cli import holdfast_parser

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
MODULE = "Client.App"
APP = (
    b"module Client.App;\n"
    b"import Provider.Left as Chosen;\n"
    b"import Provider.Shared as Shared;\n"
    b"private definition Nat Never(Nat n) => Chosen.Unused(n);\n"
    b"private definition Nat Relay(Nat n) => Chosen.Read(n) + Shared.Keep(n);\n"
    b"private definition Nat Entry(Nat n) => Relay(n);\n"
    b"public definition Nat Start(Nat n) => Entry(n);\n"
)


def _pair(workspace: Path, source: bytes) -> Path:
    provider = workspace / "provider" / "v1"
    client = workspace / "client" / "v1"
    provider.mkdir(parents=True)
    client.mkdir(parents=True)
    (provider / packages.MANIFEST).write_text(
        'name = "provider"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        'inputs = []\n[modules]\n"Provider.Left" = "Left.hf"\n"Provider.Right" = "Right.hf"\n'
        '"Provider.Shared" = "Shared.hf"\n[dependencies]\n', encoding="utf-8",
    )
    (client / packages.MANIFEST).write_text(
        'name = "client"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        'inputs = []\n[modules]\n"Client.App" = "App.hf"\n[dependencies]\nprovider = "v1"\n',
        encoding="utf-8",
    )
    for name in ("Left", "Right"):
        (provider / f"{name}.hf").write_bytes(
            f"module Provider.{name};\n".encode()
            + b"private definition Nat Secret(Nat n) => n;\n"
              b"public definition Nat Read(Nat n) => Secret(n);\n"
              b"public definition Nat Unused(Nat n) => n;\n",
        )
    (provider / "Shared.hf").write_bytes(
        b"module Provider.Shared;\npublic definition Nat Keep(Nat n) => n;\n",
    )
    (client / "App.hf").write_bytes(source)
    lock = workspace / "lock.json"
    packages.lock_package(ROOT, workspace, "client", "v1", lock)
    return lock


def _cli(workspace: Path, lock: Path, *options: str, module: str = MODULE,
         entry: str = "Start") -> tuple[int, str, str]:
    with redirect_stdout(output := StringIO()), redirect_stderr(errors := StringIO()):
        status = holdfast_parser.main([
            "analyze-package-facts", str(workspace), str(lock), module, entry, *options,
        ])
    return status, output.getvalue(), errors.getvalue()


def _bookings() -> None:
    workspace = ROOT / "examples/math-packages"
    with TemporaryDirectory(prefix="holdfast-bookings-") as tmp:
        lock = Path(tmp) / "bookings.lock"
        packages.lock_package(ROOT, workspace, "bookings", "v1", lock)
        status, output, errors = _cli(workspace, lock, "--human", module="Booking.Slots", entry="Fits")
        ensure(status == 0 and not errors, errors)
        ensure([line.partition("  bytes ")[0] for line in output.splitlines()[-4:]] == [
            "Booking.Slots.Fits", "  -> OpenAt", "    -> Math.Common.Contains (public import)",
            "  -> Math.Common.Length (public import)",
        ], f"expected one indirect import and one direct import: {output}")


def _comparison() -> None:
    with TemporaryDirectory(prefix="holdfast-package-facts-") as tmp:
        base, head, trivia = (Path(tmp) / name for name in ("base", "head", "trivia"))
        base_lock = _pair(base, APP)
        head_source = APP.replace(b"import Provider.Left", b"import Provider.Right")
        head_lock = _pair(head, head_source)
        trivia_lock = _pair(trivia, "// caf\N{LATIN SMALL LETTER E WITH ACUTE}\r\n".encode() + APP.replace(b"\n", b"\r\n"))
        status, output, errors = _cli(base, base_lock, "--against", str(head), str(head_lock))
        ensure(status == 0 and not errors, errors)
        report = json.loads(output)
        left = {"module": "Provider.Left", "name": "Read"}
        right = {"module": "Provider.Right", "name": "Read"}
        shared = {"module": "Provider.Shared", "name": "Keep"}
        ensure(report["added"] == [right] and report["removed"] == [left],
               "changing the locked import identity failed to change the reachable fact")
        for side, source, target in ((report["base"], APP, left), (report["head"], head_source, right)):
            ensure(side["imports"] == [target, shared] and side["work"] == 4,
                   "unreachable or private imports escaped the selected module projection")
            path = [(edge["premise"]["name"], edge["definition"]["name"], edge["reference_span"])
                    for edge in side["derivations"]]
            ensure([(owner, child) for owner, child, _ in path] == [
                ("Start", "Entry"), ("Entry", "Relay"), ("Relay", "Read"), ("Relay", "Keep"),
            ], "derived fact lost one of its checked premises")
            for _, name, (first, last) in path:
                ensure(source[first:last].endswith(name.encode()), f"invalid source evidence for {name}")
        ensure(report["base"]["binding"]["dependencies"]["lock_sha256"]
               != report["head"]["binding"]["dependencies"]["lock_sha256"], "report lost its lock identities")

        status, output, errors = _cli(base, base_lock, "--human", "--against", str(head), str(head_lock))
        ensure(status == 0 and not errors, errors)
        for revision, provider in (("base", "Left"), ("head", "Right")):
            side = report[revision]
            references = (edge["reference_span"] for edge in side["derivations"])
            spans = [f"bytes [{first}, {last})" for first, last in references]
            expected = [
                f"{revision.title()} lock SHA-256  {side['binding']['dependencies']['lock_sha256']}",
                "Client.App.Start",
                f"  -> Entry  {spans[0]}",
                f"    -> Relay  {spans[1]}",
                f"      -> Provider.{provider}.Read (public import)  {spans[2]}",
                f"      -> Provider.Shared.Keep (public import)  {spans[3]}",
            ]
            ensure("\n".join(expected) in output, f"tree lost a checked path or span: {output}")
        ensure(output.endswith("Added  Provider.Right.Read\nRemoved  Provider.Left.Read\n")
               and not any(name in output for name in ("Secret", "Never", "Unused", "Chosen")),
               f"unexpected comparison or import boundary: {output}")

        status, output, errors = _cli(base, base_lock, "--against", str(trivia), str(trivia_lock))
        ensure(status == 0 and not errors, errors)
        report = json.loads(output)
        ensure(report["added"] == report["removed"] == [], "trivia changed the compared facts")
        ensure(package_fact_analysis.format_human(report).endswith("Added  none\nRemoved  none"),
               "tree reported a fact change for moved references")


def _refusals() -> None:
    with TemporaryDirectory(prefix="holdfast-package-facts-") as tmp:
        workspace = Path(tmp)
        lock = _pair(workspace, APP)
        for options, diagnostic in (
            (("--rule", "unreachable-import"), "admits positive reachability only"),
            (("--max-work", "3"), "work budget exhausted"),
            (("--human", "--max-work", "3"), "work budget exhausted"),
        ):
            status, output, errors = _cli(workspace, lock, *options)
            ensure(status == 1 and not output and diagnostic in errors, f"unexpected refusal: {errors!r}")

        imported = workspace / "provider" / "v1" / "Left.hf"
        original = imported.read_bytes()
        inspected = math_inspection.inspect_locked_package

        def edit_after_inspection(
            *args: Path, module: str | None = None, require_complete_references: bool = False,
        ) -> math_inspection.MathSnapshot:
            snapshot = inspected(*args, module=module, require_complete_references=require_complete_references)
            imported.write_bytes(original + b"// import changed after checking\n")
            return snapshot

        with patch.object(math_inspection, "inspect_locked_package", side_effect=edit_after_inspection):
            status, output, errors = _cli(workspace, lock)
        ensure(status == 1 and not output and "stale package lock" in errors, f"unexpected stale import result: {errors!r}")


def _incomplete_coverage() -> None:
    with TemporaryDirectory(prefix="holdfast-package-facts-coverage-") as tmp:
        workspace = Path(tmp)
        lock = _pair(workspace, APP + b"public record Marker(Nat Value);\n")
        snapshot = math_inspection.inspect_locked_package(ROOT, workspace, lock, module=MODULE)
        ensure(snapshot.export()["status"] == "checked", "fixture must check before the reference coverage refusal")
        status, output, errors = _cli(workspace, lock)
        ensure(status == 1 and not output and "lacks complete scalar reference coverage" in errors,
               f"unexpected coverage refusal: {errors!r}")


def _cycle_converges() -> None:
    entry, relay, public = (MODULE, "Start"), (MODULE, "Relay"), ("Provider.Left", "Read")
    graph = {entry: {relay: (1, 2)}, relay: {entry: (3, 4), public: (5, 6)}}
    imported, derivations, work = package_fact_analysis._reachable(graph, entry, 3)
    ensure(imported == {public} and len(derivations) == 2 and work == 3,
           "recursive rule did not converge with finite explanations")


def _human_tree() -> None:
    entry, relay, public = (MODULE, "Start"), (MODULE, "Relay"), ("Provider.Left", "Read")
    graph: package_fact_analysis.Graph = {entry: {relay: (1, 2)}, relay: {}}
    _, derivations, _ = package_fact_analysis._reachable(graph, entry, 1)
    side: package_fact_analysis.Record = {"imports": [], "derivations": derivations}
    ensure(package_fact_analysis._import_tree(entry, side) == ["Client.App.Start", "  No reachable public imports."],
           "a local helper appeared as an import")

    graph[entry][public] = (3, 4)
    graph[relay][public] = (5, 6)
    _, derivations, _ = package_fact_analysis._reachable(graph, entry, 3)
    side.update(imports=[{"module": "Provider.Left", "name": "Read"}], derivations=derivations)
    ensure(package_fact_analysis._import_tree(entry, side) == [
        "Client.App.Start", "  -> Provider.Left.Read (public import)  bytes [3, 4)",
    ], "expected only the shortest support for a repeated import")


def _deep_tree() -> None:
    nodes = [(MODULE, f"Step{i}") for i in range(1_024)] + [("Provider.Left", "Read")]
    graph: package_fact_analysis.Graph = {a: {b: (i, i + 1)} for i, (a, b) in enumerate(pairwise(nodes))}
    _, derivations, _ = package_fact_analysis._reachable(graph, nodes[0], len(nodes))
    lines = package_fact_analysis._import_tree(nodes[0], {
        "imports": [{"module": "Provider.Left", "name": "Read"}], "derivations": derivations,
    })
    ensure(len(lines) == len(nodes) and len(lines[-1]) < 100 and "Step1023 -> Provider.Left.Read" in lines[-1],
           "deep imports need bounded indentation and an explicit parent")


def cases() -> list[Case]:
    return [Case("recursive rule converges on a cycle", _cycle_converges),
            Case("human tree omits paths that support no import", _human_tree),
            Case("deep imports keep their parent within a bounded width", _deep_tree),
            Case("booking example shows direct and indirect imports", _bookings, lane="toolchain"),
            Case("locked package import facts and dependency edit", _comparison, lane="toolchain"),
            Case("nonmonotone rule, exhausted budget, and stale import refusals", _refusals, lane="toolchain"),
            Case("incomplete reference coverage refuses after checking", _incomplete_coverage, lane="toolchain")]
