# SPDX-License-Identifier: Apache-2.0
"""Check, evaluate, format and emit pure HoldFast, run tests and verify proofs."""

import argparse
import json
import shlex
import sys
from pathlib import Path
from typing import cast

from toolchain import (
    CheckedSource,
    HoldFastError,
    check_source,
    compiler_trace,
    evaluate,
    trace_benchmark,
    translate,
)
from toolchain.atomic import write_report
from toolchain.authoring import LINT_CODES, Finding, format_checked, lint_source
from toolchain.cli import holdfast_test, report_findings
from toolchain.hashing import read_bounded
from toolchain.protocol_json import decode_message
from toolchain.source_file import (
    SourceFile,
    check_destination,
    ensure_unchanged,
    publish_checked,
    publish_compilation,
    read_source,
)
lazy from toolchain import (
    authoring_preview,
    generated_tests,
    inspection_diff,
    inspection_reader,
    native_stage0_reader,
    packet_trace_reader,
    remarks,
    sarif,
    sarif_reader,
    trace_browser,
    trace_html,
    trace_viewer,
)
lazy from toolchain.inspection import MAX_EXPORT_BYTES, current_binding, inspect
lazy from toolchain.inspection import producer_identity as inspection_producer_identity


def _inspection_unchanged(source: SourceFile, binding: dict[str, object]) -> None:
    if current_binding(source.data, uri=source.path.resolve().as_uri()) != binding:
        raise ValueError("inspection producer changed during export handoff")


def _inspect_diff(base_path: Path, head_path: Path) -> int:
    try:
        base, head = read_source(base_path), read_source(head_path)
        before = inspect(base.data, uri=base.path.resolve().as_uri())
        after = inspect(head.data, uri=head.path.resolve().as_uri())
        result = inspection_diff.compare(before, after)
        for source, snapshot in ((base, before), (head, after)):
            _inspection_unchanged(source, cast("dict[str, object]", snapshot.export()["binding"]))
            ensure_unchanged(source)
    except (OSError, ValueError) as error:
        print(f"inspect-diff: {error}", file=sys.stderr)
        return 1
    encoded = json.dumps(result, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
    if len(encoded) > MAX_EXPORT_BYTES:
        print("inspect-diff: inspection comparison exceeds export limit", file=sys.stderr)
        return 1
    print(encoded)
    return 0


def _preview_unchanged(preview: dict[str, object]) -> None:
    if inspection_producer_identity() != cast("dict[str, object]", preview["binding"])["producer"]:
        raise ValueError("compiler producer changed before lint preview publication")


def _lint_findings(source: CheckedSource) -> tuple[Finding, ...] | HoldFastError:
    try:
        return lint_source(source)
    except HoldFastError as error:
        if error.kind != "inspection-limit":
            raise
        return error


def _report_lints(path: Path, findings: tuple[Finding, ...] | HoldFastError,
                  allowed: set[str], denied: set[str], *, require_complete: bool) -> bool:
    if isinstance(findings, HoldFastError):
        level = "error" if require_complete else "warning"
        print(f"{path}:{findings.line}:{findings.column}: {level} lint-unavailable: {findings.message}",
              file=sys.stderr)
        return not require_complete
    return report_findings(path, findings, allowed, denied)


def _denied_lints(findings: tuple[Finding, ...] | HoldFastError, denied: set[str]) -> bool:
    return bool(denied) and (isinstance(findings, HoldFastError)
                             or any(finding.code in denied for finding in findings))


def _trace(args: argparse.Namespace) -> int:
    source_path = args.source
    try:
        source = read_source(source_path)
        producer = compiler_trace.producer_identity()
        if args.command == "trace-validate":
            with args.trace.open("rb") as stream:
                data = read_bounded(stream, compiler_trace.MAX_TRACE_BYTES)
            compiler_trace.validate(compiler_trace.decode(data), source.data, producer)
            ensure_unchanged(source)
            _producer_unchanged(producer, "during trace validation")
            print("ok holdfast: complete pure compiler recording; no program timing verdict")
            return 0
        check_destination(source_path, args.output)
        recorder = compiler_trace.Recorder(max_events=args.max_events)
        outcome = "success"
        result = 0
        try:
            translate(source.data, trace=recorder)
        except HoldFastError as error:
            outcome, result = "refused", 1
            print(f"{source_path}:{error.line}:{error.column}: {error.kind}: {error.message}", file=sys.stderr)
        except BaseException as error:
            outcome, result = "cancelled" if isinstance(error, KeyboardInterrupt) else "refused", 1
            raise
        finally:
            document = recorder.export(source.data, producer, outcome=outcome)
            manifest = compiler_trace.validate(document, source.data, producer, require_complete=False)
            ensure_unchanged(source)
            _producer_unchanged(producer, "during recording")
            publish_checked(
                args.output,
                lambda pending: write_report(pending, document),
                inputs=(source_path,),
                verify=lambda: (ensure_unchanged(source),
                                _producer_unchanged(producer, "before trace publication")),
            )
    except (OSError, ValueError) as error:
        print(f"{source_path}:1:1: trace: {error}", file=sys.stderr)
        return 1
    else:
        print(f"holdfast: {args.output}: {outcome}; recording complete: {manifest['complete']}")
        return result


def _remarks(args: argparse.Namespace) -> int:
    try:
        source = read_source(args.source)
        producer = compiler_trace.producer_identity()
        report = remarks.compile_remarks(source.data, source.path.name, producer)
        if args.command == "remarks-validate":
            retained = read_source(args.report, max_bytes=remarks.MAX_REMARK_BYTES)
            if report.yaml != retained.data:
                print(f"{args.report}: retained remarks differ from the current compiler decisions", file=sys.stderr)
                return 1
            ensure_unchanged(retained)
            ensure_unchanged(source)
            _producer_unchanged(producer, "during remarks validation")
            print("ok holdfast: current specialization remarks")
            return 0
        publish_checked(
            args.output,
            lambda pending: pending.write_bytes(report.yaml),
            inputs=(source.path,),
            verify=lambda: (ensure_unchanged(source),
                            _producer_unchanged(producer, "during remarks export")),
        )
    except (OSError, ValueError) as error:
        print(f"{args.source}:1:1: remarks: {error}", file=sys.stderr)
        return 1
    if report.error is not None:
        error = report.error
        print(f"{source.path}:{error.line}:{error.column}: {error.kind}: {error.message}", file=sys.stderr)
        return 1
    print(f"holdfast: {args.output}: specialization remarks")
    return 0


def _producer_unchanged(producer: str, when: str) -> None:
    if compiler_trace.producer_identity() != producer:
        raise OSError(f"compiler inputs changed {when}")


def _trace_benchmark(args: argparse.Namespace) -> int:
    source_path = args.source
    try:
        source = read_source(source_path)
        producer = compiler_trace.producer_identity()
        if args.command == "trace-benchmark-validate":
            with args.report.open("rb") as stream:
                data = read_bounded(stream, trace_benchmark.MAX_REPORT_BYTES)
            trace_benchmark.validate(trace_benchmark.decode(data), source.data, producer,
                                     max_overhead_ppm=args.max_overhead_ppm)
            ensure_unchanged(source)
            _producer_unchanged(producer, "during benchmark validation")
            print("ok holdfast: bound tracing comparison" if args.max_overhead_ppm is None
                  else f"ok holdfast: measured recording overhead within {args.max_overhead_ppm} ppm")
            return 0
        check_destination(source_path, args.output)
        report = trace_benchmark.measure(source.data, producer, samples=args.samples,
                                         warmups=args.warmups)
        if args.max_overhead_ppm is not None:
            trace_benchmark.validate(report, source.data, producer, max_overhead_ppm=args.max_overhead_ppm)
        ensure_unchanged(source)
        _producer_unchanged(producer, "during benchmark")
        publish_checked(
            args.output,
            lambda pending: write_report(pending, report),
            inputs=(source_path,),
            verify=lambda: (ensure_unchanged(source),
                            _producer_unchanged(producer, "before benchmark publication")),
        )
    except HoldFastError as error:
        print(f"{source_path}:{error.line}:{error.column}: {error.kind}: {error.message}", file=sys.stderr)
        return 1
    except (OSError, ValueError) as error:
        print(f"{source_path}:1:1: trace-benchmark: {error}", file=sys.stderr)
        return 1
    else:
        print(f"holdfast: {args.output}: {args.samples} tracing comparison pairs")
        return 0


def _trace_viewer(args: argparse.Namespace) -> int:
    service = packet_trace_reader if "packet" in args.command else trace_viewer
    try:
        if args.command.endswith("-validate"):
            with args.report.open("rb") as stream:
                data = read_bounded(stream, trace_viewer.MAX_REPORT_BYTES)
            service.validate(trace_viewer.decode(data), args.trace_processor)
            print(f"holdfast: {args.report}: current pinned Perfetto importer evidence")
            return 0
        check_destination(args.trace_processor, args.output)
        report = service.qualify(args.trace_processor)
        publish_checked(
            args.output,
            lambda pending: write_report(pending, report),
            inputs=(args.trace_processor,),
            verify=lambda: service.check_current(args.trace_processor, report),
        )
    except (OSError, ValueError) as error:
        print(f"{args.command}:1:1: qualification: {error}", file=sys.stderr)
        return 1
    else:
        print(f"holdfast: {args.output}: pinned Perfetto importer qualification passed")
        return 0


def _trace_render(args: argparse.Namespace) -> int:
    try:
        source = read_source(args.source)
        recording = read_source(args.trace, max_bytes=compiler_trace.MAX_TRACE_BYTES)
        producer = compiler_trace.producer_identity()
        check_destination(source.path, args.output)
        check_destination(recording.path, args.output)
        artifact = trace_html.render(compiler_trace.decode(recording.data), source.data, producer)
        ensure_unchanged(source)
        ensure_unchanged(recording)
        _producer_unchanged(producer, "during trace rendering")
        publish_checked(
            args.output,
            lambda pending: pending.write_text(artifact, encoding="utf-8", newline=""),
            inputs=(source.path, recording.path),
            verify=lambda: (ensure_unchanged(source), ensure_unchanged(recording),
                            _producer_unchanged(producer, "before trace HTML publication")),
        )
    except (OSError, ValueError) as error:
        print(f"trace-render:1:1: rendering: {error}", file=sys.stderr)
        return 1
    print(f"holdfast: {args.output}: complete offline compiler timeline")
    return 0


def _trace_browser(args: argparse.Namespace) -> int:
    try:
        check_destination(args.browser, args.output)
        report = trace_browser.qualify(args.browser, args.browser_sha256)
        publish_checked(
            args.output,
            lambda pending: write_report(pending, report),
            inputs=(args.browser,),
            verify=lambda: trace_browser.check_current(args.browser, args.browser_sha256, report),
        )
    except (OSError, ValueError) as error:
        print(f"trace-qualify-browser:1:1: qualification: {error}", file=sys.stderr)
        return 1
    print(f"holdfast: {args.output}: offline trace browser rendering qualification passed")
    return 0


def _sarif_sources(paths: list[Path]) -> tuple[SourceFile, ...]:
    if not 1 <= len(paths) <= sarif.MAX_FILES:
        raise ValueError("SARIF requires 1 to 16 source files")
    return tuple(read_source(path) for path in paths)


def _sarif(args: argparse.Namespace) -> int:
    try:
        sources = _sarif_sources(args.sources)
        inputs = tuple(sarif.Input(source.path.resolve().as_uri(), source.data) for source in sources)
        check_document = sarif.schema_validator(args.schema)
        producer = compiler_trace.producer_identity()
        if args.command == "sarif-validate":
            with args.report.open("rb") as stream:
                document = sarif.decode(stream.read(sarif.MAX_REPORT_BYTES + 1))
        else:
            document = sarif.export(inputs, producer, format_fixes=args.format_fixes)
        check_document(document)
        manifest = sarif.validate(document, inputs, producer)
        for source in sources:
            ensure_unchanged(source)
        _producer_unchanged(producer, "during SARIF analysis")
        sarif.check_schema_current(args.schema)
        if args.command == "sarif":
            def _verify_sarif() -> None:
                for item in sources:
                    ensure_unchanged(item)
                _producer_unchanged(producer, "before SARIF publication")
                sarif.check_schema_current(args.schema)

            publish_checked(
                args.output,
                lambda pending: pending.write_bytes(sarif.encode(document)),
                inputs=(args.schema, *(item.path for item in sources)),
                verify=_verify_sarif,
            )
        print(f"holdfast: SARIF analysis complete: {manifest['complete']}; pure development scope; unqualified")
        bindings = cast("list[sarif.Object]", manifest["inputs"])
        return 0 if manifest["complete"] and all(item["status"] == "checked" for item in bindings) else 1
    except (OSError, ValueError) as error:
        print(f"sarif:1:1: export: {error}", file=sys.stderr)
        return 1


def _sarif_reader(args: argparse.Namespace) -> int:
    try:
        report = sarif_reader.qualify(args.reader_directory, args.schema)

        def _verify_reader() -> None:
            sarif_reader.check_current(args.reader_directory, report)
            sarif.check_schema_current(args.schema)
            _producer_unchanged(cast("str", report["producer_sha256"]), "before SARIF qualification publication")

        publish_checked(
            args.output,
            lambda pending: write_report(pending, report),
            inputs=(args.schema, *(args.reader_directory / name for name in sarif_reader.WHEEL_PINS)),
            verify=_verify_reader,
        )
    except (OSError, ValueError) as error:
        print(f"sarif-qualify-reader:1:1: qualification: {error}", file=sys.stderr)
        return 1
    else:
        print(f"holdfast: {args.output}: pinned SARIF importer qualification passed")
        return 0


def _pure_diagnostic(path: Path, message: str) -> str:
    """Identify mathematical declarations that the pure parser reads as type names."""
    declarations = {f"type '{keyword}' is outside Nat and bool": keyword
                    for keyword in ("lemma", "theorem", "definition")}
    if (keyword := declarations.get(message)) is not None:
        message = f"'{keyword}' introduces a mathematical declaration outside the pure Nat/bool subset"
    elif message not in {
        "'requires' is outside the pure prototype",
        "'ensures' is outside the pure prototype",
        "'proof' is outside the pure prototype",
        "effect bounds are outside the pure prototype",
    }:
        return message
    python = "python" if sys.platform == "win32" else "python3"
    target = path.as_posix()
    if target.startswith("-"):
        target = f"./{target}"
    if sys.platform == "win32":
        target = "'" + target.replace("'", "''") + "'" if shlex.quote(target) != target else target
    else:
        target = shlex.quote(target)
    return f"{message}\nFor contracts and proofs, run {python} tools/run.py holdfast verify {target}"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    holdfast_test.register(commands)
    evaluation = commands.add_parser("eval", help="evaluate one closed Nat or bool expression in a pure module")
    evaluation.add_argument("source", type=Path)
    evaluation.add_argument("expression", help='quote the expression, e.g. "Groups(17, 5)"')
    validate_ir = commands.add_parser("validate-ir", help="check a retained Stage 0 schema 2 module or report offline")
    validate_ir.add_argument("file", type=Path)
    validate_ir.add_argument("--stage", required=True, choices=("pre-erasure", "erased", "optimized"))
    validate_ir.add_argument("--source", type=Path, help="compare the source digest with this file")
    validate_ir.add_argument("--input", type=Path, help="replay optimization from this pre-erasure export")
    audit = commands.add_parser("audit", help="audit mathematical contracts and kernel assumptions without source edits")
    audit.add_argument("source", type=Path)
    audit.add_argument("--show", metavar="NAME", help="show checked statements and their resolved definitions")
    audit.add_argument("--freeze-contracts", type=Path, metavar="BASELINE",
                       help="protect existing public contracts and require prior obligations from a .hf file")
    audit.add_argument("--ratchet", type=Path, metavar="LEDGER",
                       help="require the tiers of a prior successful audit or module obligations JSON")
    audit.add_argument("--no-cache", action="store_true",
                       help="bypass persistent Rocq caches for clean-room kernel replay")
    for name in ("check", "emit", "fmt", "lint"):
        command = commands.add_parser(name, help={
            "check": "check pure Nat/bool source (use verify for proofs)",
            "emit": "translate pure source to Gallina",
            "fmt": "format pure source",
            "lint": "report pure source style findings",
        }[name])
        command.add_argument("source", type=Path)
        if name == "fmt":
            command.add_argument("--check", action="store_true",
                                 help="report formatting differences without writing")
        else:
            command.add_argument("--allow", action="append", choices=sorted(LINT_CODES), default=[],
                                 help="suppress an optional lint (repeatable)")
            command.add_argument("--deny", action="append", choices=sorted(LINT_CODES), default=[],
                                 help="make an optional lint an error (repeatable)")
        if name in {"check", "emit"}:
            command.add_argument("--format", choices=("write", "check", "off"), default="off",
                                 help="source formatting mode (default: off; write requires explicit opt-in)")
            command.add_argument("--no-lint", action="store_true",
                                 help="disable optional lints; language checks remain required")
        if name == "emit":
            command.add_argument("--output", type=Path,
                                 help="atomically replace a file in an existing directory")
    preview = commands.add_parser("lint-preview", help="preview one checked Boolean comparison edit without writes")
    preview.add_argument("source", type=Path)
    preview.add_argument("--line", type=int, required=True, help="one-based compiler equality-operator line")
    preview.add_argument("--column", type=int, required=True, help="one-based compiler equality-operator column")
    report = commands.add_parser("remarks", help="export required-static specialization decisions as LLVM YAML")
    report.add_argument("source", type=Path)
    report.add_argument("--output", type=Path, required=True)
    validation = commands.add_parser("remarks-validate", help="recompile and check retained specialization remarks")
    validation.add_argument("source", type=Path)
    validation.add_argument("report", type=Path)
    trace = commands.add_parser("trace", help="record bounded pure compiler phase timings")
    trace.add_argument("source", type=Path)
    trace.add_argument("--output", type=Path, required=True)
    trace.add_argument("--max-events", type=int, default=compiler_trace.MAX_EVENTS)
    trace_validation = commands.add_parser("trace-validate", help="refuse incomplete or stale compiler traces")
    trace_validation.add_argument("trace", type=Path)
    trace_validation.add_argument("--source", type=Path, required=True)
    trace_render = commands.add_parser("trace-render", help="render a current complete trace as offline HTML")
    trace_render.add_argument("trace", type=Path)
    trace_render.add_argument("--source", type=Path, required=True)
    trace_render.add_argument("--output", type=Path, required=True)
    browser = commands.add_parser("trace-qualify-browser", help="qualify offline trace rendering in a selected Chromium browser")
    browser.add_argument("--browser", type=Path, required=True)
    browser.add_argument("--browser-sha256", required=True, help="explicit SHA-256 pin of the provisioned browser executable")
    browser.add_argument("--output", type=Path, required=True)
    benchmark = commands.add_parser("trace-benchmark", help="compare plain and traced pure compilation")
    benchmark.add_argument("source", type=Path)
    benchmark.add_argument("--output", type=Path, required=True)
    benchmark.add_argument("--samples", type=int, default=trace_benchmark.DEFAULT_SAMPLES)
    benchmark.add_argument("--warmups", type=int, default=trace_benchmark.DEFAULT_WARMUPS)
    benchmark_validation = commands.add_parser(
        "trace-benchmark-validate", help="refuse stale or inconsistent tracing comparisons")
    benchmark_validation.add_argument("report", type=Path)
    benchmark_validation.add_argument("--source", type=Path, required=True)
    for command in (benchmark, benchmark_validation):
        command.add_argument("--max-overhead-ppm", type=int,
                             help="require the measured elapsed overhead to fit this parts-per-million budget")
    for prefix, subject in (("", "pure"), ("packet-", "packet compiler")):
        viewer = commands.add_parser(f"trace-qualify-{prefix}viewer", help=f"import a {subject} trace in pinned Perfetto")
        viewer.add_argument("--trace-processor", type=Path, required=True)
        viewer.add_argument("--output", type=Path, required=True)
        viewer_validation = commands.add_parser(f"trace-{prefix}viewer-validate",
                                               help=f"recheck retained {subject} importer evidence without execution")
        viewer_validation.add_argument("report", type=Path)
        viewer_validation.add_argument("--trace-processor", type=Path, required=True)
    generated = commands.add_parser(
        "generated-tests",
        argument_default=argparse.SUPPRESS,
        help="run the generated development tests in an isolated Hypothesis environment",
    )
    generated.add_argument("--seed", type=int)
    generated.add_argument("--max-examples", type=int)
    generated.add_argument("--step-count", type=int)
    generated.add_argument("--timeout", type=int, dest="timeout_seconds", metavar="TIMEOUT")
    inspection = commands.add_parser("inspect", help="export versioned pure compiler facts")
    inspection.add_argument("source", type=Path)
    inspection.add_argument("--query", type=Path,
                            help="read a bounded inspection query from JSON")
    inspection.add_argument("--snapshot", type=Path,
                            help="read and independently verify an existing export without recompiling")
    diff = commands.add_parser("inspect-diff", help="compare checked pure signatures and resolved dependencies")
    diff.add_argument("base", type=Path)
    diff.add_argument("head", type=Path)
    batch = commands.add_parser("sarif", help="export bounded pure batch diagnostics as SARIF 2.1.0")
    batch.add_argument("sources", nargs="+", type=Path)
    batch.add_argument("--schema", type=Path, required=True, help="exact external OASIS 2.1.0 schema")
    batch.add_argument("--output", type=Path, required=True)
    batch.add_argument("--format-fixes", action="store_true", help="include explicit canonical-format previews")
    batch_validation = commands.add_parser("sarif-validate", help="refuse stale or corrupt SARIF handoffs")
    batch_validation.add_argument("report", type=Path)
    batch_validation.add_argument("--sources", nargs="+", type=Path, required=True)
    batch_validation.add_argument("--schema", type=Path, required=True)
    batch_reader = commands.add_parser("sarif-qualify-reader", help="qualify a pinned offline SARIF importer")
    batch_reader.add_argument("--reader-directory", type=Path, required=True)
    batch_reader.add_argument("--schema", type=Path, required=True)
    batch_reader.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.command == "validate-ir":
        verdict = native_stage0_reader.validate(args.file, args.stage, source=args.source, optimizer_input=args.input)
        print(json.dumps(verdict, sort_keys=True))
        return 0 if verdict["valid"] else 1
    if args.command in {"test", "verify"}:
        return holdfast_test.run(Path(__file__).resolve().parents[3], args)
    if args.command == "audit":
        from toolchain import contract_audit, rocq_cache

        if args.no_cache:
            with rocq_cache.bypass_cache():
                return contract_audit.run(Path(__file__).resolve().parents[3], args.source,
                                          frozen=args.freeze_contracts, ratchet=args.ratchet, show=args.show)
        return contract_audit.run(Path(__file__).resolve().parents[3], args.source,
                                  frozen=args.freeze_contracts, ratchet=args.ratchet, show=args.show)
    if args.command in {"sarif", "sarif-validate"}:
        return _sarif(args)
    if args.command == "sarif-qualify-reader":
        return _sarif_reader(args)
    if args.command in {"trace", "trace-validate"}:
        return _trace(args)
    if args.command in {"remarks", "remarks-validate"}:
        return _remarks(args)
    if args.command == "trace-render":
        return _trace_render(args)
    if args.command == "trace-qualify-browser":
        return _trace_browser(args)
    if args.command in {"trace-benchmark", "trace-benchmark-validate"}:
        return _trace_benchmark(args)
    if args.command in {"trace-qualify-viewer", "trace-viewer-validate",
                        "trace-qualify-packet-viewer", "trace-packet-viewer-validate"}:
        return _trace_viewer(args)
    if args.command == "generated-tests":
        root = Path(__file__).resolve().parents[3]
        options = {name: value for name, value in vars(args).items() if name != "command"}
        try:
            report = generated_tests.qualify_isolated_campaign(root, **options)
        except Exception as error:
            print(f"generated-tests:1:1: campaign: {error}", file=sys.stderr)
            return 1
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0
    if args.command == "inspect-diff":
        return _inspect_diff(args.base, args.head)
    allowed = set(getattr(args, "allow", []))
    denied = set(getattr(args, "deny", []))
    if allowed & denied:
        parser.error("a lint cannot be both allowed and denied")
    if getattr(args, "no_lint", False) and (allowed or denied):
        parser.error("--no-lint cannot be combined with --allow or --deny")
    path = Path(args.source)
    try:
        source = read_source(path)
        if args.command == "eval":
            result = evaluate(source.data, args.expression)
            ensure_unchanged(source)
            print(str(result.value).lower())
            return 0
        if args.command == "lint-preview":
            result = authoring_preview.preview(source.data, args.line, args.column)
            ensure_unchanged(source)
            _preview_unchanged(result)
            print(json.dumps(result, ensure_ascii=True, sort_keys=True))
            return 0
        if args.command == "inspect":
            binding = current_binding(source.data, uri=path.resolve().as_uri())
            retained = None
            snapshot = None
            if args.snapshot is None:
                snapshot = inspect(source.data, uri=path.resolve().as_uri())
                result = snapshot.export()
            else:
                with args.snapshot.open("rb") as stream:
                    publication = read_bounded(stream, MAX_EXPORT_BYTES)
                retained = inspection_reader.read(publication, source.data, binding=binding)
                result = retained.export()
            if args.query is not None:
                with args.query.open("rb") as stream:
                    request = read_bounded(stream, MAX_EXPORT_BYTES)
                if retained is not None:
                    result = retained.query(source.data, decode_message(request), binding=binding)
                elif snapshot is not None:
                    result = snapshot.query(source.data, decode_message(request))
            _inspection_unchanged(source, binding)
            ensure_unchanged(source)
            encoded = json.dumps(result, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
            print(encoded)
            return 0 if result["status"] == "checked" else 1
        # A failed complete check never rewrites even syntactically valid input.
        lint = args.command != "fmt" and not getattr(args, "no_lint", False)
        original = check_source(source.data, lint=lint)
        if args.command == "lint":
            return 0 if _report_lints(path, _lint_findings(original), allowed, denied, require_complete=True) else 1
        formatting = "check" if args.command == "fmt" and args.check else (
            "write" if args.command == "fmt" else args.format)
        candidate = original if formatting == "off" else format_checked(original)
        if formatting == "check" and candidate is not original:
            print(f"{path}:1:1: format: source differs from HoldFast style; run holdfast fmt", file=sys.stderr)
            return 1
        translation = candidate.translation
        findings = None
        if lint:
            original_findings = _lint_findings(original) if denied else None
            if original_findings is not None and _denied_lints(original_findings, denied):
                _report_lints(path, original_findings, allowed, denied, require_complete=True)
                return 1
            findings = (original_findings if candidate is original and original_findings is not None
                        else _lint_findings(candidate))
            if _denied_lints(findings, denied):
                _report_lints(path, findings, allowed, denied, require_complete=True)
                return 1
        destination = args.output if args.command == "emit" else None
        publish_compilation(source, candidate.source, translation.gallina, destination)
        if findings is not None:
            _report_lints(path, findings, allowed, denied, require_complete=bool(denied))
        if args.command == "check":
            print(f"ok holdfast: {translation.module}: pure prototype checked; unqualified")
        elif args.command == "emit" and destination is None:
            print(translation.gallina, end="")
        elif args.command == "fmt":
            print(f"ok holdfast: {translation.module}: style checked" if args.check else
                  f"ok holdfast: {translation.module}: source formatted")
    except HoldFastError as error:
        location = "<expression>" if args.command == "eval" and error.message.startswith("expression:") else path
        message = _pure_diagnostic(path, error.message) if args.command in {"check", "eval", "emit"} else error.message
        print(f"{location}:{error.line}:{error.column}: {error.kind}: {message}", file=sys.stderr)
        return 1
    except OSError as error:
        print(f"{path}:1:1: io: {error}", file=sys.stderr)
        return 1
    except ValueError as error:
        print(f"{path}:1:1: inspection: {error}", file=sys.stderr)
        return 1
    return 0
