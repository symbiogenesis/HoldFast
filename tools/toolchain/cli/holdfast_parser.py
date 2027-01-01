# SPDX-License-Identifier: Apache-2.0
"""Parse HoldFast, elaborate mathematical terms, or qualify development tooling."""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import importlib
import json
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from collections.abc import Callable, Generator, Sequence
from functools import cache
from itertools import pairwise
from pathlib import Path
from typing import TYPE_CHECKING, cast

from filelock import Timeout

from toolchain import HoldFastError
from toolchain import parser as holdfast_parser
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.atomic import atomic_path, publish_report
from toolchain.authoring import MATHEMATICAL_LINT_CODES, OPT_IN_MATHEMATICAL_LINTS, Finding
from toolchain.cli import report_findings
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import unique_object
from toolchain.source_file import (
    check_destination,
    ensure_unchanged,
    publish_compilation,
    read_source,
    rewrite_source,
)

if TYPE_CHECKING:
    from types import ModuleType

    from toolchain import elaboration_check as holdfast_elaboration_check  # noqa: F401
    from toolchain import first_slice as holdfast_first_slice  # noqa: F401
    from toolchain import (
        graded_combinators,
        graded_inference,
        meta_descriptors,
    )
    from toolchain import mathematical as holdfast_mathematical  # noqa: F401
    from toolchain import migration as holdfast_migration  # noqa: F401
    from toolchain import syntax_campaigns as holdfast_syntax_campaigns  # noqa: F401
    from toolchain.elaborate_holes import FailedClause

_LAZY_MODULES: dict[str, str] = {
    "holdfast_elaboration_check": "toolchain.elaboration_check",
    "holdfast_first_slice": "toolchain.first_slice",
    "holdfast_mathematical": "toolchain.mathematical",
    "holdfast_migration": "toolchain.migration",
    "holdfast_syntax_campaigns": "toolchain.syntax_campaigns",
}


def __getattr__(name: str) -> ModuleType:
    target = _LAZY_MODULES.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = importlib.import_module(target)
    globals()[name] = module
    return module

_FIRST_SLICE_EXAMPLE = "examples/first_slice.hf"
_SIMULATOR_CONTROLS = ("pass", "bounds-trap", "tag-trap", "perm-trap")
_GRADE_DOMAINS = ("NatExact", "NatBound", "Presence", "Linear", "Affine", "SecurityLoHi")
_INFERENCE_DOMAINS = ("NatExact", "NatBound", "Presence", "Linear", "Affine")
_DEFAULT_DIAGNOSTIC_MAX_WORK = 200_000
_DEFAULT_SYNTAX_SEED_START = 20261108
_DEFAULT_SYNTAX_CAMPAIGN_COUNT = 64
_DEFAULT_SYNTAX_GOAL_LENGTH = 36


def _packet_bytes(argument: str) -> bytes:
    try:
        packet = bytes.fromhex(argument)
    except ValueError as error:
        raise argparse.ArgumentTypeError("supply complete hexadecimal bytes, for example '56 02 6b 01 11 22'") from error
    if len(packet) > 8:
        raise argparse.ArgumentTypeError("the packet example accepts at most eight bytes")
    return packet


def _compile_bridge(directory: Path, compiler: str, options: list[str],
                    source: Path, executable: Path, *, export: bool) -> None:
    arguments = [compiler, *options, str(source), "-o", str(executable)]
    build = subprocess.run(arguments, cwd=directory, capture_output=True, text=True, check=False, timeout=30)
    if build.returncode:
        raise RuntimeError(f"packet example C build failed: {build.stderr.strip()}")
    if export:
        row = {"directory": str(directory), "arguments": arguments, "file": str(source), "output": str(executable)}
        with atomic_path(directory / "compile_commands.json") as pending:
            pending.write_text(json.dumps([row], indent=2) + "\n", encoding="utf-8")


@contextlib.contextmanager
def _packet_directory(destination: Path | None) -> Generator[Path]:
    if destination is None:
        with tempfile.TemporaryDirectory() as tmp:
            yield Path(tmp).resolve()
        return
    destination.mkdir(mode=0o700)
    directory = destination.resolve()
    try:
        yield directory
    except BaseException:
        for name in ("compile_commands.json", "packet-example", "packet.c"):
            with contextlib.suppress(OSError):
                (directory / name).unlink(missing_ok=True)
        with contextlib.suppress(OSError):
            directory.rmdir()
        raise


def _packet_example(
    root: Path, source_path: Path, packet: bytes, *,
    bridge_dir: Path | None = None, driver_source: bytes | None = None,
) -> str:
    from toolchain import first_slice as holdfast_first_slice
    from toolchain import solver_ledger
    from toolchain.elaborate import elaborate as elaborate_source

    source = holdfast_parser.read_source(source_path)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
    checked = elaborate_source(source, parsed)
    obligations = solver_ledger.ledger(checked.gallina)
    if obligations:
        first = obligations[0]
        raise HoldFastError("proof", first.line, first.column, f"unproved packet contract: {first.export}")
    generated, _ = holdfast_first_slice.lower_to_c(source, parsed, checked=checked)
    compiler = shutil.which("cc")
    if compiler is None:
        raise RuntimeError("packet example requires the C11 compiler cc")
    with _packet_directory(bridge_dir) as directory:
        (directory / "packet.c").write_text(generated, encoding="utf-8")
        driver = root / "tools/toolchain/packet_example.c"
        if driver_source is not None:
            driver = directory / driver.name
            driver.write_bytes(driver_source)
        executable = directory / "packet-example"
        _compile_bridge(directory, compiler, ["-std=c11", "-I", str(directory)], driver, executable,
                        export=bridge_dir is not None)
        execution = subprocess.run([str(executable)], input=packet, capture_output=True, check=False, timeout=5)
        if execution.returncode:
            raise RuntimeError(f"packet example exited {execution.returncode}: {execution.stderr.decode(errors='replace').strip()}")
        return execution.stdout.decode("ascii")


def _qualify_compilation_database(root: Path, scanner: Path) -> dict[str, object]:
    scanner = scanner.resolve(strict=True)
    reader_hash = file_sha256(scanner)
    if reader_hash != "268678d396d51830acbe20f958005cecc9ac155de5822807e3390c0ed3cde995":
        raise ValueError("expected the qualified Ubuntu ARM64 clang-scan-deps 21.1.8 reader")

    def inspect(directory: Path, source: Path, expected_output: Path,
                dependency: Path, flags: list[tuple[str, str]]) -> None:
        argv = [str(scanner), "-compilation-database", str(directory / "compile_commands.json"),
                "-format", "experimental-full", "-j", "1"]
        result = subprocess.run(argv, capture_output=True, check=True, timeout=30)
        if len(result.stdout) > 1024 * 1024:
            raise ValueError("compilation database reader exceeded its output budget")
        [unit] = json.loads(result.stdout)["translation-units"]
        commands = unit["commands"]
        frontend = commands[0]
        if frontend["input-file"] != str(source) or str(dependency) not in frontend["file-deps"]:
            raise ValueError("reader lost the translation unit or its included source")
        arguments = frontend["command-line"]
        pairs = set(pairwise(arguments))
        if ("-I", str(directory)) not in pairs or any(flag not in pairs for flag in flags):
            raise ValueError("reader lost the include, definition or target flags")
        if f"-fdebug-compilation-dir={directory}" not in arguments or not any(
            ("-o", str(expected_output)) in pairwise(command["command-line"]) for command in commands
        ):
            raise ValueError("reader lost the working directory or output association")

    with tempfile.TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        packet = workspace / "packet build with spaces"
        output = _packet_example(root, root / _FIRST_SLICE_EXAMPLE, bytes.fromhex("56026b011122"), bridge_dir=packet)
        if "payload 11 22" not in output:
            raise ValueError("compiled packet bridge returned unexpected bytes")
        inspect(packet, root / "tools/toolchain/packet_example.c", packet / "packet-example", packet / "packet.c", [])
        control = workspace / "target and define"
        control.mkdir()
        header = control / "measured.h"
        header.write_text("#if WIDTH != 42 || !defined(__riscv)\n#error wrong configuration\n#endif\n")
        source = workspace / "target control.c"
        source.write_text("#include <measured.h>\nint width(void) { return WIDTH; }\n")
        target = "riscv64-unknown-unknown-elf"
        obj = control / "target.o"
        _compile_bridge(control, "clang", ["--target=" + target, "-DWIDTH=42", "-I", str(control), "-c"],
                        source, obj, export=True)
        inspect(control, source, obj, header, [("-triple", target), ("-D", "WIDTH=42")])
    return {"status": "qualified", "reader_sha256": reader_hash, "packet_payload": [17, 34],
            "control_target": target, "control_define": "WIDTH=42"}


def _lint_preview(root: Path, path: Path, line: int, column: int) -> dict[str, object]:
    from toolchain import mathematical_preview

    source = holdfast_parser.read_source(path)
    with holdfast_parser.cached_build(root) as compiled:
        edit = mathematical_preview.preview(compiled, source, line, column)
    if holdfast_parser.read_source(path) != source:
        raise ValueError("source changed before mathematical preview publication")
    return edit


def _authoring(root: Path, args: argparse.Namespace, allowed: set[str], denied: set[str], annotations: bool) -> int:
    from toolchain import mathematical_authoring

    if args.command == "fmt" and args.source == Path("-"):
        if not args.syntax_only:
            raise ValueError("fmt - requires --syntax-only for an editor buffer")
        source = sys.stdin.buffer.read(MAX_SOURCE_BYTES + 1)
        with holdfast_parser.cached_build(root) as compiled:
            formatted = mathematical_authoring.format_syntax(compiled, source)
        if not args.check:
            sys.stdout.buffer.write(formatted)
        elif formatted != source:
            raise HoldFastError("format", 1, 1, "source differs from canonical mathematical layout")
        return 0
    snapshot = read_source(args.source)
    with holdfast_parser.cached_build(root) as compiled:
        if args.command == "lint":
            findings = mathematical_authoring.lint_source(compiled, snapshot.data, annotations=annotations)
            ensure_unchanged(snapshot)
            return 0 if report_findings(args.source, findings, allowed, denied) else 1
        if args.command == "fmt" and args.syntax_only:
            candidate = mathematical_authoring.format_syntax(compiled, snapshot.data)
            original = checked = None
        else:
            candidate, original, checked = mathematical_authoring.format_checked(
                compiled, snapshot.data, canonical=args.command == "fmt" or args.format != "off",
                infer_grades=getattr(args, "infer_grades", False), annotations=annotations,
            )
    check_only = args.check if args.command == "fmt" else args.format == "check"
    if check_only and candidate != snapshot.data:
        ensure_unchanged(snapshot)
        raise HoldFastError("format", 1, 1, "source differs from mathematical style; run holdfast-parser fmt")
    if args.command == "fmt":
        rewrite_source(snapshot, candidate)
        return 0
    if original is None or checked is None:
        raise RuntimeError("elaboration requires checked mathematical source")
    if original.findings or checked.findings:
        ensure_unchanged(snapshot)
        findings = checked.findings
        if original is not checked and any(finding.code in denied for finding in original.findings):
            findings = original.findings
        if not report_findings(args.source, findings, allowed, denied):
            return 1
    publish_compilation(snapshot, candidate, checked.gallina, args.output)
    if args.output is None:
        print(checked.gallina, end="")
    return 0


def _parse_cli_grade(raw: str) -> graded_inference.GradeExpr:
    from toolchain import graded_inference

    text = raw.strip()
    if text.isdigit():
        return graded_inference.GradeLit(int(text))
    return graded_inference.GradeVar(text)


def _parse_cli_type(raw: str) -> graded_combinators.CombinatorType:
    from toolchain import graded_combinators

    def parse(item: str) -> graded_combinators.CombinatorType:
        text = item.strip()
        if text == "Nat":
            return graded_combinators.NAT_TYPE
        if text == "bool":
            return graded_combinators.BOOL_TYPE
        if text in {"()", "Unit"}:
            return graded_combinators.UNIT_TYPE
        if text.startswith("Box<") and text.endswith(">"):
            inner, grade_str = [part.strip() for part in text[4:-1].split(",", 1)]
            return graded_combinators.BoxType(parse(inner), _parse_cli_grade(grade_str))
        if text.startswith("Pair<") and text.endswith(">"):
            left, right = [part.strip() for part in text[5:-1].split(",", 1)]
            return graded_combinators.PairType(parse(left), parse(right))
        if text.startswith("Either<") and text.endswith(">"):
            left, right = [part.strip() for part in text[7:-1].split(",", 1)]
            return graded_combinators.SumType(parse(left), parse(right))
        return graded_combinators.BaseType(text)

    return parse(raw)


def _run_derive_combinator(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import graded_combinators

    payload_type = _parse_cli_type(args.payload_type)
    left_type = _parse_cli_type(args.left_type)
    right_type = _parse_cli_type(args.right_type)
    derivation = graded_combinators.derive_combinator(
        args.combinator,
        domain=args.domain,
        payload_type=payload_type,
        pair_type=graded_combinators.PairType(left_type, right_type),
        sum_type=graded_combinators.SumType(left_type, right_type),
        grade=_parse_cli_grade(args.grade),
        inner_grade=_parse_cli_grade(args.inner_grade),
        target_grade=_parse_cli_grade(args.target_grade),
        verify_rocq=args.replay_rocq,
    )
    return {
        "status": "derived",
        "combinator": derivation.combinator,
        "domain": derivation.domain.value,
        "type_signature": graded_combinators._format_type_hf(derivation.signature),
        "theorem_name": derivation.theorem_name,
        "holdfast_source": derivation.holdfast_source,
        "gallina": derivation.gallina,
        "source_sha256": derivation.source_sha256,
    }


def _parse_cli_atom(raw: str) -> object:
    text = raw.strip()
    if text == "true":
        return True
    if text == "false":
        return False
    if text.lstrip("-").isdigit():
        return int(text)
    return text


def _run_synthesize_graded(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import graded_combinators, graded_inference, graded_synthesis

    goal = _parse_cli_type(args.goal)
    context: list[graded_synthesis.ContextVar] = []
    for item in args.var:
        name_part, rest = item.split(":", 1)
        type_part, grade_part = rest.rsplit("@", 1)
        allowance = int(grade_part.strip()) if grade_part.strip().isdigit() else 1
        context.append(graded_synthesis.ContextVar(name_part.strip(), _parse_cli_type(type_part), allowance=allowance))

    examples: list[tuple[tuple[object, ...], object]] = []
    for example in args.example:
        input_text, expected_output = example.split("->", 1)
        inputs = tuple(_parse_cli_atom(part) for part in input_text.split(",") if part.strip())
        examples.append((inputs, _parse_cli_atom(expected_output)))

    nat_type = graded_combinators.NAT_TYPE
    components = (
        graded_synthesis.Component("zero", nat_type, semantics=0),
        graded_synthesis.Component("inc", graded_combinators.ArrowType(graded_inference.GradeLit(1), nat_type, nat_type),
                                   semantics=lambda x: int(x) + 1),  # type: ignore[arg-type]
        graded_synthesis.Component(
            "add",
            graded_combinators.ArrowType(
                graded_inference.GradeLit(1),
                nat_type,
                graded_combinators.ArrowType(graded_inference.GradeLit(1), nat_type, nat_type),
            ),
            semantics=lambda x: (lambda y: int(x) + int(y)),  # type: ignore[arg-type]
        ),
    )
    budget = graded_synthesis.SynthesisBudget(max_nodes=args.max_nodes, max_depth=args.max_depth)
    outcome = graded_synthesis.synthesize(
        goal,
        domain=args.domain,
        context=tuple(context),
        components=components,
        budget=budget,
        examples=tuple(examples),
        verify_rocq=args.replay_rocq,
    )
    if isinstance(outcome, graded_synthesis.SynthesisSuccess):
        return {
            "status": "synthesized",
            "domain": outcome.domain.value,
            "holdfast_source": outcome.holdfast_source,
            "used_grades": outcome.used_grades,
            "pruned_branches": outcome.pruned_branches,
            "behavioral_rejections": outcome.behavioral_rejections,
            "gallina": outcome.gallina,
            "source_sha256": outcome.source_sha256,
        }
    return {
        "status": "residual",
        "domain": outcome.domain.value,
        "reason": outcome.reason,
        "pruned_branches": outcome.pruned_branches,
        "behavioral_rejections": outcome.behavioral_rejections,
    }


def _debug_simulator(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import env, simulator_debug, simulator_debug_check

    loaded = env.load()
    simulator = args.simulator or loaded.simulator
    profile = args.profile or loaded.profile
    with tempfile.TemporaryDirectory(prefix="holdfast-sail-debug-") as temporary:
        directory = Path(temporary)
        if args.qualify:
            if args.operations or args.control != "pass":
                raise ValueError("qualification runs its own controls and operations")
            return simulator_debug_check.qualify_controls(simulator, profile, directory)
        operations = args.operations or ["where"]
        if len(operations) > 64:
            raise ValueError("a batch permits up to 64 inspection commands")
        session = simulator_debug.Session(args.control, simulator, profile, directory)
        return {"control": args.control, "sha256": session.identities,
                "results": [simulator_debug.command(session, operation) for operation in operations]}


def _load_structured_file(path: Path) -> dict[str, object]:
    raw_bytes = path.read_bytes()
    if path.suffix.lower() == ".toml":
        parsed = tomllib.loads(raw_bytes.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise TypeError(f"expected TOML table in {path}")
        return cast("dict[str, object]", parsed)
    parsed_json = json.loads(raw_bytes.decode("utf-8"), object_pairs_hook=unique_object)
    if not isinstance(parsed_json, dict):
        raise TypeError(f"expected JSON object in {path}")
    return cast("dict[str, object]", parsed_json)


def _run_check_assurance(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import assurance_presets

    raw_policy = _load_structured_file(args.policy) if args.policy is not None else {"preset": args.preset}
    policy = assurance_presets.parse_policy(raw_policy)
    if args.verify_report is not None:
        retained = assurance_presets.read_assurance_report(args.verify_report)
        report = assurance_presets.verify_package_assurance(root, args.workspace, args.lock, policy, retained)
        return report.to_dict()
    previous = _load_structured_file(args.previous_report) if args.previous_report is not None else None
    report = assurance_presets.evaluate_package_assurance(
        root, args.workspace, args.lock, policy, replay=args.replay_rocq, previous_report=previous, show=args.show,
    )
    return report.to_dict()


def _run_compare_package_evidence(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import package_evidence

    directory = args.publish_upgrade or args.verify_upgrade
    if directory and (not args.replay_rocq or not (args.client_module or args.client_source)):
        raise ValueError("upgrade publication and verification require kernel replay and a frozen caller")
    client_source = holdfast_parser.read_source(args.client_source) if args.client_source is not None else None
    client_rocq = args.client_rocq_check.read_text(encoding="utf-8") if args.client_rocq_check is not None else None
    report = package_evidence.compare_locked_packages(
        root,
        args.baseline_workspace,
        args.baseline_lock,
        args.candidate_workspace,
        args.candidate_lock,
        client_source=client_source,
        client_module=args.client_module,
        client_rocq_check=client_rocq,
        replay_rocq=args.replay_rocq,
        match_theorems=args.match_theorems,
        review_api=directory is not None,
    )
    if directory is not None:
        from toolchain import release_upgrade

        if ((args.client_source and holdfast_parser.read_source(args.client_source) != client_source)
                or (args.client_rocq_check and args.client_rocq_check.read_text(encoding="utf-8") != client_rocq)):
            raise ValueError("frozen caller inputs changed during replay")
        release_upgrade.publish_or_verify(report, directory, verify=args.verify_upgrade is not None)
        del report["api_signatures"]
        report["accepted"] = report["verdict"] == "compatible-source-verified"
    return report


def _run_qualify_retained_caller(root: Path, _args: argparse.Namespace) -> dict[str, object]:
    from toolchain import package_evidence

    return package_evidence.qualify_retained_caller(root)


def _run_qualify_retained_native_caller(root: Path, _args: argparse.Namespace) -> dict[str, object]:
    from toolchain import retained_native_caller

    return retained_native_caller.qualify(root)


def _qualify_stable_lookup(root: Path, _args: argparse.Namespace) -> dict[str, object]:
    from toolchain import stable_lookup

    return stable_lookup.qualify(root)


def _measure_lookup_feedback(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import lookup_feedback

    return lookup_feedback.run(root, smoke=args.smoke)


def _run_test_package(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import package_cases

    if args.affected is not None or args.save_baseline is not None:
        from toolchain import package_selection

        return package_selection.run(root, args.manifest, affected=args.affected,
                                     save_baseline=args.save_baseline, list_only=args.list)
    return package_cases.run_manifest(root, args.manifest, names=args.case, list_only=args.list)


def _run_inspect_fields(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import meta_descriptors

    source = read_source(args.source)
    descriptors = meta_descriptors.reify_module_descriptors(
        root, source.data, requester_module=args.requester_module,
    )
    frozen = meta_descriptors.freeze_description_protocol(descriptors, requester_module=args.requester_module)
    fields = frozen.fields_for(args.type_id, variant=args.variant)
    target = frozen.descriptors[args.type_id]
    ensure_unchanged(source)
    return {
        "schema": frozen.schema_version, "type_id": target.type_id, "variant": args.variant,
        "requester_module": args.requester_module, "source_sha256": target.source_sha256,
        "descriptor_sha256": target.descriptor_sha256, "protocol_sha256": frozen.protocol_sha256,
        "fields": [field.to_dict() for field in fields],
    }


def _run_derive_codec(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import meta_construction, meta_descriptors

    if args.qualify:
        return meta_construction.qualify_codec_derivation(
            root,
            ccomp_path=args.ccomp,
            replay_rocq=args.replay_rocq,
        )
    if args.source is None or args.type_name is None or args.wire_format is None:
        raise ValueError("derive-codec requires source, type_name, and --wire-format unless --qualify is supplied")

    source = holdfast_parser.read_source(args.source)
    raw_wire = _load_structured_file(args.wire_format)
    variants: list[meta_descriptors.WireVariant] = []
    raw_variants = raw_wire.get("variants", [])
    if not isinstance(raw_variants, list):
        raise TypeError("wire format 'variants' must be a list")
    for raw_variant in raw_variants:
        if not isinstance(raw_variant, dict):
            raise TypeError("wire variant must be an object")
        fields: list[meta_descriptors.WireField] = []
        raw_fields = raw_variant.get("fields", [])
        if not isinstance(raw_fields, list):
            raise TypeError("wire variant 'fields' must be a list")
        for raw_field in raw_fields:
            if not isinstance(raw_field, dict):
                raise TypeError("wire field must be an object")
            raw_len = raw_field.get("length_field")
            raw_max = raw_field.get("max_length")
            fields.append(
                meta_descriptors.WireField(
                    name=str(raw_field["name"]),
                    wire_type=str(raw_field["wire_type"]),
                    length_field=str(raw_len) if raw_len is not None else None,
                    max_length=int(raw_max) if isinstance(raw_max, int) else None,
                )
            )
        raw_tag = raw_variant["tag_byte"]
        if not isinstance(raw_tag, int):
            raise TypeError("wire variant 'tag_byte' must be an int")
        variants.append(
            meta_descriptors.WireVariant(
                variant_name=str(raw_variant["variant_name"]),
                tag_byte=raw_tag,
                fields=tuple(fields),
            )
        )
    raw_endian = raw_wire.get("endianness", "big")
    if raw_endian == "big":
        endianness: meta_descriptors.Endianness = "big"
    elif raw_endian == "little":
        endianness = "little"
    else:
        raise ValueError(f"unsupported wire endianness {raw_endian!r}")
    raw_prefix_len = raw_wire.get("length_prefix_bytes", 1)
    if not isinstance(raw_prefix_len, int):
        raise TypeError("wire format 'length_prefix_bytes' must be an int")
    wire_format = meta_descriptors.WireFormat(
        name=str(raw_wire.get("name", "WireCodec")),
        variants=tuple(variants),
        endianness=endianness,
        length_prefix_bytes=raw_prefix_len,
    )
    derivation = meta_construction.derive_indexed_codec(
        root,
        source,
        args.type_name,
        wire_format,
        capacity=args.capacity,
        requester_module=args.requester_module,
    )
    result: dict[str, object] = {
        "module_name": derivation.module_name,
        "type_id": derivation.type_id,
        "capacity": derivation.capacity,
        "receipt": derivation.receipt.to_dict(),
    }
    if args.emit_source:
        result["generated_source"] = derivation.generated_source.decode("utf-8")
    return result


def _run_inspect_math(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import math_inspection
    from toolchain.elaborate_types import MAX_OUTPUT_BYTES

    if (args.workspace is None) != (args.lock is None):
        raise ValueError("--workspace and --lock must be supplied together")
    if args.module is not None and args.lock is None:
        raise ValueError("--module requires --workspace and --lock")
    if args.snapshot is not None and args.output is not None:
        raise ValueError("--output requires live inspection without --snapshot")

    source = holdfast_parser.read_source(args.source)
    query_req = _load_structured_file(args.query) if args.query is not None else None
    gallina = None
    if args.gallina is not None:
        with args.gallina.open("rb") as stream:
            gallina = stream.read(MAX_OUTPUT_BYTES + 1)
    if args.snapshot is not None:
        with args.snapshot.open("rb") as stream:
            publication = stream.read(math_inspection.MAX_EXPORT_BYTES + 1)
        uri = None
        locked_inputs = None
        if args.workspace is not None:
            uri = args.source.resolve().as_uri()
            locked_inputs = math_inspection.locked_snapshot_inputs(
                args.workspace, args.lock, uri, module=args.module,
            )
        return math_inspection.verify_and_query_snapshot(
            publication, source, expected_uri=uri, locked_inputs=locked_inputs,
            request=query_req, gallina=gallina,
        )
    if args.workspace is not None and args.lock is not None:
        snapshot = math_inspection.inspect_locked_package(
            root, args.workspace, args.lock, module=args.module,
        )
    else:
        snapshot = math_inspection.inspect_math_source(root, source, uri=args.source.resolve().as_uri())
    if args.output is not None:
        with atomic_path(args.output) as pending:
            pending.write_bytes(snapshot.publication)
    if query_req is not None or gallina is not None:
        return snapshot.query(source, query_req, gallina=gallina)
    return snapshot.export()


def _run_analyze_package_facts(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import package_fact_analysis

    against = None if args.against is None else (args.against[0], args.against[1])
    return package_fact_analysis.analyze(
        root, args.workspace, args.lock, args.module, args.entry,
        against=against, rule=args.rule, max_work=args.max_work,
    )


def _run_diagnose_clauses(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import clause_diagnostics, math_inspection, sarif
    from toolchain.source import SourceSnapshot

    source = read_source(args.source)
    snapshot = SourceSnapshot(args.source.resolve().as_uri(), 1, source.data.decode("utf-8"), 1)
    with holdfast_parser.cached_build(root) as compiled:
        producer = str(math_inspection.producer_identity(root, compiled)["version"])
        report = clause_diagnostics.report(compiled, snapshot, producer=producer, max_models=args.max_models,
                                           smt=args.smt, as_sarif=args.format == "sarif")
    if args.schema is not None:
        if args.format != "sarif":
            raise ValueError("--schema requires --format sarif")
        sarif.validate_schema(report, args.schema)
    if args.reader is not None:
        if args.schema is None:
            raise ValueError("--reader requires --schema")
        clause_diagnostics.verify_reader(args.reader, report)
        sarif.check_schema_current(args.schema)
    ensure_unchanged(source)
    return report


def _run_diagnose_session(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import diagnostic_session

    if args.qualify_extensions:
        return diagnostic_session.qualify_extension_diagnostics(root, replay_rocq=args.replay_rocq)
    if args.qualify:
        return diagnostic_session.qualify_diagnostic_session(
            root,
            replay_rocq=args.replay_rocq,
        )
    if args.source is None:
        raise ValueError("diagnose-session requires a source path unless --qualify is supplied")

    source = holdfast_parser.read_source(args.source)
    deps: dict[str, bytes] = {}
    for dep_path in args.dependency:
        deps[dep_path.name] = holdfast_parser.read_source(dep_path)
    budget = diagnostic_session.SearchBudget(max_work=args.max_work)
    session = diagnostic_session.DiagnosticSession(budget=budget, synchronous_controls=args.synchronous_controls)
    session.update_document(source, dependencies=deps or None)
    result = session.check_current(root, replay_rocq=args.replay_rocq)
    return {
        "generation": result.generation,
        "status": result.status,
        "closure_sha256": result.closure_sha256,
        "kernel_replayed": args.replay_rocq and result.status == "discharged" and bool(result.certificates),
        "goals": [
            {
                "goal_id": goal.goal_id,
                "kind": goal.kind,
                "line": goal.line,
                "column": goal.column,
                "span": list(goal.span),
                "proposition": goal.proposition,
                "local_facts": list(goal.local_facts),
                "status": goal.status,
                "conflict_spans": [list(span) for span in goal.conflict_spans],
                "hit_limit": goal.hit_limit,
                "reason": goal.reason,
                "trace": list(goal.trace),
            }
            for goal in result.goals
        ],
        "diagnostics": list(result.diagnostics),
        "certificate_count": len(result.certificates),
    }


def _load_json_spec(spec_path: Path | None) -> dict[str, object] | None:
    if spec_path is None:
        return None
    loaded = json.loads(spec_path.read_text(encoding="utf-8"))
    if not isinstance(loaded, dict):
        raise TypeError(f"spec {spec_path} must be a JSON object")
    return cast("dict[str, object]", loaded)


def _run_check_modal(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import modal_algebra

    spec = _load_json_spec(getattr(args, "spec", None))
    raw_loan = spec.get("loan", args.loan) if spec is not None else args.loan
    region_scoped = bool(spec.get("local", args.local)) if spec is not None else args.local
    raw_shape = spec.get("shape", args.shape) if spec is not None else args.shape
    type_name = str(spec.get("name", args.name)) if spec is not None else args.name
    loan = cast("modal_algebra.SurfaceLoanMode", str(raw_loan))
    target = modal_algebra.Mode(
        modal_algebra.Locality.GLOBAL,
        modal_algebra.Uniqueness.ALIASED,
        modal_algebra.Linearity.MANY,
        modal_algebra.Contention.SHARED,
        modal_algebra.Portability.PORTABLE,
    )
    source_mode = modal_algebra.lower_surface_mode(loan, region_scoped=region_scoped)
    shape = cast("modal_algebra.ShapeKind", str(raw_shape))
    verdict = modal_algebra.ModalChecker().check_crossing(
        modal_algebra.ModalType(type_name, shape, source_mode),
        target,
    )
    return {
        "accepted": verdict.accepted,
        "diagnostics": [diagnostic.message for diagnostic in verdict.diagnostics],
    }


def _run_specialize_staged(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import staged_poly

    spec = _load_json_spec(getattr(args, "spec", None))
    template_name = str(spec.get("template", args.template)) if spec is not None else args.template
    mode_name = str(spec.get("mode", args.mode)) if spec is not None else args.mode
    raw_effects = spec.get("effects", args.effect) if spec is not None else args.effect
    effects = raw_effects if isinstance(raw_effects, list) else list(args.effect)
    specializer = staged_poly.StagingSpecializer()
    template = (
        staged_poly.build_standard_map_template()
        if template_name == "MapSlice"
        else staged_poly.build_standard_get_template()
    )
    effect_labels = cast(
        "frozenset[staged_poly.EffectLabel]",
        frozenset(str(effect) for effect in effects if str(effect) in ("reads", "writes", "calls")),
    )
    verdict = specializer.specialize(
        template,
        mode_arg=cast("staged_poly.ConcreteMode", mode_name),
        effects_arg=staged_poly.EffectRow(effect_labels),
    )
    return {
        "accepted": verdict.accepted,
        "signature": verdict.receipt.monomorphic_signature if verdict.receipt else "",
        "receipt_sha256": verdict.receipt.receipt_sha256 if verdict.receipt else "",
        "errors": list(verdict.errors),
    }


def _run_check_quotient(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import quotient_transfer

    if args.source is not None:
        source_bytes = holdfast_parser.read_source(args.source)
        return quotient_transfer.check_quotient_surface(
            root,
            source_bytes,
            replay_rocq=args.replay_rocq,
        )

    spec = _load_json_spec(getattr(args, "spec", None))
    quotient_name = str(spec.get("name", args.name)) if spec is not None else args.name
    representation_type = str(spec.get("rep_type", "nat")) if spec is not None else "nat"
    equivalence_relation = str(spec.get("eq_relation", "mod2_eq")) if spec is not None else "mod2_eq"
    witness_class = str(spec.get("witness_class", args.witness_class)) if spec is not None else args.witness_class
    missing_proof = args.missing_respect_proof
    if spec is not None:
        missing_proof = bool(spec.get("bad_respectful", missing_proof))
    operation_name = str(spec.get("op_name", "ParityNext")) if spec is not None else "ParityNext"
    verdict = quotient_transfer.QuotientElaborator().check_quotient_and_transfer(
        quotient=quotient_transfer.QuotientDecl(quotient_name, representation_type, equivalence_relation, True, True),
        operations=(
            quotient_transfer.LiftedOperation(operation_name, quotient_name, quotient_name, not missing_proof),
        ),
        witness=quotient_transfer.TransferWitness(
            representation_type, quotient_name, f"{equivalence_relation}_rel",
            cast("quotient_transfer.RelClass", witness_class),
        ),
        polarity="covariant",
        needs_eq=True,
    )
    return {
        "accepted": verdict.accepted,
        "required_class": verdict.required_class,
        "emitted_gallina": verdict.emitted_gallina,
        "errors": list(verdict.errors),
    }


def _run_check_ifc(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import relational_ifc

    spec = _load_json_spec(getattr(args, "spec", None))
    options = spec or {}
    branch = options.get("secret_branch", False)
    name = options.get("name", "CliIfcCheck")
    raw_labels = options.get("var_labels", {"pub": "Public", "sec": "Secret"})
    if not isinstance(branch, bool) or not isinstance(name, str) or not isinstance(raw_labels, dict):
        raise TypeError("expected Boolean secret_branch, string name and object var_labels")
    if any(label not in ("Public", "Secret") for label in raw_labels.values()):
        raise ValueError("IFC labels must be Public or Secret")
    use_secret_branch = branch or args.secret_branch
    if args.stateful and use_secret_branch:
        raise ValueError("select one IFC example")
    contract = relational_ifc.RelationalContract(
        name=name,
        var_labels=cast("dict[str, relational_ifc.SecLabel]", raw_labels),
        require_constant_time=True,
        allowed_policies=frozenset({"AuditTag"}),
        mem_labels={"private": "Secret", "visible": "Public"} if args.stateful else {},
    )
    if args.stateful:
        statement = relational_ifc.stateful_example()
    elif use_secret_branch:
        statement = relational_ifc.IfcStmt(
            "if",
            expr=relational_ifc.IfcExpr("var", "sec"),
            then_branch=relational_ifc.IfcStmt("assign", target="sec", expr=relational_ifc.IfcExpr("const", value=1)),
            else_branch=relational_ifc.IfcStmt("assign", target="sec", expr=relational_ifc.IfcExpr("const", value=2)),
        )
    else:
        statement = relational_ifc.IfcStmt(
            "assign",
            target="sec",
            expr=relational_ifc.IfcExpr("mask_select", args=(relational_ifc.IfcExpr("var", "sec"), relational_ifc.IfcExpr("var", "pub"), relational_ifc.IfcExpr("const", value=0))),
        )
    return relational_ifc.check_with_replay(root, contract, statement, replay=args.replay_rocq)


def _run_check_session(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import session_types

    spec = _load_json_spec(getattr(args, "spec", None))
    incomplete_trace = bool(spec.get("incomplete", args.incomplete_trace)) if spec is not None else args.incomplete_trace
    choreography = session_types.build_copy_ring_choreography()
    client = session_types.project_endpoint("Client", choreography)
    server = session_types.project_endpoint("CopyRingService", choreography)
    raw_trace = spec.get("trace") if spec is not None else None
    if isinstance(raw_trace, list):
        trace = tuple((str(item[0]), str(item[1])) for item in raw_trace if isinstance(item, list) and len(item) == 2)
    else:
        trace = (
            (("send", "CapToken"), ("select", "cancel"))
            if incomplete_trace
            else (("send", "CapToken"), ("select", "commit"), ("recv", "Verdict"))
        )
    verdict = session_types.verify_session_pair(client, server, trace)
    return {
        "accepted": verdict.accepted,
        "dual_ok": verdict.dual_ok,
        "deadlock_free": verdict.deadlock_free,
        "linear_ok": verdict.linear_ok,
        "diagnostics": [diagnostic.message for diagnostic in verdict.diagnostics],
    }


def _run_infer_potential(root: Path, spec: dict[str, object] | None) -> dict[str, object]:
    from toolchain import resource_credits, rocq_cache

    rows = spec.get("transitions") if spec is not None else None
    if not isinstance(rows, list):
        raise TypeError("potential inference requires a --spec with a transitions array")

    def affine(value: object, field: str) -> resource_credits.AffineCost:
        if not isinstance(value, list) or len(value) != 2:
            raise ValueError(f"{field}: expected [constant, slope]")
        constant, slope = value
        if type(constant) is not int or type(slope) is not int:
            raise TypeError(f"{field}: affine components must be integers")
        return resource_credits.AffineCost(constant, slope)

    transitions = []
    for position, row in enumerate(rows, 1):
        if not isinstance(row, dict):
            raise TypeError(f"transition {position}: expected an object")
        label = row.get("label", f"transition {position}")
        if not isinstance(label, str) or not label:
            raise ValueError(f"transition {position}: label must be a nonempty string")
        transitions.append(resource_credits.PotentialTransition(
            label, affine(row.get("before"), f"{label}.before"), affine(row.get("after"), f"{label}.after"),
            affine(row.get("cost"), f"{label}.cost"), affine(row.get("budget"), f"{label}.budget"),
        ))
    coefficient, certificate = resource_credits.emit_potential_certificate(tuple(transitions))
    assumptions, _, _ = rocq_cache.verify_gallina_units(
        [("resource_credits.v", (root / "tools" / "rocq" / "resource_credits.v").read_bytes()),
         ("InferredPotential.v", certificate.encode("utf-8"))],
        audit_imports=("InferredPotential",), theorem_refs=("InferredPotential.inferred_budget",),
        module_name="InferredPotential",
    )
    if assumptions:
        raise ValueError(f"potential certificate has unexpected assumptions: {', '.join(assumptions)}")
    return {"accepted": True, "coefficient": coefficient, "checked_transitions": len(transitions),
            "assumptions": [], "gallina": certificate}


def _run_check_credits(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import resource_credits

    spec = _load_json_spec(getattr(args, "spec", None))
    if args.infer_potential:
        return _run_infer_potential(root, spec)
    raw_budget = spec.get("budget", args.budget) if spec is not None else args.budget
    budget = int(raw_budget) if isinstance(raw_budget, (int, str)) else int(args.budget)
    budget_name = str(spec.get("name", "CliBudget")) if spec is not None else "CliBudget"
    raw_steps = spec.get("steps") if spec is not None else None
    if isinstance(raw_steps, list):
        parsed_steps: list[resource_credits.CostStep] = []
        for step in raw_steps:
            if not isinstance(step, dict):
                continue
            raw_kind = str(step.get("kind", "tick"))
            raw_amount = step.get("amount", 0)
            raw_iterations = step.get("iterations", 1)
            amount = int(raw_amount) if isinstance(raw_amount, (int, str)) else 0
            iterations = int(raw_iterations) if isinstance(raw_iterations, (int, str)) else 1
            label = str(step.get("label", "step"))
            if raw_kind == "deposit_potential":
                parsed_steps.append(resource_credits.CostStep(label, "deposit_potential", amount, iterations))
            elif raw_kind == "release_potential":
                parsed_steps.append(resource_credits.CostStep(label, "release_potential", amount, iterations))
            elif raw_kind == "frame_call":
                parsed_steps.append(resource_credits.CostStep(label, "frame_call", amount, iterations))
            elif raw_kind == "loop":
                parsed_steps.append(resource_credits.CostStep(label, "loop", amount, iterations))
            else:
                parsed_steps.append(resource_credits.CostStep(label, "tick", amount, iterations))
        steps = tuple(parsed_steps)
    else:
        steps = (
            resource_credits.CostStep("work", "tick", 2),
            resource_credits.CostStep("phi", "deposit_potential", 1),
        )
    verdict = resource_credits.CreditChecker().verify_budget(
        name=budget_name,
        initial_credits=budget,
        initial_potential=0,
        steps=steps,
    )
    return {
        "accepted": verdict.accepted,
        "remaining_credits": verdict.remaining_credits,
        "remaining_potential": verdict.remaining_potential,
        "errors": list(verdict.errors),
    }


def _run_check_itree(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import guarded_itrees

    spec = _load_json_spec(getattr(args, "spec", None))
    raw_fuel = spec.get("fuel", args.fuel) if spec is not None else args.fuel
    fuel = int(raw_fuel) if isinstance(raw_fuel, (int, str)) else int(args.fuel)
    unguarded = bool(spec.get("unguarded", args.unguarded)) if spec is not None else args.unguarded
    event_name = str(spec.get("event", "recv_packet")) if spec is not None else "recv_packet"
    body = (
        guarded_itrees.CopatternNode("reccall")
        if unguarded
        else guarded_itrees.CopatternNode(
            "vis",
            event=event_name,
            children=(guarded_itrees.CopatternNode("reccall"),),
        )
    )
    verdict = guarded_itrees.simulate_finite_horizon(
        body, fuel=fuel, handled_events=frozenset({"recv_packet", "send_packet", event_name}),
    )
    return {
        "accepted": verdict.accepted,
        "productive": verdict.productive,
        "observed_events": list(verdict.observed_events),
        "errors": list(verdict.errors),
    }


def _run_check_layout(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import layout_algebra

    spec = _load_json_spec(getattr(args, "spec", None))
    raw_fields = spec.get("fields") if spec is not None else None
    if spec is not None and isinstance(raw_fields, list):
        raw_total = spec.get("total_bits", 256)
        total_bits = int(raw_total) if isinstance(raw_total, (int, str)) else 256
        parsed_fields: list[layout_algebra.BitFieldSpec] = []
        for field in raw_fields:
            if not isinstance(field, dict):
                continue
            raw_offset = field.get("bit_off", 0)
            raw_width = field.get("bit_width", 0)
            parsed_fields.append(
                layout_algebra.BitFieldSpec(
                    str(field.get("name", "field")),
                    int(raw_offset) if isinstance(raw_offset, (int, str)) else 0,
                    int(raw_width) if isinstance(raw_width, (int, str)) else 0,
                    bool(field.get("is_cheri_cap", False)),
                )
            )
        layout_spec = layout_algebra.LayoutSpec(str(spec.get("name", "CliLayout")), total_bits, tuple(parsed_fields))
    else:
        capability_offset_bits = 64 if args.misaligned_capability else 128
        layout_spec = layout_algebra.LayoutSpec(
            name="CliPacketDesc",
            total_bits=256,
            fields=(
                layout_algebra.BitFieldSpec("flags", 0, 8),
                layout_algebra.BitFieldSpec("cap", capability_offset_bits, 128, is_cheri_cap=True),
            ),
        )
    verdict = layout_algebra.LayoutValidator().validate(layout_spec)
    return {
        "accepted": verdict.accepted,
        "errors": list(verdict.errors),
    }


def _run_saturate_slotted(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import slotted_egraph

    spec = _load_json_spec(getattr(args, "spec", None))
    egraph = slotted_egraph.SlottedEGraph()
    constant_name = str(spec.get("const", "f")) if spec is not None else "f"
    right_binder = str(spec.get("rhs_var", "y")) if spec is not None else "y"
    lhs = slotted_egraph.SlottedExpr(
        "lam",
        binder="x",
        children=(
            slotted_egraph.SlottedExpr(
                "app",
                children=(slotted_egraph.SlottedExpr("const", name=constant_name), slotted_egraph.SlottedExpr("var", name="x")),
            ),
        ),
    )
    rhs = slotted_egraph.SlottedExpr(
        "lam",
        binder=right_binder,
        children=(
            slotted_egraph.SlottedExpr(
                "app",
                children=(slotted_egraph.SlottedExpr("const", name=constant_name), slotted_egraph.SlottedExpr("var", name=right_binder)),
            ),
        ),
    )
    result = egraph.saturate_and_explain(lhs, rhs)
    return {
        "accepted": result.equivalent,
        "proof_steps": list(result.proof_steps),
        "budget_exhausted": result.budget_exhausted,
    }


def _run_check_rocq4all(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import rocq4all

    return rocq4all.qualify(root, args.runtime, args.output)


def _run_check_map_replay(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import map_replay

    return map_replay.qualify(root, args.output, measure=args.measure)


def _run_check_transports(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import source_typing_replay

    source = read_source(args.source)
    with holdfast_parser.cached_build(root) as compiled:
        report = source_typing_replay.replay(root, compiled, source.data, args.check)
    ensure_unchanged(source)
    return report


def _run_check_minicic(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import kernel_verdict, minicic_checker

    source = Path(args.source)
    dependencies = cast("list[Path]", args.dependency)
    jobs = args.jobs
    if not 1 <= jobs <= minicic_checker.MAX_CHECK_JOBS:
        raise ValueError(f"expected between 1 and {minicic_checker.MAX_CHECK_JOBS} checker jobs")
    package_mode = bool(dependencies or args.dual)
    if len(dependencies) >= 64:
        raise ValueError("minimal-CIC packages accept at most 64 Gallina units")
    units: dict[str, bytes] = {}
    if package_mode:
        for path in (source, *dependencies):
            if path.suffix != ".v" or any(name.casefold() == path.stem.casefold() for name in units):
                raise ValueError(f"expected a distinct Gallina .v unit, got {path}")
            data = read_source(path).data
            if len(data) > MAX_SOURCE_BYTES:
                raise ValueError(f"{path} exceeds {MAX_SOURCE_BYTES} bytes")
            units[path.stem] = data
        if args.dual:
            with tempfile.TemporaryDirectory(prefix="holdfast-minicic-package-") as tmp:
                result = kernel_verdict.replay(source.stem, units, Path(tmp), jobs=jobs,
                                               reference=args.reference, shadow=args.shadow)
            verdict = result.verdict
            report = result.report
        else:
            verdict = minicic_checker.check_gallina_package(
                source.stem, units, jobs=jobs, reference=args.reference, shadow=args.shadow,
            )
            report = kernel_verdict.independent_report(verdict, units)
    else:
        verdict = minicic_checker.parse_and_check_gallina(
            source.read_bytes().decode("utf-8"), jobs=jobs, reference=args.reference, shadow=args.shadow,
        )
        report = kernel_verdict.independent_report(verdict, units)
    if args.shadow and verdict.accepted:
        print(f"MiniCIC shadow checked {verdict.memo_hits} memo hits, {verdict.arithmetic_hits} arithmetic folds "
              f"and {verdict.work.beta_fusions} fused applications", file=sys.stderr)
    return report


def _run_source_theory(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import source_theory

    return source_theory.qualify(root, section=args.section, check=args.check)


def _run_finite_contract(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import source_contracts

    source = read_source(args.source)
    with holdfast_parser.cached_build(root) as compiled:
        report = source_contracts.replay(root, compiled, source.data, args.check)
    ensure_unchanged(source)
    return report


def _run_refinement(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import source_refinement

    source = read_source(args.source)
    with holdfast_parser.cached_build(root) as compiled:
        report = source_refinement.replay(root, compiled, source.data, args.max_models, args.check)
    ensure_unchanged(source)
    return report


def _run_check_core_soundness(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import core_soundness

    if args.packet_validator:
        return core_soundness.qualify_packet_core()
    spec = core_soundness.load_spec(args.spec) if args.spec is not None else None
    return core_soundness.run_spec(spec)


def _run_repair_trial(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import core_repair_trial

    spec: dict[str, object] = core_repair_trial.load_spec(args.spec) if args.spec is not None else {}
    if args.replay_rocq:
        spec["verify_rocq"] = True
    return core_repair_trial.run_spec(spec)


def _run_check_handlers(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import handler_laws

    if args.progress is not None:
        from toolchain import handler_progress

        return handler_progress.qualify(_root, args.progress)
    if args.choice is not None:
        from toolchain import handler_choice

        return handler_choice.qualify(_root, args.choice)
    if args.request_source is not None:
        from toolchain import handler_request

        with holdfast_parser.cached_build(_root) as compiled:
            return handler_request.qualify(_root, compiled, holdfast_parser.read_source(args.request_source))
    if args.choice_source is not None:
        from toolchain import handler_source

        with holdfast_parser.cached_build(_root) as compiled:
            return handler_source.qualify(_root, compiled, holdfast_parser.read_source(args.choice_source))
    checker = handler_laws.HandlerAsyncChecker()
    if args.spec is not None:
        return checker.run_spec(checker.load_spec(args.spec)).as_dict()
    verdicts = checker.run_qualification_suite()
    return {
        "accepted": all(verdict.accepted for verdict in verdicts),
        "results": [verdict.as_dict() for verdict in verdicts],
    }


def _run_check_cells(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import mutation_laws

    if args.source is not None:
        from toolchain import borrow_cell

        if args.max_readers is None:
            raise ValueError("--source requires a declared --max-readers capacity")
        source = holdfast_parser.read_source(args.source)
        with holdfast_parser.cached_build(root) as compiled:
            receipt = borrow_cell.check_source(compiled, source, capacity=args.max_readers, replay_rocq=True)
        return {"accepted": True, **receipt}
    if args.max_readers is not None:
        raise ValueError("--max-readers applies only to --source")
    checker = mutation_laws.MutationCellChecker()
    if args.spec is not None:
        verdict = checker.run_spec(args.spec)
        return {
            "name": verdict.name,
            "accepted": verdict.accepted,
            "diagnostics": [
                {"code": diagnostic.code, "message": diagnostic.message, "premise": diagnostic.premise}
                for diagnostic in verdict.diagnostics
            ],
            "summary": verdict.summary,
        }
    report = checker.run_qualification_suite()
    return {
        "accepted": report.all_passed,
        "cases": [
            {
                "case_id": entry.case_id,
                "expected_accepted": entry.expected_accepted,
                "accepted": entry.verdict.accepted,
                "matched": entry.matched_expectation,
                "codes": [diagnostic.code for diagnostic in entry.verdict.diagnostics],
            }
            for entry in report.entries
        ],
    }


def _run_check_hosted_rain(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import hosted_rain

    report, results = hosted_rain.qualify(
        args.node, check=args.check, output=args.output, measure=args.measure, maintenance=args.maintenance,
    )
    if args.output is not None:
        _publish_json_report(args.output, report)
    if results is not None:
        _publish_json_report(args.measure or args.maintenance, results)
        summary = cast("dict[str, object]", results["summary"])
        field = "runtime" if args.measure else "maintenance"
        return {"accepted": summary["within_limits"], "qualification": report, field: summary}
    return report


def _run_word_benchmark(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import word_benchmark

    return word_benchmark.measure(root, replay=args.replay_rocq)


def _run_check_pool(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import bounded_pool

    checker = bounded_pool.BoundedPoolChecker()
    if args.spec is not None:
        spec_obj = checker.load_spec(args.spec)
        verdict = checker.run_spec(spec_obj, verify_rocq=args.replay_rocq)
        return {
            "name": verdict.name,
            "accepted": verdict.matches(spec_obj),
            "observed_accepted": verdict.accepted,
            "expected_accepted": spec_obj.expected_accepted,
            "refusal_reason": verdict.refusal_reason,
            "errors": list(verdict.errors),
            "owned_bytes": list(verdict.owned_bytes),
            "memory": verdict.memory_report(),
            "unchanged_inputs": verdict.unchanged_inputs,
            "module_name": verdict.module_name,
            "rocq_verified": verdict.rocq_verified,
        }
    verdicts = checker.qualify_builtin(verify_rocq=args.replay_rocq)
    return {
        "link_proofs": list(bounded_pool.verify_links()) if args.replay_rocq else None,
        "accepted": all(case_verdict.matches(spec) for case_verdict, spec in zip(verdicts, checker.builtin_qualification_specs(), strict=True)),
        "results": [
            {
                "name": case_verdict.name,
                "accepted": case_verdict.accepted,
                "refusal_reason": case_verdict.refusal_reason,
                "owned_bytes": list(case_verdict.owned_bytes),
                "memory": case_verdict.memory_report(),
                "rocq_verified": case_verdict.rocq_verified,
            }
            for case_verdict in verdicts
        ],
    }


def _json_safe(value: object) -> object:
    if dataclasses.is_dataclass(value) and not isinstance(value, type):
        value = dataclasses.asdict(value)
    if isinstance(value, bytes):
        return value.hex()
    if isinstance(value, dict):
        return {str(key): _json_safe(field_value) for key, field_value in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe(item) for item in value]
    return value


def _run_emit_dwarf(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import dwarf_debug

    bundle = dwarf_debug.emit_packet_debug_bundle(args.control, args.output)
    readelf_bin = shutil.which("readelf")
    verified = dwarf_debug.verify_dwarf_sidecar(
        bundle.sidecar_path,
        bundle.manifest_path,
        bundle.executable_path,
        readelf_path=Path(readelf_bin) if readelf_bin is not None else None,
        source_path=bundle.source_path,
    )
    simulator_info: dict[str, object] | None = None
    if args.simulator is not None or args.profile is not None:
        if args.simulator is None or args.profile is None:
            raise ValueError("supply both --simulator and --profile together")
        from toolchain import simulator_debug

        session = simulator_debug.Session(args.control, args.simulator, args.profile, args.output)
        simulator_info = {
            "identities": session.identities,
            "retirements": len(session.execution),
            "terminal_htif": session.terminal,
        }
    return {
        "accepted": True,
        "control": bundle.control,
        "executable": str(bundle.executable_path),
        "sidecar": str(bundle.sidecar_path),
        "manifest": str(bundle.manifest_path),
        "source": str(bundle.source_path),
        "executable_sha256": bundle.executable_sha256,
        "sidecar_sha256": bundle.sidecar_sha256,
        "source_sha256": bundle.source_sha256,
        "verification": _json_safe(verified),
        "simulator": simulator_info,
    }


def _run_verify_dwarf(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import dwarf_debug

    readelf_bin = shutil.which("readelf")
    readelf_exe = args.readelf if args.readelf is not None else (Path(readelf_bin) if readelf_bin is not None else None)
    verified = dwarf_debug.verify_dwarf_sidecar(
        args.sidecar,
        args.manifest,
        args.executable,
        readelf_path=readelf_exe,
    )
    return {
        "accepted": True,
        "verification": _json_safe(verified),
    }


def _publish_json_report(destination: Path, report: dict[str, object]) -> None:
    if not destination.parent.is_dir():
        raise OSError("output parent directory does not exist")
    if destination.is_symlink() or (destination.exists() and not destination.is_file()):
        raise OSError("output must be a regular file, not a symbolic link or special file")
    publish_report(destination, report)


def _run_check_primitives(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import runtime_primitives

    report = runtime_primitives.qualify_primitives(root, verify_rocq=args.replay_rocq)
    if args.output is not None:
        _publish_json_report(args.output, report)
    return report


def _run_check_ownership(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import runtime_ownership

    report = runtime_ownership.qualify_ownership(root, verify_rocq=args.replay_rocq)
    if args.output is not None:
        _publish_json_report(args.output, report)
    return report


def _run_lower_sync(root: Path, args: argparse.Namespace) -> dict[str, object]:
    sync_lowering = importlib.import_module("toolchain.sync_lowering")
    lower_file = cast("Callable[..., dict[str, object]]", sync_lowering.lower_file)
    return lower_file(
        root,
        args.source,
        output_c=args.output,
        output_receipt=args.receipt,
        ccomp_path=args.ccomp,
    )


def _run_qualify_copy_service(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import copy_service_trial

    return copy_service_trial.qualify_copy_service(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_two_phase_lowering(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import two_phase_lowering

    return two_phase_lowering.qualify_two_phase_lowering(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_release_effects(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import release_effects

    if args.workspace is not None and args.lock is not None:
        return release_effects.check_locked_release_effects(
            root, args.workspace, args.lock, replay_rocq=args.replay_rocq, receipt_path=args.receipt,
            bundle_path=args.bundle,
        )
    if args.workspace is not None or args.receipt is not None or args.bundle is not None:
        raise ValueError("check-release-effects requires WORKSPACE and LOCK when checking a locked package")
    return release_effects.qualify_release_effects(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_emit_sync_dwarf(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import sync_dwarf

    return sync_dwarf.emit_sync_debug_bundle(
        root,
        args.source,
        args.output,
        ccomp_path=args.ccomp,
    )


def _run_verify_sync_dwarf(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import sync_dwarf

    return sync_dwarf.verify_sync_debug_bundle(root, args.source, args.directory)


def _run_packet_costs(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_costs
    from toolchain.atomic import write_report
    from toolchain.source_file import publish_checked

    source = read_source(args.source)
    previous = read_source(args.ratchet, max_bytes=packet_costs.MAX_BASELINE_BYTES) if args.ratchet else None
    report = packet_costs.inspect(root, source.data, path=args.path, operation=args.operation,
                                  save_baseline=args.save_baseline is not None,
                                  ratchet=previous.data if previous else None)
    ensure_unchanged(source)
    if previous:
        ensure_unchanged(previous)
    if args.save_baseline is not None:
        def write_baseline(pending: Path) -> None:
            write_report(pending, report)
            if pending.stat().st_size > packet_costs.MAX_BASELINE_BYTES:
                raise ValueError("packet cost baseline exceeds size limit")

        publish_checked(args.save_baseline, write_baseline,
                        inputs=(source.path, root / "tools/toolchain/packet_example.c"),
                        verify=lambda: ensure_unchanged(source))
    return report


def _run_inspect_verification(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import verification_site

    source = holdfast_parser.read_source(args.source)
    retained = None if args.check_stage0 is None else _load_structured_file(args.check_stage0)
    with holdfast_parser.cached_build(root) as compiled:
        report = verification_site.inspect_site(root, compiled, source, replay=args.replay_rocq,
                                               stage0_rule=args.stage0_rule, retained=retained)
    if holdfast_parser.read_source(args.source) != source:
        raise ValueError("source changed during verification inspection")
    return report


def _run_inspect_lowering(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import lowering_inspection

    if (args.snapshot is None) != (args.c_source is None):
        raise ValueError("--snapshot and --c-source must be supplied together")
    if args.snapshot is not None and args.output is not None:
        raise ValueError("--output requires live lowering without --snapshot")
    request = None
    if args.query_json is not None:
        raw_query = cast("str", args.query_json)
        if raw_query.lstrip().startswith("{"):
            parsed_req = json.loads(raw_query)
            if not isinstance(parsed_req, dict):
                raise TypeError("expected JSON object for --query-json")
            request = cast("dict[str, object]", parsed_req)
        else:
            request = _load_structured_file(Path(raw_query))

    if args.snapshot is not None:
        source = holdfast_parser.read_source(args.source)
        with args.snapshot.open("rb") as stream:
            publication = stream.read(lowering_inspection.MAX_EXPORT_BYTES + 1)
        with args.c_source.open("rb") as stream:
            c_source = stream.read(lowering_inspection.MAX_C_SOURCE_BYTES + 1)
        return lowering_inspection.read_snapshot_query(publication, source, c_source, request)
    return lowering_inspection.export_lowering_snapshot(
        root, args.source, output_path=args.output, request=request,
    )


def _run_diff_lowering(_root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import lowering_diff, lowering_inspection

    inputs = []
    snapshots = []
    for label, paths in (("base", args.base), ("head", args.head)):
        try:
            source = read_source(paths[0])
            publication = read_source(paths[1], max_bytes=lowering_inspection.MAX_EXPORT_BYTES)
            c_source = read_source(paths[2], max_bytes=lowering_inspection.MAX_C_SOURCE_BYTES)
            inputs.extend((source, publication, c_source))
            snapshots.append(lowering_inspection.verify_retained(publication.data, source.data, c_source.data))
        except (OSError, ValueError) as error:
            raise ValueError(f"{label} lowering: {error}") from error
    report = lowering_diff.compare(snapshots[0], snapshots[1])
    for item in inputs:
        ensure_unchanged(item)
    return report


def _run_check_frontend_correspondence(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import frontend_correspondence

    return frontend_correspondence.qualify_frontend_correspondence(
        root,
        replay_rocq=args.replay_rocq,
        ccomp_path=args.ccomp,
    )


def _run_check_ownership_loops(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import ownership_trial

    return ownership_trial.qualify(root, args.source)


def _run_check_lending_loops(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import lending_loop_lowering

    return lending_loop_lowering.qualify_lending_loop_lowering(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_graded_erasure(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import graded_lowering_erasure

    return graded_lowering_erasure.qualify_graded_lowering_erasure(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_graded_core(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import graded_core_closure

    if args.shadow_audit is not None:
        return graded_core_closure.qualify_graded_core_closure(
            root, replay_rocq=args.replay_rocq, full_tree=args.full_tree, shadow_audit=args.shadow_audit,
        )
    if args.full_tree:
        return graded_core_closure.qualify_graded_core_closure(
            root,
            replay_rocq=args.replay_rocq,
            full_tree=True,
        )
    return graded_core_closure.qualify_graded_core_closure(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_check_hygiene(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import meta_construction

    return meta_construction.qualify_hygienic_construction(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_proof_transfer_trial(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import proof_transfer_trial

    return proof_transfer_trial.run_proof_transfer_trial(
        root,
        replay_rocq=args.replay_rocq,
    )


def _handle_statement_command(args: argparse.Namespace) -> int:
    from toolchain import verification_statement

    if args.diff:
        if args.base is None or args.head is None:
            raise ValueError("statement --diff requires --base and --head")
        base_doc = verification_statement.read_statement(args.base)
        head_doc = verification_statement.read_statement(args.head)
        diff_doc = verification_statement.diff_statements(base_doc, head_doc)
        print(json.dumps(diff_doc, indent=2, sort_keys=True))
        if args.no_regressions and diff_doc["has_regressions"]:
            return 1
        return 0
    if args.receipt is None:
        raise ValueError("statement requires --receipt (or --diff --base ... --head ...)")
    stmt = verification_statement.render_statement(
        args.receipt,
        spec_closure_path=args.spec_closure,
        obligations_path=args.obligations,
        dual_kernel_path=args.dual_kernel,
        unbound_notes_path=args.unbound_notes,
        passive=args.passive,
    )
    if args.format == "markdown":
        print(verification_statement.format_markdown(stmt), end="")
    else:
        print(json.dumps(stmt, indent=2, sort_keys=True))
    return 0


def _handle_obligations_command(root: Path, args: argparse.Namespace) -> int:
    from toolchain import obligations

    parsed_sources: list[tuple[str, bytes, dict[str, holdfast_parser.Json]]] = []
    if args.source:
        with holdfast_parser.cached_build(root) as compiled:
            for src_path in args.source:
                snap = read_source(src_path)
                tree = holdfast_parser.parse_source(compiled, snap.data, surface=True)
                ensure_unchanged(snap)
                parsed_sources.append((str(src_path), snap.data, tree))
    loaded_receipts: list[tuple[str, dict[str, object]]] = []
    for rec_path in args.receipt:
        raw_rec = json.loads(rec_path.read_text(encoding="utf-8"))
        if not isinstance(raw_rec, dict):
            raise TypeError(f"receipt {rec_path} must be a JSON object")
        loaded_receipts.append((str(rec_path), raw_rec))
    ledger = obligations.build_ledger(
        args.scope,
        sources=parsed_sources,
        receipts=loaded_receipts,
        audit_assumptions=args.audit_assumptions,
    )
    exit_code = 0
    payload: dict[str, object] = ledger
    if args.ratchet is not None:
        try:
            baseline = json.loads(args.ratchet.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            payload = {"schema": 1, "status": "error", "error": f"invalid baseline {args.ratchet}: {exc}"}
            exit_code = 2
        else:
            if not isinstance(baseline, dict):
                payload = {"schema": 1, "status": "error", "error": "baseline must be a JSON object"}
                exit_code = 2
            else:
                exit_code, payload = obligations.compare_ratchet(baseline, ledger)
    if args.format == "text" and args.ratchet is None:
        print(obligations.format_text(ledger), end="")
    else:
        print(json.dumps(payload, indent=2, sort_keys=True))
    return exit_code


def _run_spec_closure(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import spec_closure

    snapshot = read_source(args.source)
    with holdfast_parser.cached_build(root) as compiled:
        tree = holdfast_parser.parse_source(compiled, snapshot.data, surface=True)
    ensure_unchanged(snapshot)
    closure = spec_closure.extract_closure(snapshot.data, tree)
    if args.write is not None:
        if args.source.resolve() == args.write.resolve():
            raise HoldFastError("io", 1, 1, "output aliases the input")
        rendered = spec_closure.render_golden_bytes(closure, fmt=args.format)
        with atomic_path(args.write) as pending:
            pending.write_bytes(rendered)
        return {
            "schema": 1,
            "status": "written",
            "accepted": True,
            "module": closure["module"],
            "spec_closure_sha256": closure["spec_closure_sha256"],
            "golden_path": str(args.write),
            "format": args.format,
        }
    if args.check is not None:
        return spec_closure.check_golden(closure, args.check, fmt=args.format)
    return closure


def _run_redteam(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import redteam

    if args.list_scenarios:
        return {"schema": 1, "accepted": True, "scenarios": redteam.list_scenarios()}
    if args.self_test:
        return redteam.self_test(root, sandbox_mode=args.sandbox, include_toolchain=not args.no_toolchain)
    if not args.scenario or args.submission_dir is None:
        raise ValueError("redteam requires --list-scenarios, --self-test, or both --scenario and --submission-dir")
    return redteam.evaluate_submission(root, args.scenario, args.submission_dir, sandbox_mode=args.sandbox)


def _run_check_tripwires(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import tripwires

    if args.mode == "phase1-cleanup":
        if not args.resolved_bug:
            raise ValueError("--mode phase1-cleanup requires --resolved-bug")
        return tripwires.check_phase1_cleanup(root, args.resolved_bug, test_ref=args.test_ref)
    return tripwires.check_tree(root)


def _run_check_package_mutation(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import package_mutation

    return package_mutation.qualify(root, replay=args.replay_equivalence)


def _run_check_guard_mutation(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import guard_mutation

    return guard_mutation.evaluate_catalog(
        root,
        catalog_path=args.catalog,
        suite=args.suite,
        require_rocq=(args.suite == "rocq"),
    )


def _run_proof_harness(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import proof_harness

    return proof_harness.qualify_proof_harness(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_smt_trial(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import smt_trial

    if args.verify_bundle is not None:
        return smt_trial.replay_retained_bundle(
            root,
            args.verify_bundle,
            replay_rocq=args.replay_rocq,
        )
    return smt_trial.qualify_smt_trial(
        root,
        replay_rocq=args.replay_rocq,
        smt_bin_dir=args.smt_bin_dir,
    )


def _run_check_packet_source_core(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_source_core

    return packet_source_core.qualify_packet_source_core(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_check_streaming_scan(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import streaming_schedule

    return streaming_schedule.qualify(root, measure=args.measure)


def _run_check_find_byte(root: Path, _args: argparse.Namespace) -> dict[str, object]:
    from toolchain import find_byte

    return find_byte.qualify(root)


def _run_check_packet_rust(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_rust

    return packet_rust.qualify(root, args.receipt)


def _run_check_packet_clight(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_clight

    return packet_clight.qualify(root, args.receipt, args.ccomp)


def _run_check_packet_representation(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_clight_representation

    return packet_clight_representation.qualify(root, args.receipt, args.ccomp,
                                                 read=args.command == "check-packet-read",
                                                 caller=args.command == "check-packet-caller",
                                                 loop=args.command == "check-packet-loop",
                                                 decision=args.command == "check-packet-decision",
                                                 header=args.command == "check-packet-header",
                                                 instantiate=args.command == "check-packet-instance")


def _run_audit_packet_entry(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import packet_entry_audit

    return packet_entry_audit.audit_packet_entry(
        root,
        ccomp_path=args.ccomp,
        simulator_path=args.simulator,
        profile_path=args.profile,
        replay_rocq=args.replay_rocq,
        all_branches=args.all_branches,
    )


def _run_check_find_rv64(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import find_rv64

    return find_rv64.qualify(root, args.simulator, args.profile)


def _run_check_secret_tag(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import secret_tag_trial

    return secret_tag_trial.qualify_secret_tag(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_arena_trial(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import arena_systems_trial

    return arena_systems_trial.qualify_arena_trial(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_check_opaque_loans(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import opaque_loan_trial

    return opaque_loan_trial.qualify_opaque_loan_trial(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_emit_native_ir(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import native_stage0_ir

    return native_stage0_ir.lower_source_to_stage0_ir(root, args.source, schema=2)


def _run_check_native_ir(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import native_stage0_ir

    if args.packet or args.service:
        from toolchain import native_packet_replay, native_service_replay

        source = root / (_FIRST_SLICE_EXAMPLE if args.packet else "examples/copy_service.hf")
        if args.frames_output is not None:
            check_destination(source, args.frames_output)
        producer = native_packet_replay if args.packet else native_service_replay
        frames, report = producer.qualify_with_frames(root)
        if args.frames_output is not None and report["accepted"] is True:
            with atomic_path(args.frames_output) as pending:
                pending.write_bytes(frames)
                check_destination(source, args.frames_output)
        return report

    if args.frames_output is not None:
        raise ValueError("--frames-output requires --packet or --service")

    if args.slots:
        from toolchain import native_slot_replay

        return native_slot_replay.qualify(root)

    if args.payload:
        from toolchain import native_payload_replay

        return native_payload_replay.qualify(root)

    return native_stage0_ir.qualify_native_stage0_ir(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_optimize_native_ir(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import native_stage0_opt

    return native_stage0_opt.optimize_source(root, args.source, schema=2)


def _run_check_native_opt(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import native_stage0_opt

    return native_stage0_opt.qualify_native_stage0_opt(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_check_extension_clients(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import extension_clients

    return extension_clients.qualify_extension_clients(
        root,
        ccomp_path=args.ccomp,
        replay_rocq=args.replay_rocq,
    )


def _run_build_reference(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import offline_reference

    return offline_reference.build(root, args.output, replay_rocq=args.replay_rocq)


def _run_qualify_release_closure(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import release_closure

    if args.verify is not None:
        return release_closure.verify_release_closure(root, args.verify, replay_rocq=args.replay_rocq)
    return release_closure.qualify_release_closure(
        root,
        output_dir=args.output,
        replay_rocq=args.replay_rocq,
    )


def _run_rehearse_maintenance(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import maintenance_rehearsal

    return maintenance_rehearsal.rehearse_maintenance_cycle(
        root,
        replay_rocq=args.replay_rocq,
    )


def _run_first_slice_bindings(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import first_slice, packet_bundle

    if args.export_bundle is not None and args.receipt.is_dir():
        raise ValueError("export a portable packet from the original producer receipt")
    output = first_slice.verify_bindings(root, args.receipt, ccomp_path=args.ccomp)
    if args.export_bundle is not None:
        with packet_bundle.destination(args.export_bundle) as pending:
            first_slice.export_bundle(args.receipt, output, pending)
    return output


def _run_prepare_freehold(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import freehold_pilot

    return freehold_pilot.prepare(root, args.output, args.ccomp, base=args.base, with_replays=args.with_replays)


def _run_freehold_handoff(root: Path, args: argparse.Namespace) -> dict[str, object]:
    from toolchain import freehold_handoff as handoff

    if args.export_bundle is not None and args.verify is None:
        raise ValueError("--export-bundle requires --verify with the original producer manifest")
    if args.verify is not None:
        if args.packet_receipt is not None and args.output is None:
            raise ValueError("--packet-receipt supplies a receipt when building a handoff manifest")
        if args.protected_entry_report is not None and args.output is None:
            raise ValueError("--protected-entry-report supplies a report when building a handoff manifest")
        if args.output is not None:
            handoff.build_handoff(
                root,
                output_path=args.output,
                ccomp_path=args.ccomp,
                simulator_path=args.simulator,
                profile_path=args.profile,
                packet_receipt_path=args.packet_receipt,
                protected_entry_path=args.protected_entry_report,
                run_live_checks=args.live,
                replay_rocq=args.replay_rocq,
            )
        elif args.ccomp is not None and not args.verify.is_dir():
            raise ValueError("--ccomp selects the consumer compiler for a portable handoff bundle")
        if args.export_bundle is not None or args.verify.is_dir():
            return handoff.verify_handoff(
                root, args.verify, ccomp_path=args.ccomp, export_bundle=args.export_bundle,
            )
        return handoff.verify_handoff(root, args.verify)
    return handoff.build_handoff(
        root,
        output_path=args.output,
        ccomp_path=args.ccomp,
        simulator_path=args.simulator,
        profile_path=args.profile,
        packet_receipt_path=args.packet_receipt,
        protected_entry_path=args.protected_entry_report,
        run_live_checks=args.live,
        replay_rocq=args.replay_rocq,
    )


def _add_rocq_opt_out(
    parser: argparse.ArgumentParser,
    *aliases: str,
    help_text: str = "skip Rocq and rocqchk theorem replay",
) -> None:
    parser.add_argument("--no-rocq", *aliases, dest="replay_rocq", action="store_false", help=help_text)


@cache
def _argument_parser() -> argparse.ArgumentParser:
    """Share command definitions across invocations in the same process."""
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="bypass persistent Rocq compile, support, prelude, and rocqchk caches for clean-room replay",
    )
    commands = parser.add_subparsers(dest="command", required=True)
    web = commands.add_parser("emit-web", help="export one exhaustively checked pure Boolean function to JavaScript")
    web.add_argument("source", type=Path)
    web.add_argument("function", help="public HoldFast function to export as the default ES module function")
    web.add_argument("--output", required=True, type=Path, help="destination .mjs file")
    check_web = commands.add_parser("qualify-web", help="check independent Boolean client tables and corrupted outputs")
    for command in (web, check_web):
        command.add_argument("--node", type=Path, help="pinned Linux ARM64 Node.js executable (default: node on PATH)")
    debugger = commands.add_parser("debug-simulator", help="inspect a packet assembly control on Sail")
    debugger.set_defaults(report_handler=_debug_simulator)
    debugger.add_argument("--control", choices=_SIMULATOR_CONTROLS, default="pass")
    debugger.add_argument("--simulator", type=Path, help="local Sail executable (defaults to the current lane)")
    debugger.add_argument("--profile", type=Path, help="matching Sail JSON profile")
    debugger.add_argument("--command", action="append", dest="operations",
                          help="repeat source, where, step, until LINE, stack, eval REGISTER.FIELD, disconnect, reconnect or continue")
    debugger.add_argument("--qualify", action="store_true", help="replay independently expected live stops and refusals")
    commands.add_parser("build", help="make a fresh native parser and receipt")
    commands.add_parser("qualify", help="check independent AST/refusal fixtures and regeneration")
    model = commands.add_parser("model-check", help="explore reachable states of a finite HoldFast machine")
    model.add_argument("source", type=Path)
    model.add_argument("machine", help="machine declaration to check")
    model_check_mode = model.add_mutually_exclusive_group()
    model_check_mode.add_argument("--max-states", type=int, help="maximum number of distinct states to discover")
    model_check_mode.add_argument("--trace", type=Path, help="check every recorded event and resulting state against the machine")
    model.add_argument("--save-trace", type=Path, metavar="FILE",
                       help="atomically save a replay-checked witness, when available, for --trace")
    model_check_mode.add_argument("--history", type=Path, help="find a legal sequential order for overlapping calls")
    model.add_argument("--profile-frontier", action="store_true",
                       help="measure breadth-first search layers, work, parser, setup and search time")
    model.add_argument("--observer", type=Path, help="run this trusted executable from reset for each reachable edge")
    model.add_argument("--observer-depth", type=int, metavar="N",
                       help="with --observer, cover every enabled sequence of N actions from each state (default 1)")
    model.add_argument("--reach", action="append", default=[], metavar="FIELD=VALUE",
                       help="find a shortest path to a state matching all repeated --reach tests")
    model.add_argument("--deadlock-free", action="append", default=[], metavar="FIELD=VALUE",
                       help="require an enabled transition wherever all repeated --deadlock-free tests hold")
    model.add_argument("--leads-to", nargs=2, metavar=("TRIGGER", "GOAL"),
                       help="check that each FIELD=VALUE trigger eventually reaches the FIELD=VALUE goal")
    model.add_argument("--replay-rocq", action="store_true", help="kernel-check progress or observed edge coverage on the resolved machine")
    model.add_argument("--weak-fair", action="append", default=[], metavar="ACTION",
                       help="assume a continuously enabled transition eventually runs (repeatable)")
    model.add_argument("--strong-fair", action="append", default=[], metavar="ACTION",
                       help="assume a transition enabled infinitely often recurs (repeatable)")
    refine = commands.add_parser("model-refine", help="check one finite machine against another")
    refine.add_argument("concrete", type=Path)
    refine.add_argument("implementation", help="concrete machine name")
    refine.add_argument("abstract", type=Path)
    refine.add_argument("specification", help="abstract machine name")
    refine.add_argument("--field", action="append", default=[], metavar="ABSTRACT=CONCRETE")
    refine.add_argument("--action", action="append", default=[], metavar="CONCRETE=ABSTRACT")
    refine.add_argument("--stutter", action="append", default=[], metavar="CONCRETE")
    refine.add_argument("--max-states", type=int, help="maximum states per machine")
    refine.add_argument("--preserve-progress", action="store_true", help="check termination of hidden steps, stops and fairness")
    refine.add_argument("--weak-fair", action="append", default=[], metavar="CONCRETE")
    refine.add_argument("--strong-fair", action="append", default=[], metavar="CONCRETE")
    refine.add_argument("--leads-to", nargs=2, metavar=("TRIGGER", "GOAL"),
                        help="transfer a response between two abstract FIELD=VALUE predicates")
    refine.add_argument("--replay-rocq", action="store_true", help="kernel-check a successful comparison")
    arithmetic = commands.add_parser("check-arithmetic", help="kernel-check partial word operations against their checked variants")
    arithmetic.add_argument("source", type=Path)
    arithmetic.add_argument("--portable", action="store_true",
                            help="require separate kernel replays with 32-bit and 64-bit usize")
    finite = commands.add_parser("check-finite-contract", help="replay a finite Boolean contract against the emitted function in Rocq")
    finite.set_defaults(report_handler=_run_finite_contract)
    finite.add_argument("source", type=Path)
    finite.add_argument("--check", type=Path, help="bind fresh replay to an earlier JSON report")
    refinement = commands.add_parser("check-refinement", help="check bounded word equations or the first residual scalar clause in Rocq")
    refinement.set_defaults(report_handler=_run_refinement)
    refinement.add_argument("source", type=Path)
    refinement.add_argument("--max-models", type=int, default=256, help="valuation budget per obligation (0 to 4096)")
    refinement.add_argument("--check", type=Path, help="bind fresh replay to an earlier JSON report")
    grading = commands.add_parser("check-grades", help="replay a graded definition and report its binder demand")
    grading.add_argument("source", type=Path)
    grading.add_argument("definition", help="mathematical definition to check")
    grading.add_argument("--domain", choices=_GRADE_DOMAINS,
                         default="NatExact", help="select the computation grade domain (default: NatExact)")
    grading.add_argument("--infer-grades", action="store_true",
                         help="infer omitted or '@ _' local grades before Rocq Core replay")
    transports = commands.add_parser("check-transports", help="replay indexed vector casts and impossible arms in Rocq")
    transports.set_defaults(report_handler=_run_check_transports)
    transports.add_argument("source", type=Path)
    transports.add_argument("--check", type=Path, help="bind fresh replay to an earlier JSON report")
    derive_combinator = commands.add_parser("derive-combinator", help="derive a distributive Box/Pair/Sum/Mode combinator with Rocq replay")
    derive_combinator.set_defaults(report_handler=_run_derive_combinator)
    derive_combinator.add_argument("combinator", choices=(
        "dist_pair", "pull_pair", "push_sum", "flatten_box", "duplicate_box", "extract_box", "weaken_box", "cross_mode",
    ))
    derive_combinator.add_argument("--domain", default="NatExact",
                                   choices=_INFERENCE_DOMAINS)
    derive_combinator.add_argument("--payload-type", default="A")
    derive_combinator.add_argument("--left-type", default="A")
    derive_combinator.add_argument("--right-type", default="B")
    derive_combinator.add_argument("--grade", default="q")
    derive_combinator.add_argument("--inner-grade", default="r")
    derive_combinator.add_argument("--target-grade", default="1")
    derive_combinator.add_argument("--replay-rocq", "--verify-rocq", action="store_true",
                                   help="compile and check the generated proof in Rocq")
    synthesize_graded = commands.add_parser("synthesize-graded", help="run bounded grade-directed program synthesis")
    synthesize_graded.set_defaults(report_handler=_run_synthesize_graded)
    synthesize_graded.add_argument("--goal", default="Nat")
    synthesize_graded.add_argument("--domain", default="NatExact",
                                   choices=_INFERENCE_DOMAINS)
    synthesize_graded.add_argument("--var", action="append", default=[],
                                   help="context variable spec NAME:TYPE@GRADE (e.g. x:Nat@2)")
    synthesize_graded.add_argument("--example", action="append", default=[],
                                   help="input->output example spec (e.g. 0->1 or 1,2->3)")
    synthesize_graded.add_argument("--max-nodes", type=int, default=500)
    synthesize_graded.add_argument("--max-depth", type=int, default=4)
    synthesize_graded.add_argument("--replay-rocq", "--verify-rocq", action="store_true",
                                   help="compile and check the generated proof in Rocq")
    source_map = commands.add_parser("source-map", help="publish mathematical Gallina, an ECMA-426 map and its bindings")
    source_map.add_argument("source", type=Path)
    source_map.add_argument("--output", type=Path, required=True, metavar="NEW_DIRECTORY")
    source_map_query = commands.add_parser("source-map-query", help="locate a generated Gallina position with the checked map")
    source_map_query.add_argument("source", type=Path)
    source_map_query.add_argument("directory", type=Path)
    source_map_query.add_argument("--node", type=Path, required=True, help="pinned Node.js reader executable")
    source_map_query.add_argument("--line", type=int, required=True, help="one-based generated line")
    source_map_query.add_argument("--column", type=int, required=True, help="one-based generated UTF-16 column")
    map_check = commands.add_parser("qualify-source-maps", help="exercise the independent source-map reader and stale refusals")
    map_check.add_argument("--node", type=Path, required=True)
    remark_check = commands.add_parser("qualify-remarks", help="read specialization decisions with independent LLVM tools")
    remark_check.add_argument("reader", type=Path, help="pinned Ubuntu ARM64 LLVM 21.1.8 llvm-remarkutil")
    upgrade = commands.add_parser("check-upgrade", help="re-elaborate the same clients against two module revisions")
    upgrade.add_argument("baseline", type=Path)
    upgrade.add_argument("candidate", type=Path)
    upgrade.add_argument("--client", required=True, action="append", type=Path, help="dependent client module (repeatable)")
    upgrade.add_argument("--dependency", action="append", type=Path, default=[], help="fixed dependency module (repeatable)")
    contract_diff = commands.add_parser("diff-contract", help="compare authored public declarations and authority clauses")
    contract_diff.add_argument("baseline", type=Path)
    contract_diff.add_argument("candidate", type=Path)
    contract_diff.add_argument("--human", action="store_true", help="render a plain-text PR audit summary instead of JSON")
    contract_diff.add_argument("--semantic", action="store_true", help="replay directional clause implications in Rocq")
    spec_closure = commands.add_parser(
        "spec-closure",
        help="extract, write, or check a canonical golden specification closure",
    )
    spec_closure.set_defaults(report_handler=_run_spec_closure)
    spec_closure.add_argument("source", type=Path)
    spec_closure.add_argument("--format", choices=("text", "json"), default="text")
    closure_action = spec_closure.add_mutually_exclusive_group()
    closure_action.add_argument("--write", type=Path, help="atomically write the canonical golden spec closure")
    closure_action.add_argument("--check", type=Path, help="verify source against a checked-in golden spec closure")
    assurance = commands.add_parser(
        "check-assurance", help="evaluate a locked package closure under Safe, Contracted, or Complete policy",
    )
    assurance.set_defaults(report_handler=_run_check_assurance)
    assurance.add_argument("workspace", type=Path)
    assurance.add_argument("lock", type=Path)
    assurance_policy = assurance.add_mutually_exclusive_group()
    assurance_policy.add_argument("--preset", choices=("safe", "contracted", "complete"), default="complete")
    assurance_policy.add_argument("--policy", type=Path, help="root TOML or JSON policy with preset and foreign grants")
    assurance.add_argument("--replay-rocq", "--replay", action="store_true", help="replay emitted Gallina in Rocq with rocqchk")
    assurance_reports = assurance.add_mutually_exclusive_group()
    assurance_reports.add_argument("--show", metavar="MODULE.NAME", help="review a checked statement with --replay-rocq")
    assurance_reports.add_argument("--previous-report", type=Path, help="prior report JSON to check against flag-only downgrades")
    assurance_reports.add_argument("--verify-report", type=Path, help="cold-replay and compare a published assurance inventory")
    package_evidence = commands.add_parser(
        "compare-package-evidence",
        help="compare locked package guarantees, transitive assumptions, and opaque client replay",
    )
    package_evidence.set_defaults(report_handler=_run_compare_package_evidence)
    package_evidence.add_argument("baseline_workspace", type=Path)
    package_evidence.add_argument("baseline_lock", type=Path)
    package_evidence.add_argument("candidate_workspace", type=Path)
    package_evidence.add_argument("candidate_lock", type=Path)
    package_evidence.add_argument("--client-source", type=Path, help="frozen importing HoldFast client module")
    package_evidence.add_argument("--client-module", help="importing client module name")
    package_evidence.add_argument("--client-rocq-check", type=Path, help="frozen Rocq theorem snippet for opaque replay")
    _add_rocq_opt_out(package_evidence, "--no-replay", help_text="skip Rocq kernel replay")
    package_evidence.add_argument("--match-theorems", action="store_true", help="find and replay equivalent theorem statements")
    package_evidence.add_argument("--human", action="store_true", help="render a plain-text review summary")
    upgrade_action = package_evidence.add_mutually_exclusive_group()
    upgrade_action.add_argument("--publish-upgrade", type=Path, metavar="DIR", help="write signatures, semantic diff and migration guide")
    upgrade_action.add_argument("--verify-upgrade", type=Path, metavar="DIR", help="regenerate and compare the complete upgrade review")
    retained_caller = commands.add_parser(
        "qualify-retained-caller", help="cold-replay one saved caller proof with two locked providers",
    )
    retained_caller.set_defaults(report_handler=_run_qualify_retained_caller)
    native_caller = commands.add_parser(
        "qualify-retained-native-caller", help="link one frozen native caller against two copy-service layouts",
    )
    native_caller.set_defaults(report_handler=_run_qualify_retained_native_caller)
    stable_lookup = commands.add_parser("qualify-stable-lookup", help="bind one settings caller proof to two sort networks")
    stable_lookup.set_defaults(report_handler=_qualify_stable_lookup)
    feedback = commands.add_parser("measure-lookup-feedback", help="rehearse edits to the locked v1 lookup exercise")
    feedback.set_defaults(report_handler=_measure_lookup_feedback)
    feedback.add_argument("--smoke", action="store_true", help="exercise each path once without a sampling verdict")
    package_tests = commands.add_parser(
        "test-package", help="run package-owned native, proof replay and rejection cases",
    )
    package_tests.set_defaults(report_handler=_run_test_package)
    package_tests.add_argument("manifest", type=Path)
    selection = package_tests.add_mutually_exclusive_group()
    selection.add_argument("--case", action="append", default=[], help="select an exact case name")
    selection.add_argument("--save-baseline", type=Path, help="record a complete passing run for local selection")
    selection.add_argument("--affected", type=Path, help="select affected cases against a complete local baseline")
    package_tests.add_argument("--list", action="store_true", help="list selected cases without executing them")
    fields = commands.add_parser("inspect-fields", help="visit reified fields in declaration order")
    fields.set_defaults(report_handler=_run_inspect_fields)
    fields.add_argument("source", type=Path)
    fields.add_argument("type_id", help="qualified Module.Type name")
    fields.add_argument("--variant", help="required for a union")
    fields.add_argument("--requester-module", required=True, help="module whose visibility rules apply")
    codec = commands.add_parser(
        "derive-codec", help="reify a union descriptor and derive a bounded HoldFast codec hygienically",
    )
    codec.set_defaults(report_handler=_run_derive_codec)
    codec.add_argument("source", nargs="?", type=Path)
    codec.add_argument("type_name", nargs="?", help="union name or qualified Module.Type name")
    codec.add_argument("--wire-format", type=Path, help="JSON or TOML wire-format specification")
    codec.add_argument("--capacity", type=int, default=64, help="maximum bounded payload capacity (0..255)")
    codec.add_argument("--requester-module", help="enforces module privacy when distinct from the defining module")
    codec.add_argument("--emit-source", action="store_true", help="include generated HoldFast source in JSON output")
    codec.add_argument("--qualify", action="store_true", help="run the Q25cx frozen description protocol and C11/CompCert codec qualification")
    codec.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable (used with --qualify)")
    _add_rocq_opt_out(codec, help_text="skip Rocq / rocqchk theorem replay (used with --qualify)")
    math_inspection = commands.add_parser(
        "inspect-math", help="export or offline-verify versioned mathematical compiler inspection snapshots",
    )
    math_inspection.set_defaults(report_handler=_run_inspect_math)
    math_inspection.add_argument("source", type=Path)
    math_inspection.add_argument("--workspace", type=Path, help="locked workspace to inspect or recheck (requires --lock)")
    math_inspection.add_argument("--lock", type=Path, help="locked package lockfile")
    math_inspection.add_argument("--module", help="target module inside locked package")
    math_inspection.add_argument("--snapshot", type=Path, help="verify and query an exported snapshot JSON offline")
    math_inspection.add_argument("--gallina", type=Path, help="verify exact Gallina bytes and enable generated-origin queries")
    math_inspection.add_argument("--query", type=Path, help="bounded JSON query request")
    math_inspection.add_argument("--output", type=Path, help="atomically export the snapshot JSON")
    package_facts = commands.add_parser(
        "analyze-package-facts", help="derive and compare reachable public imports of a locked definition",
    )
    package_facts.set_defaults(report_handler=_run_analyze_package_facts)
    package_facts.add_argument("workspace", type=Path)
    package_facts.add_argument("lock", type=Path)
    package_facts.add_argument("module", help="module inside the locked closure")
    package_facts.add_argument("entry", help="public mathematical definition in the selected module")
    package_facts.add_argument("--against", nargs=2, type=Path, metavar=("WORKSPACE", "LOCK"),
                               help="compare with a second locked revision")
    package_facts.add_argument("--human", action="store_true",
                               help="show one checked path to each public import as a plain-text tree")
    package_facts.add_argument("--rule", default="reachable-import", help="registered recursive rule")
    package_facts.add_argument("--max-work", type=int, default=100_000, help="maximum edge visits per revision")
    clauses = commands.add_parser("diagnose-clauses", help="Inspect failed source obligations and untrusted witnesses")
    clauses.set_defaults(report_handler=_run_diagnose_clauses)
    clauses.add_argument("source", type=Path)
    clauses.add_argument("--format", choices=["json", "sarif"], default="json")
    clauses.add_argument("--schema", type=Path, help="validate the export against the pinned SARIF 2.1.0 schema")
    clauses.add_argument("--reader", type=Path, help="check independent import using pinned offline SARIF wheels")
    clauses.add_argument("--max-models", type=int, default=128, help="bounded scalar candidate count (0 to 1024)")
    clauses.add_argument("--smt", action="store_true", help="use Z3 for linear scalar counterexamples")
    diagnostic_session = commands.add_parser(
        "diagnose-session", help="run contextual hole, budget-residual, loan-conflict, and Rocq replay diagnostics",
    )
    diagnostic_session.set_defaults(report_handler=_run_diagnose_session)
    diagnostic_session.add_argument("source", nargs="?", type=Path)
    diagnostic_session.add_argument("--dependency", action="append", type=Path, default=[], help="imported module path (repeatable)")
    diagnostic_session.add_argument("--max-work", type=int, default=_DEFAULT_DIAGNOSTIC_MAX_WORK)
    _add_rocq_opt_out(diagnostic_session, "--no-replay", help_text="skip Rocq kernel audit of discharged obligations")
    diagnostic_session.add_argument("--synchronous-controls", action="store_true", help="check the first-release synchronous control boundary")
    diagnostic_qualification = diagnostic_session.add_mutually_exclusive_group()
    diagnostic_qualification.add_argument("--qualify", action="store_true", help="run the Q25au release-fixture diagnostic qualification gate")
    diagnostic_qualification.add_argument("--qualify-extensions", action="store_true", help="check source-bound graded, cell, effect and control diagnostics")
    modal = commands.add_parser("check-modal", help="check five-axis modal crossing and capture escape rules")
    modal.set_defaults(report_handler=_run_check_modal)
    modal.add_argument("--name", default="val")
    modal.add_argument("--shape", choices=("scalar", "immutable_flat", "mutable_ref", "capability"), default="scalar")
    modal.add_argument("--loan", choices=("in", "ref", "out", "owned"), default="in")
    modal.add_argument("--local", action="store_true")
    modal.add_argument("--spec", type=Path, help="optional JSON input specification")
    specialization = commands.add_parser("specialize-staged", help="check and specialize a 2LTT mode/effect-row template")
    specialization.set_defaults(report_handler=_run_specialize_staged)
    specialization.add_argument("--template", choices=("Get", "MapSlice"), default="Get")
    specialization.add_argument("--mode", choices=("in", "ref", "owned"), default="in")
    specialization.add_argument("--effect", action="append", default=["reads"])
    specialization.add_argument("--spec", type=Path, help="optional JSON input specification")
    quotient = commands.add_parser("check-quotient", help="check PER quotient respectfulness and Trocq transfer class")
    quotient.set_defaults(report_handler=_run_check_quotient)
    quotient.add_argument("--name", default="Mod2")
    quotient.add_argument("--witness-class", choices=("R0", "R1", "R2a", "R2b", "R3", "R4"), default="R4")
    quotient.add_argument("--missing-respect-proof", "--bad-respectful", action="store_true",
                          help="omit the proof that the operation respects the equivalence relation")
    quotient.add_argument("--spec", type=Path, help="optional JSON input specification")
    quotient.add_argument("--source", type=Path, help="optional HoldFast surface .hf quotient module to lower and replay")
    _add_rocq_opt_out(quotient, help_text="skip Rocq / rocqchk theorem replay (used with --source)")
    information_flow = commands.add_parser("check-ifc", help="check noninterference and constant-time leakage contracts")
    information_flow.set_defaults(report_handler=_run_check_ifc)
    information_flow.add_argument("--secret-branch", action="store_true",
                                  help="branch on a secret in the built-in example")
    information_flow.add_argument("--spec", type=Path, help="optional JSON input specification")
    information_flow.add_argument("--stateful", action="store_true", help="check a loop over two memory regions")
    information_flow.add_argument("--replay-rocq", action="store_true", help="audit structured lowering in Rocq and rocqchk")
    session = commands.add_parser("check-session", help="check CopyRingService choreography projection and linear exit")
    session.set_defaults(report_handler=_run_check_session)
    session.add_argument("--incomplete-trace", "--incomplete", action="store_true",
                         help="stop the built-in session trace after selecting cancellation")
    session.add_argument("--spec", type=Path, help="optional JSON input specification")
    resource_credits = commands.add_parser("check-credits", help="check linear and amortized credit conservation")
    resource_credits.set_defaults(report_handler=_run_check_credits)
    resource_credits.add_argument("--budget", type=int, default=4)
    resource_credits.add_argument("--spec", type=Path, help="optional JSON input specification")
    resource_credits.add_argument("--infer-potential", action="store_true", help="infer and kernel-check an affine potential from --spec")
    interaction_tree = commands.add_parser("check-itree", help="check cofixpoint-free copattern guardedness and simulate horizon")
    interaction_tree.set_defaults(report_handler=_run_check_itree)
    interaction_tree.add_argument("--fuel", type=int, default=4)
    interaction_tree.add_argument("--unguarded", action="store_true",
                                  help="recurse without first emitting an event")
    interaction_tree.add_argument("--spec", type=Path, help="optional JSON input specification")
    layout = commands.add_parser("check-layout", help="check declarative bitfield disjointness and CHERI granule alignment")
    layout.set_defaults(report_handler=_run_check_layout)
    layout.add_argument("--misaligned-capability", "--misaligned-cap", action="store_true",
                        help="place the built-in 128-bit capability at bit offset 64")
    layout.add_argument("--spec", type=Path, help="optional JSON input specification")
    slotted_egraph = commands.add_parser("saturate-slotted", help="run binder-aware slotted e-graph alpha/beta saturation")
    slotted_egraph.set_defaults(report_handler=_run_saturate_slotted)
    slotted_egraph.add_argument("--spec", type=Path, help="optional JSON input specification")
    comparison = commands.add_parser("check-rocq4all", help="compare the locked map replay with offline Rocq4All")
    comparison.set_defaults(report_handler=_run_check_rocq4all)
    comparison.add_argument("--runtime", type=Path, required=True, help="directory with pinned worker.js and checker.wasm")
    comparison.add_argument("--output", type=Path, help="retain comparison inputs and results in a new directory")
    maps = commands.add_parser("check-map-replay", help="replay locked map and roster proofs with both kernels")
    maps.set_defaults(report_handler=_run_check_map_replay)
    maps.add_argument("--measure", action="store_true", help="check frozen MiniCIC work budgets and measure serial replay")
    maps.add_argument("--output", type=Path, help="retain both locks and checked proof units in a new directory")
    minicic = commands.add_parser("check-minicic", help="independently verify a minimal-CIC Gallina file")
    minicic.set_defaults(report_handler=_run_check_minicic)
    minicic.add_argument("source", type=Path)
    minicic.add_argument("--dependency", type=Path, action="append", default=[], help="local Gallina dependency unit")
    minicic.add_argument("--dual", action="store_true", help="also compile and audit the exact closure in Rocq")
    minicic.add_argument("--jobs", type=int, default=1, help="check independent definitions in parallel")
    reduction = minicic.add_mutually_exclusive_group()
    reduction.add_argument("--reference", action="store_true", help="use uncached ordinary reduction")
    reduction.add_argument("--shadow", action="store_true", help="recheck each shortcut against ordinary reduction")
    mutation = commands.add_parser(
        "check-package-mutation", help="replay typed mutations of the frozen dispatch package",
    )
    mutation.set_defaults(report_handler=_run_check_package_mutation)
    mutation.add_argument("--replay-equivalence", type=Path, help="recheck the witness in an earlier trial report")
    guard_mutation = commands.add_parser(
        "check-guard-mutation",
        help="mutate cataloged soundness and policy guards and verify 100%% kill rate",
    )
    guard_mutation.set_defaults(report_handler=_run_check_guard_mutation)
    guard_mutation.add_argument("--suite", choices=("all", "python", "rocq"), default="all")
    guard_mutation.add_argument("--catalog", type=Path, help="optional TOML guard catalog")
    tripwires = commands.add_parser(
        "check-tripwires",
        help="validate Phase-0 soundness tripwires or verify Phase-1 cleanup",
    )
    tripwires.set_defaults(report_handler=_run_check_tripwires)
    tripwires.add_argument("--mode", choices=("tree", "phase1-cleanup"), default="tree")
    tripwires.add_argument("--resolved-bug", help="resolved bug ID for phase1-cleanup verification")
    tripwires.add_argument("--test-ref", type=Path, help="flipped regression test file for phase1-cleanup")
    redteam = commands.add_parser(
        "redteam",
        help="run adversarial red-teaming scenarios against HoldFast verification gates",
    )
    redteam.set_defaults(report_handler=_run_redteam)
    redteam.add_argument("--list-scenarios", action="store_true", help="list built-in red-team scenarios")
    redteam.add_argument("--self-test", action="store_true", help="run built-in adversarial probe submissions")
    redteam.add_argument("--no-toolchain", action="store_true", help="skip parser/elaborator probes in --self-test")
    redteam.add_argument("--scenario", help="scenario ID to evaluate")
    redteam.add_argument("--submission-dir", type=Path, help="untrusted submission directory")
    redteam.add_argument("--sandbox", choices=("auto", "require", "off"), default="auto")
    statement = commands.add_parser(
        "statement",
        help="render or diff verification statements with field-level provenance",
    )
    statement.add_argument("--receipt", type=Path, help="primary verification receipt JSON")
    statement.add_argument("--spec-closure", type=Path, help="optional golden spec closure JSON")
    statement.add_argument("--obligations", type=Path, help="optional obligations ledger JSON")
    statement.add_argument("--dual-kernel", type=Path, help="optional dual-kernel replay JSON")
    statement.add_argument("--unbound-notes", type=Path, help="optional unbound human/reviewer notes file")
    statement.add_argument("--passive", action="store_true", help="allow rendering tainted or failed receipts")
    statement.add_argument("--diff", action="store_true", help="diff two rendered verification statement JSON files")
    statement.add_argument("--base", type=Path, help="baseline statement JSON (used with --diff)")
    statement.add_argument("--head", type=Path, help="candidate statement JSON (used with --diff)")
    statement.add_argument("--no-regressions", action="store_true", help="exit 1 if --diff finds regressions")
    statement.add_argument("--format", choices=("json", "markdown"), default="json")
    obligations = commands.add_parser(
        "obligations",
        help="build a per-declaration evidence ledger and optionally ratchet against a baseline",
    )
    obligations.add_argument("--scope", required=True, help="logical package or crate scope identifier")
    obligations.add_argument("--source", type=Path, action="append", default=[], help="HoldFast source file (repeatable)")
    obligations.add_argument("--receipt", type=Path, action="append", default=[], help="assurance/replay JSON receipt (repeatable)")
    obligations.add_argument("--audit-assumptions", action="store_true", help="downgrade conditional proofs to assumed")
    obligations.add_argument("--format", choices=("json", "text"), default="json")
    obligations.add_argument("--ratchet", type=Path, help="baseline obligations JSON file to guard against regressions")
    theory = commands.add_parser("check-source-theory", help="replay source rules and their independent statements")
    theory.set_defaults(report_handler=_run_source_theory)
    theory.add_argument("--section", choices=("typing", "safety", "loans", "contracts", "arithmetic", "machines"))
    theory.add_argument("--check", type=Path, help="require the same inputs and statements as a previous report")
    core_soundness = commands.add_parser(
        "check-core-soundness", help="check synchronous core judgments and inline proof isolation",
    )
    core_soundness.set_defaults(report_handler=_run_check_core_soundness)
    core_input = core_soundness.add_mutually_exclusive_group()
    core_input.add_argument("--spec", type=Path, help="optional JSON input specification")
    core_input.add_argument("--packet-validator", action="store_true", help="replay the abstract packet exit models in Rocq")
    repair_trial = commands.add_parser(
        "run-repair-trial", help="run PrepareAndInspect positive oracle, negative neighbors, and 3-scenario repair trial",
    )
    repair_trial.set_defaults(report_handler=_run_repair_trial)
    repair_trial.add_argument("--spec", type=Path, help="optional JSON input specification")
    repair_trial.add_argument("--replay-rocq", action="store_true", help="compile and audit scenario proofs in Rocq")
    handlers = commands.add_parser(
        "check-handlers", help="check handler capture, one-shot disposal, incarnation, and async cancellation laws",
    )
    handlers.set_defaults(report_handler=_run_check_handlers)
    handler_input = handlers.add_mutually_exclusive_group()
    handler_input.add_argument("--spec", type=Path, help="optional JSON input specification")
    handler_input.add_argument("--progress", type=Path, help="prove checkpoint progress over a bounded reaction graph")
    handler_input.add_argument("--choice", type=Path, help="replay graded snapshot callbacks and frame usage in Rocq")
    handler_input.add_argument("--choice-source", type=Path, help="check and lower a closed graded choice client")
    handler_input.add_argument("--request-source", type=Path, help="replay a bounded helper and child through C11")
    cells = commands.add_parser(
        "check-cells", help="check interior-mutability cell, borrow, snapshot, share, and CountCell laws",
    )
    cells.set_defaults(report_handler=_run_check_cells)
    cells_input = cells.add_mutually_exclusive_group()
    cells_input.add_argument("--spec", type=Path, help="optional JSON input specification")
    cells_input.add_argument("--source", type=Path, help="check a closed scoped byte or two-byte record cell client in Rocq")
    cells.add_argument("--max-readers", type=int, help="reader capacity for --source (0 through 32)")
    rain = commands.add_parser(
        "check-hosted-rain", help="qualify the rain gauge ABI, retained callbacks and HTTP application",
    )
    rain.set_defaults(report_handler=_run_check_hosted_rain)
    rain.add_argument("--node", required=True, type=Path, help="pinned Linux ARM64 Node.js from its release tree")
    rain_runs = rain.add_mutually_exclusive_group()
    rain_runs.add_argument("--measure", type=Path, help="run 30 HTTP pairs and separately publish raw samples and ratios")
    rain_runs.add_argument("--maintenance", type=Path, help="compare recovery and repairs over five alternating pairs")
    rain_receipt = rain.add_mutually_exclusive_group()
    rain_receipt.add_argument("--output", type=Path, help="publish the qualification receipt")
    rain_receipt.add_argument("--check", type=Path, help="require an unchanged qualification receipt")
    pool = commands.add_parser(
        "check-pool", help="check explicit bounded-pool allocation, quiescence, and checkpoint reclamation",
    )
    pool.set_defaults(report_handler=_run_check_pool)
    pool.add_argument("--spec", type=Path, help="optional JSON input specification")
    pool.add_argument("--replay-rocq", "--rocq", action="store_true", help="compile and audit trace proofs in Rocq")
    primitives = commands.add_parser(
        "check-primitives",
        help="qualify represented scalar, UTF-8, TextBuilder, IFormat, and WordCount laws",
    )
    primitives.set_defaults(report_handler=_run_check_primitives)
    _add_rocq_opt_out(primitives)
    primitives.add_argument("--output", type=Path, help="atomically publish JSON report to a regular file")
    ownership = commands.add_parser(
        "check-ownership",
        help="qualify represented sequence, Slots, bounded iteration, and relocation laws",
    )
    ownership.set_defaults(report_handler=_run_check_ownership)
    _add_rocq_opt_out(ownership)
    ownership.add_argument("--output", type=Path, help="atomically publish JSON report to a regular file")
    lower_sync = commands.add_parser(
        "lower-sync",
        help="lower a checked synchronous module to freestanding C11/Clight with receipts",
    )
    lower_sync.set_defaults(report_handler=_run_lower_sync)
    lower_sync.add_argument("source", type=Path, help="HoldFast synchronous source file")
    lower_sync.add_argument("--output", type=Path, help="atomically write lowered C11 output")
    lower_sync.add_argument("--receipt", type=Path, help="atomically write schema-1 lowering receipt JSON")
    lower_sync.add_argument("--ccomp", type=Path, help="optional CHERI-CompCert ccomp executable")
    copy_service = commands.add_parser(
        "qualify-copy-service",
        help="qualify Q25bb copy-service Rocq laws, C11/CompCert ABI replay, fault controls, and evolution",
    )
    copy_service.set_defaults(report_handler=_run_qualify_copy_service)
    copy_service.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(copy_service, "--skip-rocq")
    two_phase_lowering = commands.add_parser(
        "check-two-phase-lowering",
        help="qualify Q25cd two-phase receiver lowering with Rocq proofs and C11/CompCert execution",
    )
    two_phase_lowering.set_defaults(report_handler=_run_check_two_phase_lowering)
    two_phase_lowering.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(two_phase_lowering)
    release_effects = commands.add_parser(
        "check-release-effects",
        help="qualify Q25em/Q25ey mandatory release effects and checked correspondence",
    )
    release_effects.set_defaults(report_handler=_run_check_release_effects)
    release_effects.add_argument("workspace", nargs="?", type=Path, metavar="WORKSPACE", help="locked package workspace")
    release_effects.add_argument("lock", nargs="?", type=Path, metavar="LOCK", help="package lock file")
    release_effects.add_argument("--receipt", type=Path, help="recheck a retained receipt against WORKSPACE and LOCK")
    release_effects.add_argument("--bundle", type=Path, help="publish the replayed Gallina bundle and effect receipt")
    _add_rocq_opt_out(release_effects)
    emit_sync_dwarf = commands.add_parser(
        "emit-sync-dwarf",
        help="emit and verify an ELF64 RISC-V DWARF v4 sidecar for general synchronous lowering",
    )
    emit_sync_dwarf.set_defaults(report_handler=_run_emit_sync_dwarf)
    emit_sync_dwarf.add_argument("source", type=Path, help="HoldFast synchronous source file")
    emit_sync_dwarf.add_argument("--output", required=True, type=Path, help="destination bundle directory")
    emit_sync_dwarf.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    verify_sync_dwarf = commands.add_parser(
        "verify-sync-dwarf", help="replay checked lowering against a retained synchronous DWARF mapping control",
    )
    verify_sync_dwarf.set_defaults(report_handler=_run_verify_sync_dwarf)
    verify_sync_dwarf.add_argument("source", type=Path, help="original HoldFast source file")
    verify_sync_dwarf.add_argument("directory", type=Path, help="retained debug bundle directory")
    verification = commands.add_parser("inspect-verification", help="explain the copy-service SlotIndex mask and guard")
    verification.set_defaults(report_handler=_run_inspect_verification)
    verification.add_argument("source", type=Path)
    verification.add_argument("--stage0-rule", choices=("StageSpecialize.mask_lt",),
                              help="replay the selected bounds rewrite and all copy-service calls")
    verification.add_argument("--check-stage0", type=Path, help="recheck a prior inspection's Stage 0 certificate")
    _add_rocq_opt_out(verification, "--no-replay", help_text="leave the bound and redundancy unresolved")
    inspect_lowering = commands.add_parser(
        "inspect-lowering",
        help="export or offline-verify a lowering inspection snapshot for a synchronous module",
    )
    inspect_lowering.set_defaults(report_handler=_run_inspect_lowering)
    inspect_lowering.add_argument("source", type=Path, help="HoldFast synchronous source file")
    inspect_lowering.add_argument("--output", type=Path, help="atomically export lowering snapshot JSON")
    inspect_lowering.add_argument("--snapshot", type=Path, help="verify a retained snapshot JSON offline with --c-source")
    inspect_lowering.add_argument("--c-source", type=Path, help="exact lowered C file for offline verification with --snapshot")
    inspect_lowering.add_argument("--query-json", help="bounded JSON query object string or path to JSON file")
    diff_lowering = commands.add_parser("diff-lowering", help="compare two verified C11/Clight snapshots offline")
    diff_lowering.set_defaults(report_handler=_run_diff_lowering)
    for side in ("--base", "--head"):
        diff_lowering.add_argument(side, type=Path, nargs=3, required=True, metavar=("SOURCE", "SNAPSHOT", "C"))
    frontend_correspondence = commands.add_parser(
        "check-frontend-correspondence",
        help="qualify Q25at checked synchronous frontend correspondence across Rocq, modules, and C11",
    )
    frontend_correspondence.set_defaults(report_handler=_run_check_frontend_correspondence)
    frontend_correspondence.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(frontend_correspondence)
    ownership_loops = commands.add_parser(
        "check-ownership-loops",
        help="check bounded worker and publication transfers against Rocq and C11 call traces",
    )
    ownership_loops.set_defaults(report_handler=_run_check_ownership_loops)
    ownership_loops.add_argument("source", nargs="?", type=Path, help="source with Work and Publish clients")
    lending_loops = commands.add_parser(
        "check-lending-loops",
        help="qualify Q25fa carried-loan and lending-loop lowering with Rocq and C11/CompCert",
    )
    lending_loops.set_defaults(report_handler=_run_check_lending_loops)
    lending_loops.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(lending_loops)
    graded_erasure = commands.add_parser(
        "check-graded-erasure",
        help="qualify Q25be graded lowering and erasure with Rocq and C11/CompCert",
    )
    graded_erasure.set_defaults(report_handler=_run_check_graded_erasure)
    graded_erasure.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(graded_erasure)
    graded_core = commands.add_parser(
        "check-graded-core",
        help="qualify Q25fd mechanized graded core closure, clean-tree Rocq audit, and prior-work comparison",
    )
    graded_core.set_defaults(report_handler=_run_check_graded_core)
    graded_core.add_argument(
        "--shadow-audit",
        type=Path,
        metavar="DIR",
        help="measure static Rocq audit reuse predictions against real verdicts in DIR",
    )
    _add_rocq_opt_out(graded_core)
    graded_core.add_argument("--full-tree", action="store_true", help="compile and rocqchk-audit every tracked tools/rocq/*.v unit from a clean tree")
    hygiene = commands.add_parser(
        "check-hygiene",
        help="qualify Q25cy hygienic typed construction, dependent telescopes, exit obligations, and receipt verification",
    )
    hygiene.set_defaults(report_handler=_run_check_hygiene)
    _add_rocq_opt_out(hygiene)
    proof_transfer = commands.add_parser(
        "run-proof-transfer-trial",
        help="run Q25cg bounded CoqEAL/Trocq vs native representation-proof transfer comparison",
    )
    proof_transfer.set_defaults(report_handler=_run_proof_transfer_trial)
    _add_rocq_opt_out(proof_transfer)
    proof_harness = commands.add_parser(
        "proof-harness",
        help="run Q25fp agentic Rocq proof-engineering harness qualification or stdio MCP server",
    )
    proof_harness.set_defaults(report_handler=_run_proof_harness)
    harness_mode = proof_harness.add_mutually_exclusive_group()
    harness_mode.add_argument(
        "--qualify",
        action="store_true",
        help="run the Q25fp ProofCoder-style continuous-reasoning, golfing, and adversarial refusal gate",
    )
    harness_mode.add_argument(
        "--serve-mcp",
        action="store_true",
        help="serve HoldFast proof-harness tools over JSON-RPC 2.0 stdio MCP",
    )
    _add_rocq_opt_out(proof_harness)
    proof_harness.add_argument("--proof-package", nargs=3, type=Path, metavar=("WORKSPACE", "LOCK", "SOURCE"),
                               help="bind MCP proof probes to one locked mathematical module")
    smt_trial = commands.add_parser(
        "smt-trial",
        help="run Q25fe clean-room reflective SMT certificate checker trial or replay a retained bundle",
    )
    smt_trial.set_defaults(report_handler=_run_smt_trial)
    smt_mode = smt_trial.add_mutually_exclusive_group()
    smt_mode.add_argument(
        "--qualify",
        action="store_true",
        help="run the Q25fe reflective SMT trial, negative controls, and Rocq replay",
    )
    smt_mode.add_argument(
        "--verify-bundle", "--replay",
        type=Path, metavar="FILE",
        help="replay a retained schema-1 SMT certificate bundle with search strictly off",
    )
    _add_rocq_opt_out(smt_trial)
    smt_trial.add_argument(
        "--smt-bin-dir",
        type=Path,
        default=None,
        help="directory containing pinned external SMT tools (cvc5, carcara, ethos, z3)",
    )
    packet_source = commands.add_parser(
        "check-packet-source-core",
        help="qualify Q25at authored packet validator core extraction, Rocq binding, and negative controls",
    )
    packet_source.set_defaults(report_handler=_run_check_packet_source_core)
    _add_rocq_opt_out(packet_source)
    search = commands.add_parser("check-find-byte", help="check bounded scalar and SIMD search on AArch64 Linux")
    search.set_defaults(report_handler=_run_check_find_byte)
    scan = commands.add_parser("check-streaming-scan", help="check generated checksum schedules and C11 worker joins")
    scan.add_argument("--measure", action="store_true", help="also sample forced and automatic host routes")
    scan.set_defaults(report_handler=_run_check_streaming_scan)
    rust = commands.add_parser("check-packet-rust", help="check the safe Rust packet binding on AArch64 Linux")
    rust.add_argument("--receipt", type=Path, help="bind the trial to this local compiler-backed first-slice receipt")
    rust.set_defaults(report_handler=_run_check_packet_rust)
    for name, handler, description in (
        ("check-packet-clight", _run_check_packet_clight,
         "check Q39 typed sites and replay the packet sums, guards and read offset in Clight"),
        ("check-packet-representation", _run_check_packet_representation,
         "compare internal Q39 Clight annotations and replay the packet memory proofs"),
        ("check-packet-read", _run_check_packet_representation,
         "bind the Q39 checksum call and replay its conditional Clight execution"),
        ("check-packet-caller", _run_check_packet_representation,
         "replay the guarded Q39 checksum read from descriptor stores through the caller's byte cast"),
        ("check-packet-loop", _run_check_packet_representation,
         "replay the complete Q39 checksum function from its internal call to its source-specified result"),
        ("check-packet-decision", _run_check_packet_representation,
         "replay the validator's Q39 checksum arguments, call and rejection decision against the source exit"),
        ("check-packet-header", _run_check_packet_representation,
         "replay all five conditional Q39 validator returns, destination bytes and returned view"),
        ("check-packet-instance", _run_check_packet_representation,
         "replay all five returns with the typed packet operations instantiated in Q39 Clight"),
    ):
        packet_clight = commands.add_parser(name, help=description)
        packet_clight.set_defaults(report_handler=handler)
        packet_clight.add_argument("receipt", type=Path, help="first-slice receipt or portable packet bundle")
        packet_clight.add_argument("--ccomp", type=Path, required=True, help="Q39 executable beside the compiler proof sources")
    packet_audit = commands.add_parser(
        "audit-packet-entry",
        help="run Q25ap/Q25aq protected-entry exclusion audit across Rocq, ELF symtab, scalar profile, and Sail",
    )
    packet_audit.set_defaults(report_handler=_run_audit_packet_entry)
    packet_audit.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    packet_audit.add_argument("--simulator", type=Path, help="optional FreeHold sail_riscv_sim executable")
    packet_audit.add_argument("--profile", type=Path, help="optional FreeHold profile JSON")
    packet_audit.add_argument("--all-branches", action="store_true",
                              help="exercise every guard refusal branch with the typed compiler and Sail")
    _add_rocq_opt_out(packet_audit)
    secret_tag = commands.add_parser(
        "check-secret-tag",
        help="qualify Q25ek constant-time authentication tag verification, trace equivalence, and zeroization",
    )
    secret_tag.set_defaults(report_handler=_run_check_secret_tag)
    secret_tag.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(secret_tag, "--skip-rocq")
    rv_search = commands.add_parser("check-find-rv64", help="replay a bounded scalar search in CHERI-RISC-V Sail")
    rv_search.set_defaults(report_handler=_run_check_find_rv64)
    rv_search.add_argument("--simulator", type=Path, help="FreeHold sail_riscv_sim executable")
    rv_search.add_argument("--profile", type=Path, help="matching FreeHold Sail configuration")
    arena_trial = commands.add_parser(
        "check-arena-trial",
        help="qualify Q25bs fixed-capacity bump arena and async device-grant lifecycle trial",
    )
    arena_trial.set_defaults(report_handler=_run_check_arena_trial)
    arena_trial.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(arena_trial)
    opaque_loans = commands.add_parser(
        "check-opaque-loans",
        help="compare independent and joint summaries derived from locked paired-view packages",
    )
    opaque_loans.set_defaults(report_handler=_run_check_opaque_loans)
    _add_rocq_opt_out(opaque_loans)
    emit_native_ir = commands.add_parser(
        "emit-native-ir",
        help="emit Stage-0 schema 2 JSON with module constants and executable constructor arms",
    )
    emit_native_ir.set_defaults(report_handler=_run_emit_native_ir)
    emit_native_ir.add_argument("source", type=Path)
    native_ir = commands.add_parser(
        "check-native-ir",
        help="qualify Q25dd Stage-0 explicit-memory capability IR, 9-family census, and Rocq proofs",
    )
    native_ir.set_defaults(report_handler=_run_check_native_ir)
    native_ir.add_argument("--frames-output", type=Path, metavar="FILE",
                           help="save the checked Rocq frame input for --packet or --service")
    native_checks = native_ir.add_mutually_exclusive_group()
    native_checks.add_argument("--no-rocq", dest="replay_rocq", action="store_false",
                               help="skip Rocq and rocqchk theorem replay")
    native_checks.add_argument("--slots", action="store_true", help="replay schema 2 copy-service slot frames in Rocq")
    native_checks.add_argument("--packet", action="store_true", help="replay the schema 2 packet validator in Rocq")
    native_checks.add_argument("--payload", action="store_true", help="replay both schema 2 staging transfers in Rocq")
    native_checks.add_argument("--service", action="store_true", help="replay the live ID scan and service paths in Rocq")
    optimize_native_ir = commands.add_parser(
        "optimize-native-ir",
        help="run verified NativeStage0Opt passes on a Stage-0 schema 2 IR export",
    )
    optimize_native_ir.set_defaults(report_handler=_run_optimize_native_ir)
    optimize_native_ir.add_argument("source", type=Path)
    native_optimization = commands.add_parser(
        "check-native-opt",
        help="qualify verified NativeStage0Opt IR passes with Rocq / rocqchk proofs and controls",
    )
    native_optimization.set_defaults(report_handler=_run_check_native_opt)
    _add_rocq_opt_out(native_optimization)
    extension_clients = commands.add_parser(
        "check-extension-clients",
        help="qualify Q25bg handler embedding, Q25bi scalar-counter MUT-CLIENT, and Q25bl cell protocols locally",
    )
    extension_clients.set_defaults(report_handler=_run_check_extension_clients)
    extension_clients.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable")
    _add_rocq_opt_out(extension_clients)
    reference = commands.add_parser("build-reference", help="build the offline library reference and search index")
    reference.set_defaults(report_handler=_run_build_reference)
    reference.add_argument("output", metavar="OUTPUT", type=Path, help="new directory for the reference and examples")
    reference.add_argument("--replay-rocq", action="store_true", help="also check the proof units with Rocq and rocqchk")
    release_closure = commands.add_parser(
        "qualify-release-closure",
        help="qualify Q25bc deterministic offline release closure build, verification, and negative controls",
    )
    release_closure.set_defaults(report_handler=_run_qualify_release_closure)
    closure_dir = release_closure.add_mutually_exclusive_group()
    closure_dir.add_argument("--output", type=Path, help="publish the verified release closure bundle")
    closure_dir.add_argument("--verify", type=Path, help="verify the bundle and cold-replay its package claims")
    _add_rocq_opt_out(release_closure)
    maintenance_rehearsal = commands.add_parser(
        "rehearse-maintenance",
        help="rehearse Q25bd supported-release upgrade, cache invalidation, advisory triage, and rollback",
    )
    maintenance_rehearsal.set_defaults(report_handler=_run_rehearse_maintenance)
    _add_rocq_opt_out(maintenance_rehearsal)
    pilot = commands.add_parser(
        "prepare-freehold", help="replay the FreeHold pilot and publish a portable handoff with review evidence",
    )
    pilot.set_defaults(report_handler=_run_prepare_freehold)
    pilot.add_argument("--ccomp", type=Path, required=True, help="reviewed Q39 compiler")
    pilot.add_argument("--output", type=Path, required=True, help="new directory for the verified bundle and reports")
    pilot.add_argument("--base", help="list changed inputs since this full HoldFast commit ID")
    pilot.add_argument("--with-replays", action="store_true",
                       help="publish review/ with sibling Q39 instance and protected history reports (requires --base)")
    handoff = commands.add_parser(
        "freehold-handoff",
        help="build or strictly verify a Q25ar schema-1 FreeHold readiness handoff manifest",
    )
    handoff.set_defaults(report_handler=_run_freehold_handoff)
    handoff.add_argument("--output", type=Path, help="atomically write schema-1 handoff manifest JSON")
    handoff.add_argument("--verify", type=Path, help="verify a producer manifest or portable handoff directory")
    handoff.add_argument(
        "--export-bundle",
        type=Path,
        metavar="NEW_DIRECTORY",
        help="publish the verified manifest with its original packet evidence",
    )
    handoff.add_argument("--ccomp", type=Path, help="optional FreeHold ccomp executable to bind")
    handoff.add_argument("--simulator", type=Path, help="optional FreeHold Sail simulator executable to bind")
    handoff.add_argument("--profile", type=Path, help="optional FreeHold Sail JSON profile to bind")
    handoff.add_argument("--packet-receipt", type=Path, help="bind a compiler-backed first-slice replay receipt")
    handoff.add_argument(
        "--protected-entry-report", type=Path,
        help="bind a retained protected entry report to the compiler-backed packet replay",
    )
    handoff.add_argument("--live", action="store_true", help="run live local producer checks while building")
    _add_rocq_opt_out(handoff, help_text="skip Rocq replay during --live checks")
    emit_dwarf = commands.add_parser(
        "emit-dwarf", help="emit and verify an exact-image DWARF v4 debug sidecar for a packet control",
    )
    emit_dwarf.set_defaults(report_handler=_run_emit_dwarf)
    emit_dwarf.add_argument("--control", choices=_SIMULATOR_CONTROLS, default="pass")
    emit_dwarf.add_argument("--output", required=True, type=Path, help="destination bundle directory")
    emit_dwarf.add_argument("--simulator", type=Path, help="optional Sail executable to verify control execution")
    emit_dwarf.add_argument("--profile", type=Path, help="matching Sail JSON profile")
    verify_dwarf = commands.add_parser(
        "verify-dwarf", help="verify an exact-image DWARF v4 sidecar and manifest against an executable ELF",
    )
    verify_dwarf.set_defaults(report_handler=_run_verify_dwarf)
    verify_dwarf.add_argument("sidecar", type=Path)
    verify_dwarf.add_argument("manifest", type=Path)
    verify_dwarf.add_argument("executable", type=Path)
    verify_dwarf.add_argument("--readelf", type=Path, help="optional explicit readelf executable")
    commands.add_parser("dap", help="serve read-only Debug Adapter Protocol over Sail and DWARF sidecars")
    dap_clients = commands.add_parser("qualify-dap-clients", help="qualify pinned Neovim and Emacs packet debugger clients")
    dap_clients.add_argument("--simulator", type=Path, required=True, help="local Sail executable")
    dap_clients.add_argument("--profile", type=Path, required=True, help="matching Sail JSON profile")
    lock_package = commands.add_parser("lock-package", help="lock an offline mathematical package and its declared inputs")
    lock_package.add_argument("workspace", type=Path)
    lock_package.add_argument("name")
    lock_package.add_argument("revision")
    lock_package.add_argument("--output", required=True, type=Path, help="destination lockfile")
    freehold_interfaces = commands.add_parser("check-freehold-interfaces", help="compare the locked FreeHold export with the copy service and replay interface laws")
    freehold_interfaces.add_argument("workspace", type=Path)
    freehold_interfaces.add_argument("lock", type=Path)
    scip_index = commands.add_parser("scip", help="index a locked mathematical package for offline navigation")
    scip_index.add_argument("workspace", type=Path)
    scip_index.add_argument("lock", type=Path)
    scip_index.add_argument("--output", required=True, type=Path, help="new bundle directory")
    verify_scip = commands.add_parser("scip-check", help="verify a SCIP bundle against the current package")
    verify_scip.add_argument("workspace", type=Path)
    verify_scip.add_argument("lock", type=Path)
    verify_scip.add_argument("directory", type=Path)
    verify_scip.add_argument("--require-complete", action="store_true", help="require coverage for authored reference absence")
    build_package = commands.add_parser("build-package", help="check a locked module graph and optionally publish its Gallina bundle")
    build_package.add_argument("workspace", type=Path)
    build_package.add_argument("lock", type=Path)
    build_package.add_argument("--output", type=Path, help="atomically publish the generated module bundle")
    build_package.add_argument("--linked-proofs", action="store_true", help="emit one Gallina file per module with shared support")
    build_package.add_argument("--borrow-origins", action="store_true", help="include observed return loans by source exit")
    build_package.add_argument("--explain", action="store_true",
                               help="show the failing statement, clause kind and available imported requirement")
    commands.add_parser("qualify-bsp-client", help="check the locked build graph in the pinned Neovim BSP client")
    scip_reader = commands.add_parser("qualify-scip-reader", help="query two locked package revisions in the pinned offline SCIP reader")
    scip_reader.add_argument("reader", type=Path, help="upstream v0.10.0 Linux ARM64 scip executable")
    bsp_server = commands.add_parser("bsp", help="serve the locked package graph over BSP 2.1.1 stdio")
    bsp_server.add_argument("workspace", type=Path)
    bsp_server.add_argument("locks", type=Path, nargs="+", metavar="LOCK")
    commands.add_parser("migration", help="compare pure parser outputs against independent fixtures")
    commands.add_parser("check-native-parser", help="compare the HoldFast pure grammar and surface index with Menhir")
    native_parser = commands.add_parser("parse-native", help="run the experimental HoldFast-authored parser")
    native_parser.add_argument("source", type=Path)
    native_parser.add_argument("--surface-index", action="store_true",
                               help="index surface tokens, imports, declaration signatures and typed local bindings")
    syntax_campaigns = commands.add_parser(
        "syntax-campaigns",
        help="qualify Menhir-generated syntax campaigns and independent AST/span oracles",
    )
    syntax_campaigns.add_argument(
        "--seed-start",
        type=int,
        default=_DEFAULT_SYNTAX_SEED_START,
        help="starting seed for Menhir --random-sentence generation",
    )
    syntax_campaigns.add_argument(
        "--count",
        type=int,
        default=_DEFAULT_SYNTAX_CAMPAIGN_COUNT,
        help="number of deterministic sentences to generate",
    )
    syntax_campaigns.add_argument(
        "--goal-length",
        type=int,
        default=_DEFAULT_SYNTAX_GOAL_LENGTH,
        help="goal sentence length passed to Menhir --random-sentence-length",
    )
    commands.add_parser("elaborate-qualify", help="replay pure and mathematical elaboration through the locked kernel")
    first_slice = commands.add_parser(
        "first-slice",
        help="replay packet-validator source proofs in Rocq and assembly controls in Sail",
    )
    first_slice.add_argument("--ccomp", type=Path, help="require compiler replay with this FreeHold typed ccomp")
    first_slice.add_argument("--trace", action="store_true", help="retain a bounded packet compiler timeline alongside the receipt")
    protected = commands.add_parser(
        "packet-protected-entry", help="run the compiled development packet entry with a bounded Sail caller",
    )
    protected.add_argument("--ccomp", type=Path, required=True, help="the contained FreeHold typed ccomp")
    histories = protected.add_mutually_exclusive_group()
    histories.add_argument("--all-exits", action="store_true",
                           help="check every protected validator exit and replay the observed stores in Rocq")
    histories.add_argument("--verify-histories", type=Path, metavar="REPORT",
                           help="recompile the validator and recheck retained all-exit traces and proofs")
    costs = commands.add_parser("packet-costs", help="compare source operations with instrumented packet walkthrough runs")
    costs.set_defaults(report_handler=_run_packet_costs)
    costs.add_argument("--source", type=Path, default=Path(_FIRST_SLICE_EXAMPLE))
    costs.add_argument("--path", choices=("short-header", "bad-checksum", "success", "successive"))
    costs.add_argument("--operation", help="select one operation id from the full report, such as payload-copy")
    budget = costs.add_mutually_exclusive_group()
    budget.add_argument("--save-baseline", type=Path, metavar="FILE", help="retain a complete packet cost report")
    budget.add_argument("--ratchet", type=Path, metavar="FILE", help="reject increases over a complete packet cost report")
    packet = commands.add_parser("packet-example", help="run a packet through the validator and display the destination bytes")
    packet.add_argument("packet", type=_packet_bytes, metavar="HEX", help="up to eight hexadecimal bytes")
    packet.add_argument("--source", type=Path, default=Path(_FIRST_SLICE_EXAMPLE), help="validator source to elaborate and run")
    packet.add_argument("--compile-commands", type=Path, metavar="NEW_DIRECTORY",
                        help="retain the actual C build and compilation database in a new directory")
    database = commands.add_parser("qualify-compile-commands", help="check actual C bridge commands in pinned clang-scan-deps")
    database.add_argument("scanner", type=Path)
    bindings = commands.add_parser(
        "first-slice-bindings", help="check retained first-slice identities without proof replay or admission",
    )
    bindings.add_argument("receipt", type=Path, help="producer receipt JSON or a portable packet directory")
    bindings.set_defaults(report_handler=_run_first_slice_bindings)
    bindings.add_argument(
        "--export-bundle",
        type=Path,
        metavar="NEW_DIRECTORY",
        help="publish the verified producer receipt and its retained files",
    )
    bindings.add_argument("--ccomp", type=Path, help="select the consumer compiler when checking a portable packet")
    elaborate = commands.add_parser(
        "elaborate", help="emit unqualified Gallina for the bounded generic/dependent mathematical fragment",
        description="Elaborate the supported mathematical fragment and emit Gallina. "
                    "Run kernel replay separately to check emitted proof terms. "
                    "The elaborator reports unsupported constructs and refuses unresolved holes.")
    elaborate.add_argument("source", type=Path)
    elaborate.add_argument("--format", choices=("off", "check", "write"), default="off",
                           help="explicitly check or write canonical mathematical layout before emission")
    elaborate.add_argument("--output", type=Path,
                           help="atomically replace a file in an existing directory")
    elaborate.add_argument("--allow", action="append", choices=MATHEMATICAL_LINT_CODES, default=[],
                           help="suppress an advisory mathematical lint (repeatable)")
    elaborate.add_argument("--deny", action="append", choices=MATHEMATICAL_LINT_CODES, default=[],
                           help="make an advisory mathematical lint an error (repeatable)")
    elaborate.add_argument("--warn", action="append", choices=sorted(OPT_IN_MATHEMATICAL_LINTS), default=[],
                           help="enable an opt-in mathematical lint (repeatable)")
    elaborate.add_argument("--infer-grades", action="store_true",
                           help="infer omitted or '@ _' local grades in graded definitions")
    unfoldings = commands.add_parser("trace-elaboration", help="report definition unfoldings by source declaration")
    unfoldings.add_argument("source", type=Path)
    unfoldings.add_argument("--infer-grades", action="store_true")
    unfoldings.add_argument("--measure-terms", action="store_true", help="measure sharing in emitted typed terms")
    unfoldings.add_argument("--shadow", action="store_true", help="compare normalization and inference with cold replay")
    words = commands.add_parser("benchmark-word-count", help="measure key copies, native size and word updates")
    words.set_defaults(report_handler=_run_word_benchmark)
    words.add_argument("--replay-rocq", action="store_true", help="time uncached source proofs separately")
    fmt = commands.add_parser("fmt", help="check and format a mathematically elaborated source")
    fmt.add_argument("source", type=Path, help="source file, or - for an editor buffer with --syntax-only")
    fmt.add_argument("--check", action="store_true", help="report a style difference without writing")
    fmt.add_argument("--syntax-only", action="store_true", help="check syntax and preservation without elaborating")
    lint = commands.add_parser("lint", help="check mathematical declarations, documentation and expression lints")
    lint.add_argument("source", type=Path)
    codes = ("HOLDFAST100", "HOLDFAST101", "HOLDFAST102", *MATHEMATICAL_LINT_CODES)
    lint.add_argument("--allow", action="append", choices=codes, default=[])
    lint.add_argument("--deny", action="append", choices=codes, default=[])
    lint.add_argument("--warn", action="append", choices=sorted(OPT_IN_MATHEMATICAL_LINTS), default=[],
                      help="enable an opt-in mathematical lint (repeatable)")
    preview = commands.add_parser("lint-preview", help="preview checked grouping for a mathematical HOLDFAST107 warning")
    preview.add_argument("source", type=Path)
    preview.add_argument("--line", type=int, required=True, help="one-based warning line")
    preview.add_argument("--column", type=int, required=True, help="one-based warning column")
    shorten = commands.add_parser("shorten-proof", help="preview a shorter proof of one postcondition without writes")
    shorten.add_argument("source", type=Path)
    shorten.add_argument("declaration", help="top-level lemma or theorem name")
    suggest = commands.add_parser("suggest-proof", help="try imported lemmas at a locked proof without editing it")
    suggest.add_argument("workspace", type=Path)
    suggest.add_argument("lock", type=Path)
    suggest.add_argument("source", type=Path)
    suggest.add_argument("--line", type=int, required=True, help="one-based line of the expression after 'by'")
    suggest.add_argument("--column", type=int, help="one-based expression column when the line contains several")
    suggest.add_argument("--human", action="store_true", help="show the first fit and any earlier failed attempts")
    motive = commands.add_parser("motive-preview", help="preview a replayed motive for a Boolean expression match")
    motive.add_argument("source", type=Path)
    motive.add_argument("--line", type=int, required=True, help="one-based match line")
    motive.add_argument("--column", type=int, required=True, help="one-based match column")
    support = commands.add_parser("support", help="build and kernel-check the pinned Rocq support library")
    support.add_argument("--archive", type=Path, help="use the filtered Git archive of the pinned Menhir fork")
    parse = commands.add_parser("parse", help="emit a complete located syntax tree as JSON")
    parse.add_argument("--surface", action="store_true", help="parse the full development surface and emit its AST")
    parse.add_argument("source", type=Path)
    return parser


def run_subcommand(command: str, argv: Sequence[str] | None) -> int:
    """Run a standalone module through the same parser, report and exit policy."""
    return main([command, *(sys.argv[1:] if argv is None else argv)])


def main(argv: list[str] | None = None) -> int:
    parser = _argument_parser()
    args = parser.parse_args(argv)
    allowed = set(getattr(args, "allow", []))
    denied = set(getattr(args, "deny", []))
    warned = set(getattr(args, "warn", []))
    if allowed & denied:
        parser.error("a lint cannot be both allowed and denied")
    if allowed & warned:
        parser.error("a lint cannot be both allowed and set to warn")
    enabled = denied | warned
    annotations = "HOLDFAST133" in enabled
    allowed.update(OPT_IN_MATHEMATICAL_LINTS - enabled)
    root = Path(__file__).resolve().parents[3]
    if args.no_cache:
        from toolchain import rocq_cache

        with rocq_cache.bypass_cache():
            return _dispatch_parsed(parser, args, root, allowed, denied, annotations)
    return _dispatch_parsed(parser, args, root, allowed, denied, annotations)


def _dispatch_parsed(
    parser: argparse.ArgumentParser,
    args: argparse.Namespace,
    root: Path,
    allowed: set[str],
    denied: set[str],
    annotations: bool,
) -> int:
    observed: list[FailedClause] = []
    try:
        if args.command == "bsp":
            from toolchain import bsp

            return bsp.serve(root, args.workspace, args.locks, sys.stdin.buffer, sys.stdout.buffer)
        if args.command == "dap":
            from toolchain import dap_server

            return dap_server.serve_stdio()
        if args.command == "proof-harness" and args.proof_package and not args.serve_mcp:
            parser.error("--proof-package requires --serve-mcp")
        if args.command == "proof-harness" and args.serve_mcp:
            from toolchain import proof_harness

            selected = tuple(args.proof_package) if args.proof_package else None
            return proof_harness.serve_mcp_stdio(root=root, replay_rocq=args.replay_rocq, proof_package=selected)
        if args.command == "packet-example":
            print(_packet_example(root, args.source, args.packet, bridge_dir=args.compile_commands), end="")
            return 0
        if args.command == "statement":
            return _handle_statement_command(args)
        if args.command == "obligations":
            return _handle_obligations_command(root, args)
        if args.command == "model-refine":
            from toolchain import model_check, model_refinement

            concrete = read_source(args.concrete)
            abstract = read_source(args.abstract)
            with holdfast_parser.cached_build(root) as compiled:
                implementation = holdfast_parser.parse_source(compiled, concrete.data, surface=True)
                specification = (implementation if abstract.data == concrete.data else
                                 holdfast_parser.parse_source(compiled, abstract.data, surface=True))
            mapping = model_refinement.Projection(tuple(args.field), tuple(args.action), tuple(args.stutter),
                                                  args.preserve_progress, tuple(args.weak_fair), tuple(args.strong_fair),
                                                  (args.leads_to[0], args.leads_to[1]) if args.leads_to else None)
            limit = model_check.DEFAULT_MAX_STATES if args.max_states is None else args.max_states
            result = model_refinement.check((concrete.data, implementation, args.implementation),
                                            (abstract.data, specification, args.specification),
                                            mapping, max_states=limit, replay_rocq=args.replay_rocq)
            ensure_unchanged(concrete)
            ensure_unchanged(abstract)
            print(json.dumps(result, indent=2, sort_keys=True))
            return {"refinement-checked": 0, "refused": 1, "incomplete": 2}[str(result["status"])]
        if args.command == "model-check":
            from toolchain import model_check

            if args.save_trace is not None and args.trace is not None:
                parser.error("--save-trace cannot be combined with --trace")
            if args.observer_depth is not None and args.observer is None:
                parser.error("--observer-depth requires --observer")
            if args.trace is not None and args.observer is not None:
                parser.error("--trace and --observer select different replay modes")
            if args.history is not None and (args.observer is not None or args.reach or args.deadlock_free
                                             or args.leads_to is not None or args.profile_frontier):
                parser.error("--history checks a recording independently of exploration and observation")
            if (args.reach or args.deadlock_free) and (
                    args.trace is not None or args.observer is not None or args.leads_to is not None):
                parser.error("--reach and --deadlock-free require exploration without --trace, --observer or --leads-to")
            if args.leads_to is not None and (args.trace is not None or args.observer is not None):
                parser.error("--leads-to requires exploration without --trace or --observer")
            if args.replay_rocq and args.leads_to is None and args.observer is None:
                parser.error("--replay-rocq requires --leads-to or --observer")
            if args.leads_to is None and (args.weak_fair or args.strong_fair):
                parser.error("fairness assumptions require --leads-to")
            if args.profile_frontier and (args.trace is not None or args.observer is not None):
                parser.error("--profile-frontier requires exploration without --trace or --observer")
            snapshot = read_source(args.source)
            started = time.perf_counter_ns() if args.profile_frontier else 0
            with holdfast_parser.cached_build(root) as compiled:
                parsed = holdfast_parser.parse_source(compiled, snapshot.data, surface=True)
            parse_ns = time.perf_counter_ns() - started if args.profile_frontier else 0
            if args.trace is not None or args.history is not None:
                from toolchain import model_history

                recording = read_source(args.trace or args.history, max_bytes=model_check.MAX_TRACE_BYTES)
                check_recording = model_check.replay if args.trace is not None else model_history.linearize
                result = check_recording(snapshot.data, parsed, args.machine, recording.data)
                ensure_unchanged(recording)
            else:
                limit = model_check.DEFAULT_MAX_STATES if args.max_states is None else args.max_states
                if args.observer is not None:
                    depth = 1 if args.observer_depth is None else args.observer_depth
                    result = model_check.conform(snapshot.data, parsed, args.machine, args.observer,
                                                 max_states=limit, observer_depth=depth, replay_rocq=args.replay_rocq)
                else:
                    progress = None
                    if args.leads_to is not None:
                        progress = model_check.Progress(*args.leads_to, tuple(args.weak_fair), tuple(args.strong_fair))
                    result = model_check.check(snapshot.data, parsed, args.machine, max_states=limit,
                                               reach=tuple(args.reach), deadlock_free=tuple(args.deadlock_free),
                                               progress=progress, profile_frontier=args.profile_frontier, replay_rocq=args.replay_rocq)
                    if args.profile_frontier:
                        result["parse_ns"] = parse_ns
            if args.save_trace is not None:
                from toolchain.source_file import publish_checked

                raw_trace = model_check.trace_bytes(snapshot.data, parsed, args.machine, result)
                result["saved_trace_sha256"] = None
                if raw_trace is not None:
                    inputs = tuple(path for path in (snapshot.path, args.history, args.observer) if path is not None)
                    publish_checked(args.save_trace, lambda path: path.write_bytes(raw_trace),
                                    inputs=inputs, verify=lambda: ensure_unchanged(snapshot))
                    result["saved_trace_sha256"] = sha256_bytes(raw_trace)
            ensure_unchanged(snapshot)
            print(json.dumps(result, indent=2, sort_keys=True))
            return {"safe": 0, "prefix-checked": 0, "history-checked": 0, "edges-checked": 0, "progress-checked": 0,
                    "queries-checked": 0, "unreachable-state": 1, "unreachable-condition": 1, "deadlock": 1,
                    "counterexample": 1, "mismatch": 1, "unreachable-transitions": 1,
                    "unreachable-trigger": 1, "incomplete": 2}[str(result["status"])]
        if args.command in ("fmt", "lint", "elaborate"):
            return _authoring(root, args, allowed, denied, annotations)
        report_handler = cast("Callable[[Path, argparse.Namespace], dict[str, object]] | None", getattr(args, "report_handler", None))
        if report_handler is not None:
            output = report_handler(root, args)
        elif args.command == "trace-elaboration":
            from toolchain import elaboration_trace

            snapshot = read_source(args.source)
            with holdfast_parser.cached_build(root) as compiled:
                output = elaboration_trace.report(compiled, snapshot.data, infer_grades=args.infer_grades,
                                                  measure_terms=args.measure_terms, shadow=args.shadow)
            ensure_unchanged(snapshot)
        elif args.command == "emit-web":
            from toolchain import web_output

            output = web_output.publish(args.source, args.function, args.output, node=args.node)
        elif args.command == "qualify-web":
            from toolchain import web_output_check

            output = web_output_check.qualify(root, node=args.node)
        elif args.command == "qualify-compile-commands":
            output = _qualify_compilation_database(root, args.scanner)
        elif args.command == "lint-preview":
            output = _lint_preview(root, args.source, args.line, args.column)
        elif args.command == "suggest-proof":
            from toolchain import proof_suggestions

            output = proof_suggestions.suggest(root, args.workspace, args.lock, args.source, args.line, args.column)
            if args.human:
                print(proof_suggestions.format_human(output))
                return 0
        elif args.command in ("motive-preview", "shorten-proof"):
            from toolchain import mathematical_preview

            selected = read_source(args.source)
            with holdfast_parser.cached_build(root) as compiled:
                if args.command == "shorten-proof":
                    output = mathematical_preview.shorten_proof(compiled, selected.data, args.declaration)
                else:
                    output = mathematical_preview.preview_motive(compiled, selected.data, args.line, args.column)
            ensure_unchanged(selected)
        elif args.command == "check-arithmetic":
            from toolchain import elaboration_check as holdfast_elaboration_check

            output = holdfast_elaboration_check.check_arithmetic(root, args.source, portable=args.portable)
        elif args.command == "check-grades":
            from toolchain import graded_source

            output = graded_source.check(
                root, args.source, args.definition,
                domain=graded_source.GradeDomain(args.domain), infer_grades=args.infer_grades,
            )
        elif args.command == "source-map":
            from toolchain import gallina_source_map

            output = gallina_source_map.export(root, args.source, args.output)
        elif args.command == "qualify-remarks":
            from toolchain import remarks_reader

            output = remarks_reader.qualify(args.reader)
        elif args.command == "source-map-query":
            from toolchain import gallina_source_map

            output = gallina_source_map.query(root, args.source, args.directory, args.node, args.line, args.column)
        elif args.command == "qualify-source-maps":
            from toolchain import source_map_check

            output = source_map_check.qualify(root, args.node)
        elif args.command == "check-upgrade":
            from toolchain.elaborate import check_client_upgrade

            with holdfast_parser.cached_build(root) as compiled:
                def load_module(path: Path) -> tuple[bytes, object]:
                    source = holdfast_parser.read_source(path)
                    try:
                        return source, holdfast_parser.parse_source(compiled, source, surface=True)
                    except HoldFastError as error:
                        raise HoldFastError(error.kind, error.line, error.column, f"{path}: {error.message}") from error
                output = check_client_upgrade(load_module(args.baseline), load_module(args.candidate),
                                              [load_module(path) for path in args.client],
                                              [load_module(path) for path in args.dependency])
        elif args.command == "diff-contract":
            from toolchain import contract_diff

            baseline, candidate = read_source(args.baseline), read_source(args.candidate)
            with holdfast_parser.cached_build(root) as compiled:
                old_tree = holdfast_parser.parse_source(compiled, baseline.data, surface=True)
                new_tree = holdfast_parser.parse_source(compiled, candidate.data, surface=True)
            output = contract_diff.compare(baseline.data, old_tree, candidate.data, new_tree, semantic=args.semantic)
            ensure_unchanged(baseline)
            ensure_unchanged(candidate)
        elif args.command == "qualify-dap-clients":
            from toolchain import dap_clients

            output = dap_clients.qualify(root, args.simulator, args.profile)
        elif args.command == "qualify-bsp-client":
            from toolchain import bsp_client

            output = bsp_client.qualify(root)
        elif args.command == "qualify-scip-reader":
            from toolchain import scip_reader

            output = scip_reader.qualify(root, args.reader)
        elif args.command == "lock-package":
            from toolchain import packages

            output = packages.lock_package(root, args.workspace, args.name, args.revision, args.output)
        elif args.command == "check-freehold-interfaces":
            from toolchain import interface_review

            output = interface_review.check(root, args.workspace, args.lock)
        elif args.command == "scip":
            from toolchain import scip

            output = scip.export(root, args.workspace, args.lock, args.output)
        elif args.command == "scip-check":
            from toolchain import scip

            output = scip.check(root, args.workspace, args.lock, args.directory, require_complete=args.require_complete)
        elif args.command == "build-package":
            from toolchain import packages
            from toolchain.elaborate_holes import clause_observer

            def report_package_lints(path: Path, findings: tuple[Finding, ...]) -> None:
                report_findings(path, findings, set(), set())

            with clause_observer.set(observed) if args.explain else contextlib.nullcontext():
                output = packages.build_package(
                    root, args.workspace, args.lock, args.output, report_lints=report_package_lints,
                    observe_borrow_origins=args.borrow_origins, linked_proofs=args.linked_proofs,
                )
        elif args.command == "elaborate-qualify":
            from toolchain import elaboration_check as holdfast_elaboration_check

            output = holdfast_elaboration_check.qualify(root)
        elif args.command == "first-slice":
            from toolchain import first_slice as holdfast_first_slice

            output = holdfast_first_slice.qualify(root, ccomp_path=getattr(args, "ccomp", None), trace_phases=args.trace)
        elif args.command == "packet-protected-entry":
            from toolchain import packet_protected

            if args.verify_histories is not None:
                output = packet_protected.verify_histories(root, args.ccomp, args.verify_histories)
            else:
                output = packet_protected.qualify(root, args.ccomp, all_exits=args.all_exits)
        elif args.command == "support":
            from toolchain import parser_checked as holdfast_parser_checked

            output = holdfast_parser_checked.qualify(root, archive=args.archive)
        elif args.command == "migration":
            from toolchain import migration as holdfast_migration

            output = holdfast_migration.qualify(root)
        elif args.command == "check-native-parser":
            from toolchain import native_parser

            output = native_parser.qualify(root)
        elif args.command == "parse-native":
            from toolchain import native_parser

            source = holdfast_parser.read_source(args.source)
            with native_parser.builds(root, "-O2") as candidates:
                output = candidates[0].index(source) if args.surface_index else candidates[0].parse(source)
        elif args.command == "syntax-campaigns":
            from toolchain import syntax_campaigns as holdfast_syntax_campaigns

            output = holdfast_syntax_campaigns.qualify(
                root,
                seed_start=args.seed_start,
                count=args.count,
                goal_length=args.goal_length,
            )
        elif args.command == "qualify":
            output = holdfast_parser.qualify(root)
        elif args.command == "build":
            output = holdfast_parser.build(root).receipt
        elif args.command == "parse":
            source = holdfast_parser.read_source(args.source)
            with holdfast_parser.cached_build(root) as compiled:
                output = holdfast_parser.parse_source(compiled, source, surface=args.surface)
        else:
            parser.error(f"unhandled parser command: {args.command}")
    except HoldFastError as error:
        site = str(args.source) if hasattr(args, "source") else args.command
        print(f"{site}:{error.line}:{error.column}: {error.kind}: {error.message}", file=sys.stderr)
        if args.command == "build-package" and args.explain:
            from toolchain import clause_diagnostics

            explanation = clause_diagnostics.explain_package(error, observed)
            if explanation:
                print(explanation, file=sys.stderr)
        return 1
    except (OSError, RuntimeError, TypeError, ValueError, Timeout, subprocess.TimeoutExpired) as error:
        print(f"FAIL holdfast-parser: {error}", file=sys.stderr)
        return 1
    if args.command == "diff-contract" and args.human:
        from toolchain import contract_diff

        print(contract_diff.format_human(cast("dict[str, object]", output)))
        return 0
    if args.command == "compare-package-evidence" and args.human:
        from toolchain import package_evidence

        print(package_evidence.format_human(cast("dict[str, object]", output)))
        return 1 if output.get("accepted") is False else 0
    if args.command == "analyze-package-facts" and args.human:
        from toolchain import package_fact_analysis

        print(package_fact_analysis.format_human(cast("dict[str, object]", output)))
        return 0
    print(json.dumps(output, indent=2, sort_keys=True))
    if args.command == "check-assurance" and output["status"] != "accepted":
        return 1
    if args.command == "migration" and output["status"] != "agreed":
        return 1
    if args.command in {"inspect-lowering", "inspect-math"} and args.snapshot is not None and output["status"] == "refused":
        return 1
    if isinstance(output, dict) and output.get("accepted") is False:
        return 1
    return 0
