# SPDX-License-Identifier: Apache-2.0
"""Build, verify, and qualify the deterministic HoldFast release closure (Q25bc).

Contract owners:
- [First release](../../docs/language/first-release.md#release-boundary)
- [Packet walkthrough](../../docs/tooling/packet-walkthrough.md)
- [Compiler route contract](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
- [Workflow contract](../../docs/assurance/workflow-contract.md#first-release-qualification-and-adoption)
- [Q25bc](../../PLAN.md#q25bc)
"""

from __future__ import annotations

import json
import os
import posixpath
import shutil
import stat
import subprocess
import tempfile
from collections.abc import Iterable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
from typing import Final, cast

from filelock import FileLock

from toolchain import (
    assurance_presets,
    dialect,
    elaborate,
    first_slice,
    gallina_module_name,
    offline_reference,
    package_evidence,
    packages,
    parser,
    proofenv,
    release_effects,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.atomic import atomic_path
from toolchain.cli import holdfast_parser as cli_parser
from toolchain.hashing import (
    file_sha256,
    file_sha256_many,
    inner_worker_budget,
    probe_many,
    sha256_bytes,
)
from toolchain.jsonutil import canonical_bytes, unique_object

type JsonObject = dict[str, object]

CLOSURE_FORMAT: Final = "holdfast-release-closure-v2"
CLOSURE_SCHEMA: Final = 2
PENDING_ENDPOINT: Final = "pending-external-freehold"
PACKAGE_WORKSPACE: Final = "examples/packages"
PACKAGE_PRESET: Final = "contracted"

REQUIRED_NOTICES: Final[tuple[str, ...]] = (
    "COPYRIGHT.md",
    "THIRD-PARTY.md",
    "docs/language/first-release.md",
    "docs/tooling/packet-walkthrough.md",
)
ADDITIONAL_DOCS: Final[tuple[str, ...]] = (
    "docs/assurance/compiler-route-contract.md",
    "docs/assurance/workflow-contract.md",
)
TOOLCHAIN_LOCK_PATHS: Final[tuple[str, ...]] = (
    "tools/pyproject.toml",
    "tools/uv.lock",
    "tools/opam/menhir.lock",
    "tools/opam/rocq.lock",
)
CONFORMANCE_FIXTURES: Final[tuple[str, ...]] = (
    "tools/toolchain/packet_example.c",
    "tools/toolchain/utf8_scan.c",
)

# The package lock binds the frontend. The installed commands additionally
# need the case runner, diagnostic, editor and native execution modules.
_STARTER_MODULES = (
    "asm", "assurance_presets", "cheriasm_pin", "clause_diagnostics", "clause_models", "cli/holdfast_lsp",
    "commit_trace", "compiler_diff", "compiler_services", "compiler_worker", "completion",
    "contract_diff", "dialect", "elaboration_check", "first_slice", "inspection",
    "inspection_facts", "inspection_reader", "inspection_scopes", "inspection_syntax",
    "inspection_types", "lower_bound", "lsp", "lsp_action_clients", "lsp_actions", "lsp_clients",
    "lsp_discovery", "lsp_format", "lsp_package_proof_clients", "lsp_proof_clients", "lsp_proofs",
    "lsp_recovery", "lsp_rename", "lsp_rename_clients", "lsp_services", "lsp_symbol_search", "lsp_tokens",
    "lsp_verification_clients", "lsp_workspace", "lsp_workspace_clients", "migration",
    "package_cases", "package_diagnostics", "package_evidence", "package_selection", "packet_bundle", "packet_entry",
    "packet_runtime", "packet_trace", "parser_checked", "proof_probe", "protocol_json", "pure_session",
    "runtime_ownership", "runtime_primitives", "sarif", "sarif_reader", "schema", "smt_trial",
    "signature_fields", "solver_ledger", "sync_lowering", "theorem_matching", "utf8_scan",
)


def _starter_paths(root: Path) -> list[str]:
    inputs = {
        "tools/starter.py", *dialect.assembly_inputs(root),
        "LICENSES/Apache-2.0.txt", "LICENSES/CC-BY-4.0.txt", "REUSE.toml",
        *parser.INPUT_PATHS, *(posixpath.normpath(f"tools/{name}") for name in packages.PRODUCER_INPUTS),
        *(f"tools/toolchain/{name}.py" for name in _STARTER_MODULES),
    }
    return sorted(path for path in inputs - set(TOOLCHAIN_LOCK_PATHS) if not path.startswith("tools/rocq/"))


EXTERNAL_FREEHOLD_BLOCKERS: Final[dict[str, str]] = {
    **sync_lowering.PENDING_EXTERNAL_PRODUCERS,
    "Q25ap": "contextual preservation and protected foreign entry linkage on target hardware",
    "Q35*": "FreeHold target ISA/capability admission and binary verification obligations",
    "Q39": "FreeHold exact-image TAL and admission sign-off",
    "M7.1": "FreeHold held-out staging client S target realization",
}

GUARANTEE_ENDPOINTS: Final[dict[str, dict[str, object]]] = {
    "source-language-and-proofs": {
        "endpoint": "source-verified",
        "admitted_locally": True,
        "claim": (
            "HoldFast parsing, dependent elaboration, empty solver-trust ledger, "
            f"minimal CIC profile, and Rocq {proofenv.ROCQ_VERSION} / rocqchk replay"
        ),
    },
    "first-slice-c11-compcert-lowered": {
        "endpoint": "c11-compcert-lowered",
        "admitted_locally": True,
        "claim": (
            "First-slice packet validator C11/Clight lowering, host C11 walkthrough "
            "traces, and negative-control refusals"
        ),
    },
    "exact-image-admitted": {
        "endpoint": PENDING_ENDPOINT,
        "admitted_locally": False,
        "claim": (
            "Deployed CHERI-RISC-V exact-image admission, TAL certificate, "
            "and external FreeHold Q35*/Q39/M7.1/Q25am-Q25aq target acceptance"
        ),
        "blocking_external_items": sorted(EXTERNAL_FREEHOLD_BLOCKERS),
    },
}

_WALKTHROUGH_TRACES: Final[tuple[tuple[str, str], ...]] = (
    (
        "56 02 6B",
        "before CC CC CC CC CC CC CC CC A5\n"
        "Err(FramingShort)\n"
        "after  CC CC CC CC CC CC CC CC A5",
    ),
    (
        "56 02 FF 01 11 22",
        "Err(ChecksumRejected)\n"
        "after  00 00 00 00 00 00 00 00 A5",
    ),
    (
        "56 02 6B 01 11 22",
        "Ok copied=2 offset=4 length=2 read=1 write=0\n"
        "payload 11 22\n"
        "after  56 02 6B 01 11 22 00 00 A5",
    ),
    (
        "56 00 5A 01 56 00 5A 01",
        "Ok copied=0 offset=4 length=0 read=1 write=0\n"
        "payload\n"
        "after  56 00 5A 01 00 00 00 00 A5",
    ),
)

_FRAMING_BEFORE: Final = "    if (dst.Length < 8 || pkt.Length < 4 || !dst.Disjoint(pkt))\n    {"
_CLEAR_BEFORE: Final = "\n    dst.Fill(0, 8, 0x00);\n    let magic"
_VIEW_BEFORE: Final = "return Ok(ValidatedPacket(payloadLen, in dst.Slice(4, payloadLen).ReadOnly()));"
_VIEW_AFTER: Final = (
    "var payloadView = dst.Slice(4, payloadLen).ReadOnly();\n"
    "    if (payloadLen > 0) { payloadView[0] = 0x00; }\n"
    "    return Ok(ValidatedPacket(payloadLen, in payloadView));"
)

_WALKTHROUGH_EDITS: Final[tuple[tuple[str, str, str, str], ...]] = (
    (
        "framing-short-guard-pkt-length-lt-3",
        _FRAMING_BEFORE,
        _FRAMING_BEFORE.replace("pkt.Length < 4", "pkt.Length < 3"),
        "Span index is within Span.Length bounds",
    ),
    (
        "dst-fill-overrun-9-bytes",
        _CLEAR_BEFORE,
        _CLEAR_BEFORE.replace("0, 8,", "0, 9,"),
        "Span.Fill subrange",
    ),
    (
        "write-readonly-payload-view",
        _VIEW_BEFORE,
        _VIEW_AFTER,
        "write permission (Span.CanWrite)",
    ),
)


def _as_object(value: object, what: str) -> JsonObject:
    if not isinstance(value, dict):
        raise TypeError(f"expected JSON object for {what}")
    return cast("JsonObject", value)


def _as_string_list(value: object, what: str) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
        raise ValueError(f"expected list of strings for {what}")
    return cast("list[str]", value)


def _collect_closure_paths(root: Path) -> dict[str, list[str]]:
    def members(paths: Iterable[Path]) -> list[str]:
        names = (path.relative_to(root).as_posix() for path in paths)
        files = probe_many(names, lambda name: (root / name).is_file())
        return sorted(name for name, present in files.items() if present)

    categories = {
        "language_sources": members((root / "examples").rglob("*")),
        "library_proofs": members((root / "tools" / "rocq").glob("*.v")),
        "conformance_fixtures": sorted(CONFORMANCE_FIXTURES),
        "notices": sorted({*REQUIRED_NOTICES, *ADDITIONAL_DOCS}),
        "toolchain_locks": sorted(TOOLCHAIN_LOCK_PATHS),
        "starter": _starter_paths(root),
    }
    first_for_parent: dict[Path, str] = {}
    for category, rel_paths in categories.items():
        if not rel_paths:
            raise ValueError(f"release closure category {category!r} is empty")
        for rel in rel_paths:
            first_for_parent.setdefault((root / rel).parent, rel)

    parents = probe_many(first_for_parent, lambda p: p.resolve().is_relative_to(root) and p.is_dir())
    for parent, ok in parents.items():
        if not ok:
            raise ValueError(f"missing release closure artifact: {first_for_parent[parent]}")

    def check_artifact(rel: str) -> None:
        candidate = root / rel
        try:
            st = os.lstat(candidate)
        except OSError as error:
            raise ValueError(f"missing release closure artifact: {rel}") from error
        if stat.S_ISLNK(st.st_mode):
            resolved = candidate.resolve()
            if not resolved.is_relative_to(root) or not resolved.is_file():
                raise ValueError(f"missing release closure artifact: {rel}")
        elif not stat.S_ISREG(st.st_mode):
            raise ValueError(f"missing release closure artifact: {rel}")

    probe_many(sorted({rel for rels in categories.values() for rel in rels}), check_artifact)
    return categories


def _run_walkthrough_qualification(root: Path, artifacts: Path) -> JsonObject:
    guide = (artifacts / "docs/tooling/packet-walkthrough.md").read_text(encoding="utf-8")
    validator_path = artifacts / first_slice.EXAMPLE
    driver_rel = "tools/toolchain/packet_example.c"
    driver = (artifacts / driver_rel).read_bytes()
    if driver != (root / driver_rel).read_bytes():
        raise ValueError("bundled walkthrough driver differs from the producer checkout")
    validator_text = validator_path.read_text(encoding="utf-8")
    source = parser.read_source(validator_path)
    compiler = shutil.which("cc")
    if compiler is None:
        raise RuntimeError("packet example requires the C11 compiler cc")

    trace_records: list[JsonObject] = []
    edit_records: list[JsonObject] = []
    with (
        parser.cached_build(root) as compiled,
        tempfile.TemporaryDirectory(prefix="holdfast-release-wt-") as tmp_dir,
    ):
        directory = Path(tmp_dir).resolve()
        parsed = parser.parse_source(compiled, source, surface=True)
        checked = elaborate.elaborate(source, parsed)
        if obligations := solver_ledger.ledger(checked.gallina):
            first = obligations[0]
            raise HoldFastError("proof", first.line, first.column, f"unproved packet contract: {first.export}")
        generated, _ = first_slice.lower_to_c(source, parsed, checked=checked)
        (directory / "packet.c").write_text(generated, encoding="utf-8")
        driver_path = directory / Path(driver_rel).name
        driver_path.write_bytes(driver)
        executable = directory / "packet-example"
        cli_parser._compile_bridge(
            directory, compiler, ["-std=c11", "-I", str(directory)], driver_path, executable, export=False,
        )

        for hex_input, expected_excerpt in _WALKTHROUGH_TRACES:
            if hex_input not in guide or expected_excerpt not in guide:
                raise ValueError(f"packet-walkthrough.md missing published case {hex_input!r}")
            raw_bytes = cli_parser._packet_bytes(hex_input)
            run = subprocess.run([str(executable)], cwd=executable.parent, input=raw_bytes, capture_output=True, check=False, timeout=5)
            if run.returncode:
                raise RuntimeError(f"packet example exited {run.returncode}: {run.stderr.decode(errors='replace').strip()}")
            output = run.stdout.decode("ascii")
            if expected_excerpt not in output:
                raise ValueError(
                    f"packet walkthrough trace mismatch for {hex_input!r}:\n{output}"
                )
            trace_records.append({
                "hex_input": hex_input,
                "expected_excerpt": expected_excerpt,
                "output_sha256": sha256_bytes(output.encode("utf-8")),
                "passed": True,
            })

        for name, before, after, expected_diag in _WALKTHROUGH_EDITS:
            if validator_text.count(before) != 1:
                raise ValueError(f"walkthrough edit target is missing or ambiguous: {name}")
            edited_bytes = validator_text.replace(before, after).encode("utf-8")
            try:
                ed_parsed = parser.parse_source(compiled, edited_bytes, surface=True)
                ed_checked = elaborate.elaborate(edited_bytes, ed_parsed)
                ed_obligations = solver_ledger.ledger(ed_checked.gallina)
                if not ed_obligations:
                    first_slice.lower_to_c(edited_bytes, ed_parsed, checked=ed_checked)
            except HoldFastError as err:
                if err.kind != "type" or expected_diag not in err.message:
                    raise ValueError(
                        f"walkthrough edit {name!r} produced unexpected diagnostic: {err}"
                    ) from err
                edit_records.append({
                    "name": name,
                    "expected_kind": "type",
                    "expected_diagnostic": expected_diag,
                    "observed_kind": err.kind,
                    "observed_line": err.line,
                    "observed_column": err.column,
                    "refused": True,
                })
            else:
                if ed_obligations:
                    first = ed_obligations[0]
                    raise ValueError(
                        f"walkthrough edit {name!r} produced unexpected diagnostic: "
                        f"proof:{first.line}:{first.column}: unproved packet contract: {first.export}"
                    )
                raise ValueError(f"walkthrough edit {name!r} unexpectedly succeeded")

    return {
        "guide_path": "docs/tooling/packet-walkthrough.md",
        "example_path": first_slice.EXAMPLE,
        "traces": trace_records,
        "edited_refusals": edit_records,
        "all_passed": True,
    }


def _verify_rocq_and_tcb(
    root: Path, artifacts: Path, library_proofs: Sequence[str], *, replay_rocq: bool,
) -> JsonObject:
    lock_text = (artifacts / "tools/opam/rocq.lock").read_text(encoding="utf-8")
    tcb = solver_ledger.locked_runtime_tcb(lock_text)
    if findings := solver_ledger.verify_critical_bug_register(lock_text):
        raise ValueError("critical-bug register check failed: " + "; ".join(findings))

    for rel in library_proofs:
        text = (artifacts / rel).read_text(encoding="utf-8")
        if entries := solver_ledger.ledger(text):
            raise ValueError(f"release Rocq proof {rel} declares solver-trust axioms: {entries}")

    source_path = artifacts / first_slice.EXAMPLE
    source_bytes = source_path.read_bytes()
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source_bytes, surface=True)
    checked = elaborate.elaborate(source_bytes, parsed)
    if trusted := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{first_slice.EXAMPLE} has unresolved solver-trust axioms: {trusted}")

    prover_version_tuple: list[int] | None = None
    replayed_units: list[str] = []
    if replay_rocq:
        version_proc = subprocess.run(
            [*proofenv.rocq_command()[:-1], "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=30,
        )
        prover_version_tuple = list(solver_ledger.check_prover_version(version_proc.stdout))

        exports = solver_ledger.math_exports(checked.gallina)
        rocq_mod = gallina_module_name(checked.module)
        audit_body = "\n".join(f"Print Assumptions {rocq_mod}.{exp}." for exp in exports)
        rocq_cache.replay_gallina(
            "ReleaseFirstSlice",
            checked.gallina,
            audit_body,
            expected_reports=len(exports),
            audit_module=rocq_mod,
            entries=(),
        )
        replayed_units.append("ReleaseFirstSlice")

        layout_bytes = (artifacts / first_slice.PACKET_LAYOUT).read_bytes()
        layout_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("packet_span_layout.v", layout_bytes)],
            audit_imports=("packet_span_layout",),
            theorem_refs=[f"PacketSpanLayout.{name}" for name in first_slice.PACKET_LAYOUT_THEOREMS],
            module_name="PacketSpanLayout",
            audit_filename="AuditPacketSpanLayout.v",
            prefix="holdfast-release-layout-",
        )
        if layout_axioms:
            raise ValueError(f"packet_span_layout.v reported axioms: {layout_axioms}")
        replayed_units.append("packet_span_layout")

        effects_report = release_effects.verify_release_effects_rocq(artifacts / "tools/rocq/release_effects.v")
        if effects_report.get("axioms") != []:
            raise ValueError(f"release_effects.v reported axioms: {effects_report}")
        replayed_units.append("release_effects")

    return {
        "locked_tcb": dict(sorted(tcb.items())),
        "critical_bug_register_findings": [],
        "library_proof_count": len(library_proofs),
        "first_slice_gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "solver_trusted_count": 0,
        "replay_rocq": replay_rocq,
        "prover_version": prover_version_tuple,
        "replayed_units": replayed_units,
    }


def _negative_control_inventory() -> list[JsonObject]:
    records: list[JsonObject] = [
        {
            "name": ctrl.name,
            "expected_kind": ctrl.expected_kind,
            "expected_location": list(ctrl.expected_location),
            "expected_substring": ctrl.expected_substring,
            "source_sha256": sha256_bytes(ctrl.source.encode("utf-8")),
        }
        for ctrl in first_slice.NEGATIVE_CONTROLS
    ]
    return sorted(records, key=lambda item: str(item["name"]))


def _package_selections(root: Path) -> list[tuple[str, str]]:
    workspace = root / PACKAGE_WORKSPACE
    manifests = sorted(workspace.glob(f"*/*/{packages.MANIFEST}"))
    if not manifests:
        raise ValueError("release package workspace has no manifests")
    return [(manifest.parent.parent.name, manifest.parent.name) for manifest in manifests]


def _package_lock_path(name: str, revision: str) -> str:
    return f"package-locks/{name}/{revision}.json"


def _release_signatures(root: Path, workspace: Path, lock_path: Path) -> offline_reference.ReleaseSignatures:
    release = release_effects.checked_release(root, workspace, lock_path, lower_modules=False, replay_rocq=False)
    signatures = package_evidence.public_signatures(release.raw_lock, release.closure, release.outputs)
    return offline_reference.ReleaseSignatures(PACKAGE_WORKSPACE, release.raw_lock, signatures)


def _publish_package_claims(
    root: Path, artifacts_root: Path, *, replay_rocq: bool,
) -> tuple[JsonObject, dict[str, offline_reference.ReleaseSignatures]]:
    workspace = artifacts_root / PACKAGE_WORKSPACE
    policy = assurance_presets.parse_policy({"preset": PACKAGE_PRESET})
    claims: JsonObject = {}
    releases: dict[str, offline_reference.ReleaseSignatures] = {}
    for name, revision in _package_selections(root):
        rel = _package_lock_path(name, revision)
        lock_path = artifacts_root / rel
        if lock_path.resolve() != lock_path:
            raise ValueError(f"release package lock follows a filesystem alias: {rel}")
        lock_path.parent.mkdir(parents=True, exist_ok=True)
        packages.lock_package(root, workspace, name, revision, lock_path)
        releases[rel] = _release_signatures(root, workspace, lock_path)
        publication = None
        if replay_rocq:
            report = assurance_presets.evaluate_package_assurance(
                root, workspace, lock_path, policy, replay=True, use_replay_cache=False,
            )
            if report.status != "accepted":
                raise ValueError(f"release package {name}@{revision} refused: " + "; ".join(report.violations))
            publication = report.to_dict()
        claims[f"{name}@{revision}"] = publication
    return claims, releases


def _guarantee_endpoints(*, replay_rocq: bool) -> dict[str, dict[str, object]]:
    if replay_rocq:
        return GUARANTEE_ENDPOINTS
    return GUARANTEE_ENDPOINTS | {
        "source-language-and-proofs": {
            "endpoint": "diagnostic-only",
            "admitted_locally": False,
            "claim": "HoldFast parsing, dependent elaboration and solver-ledger checks with Rocq replay skipped",
        },
    }


def build_release_closure(
    root: Path,
    output_dir: Path,
    *,
    replay_rocq: bool = True,
) -> JsonObject:
    """Assemble a deterministic, content-addressed HoldFast release closure in ``output_dir``."""
    resolved_root = root.resolve(strict=True)
    resolved_out = output_dir.resolve()
    if resolved_out == resolved_root:
        raise ValueError("release closure output_dir cannot be the repository root")

    categories = _collect_closure_paths(resolved_root)
    all_paths = sorted({path for paths in categories.values() for path in paths})

    artifacts_root = resolved_out / "artifacts"
    artifacts_root.mkdir(parents=True, exist_ok=True)
    sources = probe_many(all_paths, lambda rel: (resolved_root / rel).read_bytes())
    artifact_sha256: dict[str, str] = {}
    for rel, data in sources.items():
        dst = artifacts_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.exists():
            with atomic_path(dst) as pending:
                pending.write_bytes(data)
        else:
            dst.write_bytes(data)
        artifact_sha256[rel] = sha256_bytes(data)

    package_claims, releases = _publish_package_claims(resolved_root, artifacts_root, replay_rocq=replay_rocq)
    categories["package_locks"] = list(releases)
    artifact_sha256.update({rel: file_sha256(artifacts_root / rel) for rel in releases})
    offline_reference.publish(resolved_root, artifacts_root, replay_rocq=replay_rocq, releases=releases)
    categories["library_reference"] = list(offline_reference.FILES)
    artifact_sha256.update({rel: file_sha256(artifacts_root / rel) for rel in offline_reference.FILES})

    rocq_and_tcb = _verify_rocq_and_tcb(
        resolved_root, artifacts_root, categories["library_proofs"], replay_rocq=replay_rocq,
    )
    walkthrough = _run_walkthrough_qualification(resolved_root, artifacts_root)

    manifest_body: JsonObject = {
        "format": CLOSURE_FORMAT,
        "schema": CLOSURE_SCHEMA,
        "exact_image_admitted": PENDING_ENDPOINT,
        "pending_external_blockers": dict(sorted(EXTERNAL_FREEHOLD_BLOCKERS.items())),
        "guarantee_endpoints": _guarantee_endpoints(replay_rocq=replay_rocq),
        "notices": list(REQUIRED_NOTICES),
        "categories": categories,
        "artifact_sha256": dict(sorted(artifact_sha256.items())),
        "package_claims": package_claims,
        "negative_control_fixtures": _negative_control_inventory(),
        "walkthrough": walkthrough,
        "rocq_and_tcb": rocq_and_tcb,
    }
    closure_sha256 = sha256_bytes(canonical_bytes(manifest_body))
    manifest: JsonObject = {
        **manifest_body,
        "closure_sha256": closure_sha256,
    }

    manifest_path = output_dir / "manifest.json"
    encoded = json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    with atomic_path(manifest_path) as pending:
        pending.write_bytes(encoded.encode("utf-8"))

    return {
        "status": "built",
        "format": CLOSURE_FORMAT,
        "bundle_dir": str(output_dir),
        "manifest_path": str(manifest_path),
        "closure_sha256": closure_sha256,
        "artifact_count": len(artifact_sha256),
        "exact_image_admitted": PENDING_ENDPOINT,
        "manifest": manifest,
    }


def _check_claim_boundary(manifest: Mapping[str, object], *, replay_rocq: bool) -> dict[str, str]:
    exact_flag = manifest.get("exact_image_admitted")
    if exact_flag != PENDING_ENDPOINT:
        raise ValueError(
            f"refusing over-claimed release closure: exact_image_admitted={exact_flag!r}, "
            f"expected {PENDING_ENDPOINT!r} while external FreeHold blockers remain open"
        )

    raw_blockers = manifest.get("pending_external_blockers")
    if not isinstance(raw_blockers, dict) or not raw_blockers:
        raise ValueError("refusing release closure without pending_external_blockers")
    blockers: dict[str, str] = {}
    for key, val in cast("dict[object, object]", raw_blockers).items():
        if not isinstance(key, str) or not isinstance(val, str) or not val:
            raise ValueError(f"invalid pending_external_blockers entry: {key!r}: {val!r}")
        blockers[key] = val
    missing_blockers = set(EXTERNAL_FREEHOLD_BLOCKERS) - set(blockers)
    if missing_blockers:
        raise ValueError(
            f"release closure omitted open external FreeHold blockers: {sorted(missing_blockers)}"
        )

    expected_endpoints = _guarantee_endpoints(replay_rocq=replay_rocq)
    if canonical_bytes(manifest.get("guarantee_endpoints")) != canonical_bytes(expected_endpoints):
        mode = "Rocq" if replay_rocq else "diagnostic"
        raise ValueError(f"release guarantee endpoints differ from the declared {mode} replay policy")

    return blockers


def _verify_package_claims(
    root: Path, artifacts_root: Path, manifest: Mapping[str, object],
    artifact_sha256: Mapping[str, str], selections: Sequence[tuple[str, str]], *, replay_rocq: bool,
) -> tuple[JsonObject, dict[str, offline_reference.ReleaseSignatures]]:
    claims = _as_object(manifest.get("package_claims"), "package_claims")
    if set(claims) != {f"{name}@{revision}" for name, revision in selections}:
        raise ValueError("release package claim inventory does not cover the published packages")

    workspace = artifacts_root / PACKAGE_WORKSPACE
    policy = assurance_presets.parse_policy({"preset": PACKAGE_PRESET})
    releases: dict[str, offline_reference.ReleaseSignatures] = {}
    for name, revision in selections:
        rel = _package_lock_path(name, revision)
        lock_path = artifacts_root / rel
        raw, _, locked_name, locked_revision = packages.read_lock(lock_path)
        if (locked_name, locked_revision) != (name, revision):
            raise ValueError(f"release package selection differs from its lock: {rel}")
        inputs = packages.recheck_locked_inputs(root, workspace, lock_path, raw)
        input_paths = {path.relative_to(artifacts_root).as_posix() for path in inputs}
        if missing := sorted(input_paths - artifact_sha256.keys()):
            raise ValueError(f"release package {name}@{revision} missing input digests: {missing}")

        releases[rel] = _release_signatures(root, workspace, lock_path)
        if releases[rel].raw_lock != raw:
            raise ValueError(f"release package lock changed during verification: {rel}")
        publication = claims[f"{name}@{revision}"]
        if replay_rocq:
            if publication is None:
                raise ValueError(f"missing replayed release package claims for {name}@{revision}")
            report = _as_object(publication, f"package_claims.{name}@{revision}")
            assurance_presets.verify_package_assurance(root, workspace, lock_path, policy, report)
        elif publication is not None:
            raise ValueError("release package claims require Rocq verification")
    return claims, releases


def verify_release_closure(root: Path, bundle_dir: Path, *, replay_rocq: bool = True) -> JsonObject:
    """Verify bundle coverage and identity, then replay the bundled evidence."""
    resolved_root = root.resolve(strict=True)
    manifest_path = bundle_dir / "manifest.json"
    if not manifest_path.is_file():
        raise ValueError(f"missing release closure manifest: {manifest_path}")

    raw_manifest = manifest_path.read_text(encoding="utf-8")
    manifest = _as_object(json.loads(raw_manifest, object_pairs_hook=unique_object), "manifest.json")

    if manifest.get("format") != CLOSURE_FORMAT or manifest.get("schema") != CLOSURE_SCHEMA:
        raise ValueError(
            f"unsupported release closure format/schema: "
            f"{manifest.get('format')!r} / {manifest.get('schema')!r}"
        )

    pending_blockers = _check_claim_boundary(manifest, replay_rocq=replay_rocq)

    recorded_sha = manifest.get("closure_sha256")
    if not isinstance(recorded_sha, str) or len(recorded_sha) != 64:
        raise ValueError("manifest missing valid closure_sha256")
    manifest_body = {k: v for k, v in manifest.items() if k != "closure_sha256"}
    recomputed_sha = sha256_bytes(canonical_bytes(manifest_body))
    if recomputed_sha != recorded_sha:
        raise ValueError(
            f"manifest closure_sha256 mismatch: expected {recorded_sha}, got {recomputed_sha}"
        )

    notices = _as_string_list(manifest.get("notices"), "notices")
    artifact_sha256_raw = _as_object(manifest.get("artifact_sha256"), "artifact_sha256")
    artifact_sha256: dict[str, str] = {}
    for rel, digest in artifact_sha256_raw.items():
        if not isinstance(digest, str) or len(digest) != 64:
            raise ValueError(f"invalid artifact digest for {rel!r}")
        artifact_sha256[rel] = digest

    artifacts_root = (bundle_dir / "artifacts").resolve()
    if not artifacts_root.is_dir():
        raise ValueError(f"missing release closure artifacts directory: {artifacts_root}")

    for notice in REQUIRED_NOTICES:
        if notice not in notices or notice not in artifact_sha256:
            raise ValueError(f"missing required release notice in manifest: {notice}")
        notice_path = artifacts_root / notice
        if not notice_path.is_file():
            raise ValueError(f"missing required release notice file: {notice}")

    selections = _package_selections(resolved_root)
    categories = _collect_closure_paths(resolved_root)
    categories["package_locks"] = [_package_lock_path(name, revision) for name, revision in selections]
    categories["library_reference"] = list(offline_reference.FILES)
    recorded_categories = _as_object(manifest.get("categories"), "categories")
    if recorded_categories != categories:
        differing = sorted(name for name in categories.keys() | recorded_categories.keys()
                           if recorded_categories.get(name) != categories.get(name))
        raise ValueError(f"release artifact category coverage differs from the producer checkout: {differing}")
    expected_paths = {path for paths in categories.values() for path in paths}
    if artifact_sha256.keys() != expected_paths:
        missing = sorted(expected_paths - artifact_sha256.keys())
        extra = sorted(artifact_sha256.keys() - expected_paths)
        raise ValueError(f"release artifact digest coverage mismatch: missing {missing}, extra {extra}")

    def checked_path(rel: str) -> Path:
        candidate = (artifacts_root / rel).resolve()
        if not candidate.is_relative_to(artifacts_root) or not candidate.is_file():
            raise ValueError(f"missing or escaped release artifact: {rel}")
        return candidate

    candidate_paths = probe_many(artifact_sha256, checked_path)
    root_files = probe_many(artifact_sha256, lambda rel: (resolved_root / rel).is_file())
    candidate_digests = file_sha256_many(list(candidate_paths.values()))
    root_digests = file_sha256_many([resolved_root / rel for rel, present in root_files.items() if present])
    for rel, expected_digest in artifact_sha256.items():
        actual_digest = candidate_digests[candidate_paths[rel]]
        if actual_digest != expected_digest:
            raise ValueError(
                f"tampered release artifact {rel}: manifest has {expected_digest}, disk has {actual_digest}"
            )
        if root_files[rel] and root_digests[resolved_root / rel] != actual_digest:
            raise ValueError(f"release artifact {rel} differs from repository checkout")

    if manifest.get("negative_control_fixtures") != _negative_control_inventory():
        raise ValueError("release conformance fixture inventory differs from the producer checkout")

    claims, releases = _verify_package_claims(
        resolved_root, artifacts_root, manifest, artifact_sha256, selections, replay_rocq=replay_rocq,
    )
    rocq_and_tcb = _verify_rocq_and_tcb(
        resolved_root, artifacts_root, categories["library_proofs"], replay_rocq=replay_rocq,
    )
    if canonical_bytes(manifest.get("rocq_and_tcb")) != canonical_bytes(rocq_and_tcb):
        raise ValueError("release Rocq and TCB evidence differs from bundled replay")
    walkthrough = _run_walkthrough_qualification(resolved_root, artifacts_root)
    if canonical_bytes(manifest.get("walkthrough")) != canonical_bytes(walkthrough):
        raise ValueError("release walkthrough evidence differs from bundled replay")
    reference = offline_reference.render(resolved_root, artifacts_root, replay_rocq=replay_rocq, releases=releases)
    for path, data in reference.items():
        if data != (artifacts_root / path).read_bytes():
            raise ValueError(f"library reference differs from the locked exports and examples: {path}")
    return {
        "status": "verified",
        "format": CLOSURE_FORMAT,
        "closure_sha256": recorded_sha,
        "verified_artifacts": len(artifact_sha256),
        "exact_image_admitted": PENDING_ENDPOINT,
        "pending_external_blockers": pending_blockers,
        "guarantee_endpoints": _guarantee_endpoints(replay_rocq=replay_rocq),
        "walkthrough": walkthrough,
        "rocq_and_tcb": rocq_and_tcb,
        "package_claims": claims,
        "package_claim_replay": replay_rocq,
    }


def _link_or_copy(src: str, dst: str) -> None:
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def _run_negative_verifier_controls(root: Path, clean_bundle: Path, *, replay_rocq: bool) -> list[str]:
    cases: list[str] = []
    with tempfile.TemporaryDirectory(prefix="holdfast-release-neg-") as tmp_dir:
        tmp = Path(tmp_dir)

        # 1. Tampered artifact
        tampered = tmp / "tampered-artifact"
        shutil.copytree(clean_bundle, tampered, copy_function=_link_or_copy)
        target_art = tampered / "artifacts" / "examples/first_slice.hf"
        mutated_art = target_art.read_bytes() + b"\n// tampered\n"
        target_art.unlink()
        target_art.write_bytes(mutated_art)
        try:
            verify_release_closure(root, tampered, replay_rocq=replay_rocq)
        except ValueError as err:
            cases.append(f"tampered-artifact:{err}")
        else:
            raise ValueError("verify_release_closure accepted a tampered artifact")

        # 2. Missing notice
        missing_notice = tmp / "missing-notice"
        shutil.copytree(clean_bundle, missing_notice, copy_function=_link_or_copy)
        (missing_notice / "artifacts" / "THIRD-PARTY.md").unlink()
        try:
            verify_release_closure(root, missing_notice, replay_rocq=replay_rocq)
        except ValueError as err:
            cases.append(f"missing-notice:{err}")
        else:
            raise ValueError("verify_release_closure accepted a missing notice")

        # 3. Duplicate JSON key in manifest.json
        dup_json = tmp / "duplicate-json-key"
        shutil.copytree(clean_bundle, dup_json, copy_function=_link_or_copy)
        manifest_file = dup_json / "manifest.json"
        raw = manifest_file.read_text(encoding="utf-8")
        dup_raw = raw.replace('"format":', f'"format": "{CLOSURE_FORMAT}",\n  "format":', 1)
        manifest_file.unlink()
        manifest_file.write_text(dup_raw, encoding="utf-8", newline="\n")
        try:
            verify_release_closure(root, dup_json, replay_rocq=replay_rocq)
        except ValueError as err:
            cases.append(f"duplicate-json-key:{err}")
        else:
            raise ValueError("verify_release_closure accepted duplicate JSON keys")

        # 4. Over-claimed exact-image-admitted flag while blockers remain open
        overclaim = tmp / "overclaimed-exact-image"
        shutil.copytree(clean_bundle, overclaim, copy_function=_link_or_copy)
        over_manifest_path = overclaim / "manifest.json"
        over_manifest = json.loads(over_manifest_path.read_text(encoding="utf-8"))
        over_manifest["exact_image_admitted"] = "exact-image-admitted"
        over_manifest_path.unlink()
        over_manifest_path.write_text(
            json.dumps(over_manifest, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        try:
            verify_release_closure(root, overclaim, replay_rocq=replay_rocq)
        except ValueError as err:
            cases.append(f"overclaimed-exact-image:{err}")
        else:
            raise ValueError("verify_release_closure accepted an over-claimed exact-image-admitted flag")

    return [label.split(":", 1)[0] for label in cases]


def _publish_verified_closure(root: Path, bundle: Path, output: Path, *, replay_rocq: bool) -> JsonObject:
    """Publish the verified bytes, retaining the previous files until destination replay succeeds."""
    output = output.resolve()
    if output == root or output in root.parents:
        raise ValueError("release closure output_dir cannot be the repository root or its ancestor")
    output.parent.mkdir(parents=True, exist_ok=True)
    with (FileLock(output.parent / f".{output.name}.publish.lock", timeout=600),
          tempfile.TemporaryDirectory(dir=output.parent, prefix=".release-publication-") as staging,
          ExitStack() as rollback):
        previous = Path(staging)
        # Directories and unlisted files already in the destination belong to the caller.
        for source in (*sorted((bundle / "artifacts").rglob("*")), bundle / "manifest.json"):
            rel = source.relative_to(bundle)
            target = output / rel
            if target.resolve() != target:
                raise ValueError(f"release publication follows a filesystem alias: {rel}")
            if source.is_dir():
                continue
            if target.is_file() and file_sha256(source) == file_sha256(target):
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                saved = previous / rel
                saved.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(target, saved)
                rollback.callback(saved.replace, target)
            else:
                rollback.callback(target.unlink, missing_ok=True)
            with atomic_path(target) as pending:
                shutil.copyfile(source, pending)
        verified = verify_release_closure(root, output, replay_rocq=replay_rocq)
        rollback.pop_all()
        return verified


def qualify_release_closure(
    root: Path,
    *,
    output_dir: Path | None = None,
    replay_rocq: bool = True,
) -> JsonObject:
    """Qualify cold reproducibility, walkthrough checks, claim boundaries, and negative controls."""
    resolved_root = root.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="holdfast-release-cold-") as tmp_dir:
        tmp = Path(tmp_dir)
        cold_a = tmp / "cold-a"
        cold_b = tmp / "cold-b"

        if replay_rocq and inner_worker_budget(2) >= 2:
            with ThreadPoolExecutor(max_workers=2) as pool:
                fut_a = pool.submit(build_release_closure, resolved_root, cold_a, replay_rocq=replay_rocq)
                fut_b = pool.submit(build_release_closure, resolved_root, cold_b, replay_rocq=replay_rocq)
                built_a = fut_a.result()
                built_b = fut_b.result()
        else:
            built_a = build_release_closure(resolved_root, cold_a, replay_rocq=replay_rocq)
            built_b = build_release_closure(resolved_root, cold_b, replay_rocq=replay_rocq)

        manifest_bytes_a = (cold_a / "manifest.json").read_bytes()
        manifest_bytes_b = (cold_b / "manifest.json").read_bytes()
        if manifest_bytes_a != manifest_bytes_b:
            raise ValueError("cold release closure builds produced non-identical manifest.json")

        manifest_a = _as_object(built_a["manifest"], "built_a.manifest")
        manifest_b = _as_object(built_b["manifest"], "built_b.manifest")
        if manifest_a["artifact_sha256"] != manifest_b["artifact_sha256"]:
            raise ValueError("cold release closure builds produced different artifact_sha256 maps")

        files_a = sorted(p for p in (cold_a / "artifacts").rglob("*") if p.is_file())
        files_b = sorted(p for p in (cold_b / "artifacts").rglob("*") if p.is_file())
        if [p.relative_to(cold_a / "artifacts") for p in files_a] != [
            p.relative_to(cold_b / "artifacts") for p in files_b
        ]:
            raise ValueError("cold release closure builds produced non-identical artifact files")
        cold_digests = file_sha256_many([*files_a, *files_b])
        if any(cold_digests[pa] != cold_digests[pb] for pa, pb in zip(files_a, files_b, strict=True)):
            raise ValueError("cold release closure builds produced non-identical artifact bytes")

        negative_refusals = _run_negative_verifier_controls(resolved_root, cold_a, replay_rocq=replay_rocq)
        installed = None
        if replay_rocq:
            from toolchain import starter_replay

            installed = starter_replay.rehearse(cold_a, sha256_bytes(manifest_bytes_a))
            walkthrough = _as_object(manifest_a["walkthrough"], "walkthrough")
            traces = [_as_object(row, "trace")["output_sha256"]
                      for row in cast("list[object]", walkthrough["traces"])]
            if _as_object(installed["packets"], "installed packets")["trace_sha256"] != traces:
                raise ValueError("installed packet bytes differ from the release walkthrough")
        if output_dir is not None:
            verified_a = _publish_verified_closure(resolved_root, cold_b, output_dir, replay_rocq=replay_rocq)
        else:
            verified_a = verify_release_closure(resolved_root, cold_a, replay_rocq=replay_rocq)

    return {
        "schema": CLOSURE_SCHEMA,
        "item": "Q25bc",
        "format": CLOSURE_FORMAT,
        "accepted_locally": True,
        "cold_reproducible": True,
        "manifest_sha256": sha256_bytes(manifest_bytes_a),
        "installer_sha256": _as_object(manifest_a["artifact_sha256"], "artifacts")["tools/starter.py"],
        "installed_lookup": installed,
        "closure_sha256": built_a["closure_sha256"],
        "artifact_count": built_a["artifact_count"],
        "replay_rocq": replay_rocq,
        "exact_image_admitted": PENDING_ENDPOINT,
        "pending_external_blockers": dict(sorted(EXTERNAL_FREEHOLD_BLOCKERS.items())),
        "guarantee_endpoints": verified_a["guarantee_endpoints"],
        "walkthrough": manifest_a["walkthrough"],
        "package_claims": verified_a["package_claims"],
        "package_claim_replay": replay_rocq,
        "verified": {
            "cold_a": verified_a["status"],
            "cold_b": verified_a["status"],
        },
        "negative_verifier_controls": negative_refusals,
    }
