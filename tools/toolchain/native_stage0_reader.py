# SPDX-License-Identifier: Apache-2.0
"""Read a retained [Stage 0 module](../../docs/extensions/unified-source-contract.md#stage-0-offline-validation)."""

from pathlib import Path
from typing import Any, cast

from toolchain import native_stage0_ir as ir
from toolchain import native_stage0_opt as opt
from toolchain import native_stage0_validation as grammar
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.protocol_json import decode_object
from toolchain.source_file import ensure_unchanged, read_source

MAX_EXPORT_BYTES = 16 * 1024 * 1024
type Row = dict[str, Any]
type Checked = tuple[Row, Row, Row]


def _same(actual: object, expected: object, description: str) -> None:
    if canonical_bytes(actual) != canonical_bytes(expected):
        raise ValueError(f"inconsistent {description}")


def _lowering(report: Row, stage: str) -> Checked:
    before, after = report.get("pre_erasure_ir"), report.get("erased_ir")
    if not isinstance(before, dict) or not isinstance(after, dict):
        raise TypeError("expected both pre_erasure_ir and erased_ir")
    pre, frames = ir._validate_stage0_ir(before, stage="pre-erasure")
    post, erased_frames = ir._validate_stage0_ir(after, stage="erased")
    erased, count = ir.erase_ir_proofs(before)
    _same(after, erased, "erasure of pre_erasure_ir")
    _same(erased_frames, frames, "frame checks")
    markers = [
        {"declaration": fn["name"], "kind": node["ghost_kind"], "span": node["span"]}
        for fn in before["functions"] for node in ir._collect_ir_nodes(fn["frame"]) if node["op"] == "proof_ghost"
    ]
    declarations = report.get("erased_proof_declarations")
    if not isinstance(declarations, list) or any(
        not isinstance(row, dict) or set(row) != {"name", "kind", "span"}
        or not isinstance(row["name"], str) or not row["name"] or not grammar.valid_span(row["span"])
        or row["kind"] not in ("theorem", "lemma", "definition") for row in declarations
    ):
        raise ValueError("invalid proof declaration inventory")
    _same(report, {
        **{key: after[key] for key in ("schema", "scope", "module", "source_path", "source_sha256", "functions")},
        "pre_erasure_ir": before, "erased_ir": after,
        "pre_erasure_census": pre, "census": post, "purecap_frame_check": frames,
        "erased_proof_declarations": declarations, "erased_proof_sites": markers,
        "proof_erasure": {"byte_identical": True, "erased_ir_sha256": json_digest(after), "ghost_nodes_removed": count},
    }, "lowering report, inventories or digest")
    return (before, pre, frames) if stage == "pre-erasure" else (after, post, erased_frames)


def _optimized(report: Row, module: Row, census: Row, frames: Row) -> None:
    counts = report.get("rewrites_by_pass")
    before = report.get("nodes_before")
    if (not isinstance(counts, dict) or counts.keys() != set(opt.PASS_NAMES)
            or not all(map(grammar.natural, counts.values())) or not grammar.natural(before)
            or before < census["total_nodes"] or not grammar.digest(report.get("input_ir_sha256"))):
        raise ValueError("invalid optimization input or rewrite inventory")
    _same(report, {
        "schema": 1, "scope": "holdfast-native-stage0-opt-v1", "module": module["module"],
        "input_ir_sha256": report["input_ir_sha256"], "optimized_ir_sha256": json_digest(module),
        "nodes_before": before, "nodes_after": census["total_nodes"],
        "rewrites_by_pass": counts, "total_rewrites": sum(counts.values()), "idempotent": True,
        "census": census, "purecap_frame_check": frames, "optimized_ir": module,
    }, "optimization report or digest")


def _select(report: Row, stage: str) -> Checked:
    if "pre_erasure_ir" in report or "erased_ir" in report:
        if stage == "optimized":
            raise ValueError("expected an optimized module or optimizer report")
        return _lowering(report, stage)
    if "optimized_ir" in report:
        if stage != "optimized" or not isinstance(report["optimized_ir"], dict):
            raise ValueError("optimizer report requires --stage optimized and an optimized_ir object")
        report = report["optimized_ir"]
    return report, *ir._validate_stage0_ir(report, stage=stage)


def _check_fixed_point(module: Row) -> None:
    result, counts = opt._rewrite_once(module)
    if any(counts.values()) or canonical_bytes(module) != canonical_bytes(result):
        after = opt._nodes_by_site(result)
        for site, node in reversed(opt._nodes_by_site(module).items()):
            if site in after and node != after[site]:
                raise ir.Stage0IRRefusalError("opt_not_idempotent", site, "optimizer would rewrite this subtree",
                                              stage="optimized", span=cast("list[int]", node["span"]))
        raise ValueError("optimizer would change the module")


def validate(path: Path, stage: str, *, source: Path | None = None, optimizer_input: Path | None = None) -> Row:
    """Check an offline export. Only caller-supplied paths are ever opened."""
    result: Row = {"schema": 1, "scope": "holdfast-native-stage0-validation-v1", "stage": stage, "valid": False,
                   "rocq_verified": False}
    inputs = []

    def read(file: Path) -> bytes:
        record = read_source(file, max_bytes=MAX_EXPORT_BYTES)
        inputs.append(record)
        return record.data

    try:
        report = decode_object(read(path), max_bytes=MAX_EXPORT_BYTES)
        module, census, frames = _select(report, stage)
        if stage == "optimized":
            _check_fixed_point(module)
            if "optimized_ir" in report:
                _optimized(report, module, census, frames)
        if source is not None:
            _same(module["source_sha256"], sha256_bytes(read(source)), "source digest")
        if optimizer_input is not None:
            _same(stage, "optimized", "--input stage, expected optimized")
            original, _, _ = _select(decode_object(read(optimizer_input), max_bytes=MAX_EXPORT_BYTES), "pre-erasure")
            expected = opt.optimize_stage0_ir(original)
            _same(report, expected if "optimized_ir" in report else expected["optimized_ir"], "optimizer replay")
        for record in inputs:
            ensure_unchanged(record)
    except (ir.Stage0IRRefusalError, opt.Stage0OptRefusalError) as error:
        result["diagnostic"] = {
            "stage": getattr(error, "stage", None) or stage, "control": error.control,
            "site_id": error.site_id, "span": getattr(error, "span", None), "message": error.reason,
        }
    except (OSError, ValueError, TypeError, RecursionError) as error:
        result["diagnostic"] = {
            "stage": stage, "control": "invalid_input", "site_id": None, "span": None, "message": str(error),
        }
    else:
        result.update(valid=True, module=module["module"], ir_sha256=json_digest(module),
                      source_sha256=module["source_sha256"], source_checked=source is not None,
                      optimizer_input_checked=optimizer_input is not None, census=census, purecap_frame_check=frames)
    return result
