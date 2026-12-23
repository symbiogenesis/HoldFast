# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25bg, Q25bi, and Q25bl extension-client qualification (Rocq, C11, CompCert, frontend)."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import extension_clients, handler_laws, rocq_cache, solver_ledger
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _static_q25bg_and_rocq_profile_case() -> None:
    ext_text = extension_clients.EXTENSION_CLIENTS_V.read_text(encoding="utf-8")
    ensure(
        "graded_cbv_span_carrier" not in ext_text,
        "extension_clients.v must not import graded_cbv_span_carrier",
    )
    solver_ledger.check_kernel_profile(ext_text)
    ensure(not solver_ledger.ledger(ext_text), "extension_clients.v must declare zero axioms")

    positives, negatives = extension_clients.build_q25bg_embedding_fixtures()
    ensure(len(positives) == 3, f"expected 3 Q25bg positives, got {len(positives)}")
    ensure(len(negatives) == 13, f"expected 13 Q25bg negatives, got {len(negatives)}")

    for spec in positives:
        verdict = extension_clients.check_combined_handler_embedding(spec)
        ensure(verdict.accepted, f"Q25bg positive {spec.name} failed: {verdict.error_message}")
        if spec.disposition == "no_suspend":
            ensure(verdict.sync_core_equivalent, f"{spec.name} must match synchronous core")
            ensure(
                verdict.returned_resources == spec.delta_run + spec.delta_frame,
                f"{spec.name} returned unexpected resources: {verdict.returned_resources}",
            )
        elif spec.disposition == "resume_once":
            ensure(
                verdict.returned_resources == spec.delta_run + spec.delta_k + spec.reply_resources + spec.delta_frame,
                f"{spec.name} returned unexpected resources: {verdict.returned_resources}",
            )
        else:
            ensure(
                all(
                    not (r.kind == "owned_packet" and r.must_erase)
                    and r.kind not in ("mandatory_verdict", "pinned_loan")
                    for r in verdict.returned_resources
                ),
                f"{spec.name} leaked undisposed duty: {verdict.returned_resources}",
            )

    handler_errors = {
        "CommittedChildCancelledRejected": "committed task must finish committed protocol",
        "MissingZeroShotVerdictEliminationRejected": "Dispose mandatory-verdict elimination failed",
    }
    for spec, expected_code in negatives:
        verdict = extension_clients.check_combined_handler_embedding(spec)
        ensure(
            not verdict.accepted and verdict.error_code == expected_code,
            f"Q25bg negative {spec.name}: expected {expected_code}, got {verdict}",
        )
        if spec.name in handler_errors:
            ensure(handler_errors[spec.name] in (verdict.error_message or ""), f"{spec.name}: {verdict}")

    # Extra explicit check: active argument loans are refused at embedding boundary
    loan_active_verdict = extension_clients.check_combined_handler_embedding(
        extension_clients.CombinedEmbeddingSpec(
            name="ActiveArgLoanRefused",
            uses_actual_carrier=True,
            features=("sync_core", "one_shot_handler"),
            disposition="resume_once",
            delta_in=(handler_laws.ResourceSpec("owned_packet", 1),),
            delta_run=(),
            delta_k=(handler_laws.ResourceSpec("owned_packet", 1),),
            delta_frame=(),
            arg_loans_active=True,
        )
    )
    ensure(
        not loan_active_verdict.accepted
        and loan_active_verdict.error_code == "embedding-active-arg-loans",
        f"active argument loans must be refused: {loan_active_verdict}",
    )


def _static_q25bl_protocol_suite_case() -> None:
    report = extension_clients.check_q25bl_protocol_suite()
    ensure(report["positive"] == "CellFrontendSnapshotBeforeWrite", f"unexpected positive: {report!r}")
    negatives = cast("list[dict[str, object]]", report["negatives"])
    codes = {str(entry["error_code"]) for entry in negatives}
    ensure(
        codes == {
            "snapshot-current-bound-invalidated",
            "cell-reentrant-access-under-open-invariant",
            "exit-open-borrow-guard",
        },
        f"unexpected Q25bl portable negative codes: {codes!r}",
    )


def _rocq_extension_clients_proofs_case() -> None:
    ext_text = extension_clients.EXTENSION_CLIENTS_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(ext_text)
    ensure(not solver_ledger.ledger(ext_text), "extension_clients.v must declare zero axioms")
    ensure(
        len(extension_clients.EXTENSION_CLIENT_THEOREMS) == 17,
        "expected 17 audited theorems in ExtensionClients",
    )
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("handler_async_laws.v", extension_clients.HANDLER_ASYNC_LAWS_V.read_bytes()),
            ("mutation_cell_laws.v", extension_clients.MUTATION_CELL_LAWS_V.read_bytes()),
            ("extension_clients.v", ext_text.encode("utf-8")),
        ],
        audit_imports=("extension_clients",),
        theorem_refs=[
            f"ExtensionClients.{name}" for name in extension_clients.EXTENSION_CLIENT_THEOREMS
        ],
        module_name="ExtensionClients",
        audit_filename="AuditExtensionClientsTest.v",
        prefix="holdfast-ext-clients-rocq-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms!r}")


def _q25bg_handler_embedding_replay_case() -> None:
    report = extension_clients.qualify_q25bg_handler_embedding(replay_rocq=True)
    ensure(report.get("accepted") is True, f"Q25bg replay failed: {report!r}")
    ensure(report.get("rocq_emitted_verified") is True, "expected Rocq replay for Q25bg")
    ensure(report.get("rocq_emitted_axioms") == [], f"unexpected axioms: {report!r}")


def _q25bi_mut_client_c11_compcert_case() -> None:
    ccomp = (
        extension_clients.FREEHOLD_CCOMP_PATH
        if extension_clients.FREEHOLD_CCOMP_PATH.is_file()
        else None
    )
    report = extension_clients.qualify_q25bi_mut_client(ccomp_path=ccomp, replay_rocq=True)
    ensure(report.get("accepted") is True, f"Q25bi failed: {report!r}")
    ensure(report.get("rocq_emitted_axioms") == [], f"unexpected axioms: {report!r}")

    c11 = cast("dict[str, object]", report["c11_oracle"])
    ensure(
        c11["stdout"] == "ab=3,5 ba=2,5 pre=1:10 post=2:16 stale=3 gen=2\n",
        f"unexpected C11 oracle stdout: {c11['stdout']!r}",
    )
    opts = cast("dict[str, dict[str, object]]", c11["optimizations"])
    ensure(
        opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
        "Q25bi C11 output differed between -O0 and -O2",
    )

    faults = cast("list[dict[str, object]]", c11["fault_controls"])
    ensure(
        [str(f["name"]) for f in faults]
        == [
            "double_commit_replay",
            "unallowed_increment",
            "pre_join_reuse",
            "wrong_commit_amount",
            "wrong_cancel_allowance",
            "generation_exhaustion",
            "allowance_overflow",
            "request_ledger_capacity",
            "cross_cell_isolation",
            "duplicate_req_id",
            "precommit_join_and_postcancel_guards",
        ]
        and all(f.get("caught") is True for f in faults),
        f"unexpected Q25bi fault controls: {faults!r}",
    )

    compcert = cast("dict[str, object]", c11["compcert_sail"])
    if ccomp is not None:
        ensure(compcert.get("available") is True, f"expected CompCert available: {compcert!r}")
        ensure(compcert.get("exit_code") == 0, f"CompCert failed: {compcert!r}")
    else:
        ensure(isinstance(compcert.get("available"), bool), f"invalid compcert report: {compcert!r}")

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        extension_clients.qualify_q25bi_mut_client(
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def _q25bl_source_bound_case() -> None:
    report = extension_clients.qualify_q25bl_cell_protocols(ROOT, replay_rocq=True)
    ensure(report.get("accepted") is True, f"Q25bl failed: {report!r}")
    ensure(report.get("source_positive_module") == "CellFrontendPositive", f"unexpected module: {report!r}")
    ensure(
        report["source_observations"]
        == [
            "q25bl_snapshot_observations",
            "q25bl_window_restored",
            "q25bl_alias_observations",
            "q25bl_immutable_payload_observations",
        ],
        f"missing cell observation replays: {report!r}",
    )
    control = cast("dict[str, object]", report["source_observation_control"])
    ensure(
        control["source_sha256"] != report["source_positive_sha256"]
        and control["refused_theorem"] == "q25bl_snapshot_observations"
        and control["checked_theorem"] == "q25bl_changed_snapshot_observations",
        f"missing changed-source observation refusal: {control!r}",
    )
    scoped = cast("dict[str, object]", report["scoped_borrow"])
    trace = cast("list[dict[str, object]]", scoped["trace"])
    ensure(scoped["rocq_verified"] is True, "missing scoped guard kernel replay")
    ensure(
        [(s["op"], s["expect"]) for s in trace if "expect" in s]
        == [
            ("try_read", "ok"), ("try_read", "ok"),
            ("try_read", "capacity"), ("try_write", "conflict"),
            ("try_write", "ok"), ("try_read", "conflict"), ("try_read", "ok"),
        ],
        f"incorrect scoped acquisition order or outcome: {trace!r}",
    )
    ensure(
        [s["guard"] for s in trace if str(s["op"]).startswith("release_")]
        == ["guard2", "guard1", "guard5", "guard7"]
        and [s["val"] for s in trace if s["op"] == "observe_read"] == [5, 5, 5, 9]
        and trace[-1]["op"] == "check_exit",
        f"missing exact guard release, callback suppression or fresh observation: {trace!r}",
    )
    controls = cast("list[dict[str, object]]", scoped["negatives"])
    ensure(
        {s["name"]: s["line"] for s in controls}
        == {
            "capacity_as_conflict": 15, "conflict_as_capacity": 33,
            "writer_under_readers": 20, "reader_under_writer": 33,
            "unchecked_outcome": 24, "stale_after_release": 39,
            "write_via_reader": 10, "write_via_skipped_reader": 12,
            "wrong_mode": 28, "nested_view_capture": 10, "escaping_result": 13,
            "ready_await": 34, "guard_release_forgery": 34,
        },
        f"scoped borrow refusal locations changed: {controls!r}",
    )
    nested = cast("dict[str, object]", report["scoped_records"])
    source = (TOOLS / "tests/fixtures/borrow_cell_nested.hf").read_bytes()
    trace = cast("list[dict[str, object]]", nested["trace"])
    fields = cast("list[dict[str, object]]", nested["fields"])
    ensure(
        nested["source_sha256"] == sha256_bytes(source) and nested["rocq_verified"] is True
        and nested["payload_type"] == "Samples"
        and [(f["index"], f["path"], f["type"]) for f in fields] == [
            (0, ["Left", "Value"], "byte"), (1, ["Left", "Ready"], "bool"), (2, ["Epoch"], "byte"),
            (3, ["Right", "Value"], "byte"), (4, ["Right", "Ready"], "bool"),
        ]
        and trace[0]["fields"] == [5, False, 7, 11, True],
        f"nested field identity mismatch: {nested!r}",
    )
    writes = [step for step in trace if step["op"] == "write_field"]
    ensure(
        [(s["guard"], s["index"], s["value"]) for s in writes] == [
            ("guard1", 0, 1), ("guard1", 4, False), ("guard1", 0, 255), ("guard1", 1, True),
        ]
        and [source[slice(*cast("list[int]", s["span"]))] for s in writes] == [
            b"writeView.Left.Value = 1u8;", b"writeView.Right.Ready = false;",
            b"writeView.Left.Value = 255u8;", b"writeView.Left.Ready = true;",
        ]
        and [(s["guard"], s["index"], s["value"]) for s in trace if s["op"] == "observe_field"] == [
            ("guard3", 0, 255), ("guard3", 1, True), ("guard4", 3, 11), ("guard4", 4, False), ("guard3", 2, 7),
        ]
        and [s["guard"] for s in trace if str(s["op"]).startswith("release_")] == ["guard1", "guard4", "guard3"],
        f"nested write order, source or frame mismatch: {trace!r}",
    )
    ensure(len(cast("list[object]", nested["negatives"])) == 13, "missing nested record controls")
    negatives = cast("list[dict[str, object]]", report["source_negatives"])
    ensure(
        [str(n["name"]) for n in negatives]
        == [
            "stale_snapshot_read_after_write",
            "reentrant_mutation_during_open_invariant",
            "escaping_cell_guard_loan",
            "escaping_open_invariant_return",
            "write_through_readonly_cell",
            "write_through_readonly_cell_field",
            "write_with_live_readonly_cell_loan",
            "cell_get_copies_wrapped_span",
            "cell_new_copies_wrapped_span",
            "cell_set_discards_wrapped_span",
            "borrow_cell_read_copies_nested_cell",
            "cell_raw_primitive_bypasses_copy_check",
        ],
        f"unexpected Q25bl source negatives: {negatives!r}",
    )


def _scoped_cell_command() -> None:
    def invoke(*args: str) -> tuple[int, str, str]:
        with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
            status = holdfast_parser.main(["check-cells", *args])
        return status, out.getvalue(), err.getvalue()

    source = TOOLS / "tests/fixtures/borrow_cell.hf"
    for options, reason in (
        (("--source", str(source)), "requires a declared --max-readers"),
        (("--max-readers", "1"), "applies only to --source"),
        (("--source", str(source), "--max-readers", "33"), "reader capacity from 0 through 32"),
        (("--source", str(source), "--max-readers", "1"), ":23:9: type: borrow-reader-capacity-exhausted"),
    ):
        code, output, diagnostics = invoke(*options)
        ensure(code == 1 and not output and reason in diagnostics, f"missing refusal for {options}: {diagnostics}")

    # A zero reader capacity still allows a writer. The denied callback's
    # false observation must never execute, even after the write.
    with tempfile.TemporaryDirectory(prefix="holdfast-byte-cell-") as directory:
        path = Path(directory) / "Zero.hf"
        path.write_bytes(b"""module Zero;
public Unit Exercise() {
    var store = BorrowCell.New(0u8);
    let wrote = store.WithTryWrite((scoped ref byte selected) => {
        selected = 255u8;
        return ();
    });
    assert wrote is Updated(());
    let denied = store.WithTryRead((scoped in byte current) => {
        assert current == 0u8;
        return ();
    });
    assert denied is CapacityExhausted;
    return ();
}
""")
        code, output, diagnostics = invoke("--source", str(path), "--max-readers", "0")
        ensure(code == 0 and not diagnostics, f"zero capacity failed: {diagnostics}")
        receipt = json.loads(output)
        ensure(
            receipt["accepted"] and receipt["rocq_verified"] and receipt["max_readers"] == 0
            and receipt["source_sha256"] == sha256_bytes(path.read_bytes())
            and [step["op"] for step in receipt["trace"]]
            == ["init_borrow_cell", "try_write", "release_write", "try_read", "consume_verdict", "check_exit"]
            and receipt["trace"][2]["val"] == 255,
            f"zero capacity trace mismatch: {receipt!r}",
        )

        record_source = TOOLS / "tests/fixtures/borrow_cell_record.hf"
        source_bytes = record_source.read_bytes()
        code, output, diagnostics = invoke("--source", str(record_source), "--max-readers", "1")
        ensure(code == 0 and not diagnostics, f"record cell replay failed: {diagnostics}")
        receipt = json.loads(output)
        trace = receipt["trace"]
        ensure(
            receipt["accepted"] and receipt["rocq_verified"]
            and receipt["source_sha256"] == sha256_bytes(source_bytes)
            and [field["path"] for field in receipt["fields"]] == [["Data"], ["Status"]]
            and [(step["index"], step["value"]) for step in trace if step["op"] == "write_field"]
            == [(0, 9), (1, 11)]
            and [(step["index"], step["value"]) for step in trace if step["op"] == "observe_field"]
            == [(0, 9), (1, 7), (0, 9), (1, 11)],
            f"record cell trace mismatch: {receipt!r}",
        )
        for original, replacement, reason in (
            (b"afterData.Status == 7u8", b"afterData.Status == 9u8", "borrow-observation-mismatch"),
            (b"afterStatus.Data == 9u8", b"afterStatus.Data == 11u8", "borrow-observation-mismatch"),
            (b"first.Data = 9u8", b"first.Missing = 9u8", "assignment requires the current scoped write view"),
            (b"return ();\n    });\n    assert firstRead", b"return afterData;\n    });\n    assert firstRead",
             "a scoped view cannot escape"),
            (b"byte Status", b"Nat Status", "requires named, ungraded byte, bool or earlier record fields"),
        ):
            mutated = source_bytes.replace(original, replacement)
            ensure(mutated != source_bytes, f"record cell control did not change {original!r}")
            path.write_bytes(mutated)
            code, output, diagnostics = invoke("--source", str(path), "--max-readers", "1")
            ensure(code == 1 and not output and reason in diagnostics, f"missing record cell refusal: {diagnostics}")


def _end_to_end_extension_clients_case() -> None:
    ccomp = (
        extension_clients.FREEHOLD_CCOMP_PATH
        if extension_clients.FREEHOLD_CCOMP_PATH.is_file()
        else None
    )
    report = extension_clients.qualify_extension_clients(
        ROOT,
        ccomp_path=ccomp,
        replay_rocq=True,
    )
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("items") == ["Q25bg", "Q25bi", "Q25bl"], f"unexpected items: {report!r}")
    ensure(report.get("accepted") is True, f"qualify_extension_clients failed: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"unexpected axioms: {report.get('axioms')!r}")
    pending = cast("dict[str, str]", report["pending_external_producers"])
    ensure(
        {"Q25bt", "Q25bu", "Q25bv"} <= set(pending),
        f"missing external transport blockers: {pending!r}",
    )


def cases() -> list[Case]:
    return [
        Case(
            "Q25bg combined handler embedding and ExtensionClients CIC profile checks",
            _static_q25bg_and_rocq_profile_case,
            lane="any",
        ),
        Case(
            "Q25bl portable cell-protocol and snapshot-invalidation controls",
            _static_q25bl_protocol_suite_case,
            lane="any",
        ),
        Case(
            "Rocq ExtensionClients proofs under minimal CIC and rocqchk",
            _rocq_extension_clients_proofs_case,
            lane="toolchain",
        ),
        Case(
            "Q25bg combined handler embedding Rocq replay",
            _q25bg_handler_embedding_replay_case,
            lane="toolchain",
        ),
        Case(
            "Q25bi MUT-CLIENT freestanding C11, CompCert 3.17, and Rocq replay",
            _q25bi_mut_client_c11_compcert_case,
            lane="toolchain",
        ),
        Case(
            "Q25bl source-bound cell protocols and snapshot invalidation",
            _q25bl_source_bound_case,
            lane="toolchain",
        ),
        Case(
            "scoped byte-cell command requires a capacity and checks zero-reader execution",
            _scoped_cell_command,
            lane="toolchain",
        ),
        Case(
            "end-to-end qualify_extension_clients (Q25bg, Q25bi, Q25bl)",
            _end_to_end_extension_clients_case,
            lane="toolchain",
        ),
    ]
