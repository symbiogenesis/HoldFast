# SPDX-License-Identifier: Apache-2.0
"""Behavioral and Rocq / rocqchk tests for the Q25fp proof harness and MCP server."""

import contextlib
import io
import json
import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import proof_harness, proof_session
from toolchain.cli import holdfast_parser
from toolchain.hashing import file_sha256, sha256_bytes

INDEPENDENT_CASES = True
_ROOT = TOOLS.parent


def _qualify_proof_harness_rocq() -> None:
    report = proof_harness.qualify_proof_harness(_ROOT, replay_rocq=True)
    ensure(report["accepted"] is True, f"qualification failed: {report!r}")
    ensure(report["rocq_replayed"] is True, "expected live Rocq replay")
    ensure(report["search_disabled"] is True, "expected search_disabled=True")
    ensure(report["attended_human_hours"] is None, f"expected attended_human_hours=None, got {report['attended_human_hours']!r}")
    agent_sec = cast("float", report["agent_loop_seconds"])
    machine_sec = cast("float", report["machine_wall_seconds"])
    ensure(isinstance(agent_sec, float) and agent_sec >= 0.0, f"bad agent_loop_seconds: {agent_sec!r}")
    ensure(isinstance(machine_sec, float) and machine_sec > 0.0, f"expected positive machine_wall_seconds: {machine_sec!r}")

    fixtures = cast("dict[str, dict[str, object]]", report["fixtures"])
    span_fix = fixtures["span_bound_add"]
    ensure(span_fix["accepted"] is True, f"span_bound_add failed: {span_fix!r}")
    ensure(span_fix["golfed"] is True, f"span_bound_add was not golfed: {span_fix!r}")
    ensure(
        cast("int", span_fix["golfed_bytes"]) < cast("int", span_fix["baseline_bytes"]),
        f"expected golfed_bytes < baseline_bytes: {span_fix!r}",
    )
    ensure(span_fix["assumptions"] == [], f"expected zero Print Assumptions: {span_fix!r}")
    ensure(span_fix["rocqchk_axioms"] == [], f"expected zero rocqchk axioms: {span_fix!r}")
    ensure(
        isinstance(span_fix["statement_sha256"], str) and len(span_fix["statement_sha256"]) == 64,
        f"expected 64-hex statement digest: {span_fix!r}",
    )

    repair_fix = fixtures["add_zero_right_comm"]
    ensure(repair_fix["initial_attempt_refused"] is True, "broken attempt must be refused")
    ensure(repair_fix["accepted"] is True, f"repaired proof failed: {repair_fix!r}")
    ensure(repair_fix["assumptions"] == [], f"expected zero assumptions on repaired proof: {repair_fix!r}")
    ensure(repair_fix["rocqchk_axioms"] == [], f"expected zero rocqchk axioms on repaired proof: {repair_fix!r}")

    refusals = cast("dict[str, dict[str, object]]", report["adversarial_refusals"])
    for key in ("admitted_proof", "injected_axiom", "altered_statement", "reciprocal_dependency"):
        entry = refusals.get(key)
        ensure(entry is not None and entry["refused"] is True, f"missing adversarial refusal {key!r}: {refusals!r}")
    ensure(
        refusals["altered_statement"]["refusal_reason"] == "altered_statement",
        f"altered_statement gave wrong refusal_reason: {refusals['altered_statement']!r}",
    )
    ensure(
        refusals["admitted_proof"]["refusal_reason"] == "admitted_proof",
        f"admitted_proof gave wrong refusal_reason: {refusals['admitted_proof']!r}",
    )
    ensure(
        refusals["injected_axiom"]["refusal_reason"] == "injected_axiom",
        f"injected_axiom gave wrong refusal_reason: {refusals['injected_axiom']!r}",
    )
    ensure(
        refusals["reciprocal_dependency"]["refusal_reason"] == "reciprocal_dependency",
        f"reciprocal_dependency gave wrong refusal_reason: {refusals['reciprocal_dependency']!r}",
    )

    backend = cast("dict[str, object]", report["interactive_backend"])
    ensure(backend["backend"] == "pyrocq+rocq-mcp", f"unexpected interactive_backend: {backend!r}")
    ensure(backend["license"] == "Apache-2.0" and backend["license_audit_passed"] is True, f"bad backend license: {backend!r}")
    pyrocq_info = cast("dict[str, object]", backend["pyrocq_server"])
    ensure(pyrocq_info["available"] is True, f"expected pyrocq-server available on toolchain lane: {pyrocq_info!r}")
    ensure(pyrocq_info["pin_matched"] is True, f"pyrocq-server SHA-256 pin mismatch: {pyrocq_info!r}")
    stepping = cast("dict[str, object]", report["interactive_stepping"])
    ensure(stepping["replayed"] is True, f"expected live pyrocq stepping: {stepping!r}")
    step_a = cast("dict[str, object]", stepping["fixture_a"])
    ensure(step_a["accepted"] is True and step_a["proof_finished"] is True, f"fixture A interactive step failed: {step_a!r}")
    step_b_bad = cast("dict[str, object]", stepping["fixture_b_broken"])
    ensure(step_b_bad["accepted"] is False, f"expected broken interactive step refusal: {step_b_bad!r}")
    step_b_ok = cast("dict[str, object]", stepping["fixture_b_repaired"])
    ensure(step_b_ok["accepted"] is True and step_b_ok["proof_finished"] is True, f"fixture B repaired step failed: {step_b_ok!r}")
    ensure(step_b_bad["session_reused"] is False and step_b_ok["session_reused"] is True,
           "the repaired attempt did not reuse the initial theorem state")
    ensure(step_b_bad["initial_goals"] == step_b_ok["initial_goals"], "repaired proof inherited previous tactics")
    rocq_mcp_info = cast("dict[str, object]", backend["rocq_mcp"])
    if rocq_mcp_info["available"]:
        smoke = cast("dict[str, object]", backend["rocq_mcp_smoke"])
        ensure(smoke["passed"] is True, f"rocq-mcp smoke check failed: {smoke!r}")


def _obligations_cache_and_premises() -> None:
    # 1. Rocq declarations over tools/rocq/packet_span_layout.v
    rocq_ob = proof_harness.list_obligations(_ROOT, "tools/rocq/packet_span_layout.v")
    ensure(rocq_ob["kind"] == "rocq", f"unexpected kind: {rocq_ob!r}")
    ensure(cast("int", rocq_ob["count"]) >= 15, f"expected >= 15 declarations in packet_span_layout.v: {rocq_ob['count']!r}")
    ob_list = cast("list[dict[str, object]]", rocq_ob["obligations"])
    names = {str(item["short_name"]): item for item in ob_list}
    ensure("pre_metadata_descriptor_fields_readable" in names, "missing theorem in packet_span_layout.v")
    target = names["pre_metadata_descriptor_fields_readable"]
    ensure(isinstance(target["line"], int) and target["line"] > 1, f"bad line: {target!r}")
    ensure(
        isinstance(target["statement_sha256"], str) and len(target["statement_sha256"]) == 64,
        f"missing statement digest: {target!r}",
    )

    # 2. HoldFast .hf obligations over examples/first_slice.hf
    hf_ob = proof_harness.list_obligations(_ROOT, "examples/first_slice.hf")
    ensure(hf_ob["kind"] == "holdfast", f"unexpected kind: {hf_ob!r}")
    ensure(hf_ob["module"] == "HoldFast.FirstSlice", f"unexpected module: {hf_ob!r}")
    ensure(hf_ob["ledger_count"] == 0, f"expected empty solver ledger in first_slice.hf: {hf_ob!r}")
    ensure(cast("int", hf_ob["count"]) >= 20, f"expected >= 20 math exports in first_slice.hf: {hf_ob!r}")
    hf_items = cast("list[dict[str, object]]", hf_ob["obligations"])
    law_items = [item for item in hf_items if item["short_name"] == "LawInhabitedByteCase"]
    ensure(len(law_items) == 1, f"expected LawInhabitedByteCase export: {law_items!r}")
    ensure(cast("int", law_items[0]["line"]) > 10, f"expected source line > 10: {law_items[0]!r}")

    # 3. Read-only rocq_cache query on live cache + synthetic isolated cache dir
    live_cache = proof_harness.query_rocq_cache(_ROOT)
    ensure(live_cache["read_only"] is True and live_cache["verification_bypassed"] is False, f"bad cache metadata: {live_cache!r}")

    with tempfile.TemporaryDirectory(prefix="holdfast-cache-query-") as tmp:
        cdir = Path(tmp)
        unit_src = b"Definition dummy : nat := 0.\n"
        vo_bytes = b"synthetic-vo"
        vo_sha = sha256_bytes(vo_bytes)
        key = sha256_bytes(b"synthetic-key")
        entry = cdir / key
        entry.mkdir()
        (entry / "packet_span_layout.v").write_bytes(unit_src)
        (entry / "packet_span_layout.vo").write_bytes(vo_bytes)
        (entry / "receipt.json").write_text(
            json.dumps({"key": key, "vo_sha256": {"packet_span_layout.vo": vo_sha}}),
            encoding="utf-8",
        )
        hit = proof_harness.query_rocq_cache(_ROOT, "packet_span_layout", cache_dir=cdir)
        ensure(hit["available"] is True and hit["key_status"] == "hit", f"expected hit: {hit!r}")
        ensure(hit["entry_count"] == 1 and len(cast("list[object]", hit["matching_keys"])) == 1, f"bad hit count: {hit!r}")
        miss = proof_harness.query_rocq_cache(_ROOT, "nonexistent_unit_xyz", cache_dir=cdir)
        ensure(miss["key_status"] == "miss", f"expected miss: {miss!r}")

    # 4. Deterministic premise search across tracked tools/rocq/*.v
    res1 = proof_harness.search_premises(_ROOT, "descriptor_entry_valid descriptor_field_readable", limit=5)
    res2 = proof_harness.search_premises(_ROOT, "descriptor_entry_valid descriptor_field_readable", limit=5)
    ensure(res1 == res2, "premise search must be deterministic")
    matches = cast("list[dict[str, object]]", res1["matches"])
    ensure(len(matches) >= 1, f"expected premise search matches: {res1!r}")
    top_names = {str(m["short_name"]) for m in matches}
    ensure("pre_metadata_descriptor_fields_readable" in top_names, f"expected theorem in top matches: {top_names!r}")


def _premise_ranking() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-premises-") as tmp:
        root = Path(tmp)
        paths = [root / f"part{i:02}.v" for i in range(40)]
        for path in paths:
            path.write_text("Lemma other : False.\nLemma weaker : target.\n", encoding="utf-8")
        paths[-1].write_text("Lemma target : True.\n", encoding="utf-8")
        with patch.object(proof_harness, "_tracked_rocq_paths", return_value=paths):
            listing = proof_harness.list_obligations(root)
            result = proof_harness.search_premises(root, "target", limit=3)
            best = proof_harness.search_premises(root, "target", limit=1)
            absent = proof_harness.search_premises(root, "absent")
        rows = cast("list[dict[str, object]]", listing["obligations"])
        ensure([row["source_path"] for row in rows] == [
            *(path.name, path.name) for path in paths[:-1]
        ] + [paths[-1].name], "declarations lost tracked file order")
        ensure(listing["count"] == result["indexed_count"] == best["indexed_count"]
               == absent["indexed_count"] == 79, "search skipped declarations after filling the limit")
        matches = cast("list[dict[str, object]]", result["matches"])
        ensure([row["source_path"] for row in matches] == ["part39.v", "part00.v", "part01.v"],
               "late stronger match or source tie order lost")
        ensure(best["matches"] == matches[:1] and absent["matches"] == [], "incorrect top or empty result")


def _dependency_license_boundary() -> None:
    accepted = proof_harness.check_dependency_licenses([
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)",
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Arith Lia.",
        {"name": "Katamaran", "license": "BSD-2-Clause"},
        {"name": "Diaframe", "license": "BSD-3-Clause"},
    ])
    ensure(len(accepted) == 4, "valid permissive declarations should pass")

    backend_probe = proof_harness.probe_interactive_backend()
    ensure(backend_probe["backend"] == "pyrocq+rocq-mcp", f"unexpected probe backend: {backend_probe!r}")
    ensure(backend_probe["license"] == "Apache-2.0", f"unexpected probe license: {backend_probe!r}")
    ensure(
        cast("dict[str, object]", backend_probe["pyrocq_server"])["pinned_commit"] == proof_harness.PINNED_PYROCQ_COMMIT,
        f"unexpected pyrocq pinned commit: {backend_probe!r}",
    )

    for bad in (
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: GPL-3.0-only *)",
        # REUSE-IgnoreEnd
        "(* License: LGPL-2.1 *)",
        "(* License: AGPL-3.0 *)",
        "(* License: CeCILL-C *)",
        "From AutoRocq Require Import Auto.",
        "From SMTCoq Require Import SMTCoq.",
        "Require Import Koika.Syntax.",
        "Require Import K\u00f4ika.Syntax.",
    ):
        with raises(ValueError):
            proof_harness.check_dependency_licenses([bad])


def _session_lifetime() -> None:
    source = "Theorem first : True.\nProof. exact I. Qed.\nTheorem second : True.\nProof. exact I. Qed.\n"
    commands: list[str] = []
    faults: dict[str, str] = {}
    step_ids: list[int] = []

    def exchange(_proc: object, payload: bytes) -> bytes:
        request = json.loads(payload)
        method, params = request["method"], request["params"]
        commands.append(method)
        response: dict[str, object] = {"id": request["id"], "jsonrpc": "2.0"}
        fault = faults.pop(method, None)
        if fault == "timeout":
            raise TimeoutError
        if fault == "malformed":
            return b"{}\n"
        if fault == "exit":
            return b""
        if method == "start":
            response["result"] = {"st": 1, "proof_finished": False}
        elif method == "goals":
            response["result"] = {"goals": [] if params["st"] != 1 else [{"ty": "True"}]}
        elif method == "run":
            step_ids.append(params["st"])
            response["result"] = {"st": 2, "proof_finished": True}
        else:
            if method == "release":
                ensure(params["states"] == [2], "release must keep the initial proof state")
            response["result"] = {}
        return (json.dumps(response) + "\n").encode()

    with (
        patch.object(proof_harness, "_resolve_pyrocq_server", return_value=Path(__file__)),
        patch.object(proof_harness, "PINNED_PYROCQ_SERVER_SHA256", file_sha256(Path(__file__))),
        patch.object(proof_session.ProofSession, "_exchange", side_effect=exchange),
        patch.object(proof_session.subprocess, "Popen") as launch,
        patch.object(proof_session, "_MAX_ATTEMPTS", 2),
    ):
        process = launch.return_value.__enter__.return_value
        process.poll.return_value = None

        def attempt(text: str = source, name: str = "first") -> dict[str, object]:
            return proof_harness.step_proof_interactive(text, ["exact I."], theorem_name=name, session=session)

        with contextlib.closing(proof_session.ProofSession()) as session:
            ensure(attempt()["session_reused"] is False, "first request cannot reuse")
            ensure(attempt()["session_reused"] is True, "matching theorem did not reuse")
            ensure(step_ids == [1, 1] and commands.count("start") == 1, "scripts shared a mutable cursor")
            ensure(commands.count("release") == 2, "completed script states leaked")
            ensure(attempt()["session_reused"] is False, "attempt limit ignored")
            ensure(attempt(name="second")["session_reused"] is False, "different theorem reused")
            ensure(attempt(source + "\n", "second")["session_reused"] is False, "different source reused")

            local = "From HoldFast Require Import Others.\n" + source
            for _ in range(2):
                ensure(attempt(local)["session_reused"] is False, "local imports may be stale")
            with patch.object(proof_harness, "PINNED_PYROCQ_SERVER_SHA256", "0" * 64):
                for _ in range(2):
                    ensure(attempt()["session_reused"] is False, "unpinned binary reused")

            for method, failure in (("run", "timeout"), ("release", "malformed"), ("goals", "exit")):
                faults[method] = failure
                result = attempt()
                ensure(result["accepted"] is False and bool(result["error"]), f"{failure} went undetected")
                result = attempt()
                ensure(result["accepted"] is True and result["session_reused"] is False, "dead session reused")
            process.poll.return_value = 1
            ensure(attempt()["session_reused"] is False, "exited worker reused")
            process.poll.return_value = None

        request = {
            "jsonrpc": "2.0", "method": "tools/call", "id": 1,
            "params": {"name": "step_proof", "arguments": {"source": source, "tactics": ["exact I."]}},
        }
        before = launch.call_count
        blocked = proof_harness.handle_mcp_request(request, root=_ROOT, replay_rocq=False)
        ensure(blocked is not None and "error" in blocked and launch.call_count == before, "ignored --no-rocq")
        for tactic in ("admit.", "Abort.", "native_compute.", "Axiom claimed : False."):
            with raises(ValueError):
                proof_harness.step_proof_interactive(source, [tactic])
        ensure(launch.call_count == before, "bypass reached pyrocq")
        for _ in range(2):
            inp = io.StringIO((json.dumps(request) + "\n") * 2)
            out = io.StringIO()
            proof_harness.serve_mcp_stdio(inp, out, root=_ROOT)
            flags = [json.loads(row)["result"]["structuredContent"]["session_reused"]
                     for row in out.getvalue().splitlines()]
            ensure(flags == [False, True], f"wrong stream lifetime: {flags}")
        ensure(process.kill.call_count == launch.call_count, "a worker survived cleanup")
        ensure(all(not call.kwargs["cwd"].exists() for call in launch.call_args_list), "workspace leaked")


def _mcp_stdio_roundtrip() -> None:
    good_stmt = "forall n : nat, n + 0 = n"
    good_src = (
        "Module McpTestMod.\n"
        f"Theorem mcp_add_zero : {good_stmt}.\n"
        "Proof.\n"
        "  intros n. induction n as [| n IH]; [reflexivity | simpl; rewrite IH; reflexivity].\n"
        "Qed.\n"
        "End McpTestMod.\n"
    )
    admitted_src = (
        "Module McpTestMod.\n"
        f"Theorem mcp_add_zero : {good_stmt}.\n"
        "Proof.\n  Admitted.\n"
        "End McpTestMod.\n"
    )
    requests = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}},
        {"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {"name": "search_premises", "arguments": {"query": "disjoint_test backing_byte", "limit": 3}},
        },
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {"name": "query_rocq_cache", "arguments": {"unit_name": "packet_span_layout"}},
        },
        {
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "verify_candidate_proof",
                "arguments": {
                    "module_name": "McpTestMod",
                    "theorem_name": "mcp_add_zero",
                    "expected_statement": good_stmt,
                    "candidate_source": good_src,
                },
            },
        },
        {
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "verify_candidate_proof",
                "arguments": {
                    "module_name": "McpTestMod",
                    "theorem_name": "mcp_add_zero",
                    "expected_statement": good_stmt,
                    "candidate_source": admitted_src,
                },
            },
        },
        {
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "step_proof",
                "arguments": {
                    "source": good_src,
                    "tactics": [
                        "intros n.",
                        "induction n as [| n IH]; [reflexivity | simpl; rewrite IH; reflexivity].",
                    ],
                    "theorem_name": "mcp_add_zero",
                    "module_name": "McpTestMod",
                },
            },
        },
    ]
    stdin_buf = io.StringIO("".join(json.dumps(req) + "\n" for req in requests))
    stdout_buf = io.StringIO()
    exit_code = proof_harness.serve_mcp_stdio(stdin_buf, stdout_buf, root=_ROOT, replay_rocq=True)
    ensure(exit_code == 0, f"MCP stdio exited {exit_code}")

    lines = [line for line in stdout_buf.getvalue().splitlines() if line.strip()]
    ensure(len(lines) == 7, f"expected 7 JSON-RPC responses (notification has no reply), got {len(lines)}")
    responses = [cast("dict[str, object]", json.loads(line)) for line in lines]
    ensure([r["id"] for r in responses] == [1, 2, 3, 4, 5, 6, 7], f"unexpected response ids: {responses!r}")

    # 1: initialize
    init_res = cast("dict[str, object]", responses[0]["result"])
    ensure(init_res["protocolVersion"] == "2024-11-05", f"bad protocolVersion: {init_res!r}")

    # 2: tools/list
    tools_res = cast("dict[str, object]", responses[1]["result"])
    tool_names = {t["name"] for t in cast("list[dict[str, object]]", tools_res["tools"])}
    ensure(
        tool_names == {
            "list_obligations",
            "probe_proof",
            "query_rocq_cache",
            "search_premises",
            "verify_candidate_proof",
            "golf_proof",
            "step_proof",
        },
        f"unexpected MCP tools: {tool_names!r}",
    )

    # 3: search_premises
    prem_res = cast("dict[str, object]", responses[2]["result"])
    ensure(prem_res["isError"] is False, f"search_premises failed: {prem_res!r}")
    prem_body = cast("dict[str, object]", prem_res["structuredContent"])
    ensure(cast("int", prem_body["count"]) >= 1, f"expected premise matches: {prem_body!r}")

    # 4: query_rocq_cache
    cache_res = cast("dict[str, object]", responses[3]["result"])
    ensure(cache_res["isError"] is False, f"query_rocq_cache failed: {cache_res!r}")
    cache_body = cast("dict[str, object]", cache_res["structuredContent"])
    ensure(cache_body["verification_bypassed"] is False and cache_body["read_only"] is True, f"bad cache body: {cache_body!r}")

    # 5: verify_candidate_proof (accepted)
    ok_res = cast("dict[str, object]", responses[4]["result"])
    ensure(ok_res["isError"] is False, f"valid candidate refused: {ok_res!r}")
    ok_body = cast("dict[str, object]", ok_res["structuredContent"])
    ensure(ok_body["accepted"] is True and ok_body["assumptions"] == [] and ok_body["rocqchk_axioms"] == [], f"bad verify body: {ok_body!r}")

    # 6: verify_candidate_proof (Admitted refused)
    bad_res = cast("dict[str, object]", responses[5]["result"])
    ensure(bad_res["isError"] is True, f"Admitted candidate must set isError=True: {bad_res!r}")
    bad_body = cast("dict[str, object]", bad_res["structuredContent"])
    ensure(bad_body["accepted"] is False and bad_body["refusal_reason"] == "admitted_proof", f"unexpected refusal: {bad_body!r}")

    # 7: step_proof interactive stepping
    step_res = cast("dict[str, object]", responses[6]["result"])
    ensure(step_res["isError"] is False, f"step_proof failed: {step_res!r}")
    step_body = cast("dict[str, object]", step_res["structuredContent"])
    ensure(step_body["accepted"] is True and step_body["proof_finished"] is True, f"bad step_proof body: {step_body!r}")


def _cli_qualify_smoke() -> None:
    stdout_buf = io.StringIO()
    with contextlib.redirect_stdout(stdout_buf):
        rc = holdfast_parser.main(["proof-harness", "--qualify", "--no-rocq"])
    ensure(rc == 0, f"holdfast-parser proof-harness --qualify --no-rocq exited {rc}")
    payload = cast("dict[str, object]", json.loads(stdout_buf.getvalue()))
    ensure(payload["accepted"] is True, f"CLI qualify failed: {payload!r}")
    ensure(payload["attended_human_hours"] is None, f"missing attended_human_hours=None: {payload!r}")
    ensure(payload["rocq_replayed"] is False, f"expected rocq_replayed=False: {payload!r}")

    stub = {"accepted": True, "rocq_replayed": True, "attended_human_hours": None, "machine_wall_seconds": 0.123}
    dispatch_buf = io.StringIO()
    with (
        patch.object(proof_harness, "qualify_proof_harness", return_value=stub) as qualify_fn,
        contextlib.redirect_stdout(dispatch_buf),
    ):
        rc_live = holdfast_parser.main(["proof-harness", "--qualify"])
    ensure(rc_live == 0, f"holdfast-parser proof-harness --qualify exited {rc_live}")
    qualify_fn.assert_called_once_with(_ROOT, replay_rocq=True)
    ensure(json.loads(dispatch_buf.getvalue()) == stub, "CLI --qualify dropped dispatched payload")


def cases() -> list[Case]:
    return [
        Case("dependency-license-boundary", _dependency_license_boundary, lane="any"),
        Case("qualify-proof-harness-rocq", _qualify_proof_harness_rocq, lane="toolchain"),
        Case("obligations-cache-and-premises", _obligations_cache_and_premises, lane="toolchain"),
        Case("premise-ranking", _premise_ranking),
        Case("session-lifetime", _session_lifetime, lane="any"),
        Case("mcp-stdio-roundtrip", _mcp_stdio_roundtrip, lane="toolchain"),
        Case("cli-proof-harness-qualify-smoke", _cli_qualify_smoke, lane="toolchain"),
    ]
