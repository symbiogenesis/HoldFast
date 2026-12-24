# SPDX-License-Identifier: Apache-2.0
"""Host-independent controls for the [Rust trial](../../docs/language/systems-profile.md#rust-caller-trial)."""

import subprocess
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import first_slice, packet_rust
from toolchain.hashing import file_sha256

ROOT = TOOLS.parent


def _reject_changed_source_or_object() -> None:
    ensure(file_sha256(ROOT / first_slice.EXAMPLE) == packet_rust._PACKET_SOURCE_SHA256, "packet source pin drifted")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        source = work / first_slice.EXAMPLE
        source.parent.mkdir(parents=True)
        source.write_bytes((ROOT / first_slice.EXAMPLE).read_bytes() + b"\n")
        with raises(ValueError) as caught:
            packet_rust.qualify(work, None)
        ensure("source changed" in str(caught.exception), "source drift reached the generator")
        packet_rust._prepare_workspace(ROOT, work, "/* packet */")
        obj = work / "target/release/build/holdfast-packet-test/out/packet.o"
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"wrong object")
        with patch.object(packet_rust, "_run", return_value="") as run, raises(ValueError) as caught:
            packet_rust._build_and_check_artifacts(work)
        ensure("different C object" in str(caught.exception) and run.call_count == 1, "object drift reached execution")


def _verify_component_proof() -> None:
    ensure(packet_rust._verify_source_receipt(ROOT, None, "component") is None, "an unbound caller claimed a proof")
    receipt = Path("qualification.json")
    for component, trusted in ((None, 0), ("another", 0), ("component", 1), ("component", 0)):
        audit = {"statements_sha256": "statements", "solver_trusted_count": trusted,
                 first_slice.PACKET_SOURCE_PROOF.unit: "packet", first_slice.PACKET_SPAN_PROOF.unit: "span"}
        binding = {"protected_component_sha256": component, "receipt_sha256": "receipt", "source_proof_audit": audit}
        with patch.object(first_slice, "verify_bindings", return_value=binding) as verify:
            if component == "component" and not trusted:
                proof = packet_rust._verify_source_receipt(ROOT, receipt, "component")
                ensure(proof == {"receipt_sha256": "receipt", "statements_sha256": "statements",
                                 "packet_source": "packet", "span_layout": "span",
                                 "solver_trusted_count": 0, "proof_replayed": False},
                       "caller changed the retained source proof")
            else:
                with raises(ValueError):
                    packet_rust._verify_source_receipt(ROOT, receipt, "component")
            verify.assert_called_once_with(ROOT, receipt)


def _require_expected_client_results() -> None:
    for status, message in ((0, "error[E0506]"), (-1, "error[E0506]"), (1, "error[E0001]")):
        result = subprocess.CompletedProcess(["rustc"], status, "", message)
        with patch.object(subprocess, "run", return_value=result), raises(ValueError):
            packet_rust._run(ROOT, "rustc", expected_error="error[E0506]")
    with patch.object(packet_rust, "_run", return_value="full Ok 4\n") as run, raises(ValueError):
        packet_rust._check_client_observations(ROOT)
    run.assert_called_once_with(ROOT, "target/release/packet-client")


def cases() -> list[Case]:
    return [Case("reject-source-or-object-drift", _reject_changed_source_or_object),
            Case("require-this-component-and-proof", _verify_component_proof),
            Case("require-complete-observations-and-specific-refusals", _require_expected_client_results)]
