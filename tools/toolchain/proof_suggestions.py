# SPDX-License-Identifier: Apache-2.0
"""Public inputs and untrusted replies for the [suggestion trial](../../docs/tooling/tooling-protocols.md#independent-proof-suggestions)."""

import json
from pathlib import Path
from typing import cast

from toolchain import lsp_workspace, math_inspection
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, unique_object
from toolchain.proof_probe import MAX_CANDIDATE_BYTES
from toolchain.source import SourceSnapshot


def request(root: Path, workspace: Path, lock: Path, client: Path, source: str, offset: int) -> bytes:
    """Open one justification in memory. Never send previous proof bytes to the tool."""
    uri = client.resolve().as_uri()
    overlay = SourceSnapshot(uri, 0, source, 1)
    goal = lsp_workspace.probe(workspace.resolve(), lock.resolve(), uri, {"source": source, "offset": offset},
                               {uri: overlay}, set())
    snapshot, laws = math_inspection.inspect_imported_laws(root, workspace, lock, str(goal["module"]))
    if snapshot.uri != uri or goal["lockHash"] != snapshot.dependencies["lock_sha256"]:
        raise ValueError("proof goal and inspection use different locks or modules")
    binding = cast("dict[str, object]", snapshot.export()["binding"])
    return canonical_bytes({"schema": 1, "producer": snapshot.producer["version"],
                            "snapshot": binding["snapshot_sha256"], "probe": goal,
                            "laws": laws})


def candidate(current_request: bytes, reply: bytes) -> str | None:
    """Extract a fresh expression for a separate compiler check."""
    if len(reply) > 32768 or exceeds_nesting(reply, 2):
        raise ValueError("oversized suggestion reply")
    result = json.loads(reply.decode("utf-8"), object_pairs_hook=unique_object)
    if (not isinstance(result, dict) or set(result) != {"schema", "requestHash", "candidate", "candidateHash"}
            or type(result["schema"]) is not int or result["schema"] != 1
            or result["requestHash"] != sha256_bytes(current_request)):
        raise ValueError("stale or malformed suggestion reply")
    expression = result["candidate"]
    if expression is None and result["candidateHash"] is None:
        return None
    if (not isinstance(expression, str) or not expression.strip()
            or len(expression.encode()) > MAX_CANDIDATE_BYTES
            or result["candidateHash"] != sha256_bytes(expression.encode())):
        raise ValueError("invalid suggestion expression or digest")
    return expression
