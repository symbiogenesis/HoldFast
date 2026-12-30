# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for always-rendered canonical golden specification closures."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import parser as holdfast_parser
from toolchain import spec_closure
from toolchain.cli import holdfast_parser as cli

ROOT = TOOLS.parent


def _golden_spec_closure_invariance_and_drift() -> None:
    baseline = b"""module SpecClosureDemo;
import Base as B;

const Nat PrivateLimit = 10;
definition bool HelperBound(Nat x) => x <= PrivateLimit;

public Nat ClampStep(Nat x)
    requires HelperBound(x)
    ensures result <= PrivateLimit
{
    return x;
}

public lemma ClampLemma(Nat x)
    requires HelperBound(x)
    ensures x <= PrivateLimit
    proof {
        assert x <= 10;
    }
"""
    # The public specification ignores changes to implementation bodies, proofs and comments.
    pure_impl_edit = b"""// harmless comment
module SpecClosureDemo;
import Base as B;

const Nat PrivateLimit = 10;
definition bool HelperBound(Nat x) => x <= PrivateLimit;

public Nat ClampStep(Nat x)
    requires HelperBound(x)
    ensures result <= PrivateLimit
{
    let y = x + 0;
    return y;
}

public lemma ClampLemma(Nat x)
    requires HelperBound(x)
    ensures x <= PrivateLimit
    proof {
        assert x <= PrivateLimit;
    }
"""
    # PrivateLimit belongs to the specification because the public contract uses HelperBound.
    helper_tampered = baseline.replace(b"const Nat PrivateLimit = 10;", b"const Nat PrivateLimit = 99;")
    # A weaker postcondition must also change the specification.
    contract_weakened = baseline.replace(b"ensures result <= PrivateLimit", b"ensures result >= 0")

    with holdfast_parser.cached_build(ROOT) as compiled, tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "demo.hf"
        golden = work / "demo.spec-closure.golden"
        src.write_bytes(baseline)

        tree = holdfast_parser.parse_source(compiled, baseline, surface=True)
        closure = spec_closure.extract_closure(baseline, tree)
        helpers = cast("dict[str, object]", closure["transitive_helpers"])
        ensure("PrivateLimit" in helpers, f"missing transitive constant: {closure}")
        ensure("HelperBound" in helpers, f"missing transitive helper: {closure}")

        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["spec-closure", str(src), "--write", str(golden)])
        ensure(code == 0 and golden.is_file(), f"spec-closure --write failed: {code}")

        # Pure impl/proof/comment edit matches golden with exit 0
        src.write_bytes(pure_impl_edit)
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["spec-closure", str(src), "--check", str(golden)])
        ensure(code == 0, f"pure impl/proof edit drifted golden spec closure: {buf.getvalue()}")
        match_payload = json.loads(buf.getvalue())
        ensure(match_payload["accepted"] is True and match_payload["status"] == "matched",
               f"unexpected match payload: {match_payload}")

        # Transitive private helper tamper drifts with exit 1
        src.write_bytes(helper_tampered)
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["spec-closure", str(src), "--check", str(golden)])
        ensure(code == 1, f"transitive helper tamper was not caught: {buf.getvalue()}")
        drift_payload = json.loads(buf.getvalue())
        ensure(
            drift_payload["accepted"] is False
            and '-    "value": "10"' in str(drift_payload["diff"])
            and '+    "value": "99"' in str(drift_payload["diff"]),
            f"missing helper diff in drift payload: {drift_payload}",
        )

        # Public contract weakening drifts with exit 1
        src.write_bytes(contract_weakened)
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(["spec-closure", str(src), "--check", str(golden)])
        ensure(code == 1, f"public contract weakening was not caught: {buf.getvalue()}")


def cases() -> list[Case]:
    return [
        Case(
            "golden spec closure invariance and transitive helper drift",
            _golden_spec_closure_invariance_and_drift,
            lane="toolchain",
        ),
    ]
