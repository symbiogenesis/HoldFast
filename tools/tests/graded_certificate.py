# SPDX-License-Identifier: Apache-2.0
"""Replay and audit graded source certificates used by the behavioral fixtures."""

import hashlib
import re
import subprocess
from pathlib import Path

from tests.harness import TOOLS, ensure
from toolchain import proofenv, rocq_cache, solver_ledger

_SUPPORT = ("graded_pure.v", "graded_domains.v", "graded_core.v", "graded_core_source.v")


def verify_source_certificate(directory: Path, kernel_hashes: dict[str, str],
                              certificate: str, soundness_theorem: str) -> None:
    ensure(set(kernel_hashes) == set(_SUPPORT), f"wrong Rocq support closure: {set(kernel_hashes)}")
    support = [(name, (TOOLS / "rocq" / name).read_bytes()) for name in _SUPPORT]
    for name, raw in support:
        ensure(hashlib.sha256(raw).hexdigest() == kernel_hashes[name], f"unbound Rocq support {name}")
    compiler = [*proofenv.rocq_command(), "-q"]
    rocq_cache.materialize_units(directory, support, compiler=compiler)
    unit = directory / "SourceProof.v"
    # The certificate prints computed rows to stdout. Capture the assumption reports separately.
    capture_marker = "Example source_capture_rows_match :"
    capture_audit = (
        'Redirect "CaptureAssumptions" Print Assumptions source_capture_rows_match.\n'
        if capture_marker in certificate else ""
    )
    unit.write_text(
        certificate + f'\nRedirect "SoundnessAssumptions" Print Assumptions GradedCoreSource.{soundness_theorem}.\n'
        'Redirect "CertificateAssumptions" Print Assumptions source_rows_match.\n' + capture_audit,
        encoding="utf-8",
    )
    audits = ("SoundnessAssumptions", "CertificateAssumptions")
    audit_names = (*audits, "CaptureAssumptions") if capture_audit else audits
    compiled = rocq_cache.compile_cached_unit(
        directory,
        unit.name,
        compiler=compiler,
        timeout=30,
        redirect_outputs=tuple(f"{name}.out" for name in audit_names),
    )
    ensure(compiled.returncode == 0, compiled.stderr)
    for name in audit_names:
        output = (directory / f"{name}.out").read_text(encoding="utf-8")
        solver_ledger.audit(output, 1, "GradedCoreSource", ())

    marker = "Example source_rows_match : source_reports = "
    prefix, found, rows = certificate.partition(marker)
    expected, newline, proofs = rows.partition("\n")
    ensure(bool(found) and bool(newline) and expected.startswith("[Ok [") and expected.endswith("]."),
           "certificate has no reported demand rows")
    unit.write_text(prefix + marker + "[].\n" + proofs, encoding="utf-8")
    refused = subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True,
                             text=True, encoding="utf-8", check=False, timeout=30)
    ensure(refused.returncode != 0 and "Unable to unify" in refused.stderr, refused.stderr)

    if capture_audit:
        prefix, _, rows = certificate.partition(capture_marker)
        statement, marker, weights = rows.partition("= Ok [")
        stale, edits = re.subn(r"\b[0-9]+\b", lambda match: str(int(match[0]) + 1), weights, count=1)
        ensure(bool(marker) and edits == 1, "certificate has no direct capture weights")
        unit.write_text(prefix + capture_marker + statement + marker + stale, encoding="utf-8")
        refused = subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True,
                                 text=True, encoding="utf-8", check=False, timeout=30)
        ensure(refused.returncode != 0 and "Unable to unify" in refused.stderr, refused.stderr)
