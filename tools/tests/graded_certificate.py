# SPDX-License-Identifier: Apache-2.0
"""Replay and audit graded source certificates used by the behavioral fixtures."""

import hashlib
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
    unit.write_text(
        certificate + f'\nRedirect "SoundnessAssumptions" Print Assumptions GradedCoreSource.{soundness_theorem}.\n'
        'Redirect "CertificateAssumptions" Print Assumptions source_rows_match.\n',
        encoding="utf-8",
    )
    subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True, check=True, timeout=30)
    for name in ("SoundnessAssumptions", "CertificateAssumptions"):
        output = (directory / f"{name}.out").read_text(encoding="utf-8")
        solver_ledger.audit(output, 1, "GradedCoreSource", ())

    marker = "Example source_rows_match : source_reports = "
    prefix, found, rows = certificate.partition(marker)
    stale = rows.replace("Ok [", "Err (ErrBranchMismatch 99) :: [", 1)
    ensure(bool(found) and stale != rows, "certificate has no reported demand rows")
    unit.write_text(prefix + marker + stale, encoding="utf-8")
    refused = subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True,
                             text=True, encoding="utf-8", check=False, timeout=30)
    ensure(refused.returncode != 0, refused.stderr)
