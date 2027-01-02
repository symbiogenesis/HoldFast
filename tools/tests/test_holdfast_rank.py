# SPDX-License-Identifier: Apache-2.0
"""Compare generated rank and selection code with a flat frequency table."""

import shutil
from dataclasses import replace
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.span_imports import lower_pair
from toolchain import assurance_presets, packages, sync_lowering

_ROOT = TOOLS.parent


def _client() -> None:
    with temporary_directory() as directory:
        lock = directory / "quantiles.lock"
        packages.lock_package(_ROOT, _ROOT, "quantiles", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            _ROOT, _ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}), replay=True,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"unaudited rank claims: {report.violations}")
        covered = {(claim.module, claim.declaration) for claim in report.claims
                   if claim.establishing_outcome == "kernel-proof"}
        operations = ("Clear", "Build", "PrefixSum", "RangeSum", "Add", "Remove", "SelectByRank")
        expected = {("Collections.FenwickTree", name) for name in operations}
        expected.add(("Client.Quantiles", "UpperMedian"))
        expected.update(("Core.UInt32Codec", name) for name in ("ReadLittleEndian32", "WriteLittleEndian32"))
        ensure(expected <= covered, f"missing rank proofs: {expected - covered}")


def _instrument(unit: sync_lowering.LoweredModule) -> sync_lowering.LoweredModule:
    code = "extern void abort(void);\nstatic unsigned long reads, writes, extent;\n" + unit.c_source
    for site, counter in (("return backing[s->cursor + idx];", "reads"), ("backing[s->cursor + idx] = val;", "writes")):
        ensure(code.count(site) == 2, f"missing caller or provider span access: {site}")
        guard = "if (idx >= s->length || !s->cursor || s->cursor > extent || idx > extent - s->cursor) { abort(); }"
        code = code.replace(site, f"{guard} ++{counter}; {site}")
    return replace(unit, c_source=code)


def _lower(workspace: Path) -> sync_lowering.LoweredModule:
    unit, _ = lower_pair("fenwick-tree", "Collections.FenwickTree", "Core.UInt32Codec",
                         {"ReadLittleEndian32": 1, "WriteLittleEndian32": 1}, workspace=workspace)
    return unit


def _native() -> None:
    library = _ROOT / "stdlib"
    driver = (TOOLS / "tests/fixtures/rank.c").read_text(encoding="utf-8")
    unit = _lower(library)
    with temporary_directory() as workspace:
        for package in (Path("collections/fenwick-tree"), Path("core/uint32-codec")):
            shutil.copytree(library / package, workspace / package.name)
        path = workspace / "fenwick-tree/FenwickTree.hf"
        source = path.read_bytes()
        site = b"if (block <= remaining)"
        ensure(source.count(site) == 1, "missing rank selection decision")
        path.write_bytes(source.replace(site, b"if (block < remaining)"))
        mutant = _lower(workspace)
    sync_lowering.verify_lowered_c(_instrument(unit), driver, expected_stdout="rank histories passed\n")

    # A strict comparison loses zero-count blocks exactly at a rank boundary.
    with raises(RuntimeError) as error:
        sync_lowering.verify_lowered_c(_instrument(mutant), driver)
    ensure("C11 execution exited 1 at -O0" in str(error.exception) and "SelectByRank(" in str(error.exception),
           str(error.exception))


def cases() -> list[Case]:
    return [
        Case("Fenwick tree and upper median caller through a locked package", _client, lane="toolchain"),
        Case("Fenwick conversion, rank, selection, refusal and access bounds", _native, lane="toolchain"),
    ]
