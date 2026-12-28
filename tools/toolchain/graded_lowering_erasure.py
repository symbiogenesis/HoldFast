# SPDX-License-Identifier: Apache-2.0
"""Q25be graded lowering and erasure qualification against Rocq and freestanding C11.

Contract owners:
- [Q25be](../../PLAN.md#q25be)
- [Dimensions and lawful domains](../../docs/extensions/graded-foundation.md#dimensions-and-lawful-domains)
- [Evidence for each deployed claim](../../docs/assurance/compiler-route-contract.md#evidence-for-each-deployed-claim)
"""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    HoldFastError,
    elaborate,
    first_slice,
    graded_exchange,
    graded_fold_source,
    graded_source,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.elaborate_types import _PRELUDE
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
ROCQ_DIR: Final = TOOLS_DIR / "rocq"
GRADED_LOWERING_ERASURE_V: Final = ROCQ_DIR / "graded_lowering_erasure.v"
FREEHOLD_CCOMP_PATH: Final = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP

ROCQ_DEPENDENCIES: Final[tuple[str, ...]] = (
    "graded_pure",
    "graded_domains",
    "graded_domain_exprs",
    "graded_cbv",
    "graded_cbv_span",
    "graded_modal",
    "graded_modal_cbv",
    "graded_cbv_erasure",
)

GRADED_LOWERING_ERASURE_THEOREMS: Final[tuple[str, ...]] = (
    "erased_components_occupy_zero_bytes",
    "cbv_lowering_erasure_simulation",
    "cbv_lowering_preserves_order_and_writeback",
    "cbv_lowering_preserves_frame",
    "cbv_lowering_preserves_failure_prefix",
    "erased_witness_noninterference",
    "box0_payload_erased_in_modal_cbv",
    "grade_ty_convertible_sound",
    "natbound_grade_monotonicity",
    "natexact_mismatched_grade_refused",
    "unrelated_box_grade_return_refused",
    "eval_gexpr_subst",
    "generic_record_subst_preserves_soundness",
    "generic_record_underprovisioned_pattern_refused",
    "stale_type_use_demand_row_refused",
    "exact_lowering_erasure_example",
    "bound_lowering_erasure_failure_example",
)

EXACT_ERASURE_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module ExactLoweringErasure;

public record Box<T, grade q : NatExact>(T Value @ q);
public record IndexedFrame(Nat Extent, Vec<Nat, (Extent)> Samples);

public definition Nat ExactZeroBinder(
    Nat unused @ NatExact(0, 0),
    Nat live @ NatExact(2, 0)
) => live + live;

public definition Vec<Nat, (extent + extent)> TypeOnlyIndexField(
    Nat extent @ NatExact(0, 4),
    Vec<Nat, (extent + extent)> samples @ NatExact(1, 0)
) => samples;

public definition Nat OpenZeroBox(
    Box<Nat, 0> zeroBox @ NatExact(1, 0),
    Nat live @ NatExact(2, 0)
) => let Box(dead) = zeroBox in live + live;

public definition Box<Nat, 2> ReturnExactBox(Nat n @ NatExact(2, 0)) => Box<Nat, 2>(n);

public definition Box<Nat, (q + r)> PromAddExact<grade q : NatExact, grade r : NatExact>(
    Nat n @ (q + r)
) => Box<Nat, (q + r)>(n);

public definition Fn(Vec<Nat, (IndexedFrame(n + n, samples).Extent)> values @ NatExact(1)) ->
    Vec<Nat, (IndexedFrame(n + n, samples).Extent)>
BuildAndEraseExtent(
    Nat n @ NatExact(0),
    Vec<Nat, (n + n)> samples @ NatExact(0)
) => match (IndexedFrame(n + n, samples)) as whole :
    Fn(Vec<Nat, (whole.Extent)> values @ NatExact(1)) -> Vec<Nat, (whole.Extent)> {
    IndexedFrame(extent, payload) =>
        (Vec<Nat, (IndexedFrame(extent, payload).Extent)> same @ NatExact(1)) => same,
};
"""

BOUNDED_ERASURE_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module BoundedLoweringErasure;

public record Box<T, grade q : NatBound>(T Value @ q);
public record IndexedFrame(Nat Extent, Vec<Nat, (Extent)> Samples);

public definition Nat BoundedZeroBinder(
    Nat unused @ NatBound(0, 0),
    Nat live @ NatBound(3, 0)
) => live + live;

public definition Vec<Nat, (extent + extent)> BoundedTypeOnlyIndex(
    Nat extent @ NatBound(0, 4),
    Vec<Nat, (extent + extent)> samples @ NatBound(2, 0)
) => samples;

public definition Nat BoundedZeroBox(
    Box<Nat, 0> zeroBox @ NatBound(1, 0),
    Nat live @ NatBound(3, 0)
) => let Box(dead) = zeroBox in live + live;

public definition Box<Nat, 3> ReturnBoundedBox(Nat n @ NatBound(3, 0)) => Box<Nat, 3>(n);

public definition Box<Nat, (q + r)> PromAddBound<grade q : NatBound, grade r : NatBound>(
    Nat n @ (q + r)
) => Box<Nat, (q + r)>(n);

public definition Fn(Vec<Nat, (IndexedFrame(n + n, samples).Extent)> values @ NatBound(2)) ->
    Vec<Nat, (IndexedFrame(n + n, samples).Extent)>
BuildAndEraseExtentBound(
    Nat n @ NatBound(0),
    Vec<Nat, (n + n)> samples @ NatBound(1)
) => match (IndexedFrame(n + n, samples)) as whole :
    Fn(Vec<Nat, (whole.Extent)> values @ NatBound(2)) -> Vec<Nat, (whole.Extent)> {
    IndexedFrame(extent, payload) =>
        (Vec<Nat, (IndexedFrame(extent, payload).Extent)> same @ NatBound(2)) => same,
};
"""

RUNTIME_ERASURE_TEMPLATE: Final[str] = """// SPDX-License-Identifier: Apache-2.0
module RuntimeErasureModule;

public record ScopedCell<ghost Nat witness, ghost Nat box0, ghost Nat extent>(byte Value);
public record AccBox(byte Total, byte Steps);

public definition Nat ExactZeroAndUse(
    Nat unused @ NatExact(0, 0),
    Nat live @ NatExact(2, 0)
) => live + live;

private byte BumpAcc(ref AccBox acc, byte delta) {
    acc = AccBox(acc.Total.WrappingAdd(delta), acc.Steps.WrappingAdd(1u8));
    return acc.Total;
}

public byte WriteScopedCell<ghost Nat witness, ghost Nat box0, ghost Nat extent>(
    ScopedCell<witness, box0, extent> cell,
    ref Span<byte> dst,
    usize offset,
    usize len,
    usize idx
)
    requires dst.CanRead && dst.CanWrite
    requires offset <= dst.Length && len <= dst.Length - offset && idx < len
{
    var sliceBuf = dst.Slice(offset, len);
    let prev = sliceBuf[idx];
    sliceBuf[idx] = cell.Value;
    return prev;
}

public byte RunCbvSequence(
    ref AccBox acc,
    ref Span<byte> dst,
    byte a,
    byte b
)
    requires dst.CanRead && dst.CanWrite && dst.Length >= 4usize
{
    let ScopedCell<WITNESS_A, BOX0_A, EXTENT_A> c1 = ScopedCell(BumpAcc(ref acc, a));
    let first = WriteScopedCell(c1, ref dst, 1usize, 2usize, 0usize);
    let ScopedCell<WITNESS_B, BOX0_B, EXTENT_B> c2 = ScopedCell(BumpAcc(ref acc, b));
    let second = WriteScopedCell(c2, ref dst, 1usize, 2usize, 1usize);
    return first.WrappingAdd(second).WrappingAdd(acc.Total);
}

public Result<byte, ArithmeticError> CancelOnOverflow(
    ref AccBox acc,
    byte baseVal,
    byte delta,
    byte suffixDelta
) {
    let checked = u8.CheckedAdd(baseVal, delta)?;
    let s1 = BumpAcc(ref acc, checked);
    let s2 = BumpAcc(ref acc, suffixDelta);
    return Ok(s1.WrappingAdd(s2));
}
"""

WITNESS_VARIANTS: Final[tuple[tuple[str, dict[str, str]], ...]] = (
    (
        "witness_a",
        {
            "WITNESS_A": "17",
            "BOX0_A": "42",
            "EXTENT_A": "9",
            "WITNESS_B": "3",
            "BOX0_B": "0",
            "EXTENT_B": "5",
        },
    ),
    (
        "witness_b",
        {
            "WITNESS_A": "999",
            "BOX0_A": "123",
            "EXTENT_A": "77",
            "WITNESS_B": "88",
            "BOX0_B": "0",
            "EXTENT_B": "11",
        },
    ),
)

_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    unsigned char backing[8] = {10U, 20U, 30U, 40U, 50U, 60U, 70U, 80U};
    struct holdfast_span_byte dst = {0UL, 0UL, 4UL, 1, 1, 0};
    struct holdfast_AccBox acc = {0U, 0U};
    unsigned char seq_ret = RunCbvSequence(backing, &acc, &dst, 5U, 7U);

    struct holdfast_AccBox ok_acc = {1U, 0U};
    struct holdfast_result_u8_arith res_ok = {0};
    CancelOnOverflow(&res_ok, &ok_acc, 10U, 20U, 3U);

    struct holdfast_AccBox err_acc = {1U, 0U};
    struct holdfast_result_u8_arith res_err = {0};
    CancelOnOverflow(&res_err, &err_acc, 250U, 10U, 3U);

    printf("sz=%lu seq=%u acc=%u,%u span=%u,%u,%u,%u ok=%d:%u:%u,%u err=%d:%d:%u,%u\\n",
           (unsigned long)sizeof(struct holdfast_ScopedCell),
           seq_ret, acc.Total, acc.Steps,
           backing[0], backing[1], backing[2], backing[3],
           res_ok.is_ok, res_ok.ok, ok_acc.Total, ok_acc.Steps,
           res_err.is_ok, res_err.err, err_acc.Total, err_acc.Steps);
    return 0;
}
"""

_EXPECTED_STDOUT: Final[str] = (
    "sz=1 seq=62 acc=12,2 span=10,5,12,40 ok=1:65:34,2 err=0:1:1,0\n"
)

_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    unsigned char backing[8] = {10U, 20U, 30U, 40U, 50U, 60U, 70U, 80U};
    struct holdfast_span_byte dst = {0UL, 0UL, 4UL, 1, 1, 0};
    struct holdfast_AccBox acc = {0U, 0U};
    unsigned char seq_ret = RunCbvSequence(backing, &acc, &dst, 5U, 7U);
    if (sizeof(struct holdfast_ScopedCell) != 1UL) return 1;
    if (seq_ret != 62U || acc.Total != 12U || acc.Steps != 2U) return 2;
    if (backing[0] != 10U || backing[1] != 5U || backing[2] != 12U || backing[3] != 40U) return 3;

    struct holdfast_AccBox ok_acc = {1U, 0U};
    struct holdfast_result_u8_arith res_ok = {0};
    CancelOnOverflow(&res_ok, &ok_acc, 10U, 20U, 3U);
    if (!res_ok.is_ok || res_ok.ok != 65U || ok_acc.Total != 34U || ok_acc.Steps != 2U) return 4;

    struct holdfast_AccBox err_acc = {1U, 0U};
    struct holdfast_result_u8_arith res_err = {0};
    CancelOnOverflow(&res_err, &err_acc, 250U, 10U, 3U);
    if (res_err.is_ok || res_err.err != 1 || err_acc.Total != 1U || err_acc.Steps != 0U) return 5;
    return 0;
}
"""


def _resolve_optional_ccomp(ccomp_path: Path | None) -> Path | None:
    """Resolve explicit ``ccomp_path`` or gate cleanly on optional FreeHold ``ccomp``."""
    resolved = first_slice._resolve_ccomp(ccomp_path)
    if resolved is not None:
        return resolved
    if ccomp_path is None and FREEHOLD_CCOMP_PATH.is_file():
        return FREEHOLD_CCOMP_PATH.resolve()
    return None


def _instantiate_runtime_source(mapping: dict[str, str]) -> bytes:
    text = RUNTIME_ERASURE_TEMPLATE
    for placeholder, replacement in mapping.items():
        text = text.replace(placeholder, replacement)
    return text.encode("utf-8")


def _verify_erasure_c_projection(c_source: str) -> dict[str, object]:
    """Verify erased witnesses occupy 0 struct and argument bytes in lowered C11."""
    struct_match = re.search(
        r"struct holdfast_ScopedCell\s*\{(?P<body>[^}]*)\};",
        c_source,
        flags=re.MULTILINE,
    )
    if struct_match is None:
        raise ValueError("lowered C missing struct holdfast_ScopedCell")
    fields = [
        line.strip()
        for line in struct_match.group("body").splitlines()
        if line.strip()
    ]
    if fields != ["unsigned char Value;"]:
        raise ValueError(
            f"ScopedCell leaked non-zero erased struct fields into lowered C: {fields!r}"
        )

    proto_match = re.search(
        r"WriteScopedCell\((?P<params>[^)]*)\)",
        c_source,
    )
    if proto_match is None:
        raise ValueError("lowered C missing WriteScopedCell prototype")
    params_text = proto_match.group("params")
    for leaked in ("witness", "box0", "extent"):
        if re.search(rf"\b{leaked}\b", params_text):
            raise ValueError(
                f"WriteScopedCell leaked erased parameter '{leaked}' into C signature: {params_text!r}"
            )
    return {
        "scoped_cell_fields": fields,
        "write_scoped_cell_params": [p.strip() for p in params_text.split(",")],
    }


def _run_c_variants(
    c_source_left: str,
    c_source_right: str,
    driver_left: str,
    driver_right: str,
) -> tuple[str, str]:
    """Compile and run two C11 variants at -O2 and return their stdout strings."""
    outputs: list[str] = []
    with tempfile.TemporaryDirectory(prefix="holdfast-gle-obs-") as tmp:
        tmp_dir = Path(tmp)
        for idx, (c_src, drv) in enumerate(((c_source_left, driver_left), (c_source_right, driver_right))):
            c_path = tmp_dir / f"variant_{idx}.c"
            exe_path = tmp_dir / f"variant_{idx}"
            c_path.write_text(f"{c_src}\n{drv}\n", encoding="utf-8", newline="")
            comp = subprocess.run(
                ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(exe_path)],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise ValueError(f"C11 compilation failed for variant {idx}: {comp.stderr.strip()}")
            run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != 0:
                raise ValueError(f"C11 execution exited {run.returncode} for variant {idx}")
            outputs.append(run.stdout)
    return outputs[0], outputs[1]


def _check_observation_agreement(
    c_source_left: str,
    c_source_right: str,
    driver_c: str,
    *,
    driver_right: str | None = None,
    check_layout: bool = True,
) -> dict[str, object]:
    """Compile and execute two lowered C variants and require identical runtime observations."""
    if check_layout:
        _verify_erasure_c_projection(c_source_left)
        _verify_erasure_c_projection(c_source_right)

    out_left, out_right = _run_c_variants(
        c_source_left,
        c_source_right,
        driver_c,
        driver_c if driver_right is None else driver_right,
    )
    if out_left != out_right:
        raise ValueError(
            f"erased witness leaked into runtime observations:\n"
            f"left:  {out_left!r}\nright: {out_right!r}"
        )
    return {"stdout": out_left, "stdout_sha256": sha256_bytes(out_left.encode("utf-8"))}


def _bind_certificate(
    emission: str,
    source_sha256: str,
    declaration: str,
    domain: graded_source.GradeDomain,
    report: dict[str, object],
) -> tuple[bytes, str]:
    """Require ordinary elaboration and independent demand replay to agree on the derivation."""
    certificate = report["gallina"]
    if (
        not isinstance(certificate, str)
        or report["status"] != "checked"
        or report["source_sha256"] != source_sha256
        or report["declaration"] != declaration
        or report["domain"] != domain.value
        or certificate.count(f"(* Source SHA256: {source_sha256} *)") != 1
    ):
        raise ValueError(f"{declaration}: stale graded source or demand certificate")
    solver_ledger.check_kernel_profile(certificate)
    if solver_ledger.ledger(certificate):
        raise ValueError(f"{declaration}: graded certificate relies on solver axioms")
    receipt = json_digest({"certificate": certificate, "support": report["kernel_sha256"]})
    if emission.count(f"(* Graded replay {declaration} {domain.value}: SHA256 {receipt} *)") != 1:
        raise ValueError(f"{declaration}: graded replay differs from elaboration")
    digest = sha256_bytes(certificate.encode())
    if emission.count(f"(* CBV erasure link for {declaration}: cert {digest[:16]},") != 1:
        raise ValueError(f"{declaration}: stale erasure link")
    return certificate.encode(), receipt


def _replay_graded_fixture(
    root: Path,
    compiled: parser.Build,
    source: bytes,
    domain: graded_source.GradeDomain,
    declarations: tuple[str, ...],
) -> graded_exchange.GradedClient:
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{checked.module} relies on solver axioms: {ledger}")

    correspondence_theorems = [
        line.split()[1]
        for line in checked.gallina.splitlines()
        if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
    ]
    if correspondence_theorems != [f"holdfast_erased_{name}_correspondence" for name in declarations]:
        raise ValueError(f"{checked.module}: incomplete or unexpected erasure correspondence inventory")

    decl_reports: dict[str, dict[str, object]] = {}
    certificates: dict[str, bytes] = {}
    with tempfile.TemporaryDirectory(prefix=f"holdfast-gle-{domain.value.lower()}-") as tmp:
        hf_path = Path(tmp) / f"{checked.module}.hf"
        hf_path.write_bytes(source)
        for decl in declarations:
            rep = graded_source.check(root, hf_path, decl, domain=domain)
            certificates[decl], receipt = _bind_certificate(
                checked.gallina, checked.source_sha256, decl, domain, rep,
            )
            decl_reports[decl] = {
                "replay_sha256": receipt,
                "certificate_sha256": sha256_bytes(certificates[decl]),
                "result_type_uses": rep["result_type_uses"],
                "annotation_type_uses": {
                    str(b["name"]): b["annotation_type_uses"]
                    for b in cast("list[dict[str, object]]", rep["binders"])
                },
                "binders": [
                    {
                        "name": b["name"],
                        "computation": b["computation"],
                        "type": b["type"],
                    }
                    for b in cast("list[dict[str, object]]", rep["binders"])
                ],
                "zero_type_use_binders": [
                    z["name"] for z in cast("list[dict[str, object]]", rep["zero_type_use_binders"])
                ],
            }

    return graded_exchange.GradedClient(checked.module, checked.gallina.encode(), certificates, {
        "module": checked.module,
        "domain": domain.value,
        "source_sha256": checked.source_sha256,
        "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "correspondence_theorems": correspondence_theorems,
        "declarations": decl_reports,
    })


def _run_negative_controls(
    compiled: parser.Build,
    clean_c_source: str,
) -> list[dict[str, object]]:
    results: list[dict[str, object]] = []
    source_controls: tuple[tuple[str, bytes, str], ...] = (
        (
            "nat_exact_allowance_violation",
            EXACT_ERASURE_SOURCE.replace(b"Nat live @ NatExact(2, 0)", b"Nat live @ NatExact(3, 0)"),
            "fails exact computation demand",
        ),
        (
            "nat_bound_allowance_violation",
            BOUNDED_ERASURE_SOURCE.replace(b"Nat live @ NatBound(3, 0)", b"Nat live @ NatBound(1, 0)"),
            "fails bounded computation demand",
        ),
        (
            "unrelated_box_grade_return",
            EXACT_ERASURE_SOURCE.replace(
                b"ReturnExactBox(Nat n @ NatExact(2, 0)) => Box<Nat, 2>(n);",
                b"ReturnExactBox(Nat n @ NatExact(2, 0)) => Box<Nat, 1>(n);",
            ),
            "fails exact computation demand",
        ),
        (
            "stale_type_use_demand_row",
            EXACT_ERASURE_SOURCE.replace(
                b"Vec<Nat, (extent + extent)> samples @ NatExact(1, 0)",
                b"Vec<Nat, extent> samples @ NatExact(1, 0)",
            ),
            "fails exact type-use demand",
        ),
        (
            "wrong_indexed_motive",
            EXACT_ERASURE_SOURCE.replace(
                b"(IndexedFrame(extent, payload).Extent)> same",
                b"(IndexedFrame(extent + 1, payload).Extent)> same",
            ),
            "modal motive specialization mismatch",
        ),
    )

    for name, bad_source, expected_substr in source_controls:
        parsed = parser.parse_source(compiled, bad_source, surface=True)
        try:
            elaborate.elaborate(bad_source, parsed)
        except HoldFastError as error:
            if expected_substr not in error.message:
                raise ValueError(
                    f"negative control '{name}' failed with unexpected message: {error.message}"
                ) from error
            results.append({
                "name": name,
                "layer": "elaboration",
                "kind": error.kind,
                "line": error.line,
                "column": error.column,
                "message": error.message,
            })
        else:
            raise AssertionError(f"negative control '{name}' unexpectedly passed elaboration")

    # Fault-injected C control:
    # (1) inject an un-erased witness byte into struct holdfast_ScopedCell (caught by layout check), and
    # (2) leak distinct erased witness values into runtime output (caught by observation-agreement check).
    leaked_c = clean_c_source.replace(
        "struct holdfast_ScopedCell {\n    unsigned char Value;\n};",
        "struct holdfast_ScopedCell {\n    unsigned char Value;\n    unsigned char leaked_witness;\n};",
        1,
    )
    try:
        _verify_erasure_c_projection(leaked_c)
    except ValueError as caught_layout:
        layout_reason = str(caught_layout)
    else:
        raise AssertionError("fault-injected C struct leak escaped zero-byte layout verification")

    fault_c_a = clean_c_source.replace(
        "return prev;",
        "return (unsigned char)(prev ^ 17U);",
        1,
    )
    fault_c_b = clean_c_source.replace(
        "return prev;",
        "return (unsigned char)(prev ^ 99U);",
        1,
    )
    try:
        _check_observation_agreement(
            fault_c_a,
            fault_c_b,
            _DRIVER_C,
        )
    except ValueError as caught_obs:
        obs_reason = str(caught_obs)
    else:
        raise AssertionError("fault-injected C witness leak escaped observation-agreement check")

    results.append({
        "name": "fault_injected_witness_leak",
        "layer": "c11_erasure_observation",
        "caught_layout_error": layout_reason,
        "caught_observation_error": obs_reason,
    })
    return results


def qualify_graded_lowering_erasure(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25be graded lowering and erasure with Rocq/rocqchk and C11/CompCert."""
    resolved_ccomp = _resolve_optional_ccomp(ccomp_path)
    rocq_text = GRADED_LOWERING_ERASURE_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"graded_lowering_erasure.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        units: list[tuple[str, bytes]] = [
            ("graded_cbv_span_carrier.v", _PRELUDE.encode("utf-8")),
            *((f"{dep}.v", (ROCQ_DIR / f"{dep}.v").read_bytes()) for dep in ROCQ_DEPENDENCIES),
            ("graded_lowering_erasure.v", rocq_text.encode("utf-8")),
        ]
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=("graded_lowering_erasure",),
            theorem_refs=[f"GradedLoweringErasure.{name}" for name in GRADED_LOWERING_ERASURE_THEOREMS],
            module_name="GradedLoweringErasure",
            audit_filename="AuditGradedLoweringErasure.v",
            prefix="holdfast-graded-lowering-erasure-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in GradedLoweringErasure: {axioms}")
        rocq_verified = True

    with parser.cached_build(root) as compiled:
        fold_report = graded_fold_source.qualify(
            root, compiled, (root / graded_fold_source.FIXTURE).read_bytes(), replay=replay_rocq,
            ccomp_path=resolved_ccomp,
        )
        exact = _replay_graded_fixture(
            root,
            compiled,
            EXACT_ERASURE_SOURCE,
            graded_source.GradeDomain.EXACT,
            (
                "ExactZeroBinder",
                "TypeOnlyIndexField",
                "OpenZeroBox",
                "ReturnExactBox",
                "PromAddExact",
                "BuildAndEraseExtent",
            ),
        )
        bounded = _replay_graded_fixture(
            root,
            compiled,
            BOUNDED_ERASURE_SOURCE,
            graded_source.GradeDomain.BOUND,
            (
                "BoundedZeroBinder",
                "BoundedTypeOnlyIndex",
                "BoundedZeroBox",
                "ReturnBoundedBox",
                "PromAddBound",
                "BuildAndEraseExtentBound",
            ),
        )

        exchange_report = graded_exchange.qualify(
            root, compiled, clients=(exact, bounded), replay=replay_rocq, ccomp_path=resolved_ccomp,
        )
        lowered_variants: dict[str, sync_lowering.LoweredModule] = {}
        for variant_name, mapping in WITNESS_VARIANTS:
            rt_source = _instantiate_runtime_source(mapping)
            rt_parsed = parser.parse_source(compiled, rt_source, surface=True)
            rt_checked = elaborate.elaborate(rt_source, rt_parsed)
            solver_ledger.check_kernel_profile(rt_checked.gallina)
            if rt_ledger := solver_ledger.ledger(rt_checked.gallina):
                raise ValueError(f"{variant_name} relies on solver axioms: {rt_ledger}")
            lowered_variants[variant_name] = sync_lowering.lower_module(
                rt_source, rt_parsed, checked=rt_checked
            )

        lowered_a = lowered_variants["witness_a"]
        lowered_b = lowered_variants["witness_b"]
        if lowered_a.c_source != lowered_b.c_source:
            raise ValueError("erased ghost/type-only witnesses changed lowered C output")

        c_projection = _verify_erasure_c_projection(lowered_a.c_source)
        agreement = _check_observation_agreement(
            lowered_a.c_source,
            lowered_b.c_source,
            _DRIVER_C,
        )
        exec_report = sync_lowering.verify_lowered_c(
            lowered_a,
            _DRIVER_C,
            ccomp_path=resolved_ccomp,
            ccomp_driver_c=_CCOMP_DRIVER_C,
        )
        if exec_report["stdout"] != _EXPECTED_STDOUT:
            raise ValueError(
                f"graded lowering C11 output mismatch:\n"
                f"expected: {_EXPECTED_STDOUT!r}\ngot:      {exec_report['stdout']!r}"
            )

        negative_controls = _run_negative_controls(compiled, lowered_a.c_source)

    return {
        "schema": 1,
        "item": "Q25be",
        "accepted": True,
        "module": lowered_a.module_name,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(GRADED_LOWERING_ERASURE_THEOREMS),
        "exact_fixture": exact.report,
        "bounded_fixture": bounded.report,
        "strict_fold": fold_report,
        "exchange": exchange_report,
        "c_erasure_projection": c_projection,
        "witness_agreement": {
            "c_source_identical": True,
            "c_sha256": sha256_bytes(lowered_a.c_source.encode("utf-8")),
            "observation": agreement,
        },
        "execution": exec_report,
        "negative_controls": negative_controls,
        "receipt": lowered_a.receipt,
        "pending_external_producers": dict(sync_lowering.PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_graded_lowering_erasure(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0
