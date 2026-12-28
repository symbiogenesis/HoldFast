# SPDX-License-Identifier: Apache-2.0
"""Relate [exchange evaluation](../tests/fixtures/graded-exchange.hf) to graded erasure."""

from dataclasses import dataclass, replace
from pathlib import Path

from toolchain import (
    elaborate,
    elaborate_types,
    graded_source,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

FIXTURE = Path("tools/tests/fixtures/graded-exchange.hf")
SUPPORT = (
    *graded_source.SUPPORT_FILES, "graded_cbv.v", "graded_cbv_span.v", "graded_cbv_erasure.v",
    "graded_core_meta_base.v", "graded_core_meta_subst_helpers.v",
    "graded_core_meta_irrelevance.v", "graded_core_erasure.v",
)
DEMAND_THEOREMS = ("source_symbolic_ok", "source_checks_ok", "source_rows_match", "source_closed_sound")
REPRESENTATION_THEOREMS = (
    "exact_callback", "bounded_callback", "promote", "project_erases",
    "store_preserves", "represented_sequence", "caller_reuse",
    "valid_transfer", "inhabited_entry", "refused_entries", "body_demand", "checked_application",
)
THEOREMS = (
    "retained_arguments", "erase_sequence", "ordered_trace", "emitted_writes",
    "last_write", "erased_result", "zero_use_and_reuse",
)

_DRIVER = """\
int main(void) {
    unsigned int a, b, cancel;
    for (a = 0; a < 256; ++a) {
        for (b = 0; b < 256; ++b) {
            for (cancel = 0; cancel < 2; ++cancel) {
                unsigned char bytes[6] = {5U, 6U, (unsigned char)a, 7U, 8U, 9U};
                struct holdfast_span_byte owner = {1UL, 11UL, 4UL, 1, 1, 1};
                struct holdfast_result_u8__Failure r;
                unsigned char x = (unsigned char)(a + 1U);
                unsigned char z = (unsigned char)(b + 1U);
#ifdef TRACK_EXCHANGES
                accesses = bad_access = 0;
#endif
                Sequence(bytes, &r, &owner, x, (unsigned char)b, z, cancel ? x : (unsigned char)a);
#ifdef TRACK_EXCHANGES
                if (bad_access || accesses != (cancel ? 4U : 6U) ||
                    values[0] != a || values[1] != x || values[2] != x || values[3] != b ||
                    (!cancel && (values[4] != b || values[5] != z))) return 6;
                accesses = 0;
#endif
                if (owner.cursor != 1UL || owner.base != 11UL || owner.length != 4UL ||
                    !owner.tag || !owner.perm_read || !owner.perm_write) return 1;
                if (bytes[0] != 5U || bytes[1] != 6U || bytes[3] != 7U ||
                    bytes[4] != 8U || bytes[5] != 9U) return 2;
                if (cancel) {
                    if (r.is_ok || r.err != HF_TAG_Failure_Cancelled || bytes[2] != b) return 3;
                } else if (!r.is_ok || r.ok != (unsigned char)(2U * a + b) || bytes[2] != z) return 4;
                if (Exchange(bytes, &owner, 42U) != (cancel ? b : z) || bytes[2] != 42U) return 5;
#ifdef TRACK_EXCHANGES
                if (bad_access || accesses != 2U || values[0] != (cancel ? b : z) ||
                    values[1] != 42U) return 7;
#endif
            }
        }
    }
    return 0;
}
"""


def _instrument(lowered: sync_lowering.LoweredModule) -> sync_lowering.LoweredModule:
    """Check each span helper's slice, transfer order and value in a separate build."""
    globals_c = """\
#define TRACK_EXCHANGES 1
static unsigned int accesses, bad_access;
static unsigned char values[6];
"""
    src = lowered.c_source
    for site, direction, value in (
        ("return backing[s->cursor + idx];", 0, "observed"),
        ("backing[s->cursor + idx] = val;", 1, "val"),
    ):
        if src.count(site) != 1:
            raise ValueError(f"expected one span helper access: {site}")
        hook = f"""if (s->cursor != 2UL || s->base != 12UL || s->length != 2UL || idx != 0UL ||
        !s->tag || !s->perm_read || !s->perm_write || (accesses & 1U) != {direction}U) bad_access = 1U;
    if (accesses < 6U) values[accesses] = {value};
    ++accesses;
    """
        observed = hook + site if direction else (
            "unsigned char observed = backing[s->cursor + idx];\n    " + hook + "return observed;"
        )
        src = src.replace(site, observed)
    return replace(lowered, c_source=globals_c + src)


def bind_certificate(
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


@dataclass(frozen=True)
class GradedClient:
    module: str
    emission: bytes
    certificates: dict[str, bytes]
    report: dict[str, object]


def qualify(
    root: Path, compiled: parser.Build, *, clients: tuple[GradedClient, GradedClient],
    replay: bool, ccomp_path: Path | None = None,
) -> dict[str, object]:
    source = (root / FIXTURE).read_bytes()
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    emission = checked.gallina + "\nExport HoldFast_GradedExchange.\n"
    words = ("Require Import graded_cbv_span_carrier.\n"
             + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE
             + Path(__file__).with_name("GradedByte.v").read_text(encoding="utf-8"))
    proof = Path(__file__).with_name("GradedExchange.v").read_text(encoding="utf-8")
    representation = Path(__file__).with_name("GradedRelease.v").read_bytes()
    for unit in (emission, words, proof, representation.decode()):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("exchange replay requires axiom-free inputs")
    units: list[tuple[str, bytes]] = [
        ("graded_cbv_span_carrier.v", emission.encode()),
        *((name, (root / "tools/rocq" / name).read_bytes()) for name in SUPPORT),
        ("ExchangeWords.v", words.encode()), ("ExchangeBinding.v", proof.encode()),
    ]
    imports = ["graded_cbv_span_carrier", "ExchangeBinding"]
    refs = [f"GradedExchange.{name}" for name in THEOREMS]
    exchange_certificates: dict[str, bytes] = {}
    receipts: dict[str, str] = {}
    for name, domain in (("ExactUse", graded_source.GradeDomain.EXACT),
                         ("BoundedUse", graded_source.GradeDomain.BOUND)):
        report = graded_source.check(root, root / FIXTURE, name, domain=domain)
        exchange_certificates[name], receipts[name] = bind_certificate(
            emission, checked.source_sha256, name, domain, report,
        )
    for client in clients:
        units.append((f"{client.module}.v", client.emission))
        imports.append(client.module)
    modules = [(client.module, client.certificates) for client in clients]
    modules.append((checked.module, exchange_certificates))
    for module, certificates in modules:
        for name, certificate in certificates.items():
            stem = f"Demand{name}"
            units.append((f"{stem}.v", certificate))
            imports.append(stem)
            refs.extend(f"{stem}.{thm}" for thm in DEMAND_THEOREMS)
            refs.append(f"HoldFast_{module}.holdfast_erased_{name}_correspondence")
    units.append(("ReleaseBinding.v", representation))
    imports.append("ReleaseBinding")
    if replay:
        rocq_cache.verify_gallina_units(
            units,
            audit_imports=imports,
            theorem_refs=[*refs, *(f"GradedRelease.{name}" for name in REPRESENTATION_THEOREMS)],
            module_name="GradedExchange",
        )
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    instrumented = _instrument(lowered)
    return {
        "source_sha256": checked.source_sha256, "proof_sha256": sha256_bytes(proof.encode()),
        "word_laws_sha256": sha256_bytes(words.encode()),
        "emission_sha256": sha256_bytes(emission.encode()), "driver_sha256": sha256_bytes(_DRIVER.encode()),
        "theorems": list(THEOREMS), "rocq_verified": replay, "cases": 256 * 256 * 2,
        "source_obligations": refs[len(THEOREMS):],
        "replay_sha256": receipts,
        "representation": {
            "proof_sha256": sha256_bytes(representation), "theorems": list(REPRESENTATION_THEOREMS),
            "rocq_verified": replay,
        },
        "execution": sync_lowering.verify_lowered_c(
            lowered, _DRIVER, ccomp_path=ccomp_path, ccomp_driver_c=_DRIVER,
        ),
        "instrumented_sha256": sha256_bytes(instrumented.c_source.encode()),
        "trace_execution": sync_lowering.verify_lowered_c(
            instrumented, _DRIVER, ccomp_path=ccomp_path, ccomp_driver_c=_DRIVER,
        ),
        "receipt": lowered.receipt,
    }
