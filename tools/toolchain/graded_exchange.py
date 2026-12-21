# SPDX-License-Identifier: Apache-2.0
"""Relate [exchange evaluation](../tests/fixtures/graded-exchange.hf) to graded erasure."""

from dataclasses import replace
from pathlib import Path

from toolchain import elaborate, elaborate_types, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.hashing import sha256_bytes

FIXTURE = Path("tools/tests/fixtures/graded-exchange.hf")
SUPPORT = ("graded_pure", "graded_domains", "graded_cbv", "graded_cbv_span", "graded_cbv_erasure")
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
                calls = 0;
#endif
                Sequence(bytes, &r, &owner, x, (unsigned char)b, z, cancel ? x : (unsigned char)a);
#ifdef TRACK_EXCHANGES
                if (calls != (cancel ? 2U : 3U) || writes[0] != x || writes[1] != b ||
                    (!cancel && writes[2] != z)) return 6;
#endif
                if (owner.cursor != 1UL || owner.base != 11UL || owner.length != 4UL ||
                    !owner.tag || !owner.perm_read || !owner.perm_write) return 1;
                if (bytes[0] != 5U || bytes[1] != 6U || bytes[3] != 7U ||
                    bytes[4] != 8U || bytes[5] != 9U) return 2;
                if (cancel) {
                    if (r.is_ok || r.err != HF_TAG_Failure_Cancelled || bytes[2] != b) return 3;
                } else if (!r.is_ok || r.ok != (unsigned char)(2U * a + b) || bytes[2] != z) return 4;
                if (Exchange(bytes, &owner, 42U) != (cancel ? b : z) || bytes[2] != 42U) return 5;
            }
        }
    }
    return 0;
}
"""


def _instrument(lowered: sync_lowering.LoweredModule) -> sync_lowering.LoweredModule:
    """Record even idempotent repeated exchanges in a separate observation build."""
    site = "    holdfast_span_write(backing, &window, 0UL, fresh);"
    if lowered.c_source.count(site) != 1:
        raise ValueError("expected one exchange write site")
    globals_c = "#define TRACK_EXCHANGES 1\nstatic unsigned int calls;\nstatic unsigned char writes[3];\n"
    hook = "\n    if (calls < 3U) writes[calls] = fresh;\n    ++calls;"
    return replace(lowered, c_source=globals_c + lowered.c_source.replace(site, site + hook))


def qualify(root: Path, compiled: parser.Build, *, replay: bool, ccomp_path: Path | None = None) -> dict[str, object]:
    source = (root / FIXTURE).read_bytes()
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    emission = checked.gallina + "\nExport HoldFast_GradedExchange.\n"
    words = ("Require Import graded_cbv_span_carrier.\n"
             + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE
             + Path(__file__).with_name("GradedByte.v").read_text(encoding="utf-8"))
    proof = Path(__file__).with_name("GradedExchange.v").read_text(encoding="utf-8")
    for unit in (emission, words, proof):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("exchange replay requires axiom-free inputs")
    if replay:
        rocq_cache.verify_gallina_units(
            [("graded_cbv_span_carrier.v", emission.encode()),
             *((f"{name}.v", (root / "tools/rocq" / f"{name}.v").read_bytes()) for name in SUPPORT),
             ("ExchangeWords.v", words.encode()), ("ExchangeBinding.v", proof.encode())],
            audit_imports=("ExchangeBinding",),
            theorem_refs=[f"GradedExchange.{name}" for name in THEOREMS],
            module_name="GradedExchange",
        )
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    instrumented = _instrument(lowered)
    return {
        "source_sha256": checked.source_sha256, "proof_sha256": sha256_bytes(proof.encode()),
        "word_laws_sha256": sha256_bytes(words.encode()),
        "emission_sha256": sha256_bytes(emission.encode()), "driver_sha256": sha256_bytes(_DRIVER.encode()),
        "theorems": list(THEOREMS), "rocq_verified": replay, "cases": 256 * 256 * 2,
        "execution": sync_lowering.verify_lowered_c(
            lowered, _DRIVER, ccomp_path=ccomp_path, ccomp_driver_c=_DRIVER,
        ),
        "instrumented_sha256": sha256_bytes(instrumented.c_source.encode()),
        "trace_execution": sync_lowering.verify_lowered_c(
            instrumented, _DRIVER, ccomp_path=ccomp_path, ccomp_driver_c=_DRIVER,
        ),
        "receipt": lowered.receipt,
    }
