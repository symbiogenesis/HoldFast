# SPDX-License-Identifier: Apache-2.0
"""Q25ek secret-processing trial: constant-time tag verification, zeroization, Rocq proofs, and C11/CompCert oracle.

Contract owners:
- [Secret-processing client](../../docs/language/systems-profile.md#secret-processing-client)
- [Tag-verify HoldFast module](../../examples/tag_verify.hf)
- [Rocq constant-time tag laws](../rocq/secret_tag_verify.v)
- [Relational IFC checker](relational_ifc.py)
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    elaborate,
    first_slice,
    gallina_module_name,
    parser,
    proofenv,
    relational_ifc,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import file_sha256, sha256_bytes

TAG_VERIFY_EXAMPLE: Final = Path("examples/tag_verify.hf")
SECRET_TAG_VERIFY_V: Final = Path("tools/rocq/secret_tag_verify.v")

SECRET_TAG_THEOREMS: Final[tuple[str, ...]] = (
    "ct_verify_functional_exact",
    "ct_verify_trace_secret_independent",
    "ct_verify_mismatch_positions_trace_equal",
    "early_exit_functional_agrees",
    "early_exit_violates_trace_equivalence",
    "zeroize_clears_all_secret_bytes",
    "zeroize_trace_secret_independent",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    "Q25am": "machine-logic operational/resource interpretation and adequacy on qualified canonical Sail",
    "Q25an": "concrete CHERI-RISC-V byte, frame, initialization, and scoped-resource laws over canonical Sail",
    "Q25ao": "retained source-to-target Clight/CompCert refinement through CHERI-CompCert to canonical Sail",
    "Q25ap": "contextual security preservation at the installed purecap service endpoint",
    "Q25aq": "independently checked TAL and exact-image admission receipt (VerifiedOS Q35/Q39)",
}

_FALLBACK_VERIFIEDOS_CCOMP: Final = Path(
    "/root/build/lane-hf-q25ba-85b9462-20261127/ccomp-readonly/compiler/ccomp"
)
_EXTRA_HELPERS_END: Final = "#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */"
_FORBIDDEN_CT_LOOP_TOKEN_RE: Final = re.compile(r"\b(?:return|break|goto|if)\b")

_EXIT_EARLY_EXIT_CAUGHT: Final = 41
_EXIT_INCOMPLETE_ZEROIZE_CAUGHT: Final = 42


def _resolve_ccomp(ccomp_path: Path | None) -> Path | None:
    if ccomp_path is not None:
        if not ccomp_path.is_file():
            raise ValueError(f"--ccomp requires the VerifiedOS typed compiler executable at {ccomp_path}")
        return ccomp_path.resolve()
    candidates = (*first_slice.DEFAULT_CCOMP_CANDIDATES, str(_FALLBACK_VERIFIEDOS_CCOMP))
    for candidate in candidates:
        path = Path(candidate)
        if path.is_file():
            return path.resolve()
    return None


def _compile_rocq_laws(
    rocq_bytes: bytes,
    *,
    replay_rocq: bool,
) -> tuple[bool, list[str], float, float]:
    if not replay_rocq:
        return False, [], 0.0, 0.0

    theorem_refs = [f"SecretTagVerify.{name}" for name in SECRET_TAG_THEOREMS]
    compiler = [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(compiler)

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="holdfast-secret-tag-cold-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "secret_tag_verify.v").write_bytes(rocq_bytes)
        comp = subprocess.run(
            [*compiler, "secret_tag_verify.v"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if comp.returncode != 0:
            raise RuntimeError(f"cold Rocq compilation failed: {(comp.stderr or comp.stdout).strip()}")
        audit_src = (
            "Require Import secret_tag_verify.\n"
            + "\n".join(f"Print Assumptions {ref}." for ref in theorem_refs)
            + "\n"
        )
        (tmp_dir / "AuditSecretTagVerify.v").write_text(audit_src, encoding="utf-8")
        audit_run = subprocess.run(
            [*compiler, "AuditSecretTagVerify.v"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if audit_run.returncode != 0:
            raise RuntimeError(f"Rocq Print Assumptions failed: {(audit_run.stderr or audit_run.stdout).strip()}")
        solver_ledger.audit(audit_run.stdout, len(theorem_refs), "SecretTagVerify", ())
        axioms = rocq_cache.check_kernel(
            tmp_dir,
            ("secret_tag_verify", "AuditSecretTagVerify"),
            allowed_axioms=(),
        )
    cold_seconds = round(time.monotonic() - t0, 3)
    if axioms:
        raise ValueError(f"rocqchk reported axioms in SecretTagVerify: {axioms}")

    rocq_cache.verify_gallina_units(
        [("secret_tag_verify.v", rocq_bytes)],
        audit_imports=("secret_tag_verify",),
        theorem_refs=theorem_refs,
        module_name="SecretTagVerify",
        audit_filename="AuditSecretTagVerify.v",
        prefix="holdfast-secret-tag-warm-",
    )
    t1 = time.monotonic()
    warm_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("secret_tag_verify.v", rocq_bytes)],
        audit_imports=("secret_tag_verify",),
        theorem_refs=theorem_refs,
        module_name="SecretTagVerify",
        audit_filename="AuditSecretTagVerify.v",
        prefix="holdfast-secret-tag-warm-",
    )
    incremental_seconds = round(time.monotonic() - t1, 3)
    if warm_axioms:
        raise ValueError(f"warm rocqchk reported axioms in SecretTagVerify: {warm_axioms}")
    return True, list(warm_axioms), cold_seconds, incremental_seconds


def _audit_ct_lowering(lowered: sync_lowering.LoweredModule) -> dict[str, object]:
    if lowered.module_name != "Examples.TagVerify":
        raise ValueError(f"unexpected module name: {lowered.module_name!r}")
    if lowered.receipt.get("schema") != 1:
        raise ValueError(f"unexpected receipt schema: {lowered.receipt.get('schema')!r}")

    exec_sigs = cast("list[dict[str, object]]", lowered.receipt["executable_signatures"])
    sig_names = {str(item["name"]) for item in exec_sigs}
    for required in ("VerifyTag", "ZeroizeTag"):
        if required not in sig_names:
            raise ValueError(f"missing lowered executable signature {required!r}")

    verify_entries = [row for row in lowered.source_map if row.get("declaration") == "VerifyTag"]
    verify_loops = [row for row in verify_entries if row.get("rule_family") == "loop"]
    if len(verify_loops) != 1:
        raise ValueError(f"expected exactly 1 loop in VerifyTag, found {len(verify_loops)}")
    loop_row = verify_loops[0]
    loop_start = int(cast("int", loop_row["c_start_line"]))
    loop_end = int(cast("int", loop_row["c_end_line"]))
    if loop_end <= loop_start:
        raise ValueError(f"malformed VerifyTag loop line range: {loop_start}..{loop_end}")

    for row in verify_entries:
        c_start = int(cast("int", row["c_start_line"]))
        c_end = int(cast("int", row["c_end_line"]))
        family = str(row.get("rule_family"))
        if family == "branch" and loop_start <= c_start <= loop_end:
            raise ValueError(f"VerifyTag comparison loop contains forbidden branch mapping: {row}")
        if family == "value" and loop_start <= c_start <= loop_end and c_end <= loop_end:
            raise ValueError(f"VerifyTag comparison loop contains forbidden return/value mapping: {row}")

    c_lines = lowered.c_source.splitlines()
    loop_slice = c_lines[loop_start - 1 : loop_end]
    loop_body_text = "\n".join(loop_slice[1:-1])
    if _FORBIDDEN_CT_LOOP_TOKEN_RE.search(loop_body_text):
        raise ValueError(f"VerifyTag lowered C loop body contains forbidden control-flow token:\n{loop_body_text}")
    if "holdfast_span_read" not in loop_body_text or "^" not in loop_body_text or "|" not in loop_body_text:
        raise ValueError("VerifyTag lowered C loop body must combine expected/submitted reads with ^ and |")

    verify_values = [
        row for row in verify_entries if row.get("rule_family") == "value" and int(cast("int", row["c_start_line"])) > loop_end
    ]
    if not verify_values:
        raise ValueError("expected VerifyTag return mapping strictly after comparison loop")

    zeroize_loops = [
        row
        for row in lowered.source_map
        if row.get("declaration") == "ZeroizeTag" and row.get("rule_family") == "loop"
    ]
    if len(zeroize_loops) != 1:
        raise ValueError(f"expected exactly 1 loop in ZeroizeTag, found {len(zeroize_loops)}")
    z_start = int(cast("int", zeroize_loops[0]["c_start_line"]))
    z_end = int(cast("int", zeroize_loops[0]["c_end_line"]))
    z_body_text = "\n".join(c_lines[z_start:z_end - 1])
    if _FORBIDDEN_CT_LOOP_TOKEN_RE.search(z_body_text) or "holdfast_span_write" not in z_body_text:
        raise ValueError(f"ZeroizeTag lowered C loop body malformed:\n{z_body_text}")

    return {
        "verify_loop_c_lines": [loop_start, loop_end],
        "zeroize_loop_c_lines": [z_start, z_end],
        "no_early_return_in_verify_loop": True,
        "no_branch_in_verify_loop": True,
        "return_after_loop_c_lines": [
            int(cast("int", verify_values[-1]["c_start_line"])),
            int(cast("int", verify_values[-1]["c_end_line"])),
        ],
    }


def _build_c_oracle_source(
    lowered_c: str,
    *,
    mode: str = "positive",
    emit_trace_stdout: bool = False,
) -> str:
    if mode not in {"positive", "early_exit", "incomplete_zeroize"}:
        raise ValueError(f"unsupported oracle mode: {mode!r}")
    prefix, sep, suffix = lowered_c.partition(_EXTRA_HELPERS_END)
    if not sep:
        raise ValueError("lowered C source missing HOLDFAST_SYNC_EXTRA_HELPERS_H boundary")

    stdio_include = "#include <stdio.h>\n" if emit_trace_stdout else ""
    print_fn = (
        """
static void hf_print_trace(const char *label, int verdict) {
    unsigned long k;
    printf("CASE=%s VERDICT=%d COUNT=%lu TRACE=", label, verdict, g_trace.count);
    for (k = 0UL; k < g_trace.count; k += 1UL) {
        const struct hf_trace_ev *ev = &g_trace.events[k];
        if (k > 0UL) {
            putchar(',');
        }
        printf("%c%lu@%lu", (ev->kind == 1U) ? 'E' : ((ev->kind == 2U) ? 'S' : 'W'), ev->idx, ev->addr);
    }
    putchar('\\n');
}
"""
        if emit_trace_stdout
        else """
static void hf_print_trace(const char *label, int verdict) {
    (void)label;
    (void)verdict;
}
"""
    )

    if mode == "early_exit":
        extra_fns = """
static int EarlyExitVerifyTag(
    unsigned char *backing,
    struct holdfast_span_byte *expected,
    struct holdfast_span_byte *submitted) {
    unsigned long i;
    unsigned long n = expected->length;
    for (i = 0UL; i < n; i += 1UL) {
        unsigned char e = holdfast_span_read(backing, expected, i);
        unsigned char s = holdfast_span_read(backing, submitted, i);
        if (e != s) {
            return 0;
        }
    }
    return 1;
}
"""
        driver = f"""
int main(void) {{
    unsigned char backing[64];
    struct holdfast_span_byte expected;
    struct holdfast_span_byte submitted;
    struct hf_trace_log first_trace;
    struct hf_trace_log last_trace;
    unsigned long i;
    int v_eq;
    int v_first;
    int v_mid;
    int v_last;

    for (i = 0UL; i < 64UL; i += 1UL) {{
        backing[i] = 0U;
    }}
    for (i = 0UL; i < 16UL; i += 1UL) {{
        backing[i] = (unsigned char)(0x20U + i);
        backing[16UL + i] = (unsigned char)(0x20U + i);
    }}
    expected.cursor = 0UL; expected.base = 0UL; expected.length = 16UL;
    expected.tag = 1; expected.perm_read = 1; expected.perm_write = 0;
    submitted.cursor = 16UL; submitted.base = 16UL; submitted.length = 16UL;
    submitted.tag = 1; submitted.perm_read = 1; submitted.perm_write = 0;

    hf_trace_reset();
    v_eq = EarlyExitVerifyTag(backing, &expected, &submitted);
    hf_print_trace("early_equal", v_eq);
    if (v_eq != 1) return 1;

    backing[16UL] ^= 0x01U;
    hf_trace_reset();
    v_first = EarlyExitVerifyTag(backing, &expected, &submitted);
    hf_print_trace("early_first_mismatch", v_first);
    if (v_first != 0) return 2;
    first_trace = g_trace;

    backing[16UL] ^= 0x01U;
    backing[16UL + 8UL] ^= 0x01U;
    hf_trace_reset();
    v_mid = EarlyExitVerifyTag(backing, &expected, &submitted);
    hf_print_trace("early_middle_mismatch", v_mid);
    if (v_mid != 0) return 3;

    backing[16UL + 8UL] ^= 0x01U;
    backing[16UL + 15UL] ^= 0x01U;
    hf_trace_reset();
    v_last = EarlyExitVerifyTag(backing, &expected, &submitted);
    hf_print_trace("early_last_mismatch", v_last);
    if (v_last != 0) return 4;
    last_trace = g_trace;

    if (!hf_traces_equal(&first_trace, &last_trace)) {{
        return {_EXIT_EARLY_EXIT_CAUGHT};
    }}
    return 0;
}}
"""
    elif mode == "incomplete_zeroize":
        extra_fns = """
static void IncompleteZeroizeTag(
    unsigned char *backing,
    struct holdfast_span_byte *scratch) {
    unsigned long i;
    unsigned long n = scratch->length;
    for (i = 0UL; i + 1UL < n; i += 1UL) {
        holdfast_span_write(backing, scratch, i, (unsigned char)(0U));
    }
}
"""
        driver = f"""
int main(void) {{
    unsigned char backing[64];
    volatile const unsigned char *vbacking = backing;
    struct holdfast_span_byte scratch;
    unsigned long i;

    for (i = 0UL; i < 64UL; i += 1UL) {{
        backing[i] = 0U;
    }}
    for (i = 0UL; i < 16UL; i += 1UL) {{
        backing[32UL + i] = (unsigned char)(0xB0U + i);
    }}
    scratch.cursor = 32UL; scratch.base = 32UL; scratch.length = 16UL;
    scratch.tag = 1; scratch.perm_read = 1; scratch.perm_write = 1;

    hf_trace_reset();
    IncompleteZeroizeTag(backing, &scratch);
    hf_print_trace("incomplete_zeroize", 0);
    for (i = 0UL; i < 16UL; i += 1UL) {{
        if (vbacking[32UL + i] != (unsigned char)(0U)) {{
            return {_EXIT_INCOMPLETE_ZEROIZE_CAUGHT};
        }}
    }}
    return 0;
}}
"""
    else:
        extra_fns = ""
        driver = """
int main(void) {
    unsigned char backing[64];
    volatile const unsigned char *vbacking = backing;
    struct holdfast_span_byte expected;
    struct holdfast_span_byte submitted;
    struct holdfast_span_byte scratch;
    struct hf_trace_log tr_eq;
    struct hf_trace_log tr_first;
    struct hf_trace_log tr_mid;
    struct hf_trace_log tr_last;
    unsigned long i;
    int v_eq;
    int v_first;
    int v_mid;
    int v_last;

    for (i = 0UL; i < 64UL; i += 1UL) {
        backing[i] = 0U;
    }
    for (i = 0UL; i < 16UL; i += 1UL) {
        backing[i] = (unsigned char)(0x10U + i);
        backing[16UL + i] = (unsigned char)(0x10U + i);
        backing[32UL + i] = (unsigned char)(0xA5U ^ (unsigned char)i);
    }
    expected.cursor = 0UL; expected.base = 0UL; expected.length = 16UL;
    expected.tag = 1; expected.perm_read = 1; expected.perm_write = 0;
    submitted.cursor = 16UL; submitted.base = 16UL; submitted.length = 16UL;
    submitted.tag = 1; submitted.perm_read = 1; submitted.perm_write = 0;
    scratch.cursor = 32UL; scratch.base = 32UL; scratch.length = 16UL;
    scratch.tag = 1; scratch.perm_read = 1; scratch.perm_write = 1;

    hf_trace_reset();
    v_eq = VerifyTag(backing, &expected, &submitted);
    hf_print_trace("equal", v_eq);
    if (v_eq != 1 || g_trace.count != 32UL) return 1;
    tr_eq = g_trace;

    backing[16UL] ^= 0x01U;
    hf_trace_reset();
    v_first = VerifyTag(backing, &expected, &submitted);
    hf_print_trace("first_mismatch", v_first);
    if (v_first != 0 || g_trace.count != 32UL) return 2;
    tr_first = g_trace;

    backing[16UL] ^= 0x01U;
    backing[16UL + 8UL] ^= 0x01U;
    hf_trace_reset();
    v_mid = VerifyTag(backing, &expected, &submitted);
    hf_print_trace("middle_mismatch", v_mid);
    if (v_mid != 0 || g_trace.count != 32UL) return 3;
    tr_mid = g_trace;

    backing[16UL + 8UL] ^= 0x01U;
    backing[16UL + 15UL] ^= 0x01U;
    hf_trace_reset();
    v_last = VerifyTag(backing, &expected, &submitted);
    hf_print_trace("last_mismatch", v_last);
    if (v_last != 0 || g_trace.count != 32UL) return 4;
    tr_last = g_trace;

    if (!hf_traces_equal(&tr_eq, &tr_first)
        || !hf_traces_equal(&tr_eq, &tr_mid)
        || !hf_traces_equal(&tr_eq, &tr_last)) {
        return 5;
    }

    hf_trace_reset();
    ZeroizeTag(backing, &scratch);
    hf_print_trace("zeroize", 1);
    if (g_trace.count != 16UL) return 6;
    if (scratch.base != 32UL || scratch.length != 16UL || scratch.perm_read != 1 || scratch.perm_write != 1) {
        return 7;
    }
    for (i = 0UL; i < 16UL; i += 1UL) {
        if (vbacking[32UL + i] != (unsigned char)(0U)) return 8;
        if (g_trace.events[i].kind != 3U || g_trace.events[i].idx != i || g_trace.events[i].addr != 32UL + i) {
            return 9;
        }
    }
    return 0;
}
"""

    return (
        stdio_include
        + prefix
        + sep
        + """

#define HF_MAX_TRACE 128
struct hf_trace_ev {
    unsigned char kind; /* 1=read_expected, 2=read_submitted, 3=write_scratch */
    unsigned long span_base;
    unsigned long idx;
    unsigned long addr;
};
struct hf_trace_log {
    unsigned long count;
    struct hf_trace_ev events[HF_MAX_TRACE];
};
static struct hf_trace_log g_trace;

static void hf_trace_reset(void) {
    g_trace.count = 0UL;
}

static inline int hf_traces_equal(const struct hf_trace_log *a, const struct hf_trace_log *b) {
    unsigned long i;
    if (a->count != b->count) {
        return 0;
    }
    for (i = 0UL; i < a->count; i += 1UL) {
        if (a->events[i].kind != b->events[i].kind
            || a->events[i].span_base != b->events[i].span_base
            || a->events[i].idx != b->events[i].idx
            || a->events[i].addr != b->events[i].addr) {
            return 0;
        }
    }
    return 1;
}

static unsigned char hf_traced_span_read(
    const unsigned char *backing, const struct holdfast_span_byte *s, unsigned long idx) {
    if (g_trace.count < HF_MAX_TRACE) {
        struct hf_trace_ev *ev = &g_trace.events[g_trace.count++];
        ev->kind = (s->base == 0UL) ? (unsigned char)1U : (unsigned char)2U;
        ev->span_base = s->base;
        ev->idx = idx;
        ev->addr = s->cursor + idx;
    }
    return backing[s->cursor + idx];
}

static void hf_traced_span_write(
    unsigned char *backing, struct holdfast_span_byte *s, unsigned long idx, unsigned char val) {
    if (g_trace.count < HF_MAX_TRACE) {
        struct hf_trace_ev *ev = &g_trace.events[g_trace.count++];
        ev->kind = (unsigned char)3U;
        ev->span_base = s->base;
        ev->idx = idx;
        ev->addr = s->cursor + idx;
    }
    backing[s->cursor + idx] = val;
}
"""
        + print_fn
        + """
#define holdfast_span_read hf_traced_span_read
#define holdfast_span_write hf_traced_span_write
"""
        + suffix
        + extra_fns
        + """
#undef holdfast_span_read
#undef holdfast_span_write
"""
        + driver
    )


def _parse_trace_stdout(stdout: str) -> dict[str, dict[str, object]]:
    parsed: dict[str, dict[str, object]] = {}
    for line in stdout.splitlines():
        if not line.startswith("CASE="):
            continue
        parts = line.split()
        row: dict[str, str] = {}
        for part in parts:
            key, _, val = part.partition("=")
            row[key] = val
        case_name = row["CASE"]
        parsed[case_name] = {
            "verdict": int(row["VERDICT"]),
            "count": int(row["COUNT"]),
            "trace": row.get("TRACE", ""),
            "trace_sha256": sha256_bytes(row.get("TRACE", "").encode("utf-8")),
        }
    return parsed


def _run_c11_oracle(
    lowered: sync_lowering.LoweredModule,
    *,
    mode: str,
    expected_exit: int,
) -> dict[str, object]:
    if shutil.which("cc") is None:
        raise RuntimeError("C11 compiler 'cc' is required on PATH to execute secret-tag C oracle")
    c_src = _build_c_oracle_source(lowered.c_source, mode=mode, emit_trace_stdout=True)
    opt_results: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory(prefix=f"holdfast-secret-tag-{mode}-") as tmp:
        tmp_dir = Path(tmp)
        c_path = tmp_dir / f"tag_{mode}.c"
        c_path.write_text(c_src, encoding="utf-8", newline="\n")
        for opt in ("-O0", "-O2"):
            exe_path = tmp_dir / f"tag_{mode}_{opt.lstrip('-')}"
            comp = subprocess.run(
                ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(exe_path)],
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"C11 compilation ({mode}, {opt}) failed: {(comp.stderr or comp.stdout).strip()}")
            run = subprocess.run(
                [str(exe_path)],
                cwd=tmp_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=60,
            )
            if run.returncode != expected_exit:
                raise AssertionError(
                    f"C11 oracle {mode!r} at {opt}: expected exit {expected_exit}, got {run.returncode}\n"
                    f"stdout={run.stdout}\nstderr={run.stderr}"
                )
            cases = _parse_trace_stdout(run.stdout)
            opt_results[opt] = {
                "returncode": run.returncode,
                "cases": cases,
            }
    return {
        "c_source_sha256": sha256_bytes(c_src.encode("utf-8")),
        "optimizations": opt_results,
    }


def _verify_positive_traces(c11_positive: dict[str, object]) -> dict[str, object]:
    opts = cast("dict[str, dict[str, object]]", c11_positive["optimizations"])
    expected_verdicts = {
        "equal": 1,
        "first_mismatch": 0,
        "middle_mismatch": 0,
        "last_mismatch": 0,
        "zeroize": 1,
    }
    trace_digests: dict[str, str] = {}
    for opt in ("-O0", "-O2"):
        cases = cast("dict[str, dict[str, object]]", opts[opt]["cases"])
        if set(cases) != set(expected_verdicts):
            raise AssertionError(f"missing cases at {opt}: {set(cases)}")
        for name, exp_verdict in expected_verdicts.items():
            if cases[name]["verdict"] != exp_verdict:
                raise AssertionError(f"case {name!r} at {opt} returned {cases[name]['verdict']}, expected {exp_verdict}")
        verify_traces = {
            name: str(cases[name]["trace"])
            for name in ("equal", "first_mismatch", "middle_mismatch", "last_mismatch")
        }
        unique_traces = set(verify_traces.values())
        if len(unique_traces) != 1:
            raise AssertionError(f"constant-time trace mismatch at {opt}: {verify_traces}")
        if cases["equal"]["count"] != 32:
            raise AssertionError(f"expected 32 read events for 16-byte VerifyTag, got {cases['equal']['count']}")
        if cases["zeroize"]["count"] != 16:
            raise AssertionError(f"expected 16 write events for 16-byte ZeroizeTag, got {cases['zeroize']['count']}")
        trace_digests[opt] = str(cases["equal"]["trace_sha256"])
    if trace_digests["-O0"] != trace_digests["-O2"]:
        raise AssertionError(f"-O0 and -O2 traces differ: {trace_digests}")
    return {
        "verify_trace_events": 32,
        "zeroize_trace_events": 16,
        "verify_trace_sha256": trace_digests["-O0"],
        "o0_o2_traces_identical": True,
    }


def _run_compcert_oracle(
    lowered: sync_lowering.LoweredModule,
    *,
    ccomp_path: Path | None,
) -> dict[str, object]:
    resolved_ccomp = _resolve_ccomp(ccomp_path)
    if resolved_ccomp is None:
        return {
            "available": False,
            "reason": "VerifiedOS ccomp executable not available",
        }

    ccomp_sha = file_sha256(resolved_ccomp)
    pos_c = _build_c_oracle_source(lowered.c_source, mode="positive", emit_trace_stdout=False)
    early_c = _build_c_oracle_source(lowered.c_source, mode="early_exit", emit_trace_stdout=False)
    zero_c = _build_c_oracle_source(lowered.c_source, mode="incomplete_zeroize", emit_trace_stdout=False)

    with tempfile.TemporaryDirectory(prefix="holdfast-secret-tag-ccomp-") as tmp:
        tmp_dir = Path(tmp)
        pos_path = tmp_dir / "tag_positive.c"
        early_path = tmp_dir / "tag_early_exit.c"
        zero_path = tmp_dir / "tag_incomplete_zeroize.c"
        pos_path.write_text(pos_c, encoding="utf-8", newline="\n")
        early_path.write_text(early_c, encoding="utf-8", newline="\n")
        zero_path.write_text(zero_c, encoding="utf-8", newline="\n")

        comp_res = compiler_diff.compile_c(
            [str(resolved_ccomp), "-Wp,-ffreestanding"],
            pos_path,
            tmp_dir / "compile_pos",
        )
        if comp_res.exit_code != 0:
            raise RuntimeError(f"VerifiedOS ccomp compilation failed: {comp_res.output}")

        interp_pos = compiler_diff.interpret_c(
            [str(resolved_ccomp), "-Wp,-ffreestanding"],
            pos_path,
            tmp_dir / "interp_pos",
        )
        if interp_pos.exit_code != 0 or interp_pos.program_exit_code != 0:
            raise AssertionError(f"CompCert -interp positive oracle failed: {interp_pos}")

        interp_early = compiler_diff.interpret_c(
            [str(resolved_ccomp), "-Wp,-ffreestanding"],
            early_path,
            tmp_dir / "interp_early",
        )
        if interp_early.program_exit_code != _EXIT_EARLY_EXIT_CAUGHT:
            raise AssertionError(
                f"CompCert -interp early-exit control expected {_EXIT_EARLY_EXIT_CAUGHT}, got {interp_early}"
            )

        interp_zero = compiler_diff.interpret_c(
            [str(resolved_ccomp), "-Wp,-ffreestanding"],
            zero_path,
            tmp_dir / "interp_zero",
        )
        if interp_zero.program_exit_code != _EXIT_INCOMPLETE_ZEROIZE_CAUGHT:
            raise AssertionError(
                f"CompCert -interp incomplete-zeroize control expected {_EXIT_INCOMPLETE_ZEROIZE_CAUGHT}, "
                f"got {interp_zero}"
            )

    return {
        "available": True,
        "ccomp": str(resolved_ccomp),
        "ccomp_sha256": ccomp_sha,
        "compile_exit_code": comp_res.exit_code,
        "assembly_sha256": comp_res.stream_sha256,
        "assembly_line_count": comp_res.assembly_line_count,
        "interp_positive_exit_code": interp_pos.program_exit_code,
        "interp_early_exit_control_code": interp_early.program_exit_code,
        "interp_incomplete_zeroize_control_code": interp_zero.program_exit_code,
    }


def _run_ifc_policy_checks() -> dict[str, object]:
    checker = relational_ifc.IfcChecker()
    contract = relational_ifc.RelationalContract(
        name="VerifyTagPolicy",
        var_labels={
            "expected_byte": "Secret",
            "submitted_byte": "Public",
            "diff": "Secret",
            "mismatch_index": "Secret",
            "idx": "Public",
            "verdict": "Public",
            "leaked_index": "Public",
        },
        require_constant_time=True,
        allowed_policies=frozenset({"tag_equality_verdict"}),
    )

    positive_body = relational_ifc.IfcStmt(
        kind="seq",
        stmts=(
            relational_ifc.IfcStmt(
                kind="load",
                target="diff",
                expr=relational_ifc.IfcExpr(kind="var", name="idx"),
            ),
            relational_ifc.IfcStmt(
                kind="assign",
                target="diff",
                expr=relational_ifc.IfcExpr(
                    kind="add",
                    args=(
                        relational_ifc.IfcExpr(kind="var", name="diff"),
                        relational_ifc.IfcExpr(kind="var", name="expected_byte"),
                    ),
                ),
            ),
            relational_ifc.IfcStmt(
                kind="assign",
                target="diff",
                expr=relational_ifc.IfcExpr(
                    kind="add",
                    args=(
                        relational_ifc.IfcExpr(kind="var", name="diff"),
                        relational_ifc.IfcExpr(kind="var", name="submitted_byte"),
                    ),
                ),
            ),
            relational_ifc.IfcStmt(
                kind="declassify",
                target="verdict",
                expr=relational_ifc.IfcExpr(kind="var", name="diff"),
                policy_id="tag_equality_verdict",
            ),
        ),
    )
    pos_verdict = checker.check(contract, positive_body)
    if not pos_verdict.accepted or not pos_verdict.constant_time:
        raise AssertionError(f"positive VerifyTag IFC check failed: {pos_verdict}")
    if pos_verdict.declassifications != ("verdict:tag_equality_verdict",):
        raise AssertionError(f"unexpected declassifications: {pos_verdict.declassifications}")
    solver_ledger.check_kernel_profile(pos_verdict.product_gallina)

    # Negative control 3a: undeclared declassify policy for mismatch_index alongside verdict.
    undeclared_policy_body = relational_ifc.IfcStmt(
        kind="seq",
        stmts=(
            relational_ifc.IfcStmt(
                kind="declassify",
                target="verdict",
                expr=relational_ifc.IfcExpr(kind="var", name="diff"),
                policy_id="tag_equality_verdict",
            ),
            relational_ifc.IfcStmt(
                kind="declassify",
                target="leaked_index",
                expr=relational_ifc.IfcExpr(kind="var", name="mismatch_index"),
                policy_id="leak_mismatch_index",
            ),
        ),
    )
    neg_policy_verdict = checker.check(contract, undeclared_policy_body)
    if neg_policy_verdict.accepted:
        raise AssertionError("undeclared mismatch_index declassification was unexpectedly accepted")

    # Negative control 3b: direct secret flow of mismatch_index into public output without policy.
    direct_leak_body = relational_ifc.IfcStmt(
        kind="seq",
        stmts=(
            relational_ifc.IfcStmt(
                kind="declassify",
                target="verdict",
                expr=relational_ifc.IfcExpr(kind="var", name="diff"),
                policy_id="tag_equality_verdict",
            ),
            relational_ifc.IfcStmt(
                kind="assign",
                target="leaked_index",
                expr=relational_ifc.IfcExpr(kind="var", name="mismatch_index"),
            ),
        ),
    )
    neg_direct_verdict = checker.check(contract, direct_leak_body)
    if neg_direct_verdict.accepted:
        raise AssertionError("direct mismatch_index flow to Public output was unexpectedly accepted")

    return {
        "positive": {
            "accepted": pos_verdict.accepted,
            "constant_time": pos_verdict.constant_time,
            "declassifications": list(pos_verdict.declassifications),
            "product_gallina_sha256": sha256_bytes(pos_verdict.product_gallina.encode("utf-8")),
        },
        "policy_undeclared_declassification_refused": {
            "caught": True,
            "undeclared_policy_accepted": neg_policy_verdict.accepted,
            "undeclared_policy_diagnostics": [d.code for d in neg_policy_verdict.diagnostics],
            "direct_leak_accepted": neg_direct_verdict.accepted,
            "direct_leak_diagnostics": [d.code for d in neg_direct_verdict.diagnostics],
        },
    }


def qualify_secret_tag(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Run the Q25ek constant-time tag verification and zeroization qualification protocol."""
    root = root.resolve(strict=True)

    laws_path = root / SECRET_TAG_VERIFY_V
    laws_bytes = laws_path.read_bytes()
    laws_text = laws_bytes.decode("utf-8")
    solver_ledger.check_kernel_profile(laws_text)
    if laws_ledger := solver_ledger.ledger(laws_text):
        raise ValueError(f"secret_tag_verify.v must declare zero axioms, found {laws_ledger}")

    laws_verified, laws_axioms, cold_seconds, incremental_seconds = _compile_rocq_laws(
        laws_bytes,
        replay_rocq=replay_rocq,
    )

    hf_path = root / TAG_VERIFY_EXAMPLE
    hf_bytes = parser.read_source(hf_path)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"examples/tag_verify.hf relies on solver axioms: {ledger}")

    source_replay_axioms: list[str] = []
    if replay_rocq:
        rocq_mod = gallina_module_name(checked.module)
        exports = solver_ledger.math_exports(checked.gallina)
        rep_ax, _, _ = rocq_cache.verify_gallina_units(
            [("TagVerify.v", checked.gallina.encode("utf-8"))],
            audit_imports=("TagVerify",),
            theorem_refs=[f"{rocq_mod}.{exp}" for exp in exports],
            module_name=rocq_mod,
            audit_filename="AuditTagVerify.v",
            prefix="holdfast-tag-verify-",
        )
        source_replay_axioms = list(rep_ax)
        if source_replay_axioms:
            raise ValueError(f"rocqchk reported axioms in examples/tag_verify.hf: {source_replay_axioms}")

    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)
    ct_loop_audit = _audit_ct_lowering(lowered)

    c11_positive = _run_c11_oracle(lowered, mode="positive", expected_exit=0)
    trace_summary = _verify_positive_traces(c11_positive)

    c11_early_exit = _run_c11_oracle(lowered, mode="early_exit", expected_exit=_EXIT_EARLY_EXIT_CAUGHT)
    early_opts = cast("dict[str, dict[str, object]]", c11_early_exit["optimizations"])
    for opt in ("-O0", "-O2"):
        early_cases = cast("dict[str, dict[str, object]]", early_opts[opt]["cases"])
        if (
            early_cases["early_equal"]["verdict"] != 1
            or early_cases["early_first_mismatch"]["verdict"] != 0
            or early_cases["early_middle_mismatch"]["verdict"] != 0
            or early_cases["early_last_mismatch"]["verdict"] != 0
        ):
            raise AssertionError(f"early-exit neighbor should pass functional checks at {opt}: {early_cases}")
        if early_cases["early_first_mismatch"]["count"] == early_cases["early_last_mismatch"]["count"]:
            raise AssertionError(f"expected early-exit trace divergence at {opt}: {early_cases}")

    c11_incomplete_zeroize = _run_c11_oracle(
        lowered,
        mode="incomplete_zeroize",
        expected_exit=_EXIT_INCOMPLETE_ZEROIZE_CAUGHT,
    )

    compcert_report = _run_compcert_oracle(lowered, ccomp_path=ccomp_path)
    ifc_report = _run_ifc_policy_checks()

    return {
        "schema": 1,
        "item": "Q25ek",
        "accepted": True,
        "production_admission": False,
        "target_leakage_closed": False,
        "open_target_gaps": {
            "microarchitectural_speculative_leakage": (
                "Microarchitectural instruction-latency, cache, port-contention, and speculative/transient "
                "leakage models remain open outside source and C11/CompCert-interp trace equivalence."
            ),
            "exact_image_tal": (
                "Independently checked TAL and exact-image admission receipt (Q25aq) remain open."
            ),
        },
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
        "rocq_laws": {
            "path": str(SECRET_TAG_VERIFY_V),
            "module": "SecretTagVerify",
            "theorems": list(SECRET_TAG_THEOREMS),
            "theorem_count": len(SECRET_TAG_THEOREMS),
            "kernel_profile_checked": True,
            "replayed": laws_verified,
            "axioms": laws_axioms,
            "cold_replay_seconds": cold_seconds,
            "incremental_replay_seconds": incremental_seconds,
        },
        "source_example": {
            "path": str(TAG_VERIFY_EXAMPLE),
            "module": lowered.module_name,
            "source_sha256": checked.source_sha256,
            "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
            "solver_ledger": [],
            "rocq_replayed": replay_rocq,
            "rocq_axioms": source_replay_axioms,
            "lowered_c_sha256": sha256_bytes(lowered.c_source.encode("utf-8")),
            "source_map_count": len(lowered.source_map),
            "lowered_receipt": lowered.receipt,
            "ct_loop_audit": ct_loop_audit,
        },
        "ifc_policy_check": ifc_report["positive"],
        "c_oracle": {
            "optimizations": c11_positive["optimizations"],
            "trace_summary": trace_summary,
            "trace_equivalence_verified": True,
            "zeroization_verified": True,
            "compcert": compcert_report,
        },
        "negative_controls": {
            "early_exit_comparator_refused": {
                "caught": True,
                "expected_exit": _EXIT_EARLY_EXIT_CAUGHT,
                "observed_o0": early_opts["-O0"]["returncode"],
                "observed_o2": early_opts["-O2"]["returncode"],
                "functional_verdicts_passed": True,
                "first_mismatch_events_o0": cast("dict[str, dict[str, object]]", early_opts["-O0"]["cases"])[
                    "early_first_mismatch"
                ]["count"],
                "last_mismatch_events_o0": cast("dict[str, dict[str, object]]", early_opts["-O0"]["cases"])[
                    "early_last_mismatch"
                ]["count"],
            },
            "incomplete_zeroization_refused": {
                "caught": True,
                "expected_exit": _EXIT_INCOMPLETE_ZEROIZE_CAUGHT,
                "observed_o0": cast(
                    "dict[str, dict[str, object]]", c11_incomplete_zeroize["optimizations"]
                )["-O0"]["returncode"],
                "observed_o2": cast(
                    "dict[str, dict[str, object]]", c11_incomplete_zeroize["optimizations"]
                )["-O2"]["returncode"],
            },
            "policy_undeclared_declassification_refused": ifc_report["policy_undeclared_declassification_refused"],
        },
    }


def main(argv: list[str] | None = None) -> int:
    argp = argparse.ArgumentParser(description="Run Q25ek secret-tag verification and zeroization trial")
    argp.add_argument("--ccomp", type=Path, default=None, help="Optional path to VerifiedOS ccomp executable")
    argp.add_argument("--skip-rocq", action="store_true", help="Skip Rocq compilation/rocqchk replay")
    parsed_args = argp.parse_args(argv)
    root = Path(__file__).resolve().parents[2]
    report = qualify_secret_tag(
        root,
        ccomp_path=parsed_args.ccomp,
        replay_rocq=not parsed_args.skip_rocq,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
