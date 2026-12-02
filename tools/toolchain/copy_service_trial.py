# SPDX-License-Identifier: Apache-2.0
"""Q25bb independent copy-service trial: Rocq laws, C11/CompCert ABI replay, fault controls, and package evolution.

Contract owners:
- [Q25bb](../../PLAN.md#q25bb)
- [Frozen client header](../tests/fixtures/q25bb-copy-client.h)
- [Frozen client source](../tests/fixtures/q25bb-copy-client.c)
- [Copy-service laws](../rocq/copy_service_laws.v)
- [Copy-service HoldFast core](../../examples/copy_service.hf)
- [Adoption criteria](../../docs/assurance/workflow-contract.md#first-release-qualification-and-adoption)
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import tempfile
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    elaborate,
    first_slice,
    gallina_module_name,
    mathematical_authoring,
    package_evidence,
    packages,
    parser,
    proofenv,
    release_effects,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes

COPY_SERVICE_EXAMPLE: Final = Path("examples/copy_service.hf")
COPY_SERVICE_LAWS_V: Final = Path("tools/rocq/copy_service_laws.v")
COPY_CLIENT_H: Final = Path("tools/tests/fixtures/q25bb-copy-client.h")
COPY_CLIENT_C: Final = Path("tools/tests/fixtures/q25bb-copy-client.c")

COPY_SERVICE_THEOREMS: Final[tuple[str, ...]] = (
    "occupancy_wrap_exact",
    "occupancy_empty_vs_full_distinct",
    "reclaim_refused_while_readers_active",
    "fifo_submit_take_order",
    "staged_snapshot_immune_to_source_mutation",
    "take_initializes_prefix_preserves_suffix",
    "refusals_preserve_ring_and_outputs",
    "disjoint_views_preserved",
    "overlapping_views_refused",
    "opaque_caller_survives_rep_change",
    "weakened_law_refuses_caller",
    "tightened_limit_excludes_frozen_caller",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    "Q35*": "VerifiedOS qualified Sail emitter, production support, bindings, and kernel-closed replay",
    "Q39": "VerifiedOS qualified purecap compiler producer",
    "M7.1": "VerifiedOS authenticated installed copy-service image, capability wiring, and target envelopes",
    "Q25am": "machine-logic operational/resource interpretation and adequacy on qualified canonical Sail",
    "Q25an": "concrete CHERI-RISC-V byte, frame, initialization, and scoped-resource laws over canonical Sail",
    "Q25ao": "retained source-to-target Clight/CompCert refinement through CHERI-CompCert to canonical Sail",
    "Q25ap": "contextual security preservation at the installed purecap service endpoint",
    "Q25aq": "independently checked TAL and exact-image admission receipt",
}

_ANNOTATION_RE: Final = re.compile(
    r"\b(?:requires|ensures|effects|invariant|assert|proof|theorem|lemma)\b"
)

_EXPECTED_FAULT_EXITS: Final[dict[str, int]] = {
    "wrong_payload_boundary": 15,      # HOLDFAST_COPY_TRIAL_PAYLOAD_OVER_LIMIT
    "mutated_staged_prefix": 7,        # HOLDFAST_COPY_TRIAL_SNAPSHOT
    "corrupted_untouched_suffix": 8,   # HOLDFAST_COPY_TRIAL_SUFFIX
    "mutated_refusal_output": 2,       # HOLDFAST_COPY_TRIAL_EMPTY
}

COPY_SERVICE_ABI_CONSTANTS: Final = """#define VOS_COPY_MAX_PAYLOAD 4096u
#define VOS_COPY_GENERATION 1u
#define VOS_COPY_INDEX_SPAN 256u
#define VOS_COPY_CAPACITY 64u
#define VOS_COPY_OPERATION_COUNT 5u
"""


def _count_source_metrics(source_text: str) -> dict[str, int]:
    lines = source_text.splitlines()
    nonempty = sum(1 for line in lines if line.strip())
    annotations = len(_ANNOTATION_RE.findall(source_text))
    return {
        "source_lines": len(lines),
        "nonempty_lines": nonempty,
        "annotation_count": annotations,
    }


def _render_vos_copy_service_header(
    lowered_c: str,
    *,
    mutate_fault: str | None = None,
    external: bool = False,
) -> str:
    """Wrap lowered HoldFast functions to expose the frozen vos_copy_service.h C11 ABI."""
    linkage = "" if external else "static inline "
    constants = "" if external else COPY_SERVICE_ABI_CONSTANTS
    patched_c = lowered_c
    if mutate_fault == "wrong_payload_boundary":
        target = "if ((((length) > (extent)) || ((length) > (limit)))) {"
        replacement = "if ((((length) > (extent)) || ((length) > (limit + 1UL)))) {"
        if target not in patched_c:
            raise ValueError("failed to inject wrong_payload_boundary fault in lowered C")
        patched_c = patched_c.replace(target, replacement, 1)

    prefix_fault_stmt = ""
    if mutate_fault == "mutated_staged_prefix":
        prefix_fault_stmt = "    if (out_len > 0UL) { ring->backing[VOS_COPY_IO_BASE] ^= 0x01U; }\n"

    suffix_fault_stmt = ""
    if mutate_fault == "corrupted_untouched_suffix":
        suffix_fault_stmt = (
            "    if (out_len < io_cap) { ring->backing[VOS_COPY_IO_BASE + out_len] ^= 0xFFU; }\n"
        )

    refusal_fault_stmt = ""
    if mutate_fault == "mutated_refusal_output":
        refusal_fault_stmt = "        *length = 0U;\n"

    return f"""/* SPDX-License-Identifier: Apache-2.0 */
#ifndef VOS_COPY_SERVICE_H
#define VOS_COPY_SERVICE_H

#include <stddef.h>
#include <stdint.h>

{constants}
#define VOS_COPY_META_BYTES 1024u
#define VOS_COPY_STAGING_BYTES (64u * 4096u)
#define VOS_COPY_IO_BASE (VOS_COPY_META_BYTES + VOS_COPY_STAGING_BYTES)
#define VOS_COPY_IO_BYTES (VOS_COPY_MAX_PAYLOAD + 1u)
#define VOS_COPY_BACKING_BYTES (VOS_COPY_IO_BASE + VOS_COPY_IO_BYTES)

{patched_c}

typedef struct vos_copy_ring {{
    int initialized;
    struct holdfast_RingHeader hdr;
    struct holdfast_span_byte meta;
    struct holdfast_span_byte staging;
    uint8_t backing[VOS_COPY_BACKING_BYTES];
}} vos_copy_ring;

{linkage}size_t vos_copy_payload_limit(uint32_t op) {{
    return (size_t)PayloadLimit(op);
}}

{linkage}int vos_copy_init_generation(vos_copy_ring *ring, uint32_t generation) {{
    if (ring == NULL) return 0;
    if (!ring->initialized) {{
        ring->hdr.Generation = 0U;
        ring->hdr.Produced = 0U;
        ring->hdr.Consumed = 0U;
        ring->meta = (struct holdfast_span_byte){{
            0UL, 0UL, (unsigned long)VOS_COPY_META_BYTES, 1, 1, 1
        }};
        ring->staging = (struct holdfast_span_byte){{
            (unsigned long)VOS_COPY_META_BYTES,
            (unsigned long)VOS_COPY_META_BYTES,
            (unsigned long)VOS_COPY_STAGING_BYTES,
            1, 1, 1
        }};
        ring->initialized = 1;
    }}
    return InitGeneration(&ring->hdr, generation);
}}

{linkage}int vos_copy_submit(
    vos_copy_ring *ring,
    uint32_t generation,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *source,
    size_t extent,
    size_t length,
    uint32_t *signal) {{
    size_t copy_len;
    size_t i;
    struct holdfast_span_byte src_span;
    if (ring == NULL || !ring->initialized || signal == NULL) return 0;
    if (source == NULL && extent > 0u) return 0;
    copy_len = extent <= VOS_COPY_IO_BYTES ? extent : VOS_COPY_IO_BYTES;
    for (i = 0u; i < copy_len; ++i) {{
        ring->backing[VOS_COPY_IO_BASE + i] = source[i];
    }}
    src_span = (struct holdfast_span_byte){{
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)copy_len,
        1, 1, 0
    }};
    return Submit(
        ring->backing,
        &ring->hdr,
        &ring->meta,
        &ring->staging,
        generation,
        request_id,
        op,
        &src_span,
        (unsigned long)extent,
        (unsigned long)length,
        signal);
}}

{linkage}int vos_copy_take(
    vos_copy_ring *ring,
    uint8_t *destination,
    size_t capacity,
    size_t *length,
    uint32_t *request_id) {{
    size_t io_cap;
    size_t i;
    unsigned long out_len = 0UL;
    unsigned int out_req = 0U;
    struct holdfast_span_byte dst_span;
    int ok;
    if (ring == NULL || !ring->initialized || length == NULL || request_id == NULL) return 0;
    if (destination == NULL && capacity > 0u) return 0;
    io_cap = capacity <= VOS_COPY_IO_BYTES ? capacity : VOS_COPY_IO_BYTES;
    for (i = 0u; i < io_cap; ++i) {{
        ring->backing[VOS_COPY_IO_BASE + i] = destination[i];
    }}
    dst_span = (struct holdfast_span_byte){{
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)io_cap,
        1, 1, 1
    }};
    ok = Take(
        ring->backing,
        &ring->hdr,
        &ring->meta,
        &ring->staging,
        &dst_span,
        (unsigned long)capacity,
        &out_len,
        &out_req);
    if (!ok) {{
{refusal_fault_stmt}        return 0;
    }}
{prefix_fault_stmt}{suffix_fault_stmt}    for (i = 0u; i < io_cap; ++i) {{
        destination[i] = ring->backing[VOS_COPY_IO_BASE + i];
    }}
    *length = (size_t)out_len;
    *request_id = (uint32_t)out_req;
    return 1;
}}

#endif /* VOS_COPY_SERVICE_H */
"""


def run_frozen_c_client(
    root: Path,
    lowered: sync_lowering.LoweredModule,
    *,
    ccomp_path: Path | None = None,
    mutate_fault: str | None = None,
) -> dict[str, object]:
    """Compile and run the untouched frozen q25bb-copy-client.c at -O0/-O2 and optional ccomp."""
    adapter_h = _render_vos_copy_service_header(lowered.c_source, mutate_fault=mutate_fault)
    client_h_src = (root / COPY_CLIENT_H).read_bytes()
    client_c_src = (root / COPY_CLIENT_C).read_bytes()

    opt_results: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-q25bb-c-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "vos_copy_service.h").write_text(adapter_h, encoding="utf-8", newline="")
        (tmp_dir / "q25bb-copy-client.h").write_bytes(client_h_src)
        c_path = tmp_dir / "q25bb-copy-client.c"
        c_path.write_bytes(client_c_src)

        for opt in ("-O0", "-O2"):
            exe_path = tmp_dir / f"q25bb_client_{opt[1:]}"
            comp = subprocess.run(
                [
                    "cc",
                    "-std=c11",
                    opt,
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-DHOLDFAST_COPY_TRIAL_HOST",
                    "-I",
                    str(tmp_dir),
                    str(c_path),
                    "-o",
                    str(exe_path),
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"C11 compilation of q25bb-copy-client.c failed at {opt}: {comp.stderr.strip()}")
            run = subprocess.run([str(exe_path)], capture_output=True, text=True, check=False, timeout=60)
            opt_results[opt] = {"returncode": run.returncode}
            if mutate_fault is None and run.returncode != 0:
                raise ValueError(
                    f"frozen q25bb-copy-client.c failed at {opt} with exit code {run.returncode}"
                )

        if mutate_fault is None:
            resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
            if resolved_ccomp is not None:
                comp_res = compiler_diff.compile_c(
                    [str(resolved_ccomp), "-Wp,-ffreestanding"], c_path, tmp_dir / "ccomp",
                )
                if comp_res.exit_code != 0:
                    raise RuntimeError(f"VerifiedOS ccomp compilation failed: {comp_res.output}")
                compcert_report: dict[str, object] = {
                    "available": True,
                    "ccomp": str(resolved_ccomp),
                    "exit_code": comp_res.exit_code,
                    "assembly_sha256": comp_res.stream_sha256,
                    "assembly_line_count": comp_res.assembly_line_count,
                }
            else:
                compcert_report = {
                    "available": False,
                    "reason": "VerifiedOS ccomp executable not available",
                }
        else:
            compcert_report = {"available": False, "reason": "skipped on fault-injection control"}

    return {
        "client_c_sha256": sha256_bytes(client_c_src),
        "client_h_sha256": sha256_bytes(client_h_src),
        "adapter_sha256": sha256_bytes(adapter_h.encode("utf-8")),
        "optimizations": opt_results,
        "compcert": compcert_report,
    }


def _write_pkg(workspace: Path, name: str, revision: str, deps: dict[str, str], modules: dict[str, str]) -> Path:
    directory = workspace / name / revision
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "target.cfg").write_bytes(b"q25bb-copy-service-trial")
    mod_lines = "".join(f'"{mod}" = "{rel}"\n' for mod, rel in sorted(modules.items()))
    dep_lines = "".join(f'{key} = "{val}"\n' for key, val in sorted(deps.items()))
    (directory / packages.MANIFEST).write_text(
        f'name = "{name}"\nrevision = "{revision}"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        f'inputs = ["target.cfg"]\n[modules]\n{mod_lines}[dependencies]\n{dep_lines}',
        encoding="utf-8",
    )
    return directory


def _format_and_lock(
    root: Path,
    workspace: Path,
    root_pkg: str,
    revision: str,
    lock_path: Path,
    hf_paths: Sequence[Path],
) -> None:
    with parser.cached_build(root) as compiled:
        for path in hf_paths:
            path.write_bytes(mathematical_authoring.format_syntax(compiled, path.read_bytes()))
    packages.lock_package(root, workspace, root_pkg, revision, lock_path)


def _baseline_limits_hf(*, faulty_dep: bool = False) -> str:
    body = "if (x < 9u32) {\n        return x + 1u32;\n    }\n    return x;" if faulty_dep else "return x;"
    return f"""module CopyService.Limits;

public u32 PayloadLimitForOp(u32 op)
    effects none
    ensures result <= 4096u32
{{
    if (op == 0u32 || op == 1u32) {{
        return 4096u32;
    }}
    if (op == 3u32) {{
        return 64u32;
    }}
    return 0u32;
}}

public u32 BoundedStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{{
    {body}
}}
"""


def _baseline_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

private record InternalQueue(u32 Generation, u32 Produced, u32 Consumed);

public u32 PayloadLimit(u32 op)
    effects none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    effects none
    requires op == 3u32 && len <= 64u32
    ensures result == srcWord
{
    let _q = InternalQueue(1u32, 0u32, 0u32);
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    effects reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    let _q = InternalQueue(1u32, 0u32, 0u32);
    dst[0usize] = src[0usize];
    return true;
}
"""


def _refactored_slot_table_hf() -> str:
    return """module CopyService.SlotTable;

internal record InternalSlotRow(u32 SlotIdx, u32 RequestId, u32 Length);

internal u32 WrapSlot(u32 wireIdx)
    effects none
    ensures result < 64u32
{
    let raw = wireIdx & 63u32;
    if (raw < 64u32) {
        return raw;
    }
    return 0u32;
}

internal u32 StageSlotWord(u32 srcWord)
    ensures result == srcWord
{
    let _slot = InternalSlotRow(WrapSlot(0u32), 41u32, 4u32);
    return srcWord;
}
"""


def _refactored_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;
import CopyService.SlotTable as SlotTbl;

public u32 PayloadLimit(u32 op)
    effects none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    effects none
    requires op == 3u32 && len <= 64u32
    ensures result == srcWord
{
    let w = SlotTbl.StageSlotWord(srcWord);
    if (w == srcWord) {
        return w;
    }
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    effects reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    let _idx = SlotTbl.WrapSlot(0u32);
    dst[0usize] = src[0usize];
    return true;
}
"""


def _weakened_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

public u32 PayloadLimit(u32 op)
    effects none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    effects none
    requires op == 3u32 && len <= 64u32
    ensures result == result
{
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    effects reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    dst[0usize] = src[0usize];
    return true;
}
"""


def _tightened_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

public u32 PayloadLimit(u32 op)
    effects none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    effects none
    requires op == 3u32 && len <= 63u32
    ensures result == srcWord
{
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    effects reads(src), writes(dst)
    requires op == 3u32 && len <= 63u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    dst[0usize] = src[0usize];
    return true;
}
"""


def run_package_evolution_protocol(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the 5-part Q25bb developer-value & contract-evolution protocol in a locked workspace."""
    frozen_client = b"""module FrozenCopyClient;
import CopyService.API as Svc;

public u32 ObserveStageWord(u32 word)
    effects none
    ensures result == word
{
    return Svc.StagePrefixWord(3u32, 64u32, word);
}

public theorem ClientPreservesSnapshot(u32 word)
    ensures Svc.StagePrefixWord(3u32, 64u32, word) == word
    proof
    {
        assert Svc.StagePrefixWord(3u32, 64u32, word) == word;
    }

public u32 ForwardStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    return Svc.CheckLimitStep(x);
}
"""
    rocq_check = """
Example frozen_client_preserves_prefix := {module}.{def:ClientPreservesSnapshot}.
Print Assumptions frozen_client_preserves_prefix.
"""
    boundary_witness = package_evidence.DomainWitness(
        name="query-geometry-boundary-64",
        module="CopyService.API",
        declaration="StageCopyByte",
        call_args_hf=(
            "let src = Span.AllocZeroed(0x1000usize, 1usize); "
            "var dst = Span.AllocZeroed(0x2000usize, 2usize); "
            "let _ok = API.StageCopyByte(3u32, 64u32, in src, ref dst);"
        ),
    )

    overlapping_probe_src = b"""module OverlappingProbe;
import CopyService.API as Svc;
public bool BadOverlap()
    effects none
{
    var arena = Span.AllocZeroed(0x1000usize, 8usize);
    let src = arena.Slice(0usize, 2usize);
    var dst = arena.Slice(1usize, 2usize);
    return Svc.StageCopyByte(3u32, 64u32, in src, ref dst);
}
"""

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bb-pkg-") as tmp:
        tmp_dir = Path(tmp)
        base_ws = tmp_dir / "baseline"
        ref_ws = tmp_dir / "refactored"
        weak_ws = tmp_dir / "weakened"
        tight_ws = tmp_dir / "tightened"
        dep_ws = tmp_dir / "dep_fault"

        # 1. Baseline locked package closure: copy-client -> copy-service -> copy-limits
        def _setup_ws(
            ws: Path,
            *,
            limits_src: str,
            service_src: str,
            extra_service_mods: dict[str, str] | None = None,
        ) -> Path:
            lim_dir = _write_pkg(ws, "copy-limits", "v1", {}, {"CopyService.Limits": "limits.hf"})
            (lim_dir / "limits.hf").write_text(limits_src, encoding="utf-8")

            svc_mods = {"CopyService.API": "service.hf"}
            if extra_service_mods is not None:
                svc_mods.update(extra_service_mods)
            svc_dir = _write_pkg(ws, "copy-service", "v1", {"copy-limits": "v1"}, svc_mods)
            (svc_dir / "service.hf").write_text(service_src, encoding="utf-8")
            hf_files = [lim_dir / "limits.hf", svc_dir / "service.hf"]
            if extra_service_mods is not None:
                for rel, body in (
                    ("slot_table.hf", _refactored_slot_table_hf()),
                ):
                    if rel in extra_service_mods.values():
                        (svc_dir / rel).write_text(body, encoding="utf-8")
                        hf_files.append(svc_dir / rel)

            cli_dir = _write_pkg(ws, "copy-client", "v1", {"copy-service": "v1"}, {"CopyService.Client": "client.hf"})
            (cli_dir / "client.hf").write_text(
                """module CopyService.Client;
import CopyService.API as Svc;
public u32 UseStep(u32 x)
    effects none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Svc.CheckLimitStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 ObserveStageWord(u32 word)
    effects none
    => Svc.StagePrefixWord(3u32, 63u32, word);
""",
                encoding="utf-8",
            )
            hf_files.append(cli_dir / "client.hf")
            lock_path = ws / "lock.json"
            _format_and_lock(root, ws, "copy-client", "v1", lock_path, hf_files)
            return lock_path

        b_lock = _setup_ws(base_ws, limits_src=_baseline_limits_hf(), service_src=_baseline_service_hf())
        r_lock = _setup_ws(
            ref_ws,
            limits_src=_baseline_limits_hf(),
            service_src=_refactored_service_hf(),
            extra_service_mods={"CopyService.SlotTable": "slot_table.hf"},
        )
        w_lock = _setup_ws(weak_ws, limits_src=_baseline_limits_hf(), service_src=_weakened_service_hf())
        t_lock = _setup_ws(tight_ws, limits_src=_baseline_limits_hf(), service_src=_tightened_service_hf())
        d_lock = _setup_ws(dep_ws, limits_src=_baseline_limits_hf(faulty_dep=True), service_src=_baseline_service_hf())

        effect_receipt = release_effects.check_locked_release_effects(
            root, ref_ws, r_lock, lower_modules=False, replay_rocq=replay_rocq,
        )

        # Check overlapping-view sibling refusal against baseline closure
        _, b_closure, _ = packages.checked_modules(root, base_ws, b_lock)
        overlap_checked, _, overlap_err = package_evidence._elaborate_client_against_closure(
            root,
            b_closure,
            {},
            client_source=overlapping_probe_src,
            client_module="OverlappingProbe",
        )
        if overlap_checked is not None or overlap_err is None or "disjoint" not in overlap_err.lower():
            raise AssertionError(f"overlapping sibling probe was not refused on disjointness: {overlap_err!r}")

        # 1 & 2. Baseline opaque caller + Preserving refactor / representation change
        refactor_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            ref_ws,
            r_lock,
            client_source=frozen_client,
            client_module="FrozenCopyClient",
            client_rocq_check=rocq_check,
            domain_witnesses=[boundary_witness],
            replay_rocq=replay_rocq,
        )
        if refactor_report["verdict"] != "compatible-source-verified":
            raise ValueError(f"preserving refactor failed compatibility: {refactor_report}")
        if refactor_report["baseline_lock_sha256"] == refactor_report["candidate_lock_sha256"]:
            raise ValueError("preserving refactor did not produce fresh lock digest")
        ref_replay = cast("dict[str, object]", refactor_report["client_replay"])
        if replay_rocq and (
            ref_replay["baseline_client_replayed"] is not True
            or ref_replay["candidate_client_replayed"] is not True
            or ref_replay["baseline_kernel_assumptions"] != []
            or ref_replay["candidate_kernel_assumptions"] != []
        ):
            raise ValueError(f"opaque client failed zero-axiom replay on refactor: {ref_replay}")

        # Stale lock refusal
        stale_ws = tmp_dir / "stale"
        shutil.copytree(ref_ws, stale_ws)
        stale_service = stale_ws / "copy-service" / "v1" / "service.hf"
        stale_service.write_text(stale_service.read_text(encoding="utf-8") + "\n// stale edit\n", encoding="utf-8")
        stale_report = package_evidence.compare_locked_packages(
            root, base_ws, b_lock, stale_ws, stale_ws / "lock.json", replay_rocq=False,
        )
        if stale_report["verdict"] != "refused-stale-or-invalid":
            raise ValueError(f"stale lock was not refused: {stale_report}")

        # 3. Weakened postcondition breaks opaque caller
        weakened_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            weak_ws,
            w_lock,
            client_source=frozen_client,
            client_module="FrozenCopyClient",
            client_rocq_check=rocq_check,
            replay_rocq=replay_rocq,
        )
        if weakened_report["verdict"] != "breaking-contract-change":
            raise ValueError(f"weakened postcondition did not break compatibility: {weakened_report}")
        weak_replay = cast("dict[str, object]", weakened_report["client_replay"])
        if replay_rocq and weak_replay["candidate_client_replayed"] is not False:
            raise ValueError(f"weakened postcondition did not break opaque client proof: {weak_replay}")

        # 4. Tightened precondition (limit reduced by 1: 64 -> 63) drops boundary witness
        tightened_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            tight_ws,
            t_lock,
            domain_witnesses=[boundary_witness],
            replay_rocq=replay_rocq,
        )
        if tightened_report["verdict"] != "breaking-contract-change":
            raise ValueError(f"tightened limit did not break compatibility: {tightened_report}")
        dom_checks = cast("dict[str, object]", tightened_report["domain_checks"])
        if dom_checks["dropped_witnesses"] != [boundary_witness.name]:
            raise ValueError(f"tightened limit did not drop boundary witness: {dom_checks}")

        # 5. Transitive foreign premise injection reports exact dependency path and refuses old policy
        dep_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            dep_ws,
            d_lock,
            client_module="CopyService.Client",
            replay_rocq=replay_rocq,
        )
        if dep_report["verdict"] != "trust-policy-violation":
            raise ValueError(f"transitive premise injection did not trigger trust-policy-violation: {dep_report}")
        ledger = cast("dict[str, object]", dep_report["assumption_ledger"])
        added = cast("list[dict[str, object]]", ledger["added_assumptions"])
        if ledger["unchanged_signature_trust_expanded"] is not True or not added:
            raise ValueError(f"missing trust-expansion attribution: {ledger}")
        dep_path = added[0].get("dependency_path")
        if dep_path != ["copy-client", "copy-service", "copy-limits"]:
            raise ValueError(f"unexpected transitive dependency path: {dep_path!r}")

    return {
        "overlapping_sibling_refused": overlap_err,
        "release_effects": effect_receipt,
        "preserving_refactor": {
            "verdict": refactor_report["verdict"],
            "baseline_lock_sha256": refactor_report["baseline_lock_sha256"],
            "candidate_lock_sha256": refactor_report["candidate_lock_sha256"],
            "baseline_client_replayed": ref_replay["baseline_client_replayed"],
            "candidate_client_replayed": ref_replay["candidate_client_replayed"],
            "kernel_assumptions": ref_replay["candidate_kernel_assumptions"],
        },
        "stale_lock_refusal": {
            "verdict": stale_report["verdict"],
            "refusal_reasons": stale_report["refusal_reasons"],
        },
        "weakened_law_refusal": {
            "verdict": weakened_report["verdict"],
            "candidate_client_replayed": weak_replay["candidate_client_replayed"],
            "breaking_reasons": weakened_report["breaking_reasons"],
        },
        "tightened_limit_exclusion": {
            "verdict": tightened_report["verdict"],
            "dropped_witnesses": dom_checks["dropped_witnesses"],
        },
        "transitive_premise_injection": {
            "verdict": dep_report["verdict"],
            "unchanged_signature_trust_expanded": ledger["unchanged_signature_trust_expanded"],
            "dependency_path": dep_path,
        },
    }


def _compile_rocq_laws_cold_and_incremental(
    rocq_bytes: bytes,
    *,
    replay_rocq: bool,
) -> tuple[bool, list[str], float, float]:
    if not replay_rocq:
        return False, [], 0.0, 0.0

    theorem_refs = [f"CopyServiceLaws.{name}" for name in COPY_SERVICE_THEOREMS]
    compiler = [*proofenv.rocq_command(), "-q"]

    # Cold measurement: fresh isolated directory running rocq c + rocqchk directly.
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="holdfast-copy-laws-cold-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "copy_service_laws.v").write_bytes(rocq_bytes)
        comp = subprocess.run(
            [*compiler, "copy_service_laws.v"],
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
            "Require Import copy_service_laws.\n"
            + "\n".join(f"Print Assumptions {ref}." for ref in theorem_refs)
            + "\n"
        )
        (tmp_dir / "AuditCopyServiceLaws.v").write_text(audit_src, encoding="utf-8")
        audit_run = subprocess.run(
            [*compiler, "AuditCopyServiceLaws.v"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if audit_run.returncode != 0:
            raise RuntimeError(f"Rocq Print Assumptions failed: {(audit_run.stderr or audit_run.stdout).strip()}")
        axioms = rocq_cache.check_kernel(
            tmp_dir,
            ("copy_service_laws", "AuditCopyServiceLaws"),
            allowed_axioms=(),
        )
    cold_seconds = round(time.monotonic() - t0, 3)
    if axioms:
        raise ValueError(f"rocqchk reported axioms in CopyServiceLaws: {axioms}")

    # Incremental/warm measurement via rocq_cache.
    rocq_cache.verify_gallina_units(
        [("copy_service_laws.v", rocq_bytes)],
        audit_imports=("copy_service_laws",),
        theorem_refs=theorem_refs,
        module_name="CopyServiceLaws",
        audit_filename="AuditCopyServiceLaws.v",
        prefix="holdfast-copy-laws-warm-",
    )
    t1 = time.monotonic()
    warm_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("copy_service_laws.v", rocq_bytes)],
        audit_imports=("copy_service_laws",),
        theorem_refs=theorem_refs,
        module_name="CopyServiceLaws",
        audit_filename="AuditCopyServiceLaws.v",
        prefix="holdfast-copy-laws-warm-",
    )
    incremental_seconds = round(time.monotonic() - t1, 3)
    if warm_axioms:
        raise ValueError(f"warm rocqchk reported axioms in CopyServiceLaws: {warm_axioms}")
    return True, list(warm_axioms), cold_seconds, incremental_seconds


def qualify_copy_service(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Run the full Q25bb independent copy-service qualification protocol."""
    root = root.resolve(strict=True)

    laws_bytes = (root / COPY_SERVICE_LAWS_V).read_bytes()
    laws_text = laws_bytes.decode("utf-8")
    solver_ledger.check_kernel_profile(laws_text)
    if laws_ledger := solver_ledger.ledger(laws_text):
        raise ValueError(f"copy_service_laws.v must declare zero axioms, found {laws_ledger}")

    laws_verified, laws_axioms, cold_seconds, incremental_seconds = _compile_rocq_laws_cold_and_incremental(
        laws_bytes, replay_rocq=replay_rocq,
    )

    hf_path = root / COPY_SERVICE_EXAMPLE
    hf_bytes = parser.read_source(hf_path)
    hf_text = hf_bytes.decode("utf-8")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"examples/copy_service.hf relies on solver axioms: {ledger}")

    source_replay_axioms: list[str] = []
    if replay_rocq:
        rocq_mod = gallina_module_name(checked.module)
        exports = solver_ledger.math_exports(checked.gallina)
        rep_ax, _, _ = rocq_cache.verify_gallina_units(
            [("CopyService.v", checked.gallina.encode("utf-8"))],
            audit_imports=("CopyService",),
            theorem_refs=[f"{rocq_mod}.{exp}" for exp in exports],
            module_name=rocq_mod,
            audit_filename="AuditCopyService.v",
            prefix="holdfast-copy-svc-",
        )
        source_replay_axioms = list(rep_ax)
        if source_replay_axioms:
            raise ValueError(f"rocqchk reported axioms in examples/copy_service.hf: {source_replay_axioms}")

    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)
    c_exec = run_frozen_c_client(root, lowered, ccomp_path=ccomp_path)

    fault_controls: dict[str, dict[str, object]] = {}
    for fault_name, expected_exit in _EXPECTED_FAULT_EXITS.items():
        fault_run = run_frozen_c_client(root, lowered, mutate_fault=fault_name)
        opts = cast("dict[str, dict[str, object]]", fault_run["optimizations"])
        for opt in ("-O0", "-O2"):
            actual_exit = opts[opt]["returncode"]
            if actual_exit != expected_exit:
                raise AssertionError(
                    f"fault control {fault_name!r} at {opt}: expected exit {expected_exit}, got {actual_exit}"
                )
        fault_controls[fault_name] = {
            "expected_exit": expected_exit,
            "observed_o0": opts["-O0"]["returncode"],
            "observed_o2": opts["-O2"]["returncode"],
            "caught": True,
        }

    evolution = run_package_evolution_protocol(root, replay_rocq=replay_rocq)
    metrics = _count_source_metrics(hf_text)
    measurements: dict[str, object] = {
        **metrics,
        "rocq_laws_theorem_count": len(COPY_SERVICE_THEOREMS),
        "cold_replay_seconds": cold_seconds,
        "incremental_replay_seconds": incremental_seconds,
        "lowered_c_bytes": len(lowered.c_source.encode("utf-8")),
        "source_map_count": len(lowered.source_map),
    }

    return {
        "schema": 1,
        "item": "Q25bb",
        "accepted": True,
        "rocq_laws_verified": laws_verified,
        "rocq_laws_axioms": laws_axioms,
        "rocq_laws_theorems": list(COPY_SERVICE_THEOREMS),
        "source_example": {
            "module": lowered.module_name,
            "source_sha256": checked.source_sha256,
            "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
            "solver_ledger": [],
            "rocq_replayed": replay_rocq,
            "rocq_axioms": source_replay_axioms,
            "lowered_receipt": lowered.receipt,
        },
        "frozen_c_client": c_exec,
        "fault_controls": fault_controls,
        "package_evolution": evolution,
        "measurements": measurements,
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    argp = argparse.ArgumentParser(description="Run Q25bb independent copy-service trial")
    argp.add_argument("--ccomp", type=Path, default=None, help="Optional path to VerifiedOS ccomp executable")
    argp.add_argument("--skip-rocq", action="store_true", help="Skip Rocq compilation/rocqchk replay")
    parsed_args = argp.parse_args(argv)
    root = Path(__file__).resolve().parents[2]
    report = qualify_copy_service(
        root,
        ccomp_path=parsed_args.ccomp,
        replay_rocq=not parsed_args.skip_rocq,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
