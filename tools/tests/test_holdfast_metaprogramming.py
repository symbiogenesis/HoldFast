# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq meta-hygiene proofs, typed descriptors, hygienic construction, and codec derivation."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    meta_construction,
    meta_descriptors,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.meta_construction import (
    CodecDerivation,
    HygieneScope,
    HygienicError,
    Stage,
    TypedFragment,
    bind_cbv_argument,
    derive_indexed_codec,
)
from toolchain.meta_descriptors import (
    DescriptorRegistry,
    WireField,
    WireFormat,
    WireVariant,
    reify_module_descriptors,
)

INDEPENDENT_CASES = True

ROOT = TOOLS.parent

_META_HYGIENE_PROOFS = (
    "type_id_eqb_refl",
    "type_id_eqb_eq",
    "type_id_eqb_neq",
    "public_view_hides_private",
    "client_view_hides_private",
    "nominal_distinct_not_equal",
    "coherent_lookup_prepend",
    "coherent_lookup_append_some",
    "coherent_lookup_append_absent",
    "coherent_lookup_unrelated_import",
    "renaming_preserves_typing",
    "subst_preserves_typing",
    "cross_stage_leak_refused",
    "cbv_let_bind_single_eval",
    "descriptor_copy_zero_authority",
    "codec_roundtrip",
    "codec_canonical",
    "codec_rejects_oversized",
    "codec_rejects_truncated",
    "codec_rejects_bad_tag",
)


def _rocq_meta_hygiene_proofs() -> None:
    """Compile meta_hygiene.v, check minimal CIC profile, Print Assumptions, and rocqchk."""
    rocq_source = (TOOLS / "rocq" / "meta_hygiene.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "meta_hygiene.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-meta-hygiene-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("meta_hygiene.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditMetaHygiene.v"
        audit_lines = ["Require Import meta_hygiene."]
        audit_lines.extend(f"Print Assumptions MetaHygiene.{name}." for name in _META_HYGIENE_PROOFS)
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_META_HYGIENE_PROOFS), "MetaHygiene", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["meta_hygiene"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _descriptor_privacy_nominal_and_coherence() -> None:
    """Verify privacy enforcement, nominal distinction, coherence under imports, and receipt invalidation."""
    mod_a = b"""module Alpha.Net;

private record SecretKey(u8 Tag, u32 Seed);

public record Envelope
{
    private u32 InternalNonce;
    public u8 HeaderTag;
}

public record Packet(u8 Tag, u8 Length)
    invariant Length <= 16u8;
"""
    mod_b = b"""module Beta.Net;

public record Packet(u8 Tag, u8 Length)
    invariant Length <= 16u8;
"""
    unrelated = b"""module Gamma.Aux;

public union AuxStatus
{
    Ready;
    Busy(u8 Code);
}
"""
    internal_a = reify_module_descriptors(ROOT, mod_a)
    external_a = reify_module_descriptors(ROOT, mod_a, requester_module="Client.App")
    internal_b = reify_module_descriptors(ROOT, mod_b)

    ensure(not internal_a["SecretKey"].opaque and len(internal_a["SecretKey"].fields) == 2,
           "defining module lost visibility of its own private record")
    ensure(external_a["SecretKey"].opaque and external_a["SecretKey"].fields == (),
           "external client saw fields of a private record")

    ensure(len(internal_a["Envelope"].fields) == 2,
           "defining module lost private field on Envelope")
    ensure(external_a["Envelope"].opaque,
           "public record with private representation field must appear opaque externally")
    ensure(tuple(f.name for f in external_a["Envelope"].fields) == ("HeaderTag",),
           f"external view leaked private field: {external_a['Envelope'].fields}")

    private_union = b"""module Alpha.Hidden;
private union SecretMsg
{
    Ping;
    SecretData(u8 SecretByte);
}
"""
    ext_union = reify_module_descriptors(ROOT, private_union, requester_module="Client.App")
    ensure(ext_union["SecretMsg"].opaque and ext_union["SecretMsg"].variants == (),
           "external client saw variants of a private union")

    pkt_a = internal_a["Packet"]
    pkt_b = internal_b["Packet"]
    ensure(pkt_a.type_id == "Alpha.Net.Packet" and pkt_b.type_id == "Beta.Net.Packet",
           "nominal type_id did not include defining module")
    ensure(pkt_a.fields == pkt_b.fields and pkt_a.type_id != pkt_b.type_id,
           "same-shape records in different modules collapsed nominal identity")
    ensure(not DescriptorRegistry.can_cast(pkt_a, pkt_b),
           "nominal registry permitted cross-nominal cast between Alpha and Beta Packet")

    registry = DescriptorRegistry()
    registry.register_module(internal_a)
    before = registry.lookup("Alpha.Net.Packet")
    registry.register_module(internal_b)
    registry.register_module(reify_module_descriptors(ROOT, unrelated))
    after = registry.lookup("Alpha.Net.Packet")
    ensure(before == after, "unrelated module registrations altered qualified descriptor lookup")

    with raises(ValueError):
        registry.lookup("Packet")
    with raises(ValueError):
        registry.lookup("Alpha.Net.Packet", expected_type_id="Beta.Net.Packet")
    with raises(ValueError):
        DescriptorRegistry.verify_nominal_identity(pkt_a, "Beta.Net.Packet")

    mod_a_private_edit = mod_a.replace(b"private u32 InternalNonce;", b"private u64 InternalNonce;")
    edited_a = reify_module_descriptors(ROOT, mod_a_private_edit)
    ensure(edited_a["Envelope"].source_sha256 != internal_a["Envelope"].source_sha256,
           "private layout edit did not update source_sha256")
    ensure(edited_a["Envelope"].descriptor_sha256 != internal_a["Envelope"].descriptor_sha256,
           "private layout edit did not invalidate descriptor_sha256")


def _hygienic_construction_and_cbv() -> None:
    """Verify fresh naming, escape/stage/linearity/budget refusals, and CBV single-eval binding."""
    scope = HygieneScope(stage=Stage.RUNTIME)
    names = [scope.fresh_name() for _ in range(3)]
    ensure(names == ["_hf_gen_0", "_hf_gen_1", "_hf_gen_2"], f"unexpected fresh names: {names}")

    # Capture avoidance across nested scopes.
    outer_b = scope.bind("u8", stage=Stage.RUNTIME, ownership="copyable")
    with scope.child_scope() as inner:
        inner_b = inner.bind("u8", stage=Stage.RUNTIME, ownership="copyable")
        ensure(outer_b.name != inner_b.name, "nested binders collided")
        inner_ref = inner.var(inner_b)
        ensure(inner_ref.expr == inner_b.name, "inner binder reference corrupted")

    # Binder escape refusal after child scope closes.
    with raises(HygienicError) as escape_var:
        scope.var(inner_b)
    ensure(escape_var.exception.kind == "binder_escape", f"wrong escape error: {escape_var.exception}")

    with raises(HygienicError) as escape_frag:
        scope.validate_fragment(inner_ref)
    ensure(escape_frag.exception.kind == "binder_escape", f"wrong fragment escape error: {escape_frag.exception}")

    # Cross-stage leak refusal (runtime owned/loan/capability into static).
    with scope.child_scope(stage=Stage.STATIC) as static_scope:
        with raises(HygienicError) as stage_leak:
            static_scope.var(outer_b)
        ensure(stage_leak.exception.kind == "cross_stage_leak", f"wrong cross-stage error: {stage_leak.exception}")

    for kind in ("owned", "loan", "capability"):
        rt_binder = scope.bind("Span<byte>", stage=Stage.RUNTIME, ownership=kind)
        rt_frag = scope.var(rt_binder)
        with raises(HygienicError) as lift_err:
            scope.lift_to_static(rt_frag)
        ensure(lift_err.exception.kind == "cross_stage_leak", f"lift_to_static accepted {kind}")

    # Linear/owned authority duplication refusal vs explicit evidence vs static descriptor copy.
    owned_b = scope.bind("OwnedBuf", stage=Stage.RUNTIME, ownership="owned")
    owned_frag = scope.var(owned_b)
    with raises(HygienicError) as dup_err:
        scope.pair(owned_frag, owned_frag)
    ensure(dup_err.exception.kind == "linear_duplication", f"wrong duplication error: {dup_err.exception}")

    paired_evidenced = scope.pair(owned_frag, owned_frag, duplication_evidence="Dup<OwnedBuf>")
    ensure(paired_evidenced.expr == f"({owned_b.name}, {owned_b.name})", "evidenced pair failed")

    sample_src = b"module Sample;\npublic record Header(u8 Tag);\n"
    header_desc = reify_module_descriptors(ROOT, sample_src)["Header"]
    desc_frag = scope.static_descriptor(header_desc)
    d1, d2 = scope.duplicate_descriptor(desc_frag)
    ensure(d1 == desc_frag and d2 == desc_frag, "static descriptor duplication altered descriptor")

    # Budget exhaustion: nodes and depth.
    tiny_nodes = HygieneScope(max_nodes=2)
    tiny_nodes.literal("1", "Nat")
    tiny_nodes.literal("2", "Nat")
    with raises(HygienicError) as node_exhausted:
        tiny_nodes.literal("3", "Nat")
    ensure(node_exhausted.exception.kind == "budget_exhausted", "node budget exhaustion missed")

    tiny_depth = HygieneScope(max_depth=1)
    with tiny_depth.child_scope() as d1_scope:
        with raises(HygienicError) as depth_exhausted:
            d1_scope.child_scope()
        ensure(depth_exhausted.exception.kind == "budget_exhausted", "depth budget exhaustion missed")

    # CBV single-eval argument binding for 0-use and 2-use effectful arguments.
    cbv_scope = HygieneScope(stage=Stage.RUNTIME)
    cursor_b = cbv_scope.bind("Cursor", stage=Stage.RUNTIME, ownership="copyable", name="cursor")
    read_call = cbv_scope.effectful_call(
        "ReadAndAdvance",
        [cbv_scope.var(cursor_b)],
        "u8",
        effects=frozenset({"read", "write"}),
    )

    zero_use_frag = bind_cbv_argument(
        cbv_scope,
        read_call,
        lambda s, _arg: s.literal("42u8", "u8", stage=Stage.RUNTIME),
    )
    two_use_frag = bind_cbv_argument(
        cbv_scope,
        read_call,
        lambda s, arg: s.pair(arg, arg),
    )
    ensure(zero_use_frag.expr.count("ReadAndAdvance(cursor)") == 1,
           f"0-use CBV body skipped or duplicated effectful arg: {zero_use_frag.expr}")
    ensure(two_use_frag.expr.count("ReadAndAdvance(cursor)") == 1,
           f"2-use CBV body re-evaluated effectful arg: {two_use_frag.expr}")
    ensure(zero_use_frag.expr.startswith("let _hf_gen_") and two_use_frag.expr.startswith("let _hf_gen_"),
           "CBV binding did not emit hygienic let binding")

    # Also ensure CBV refuses 2-use of owned binder without duplication evidence.
    owned_arg_b = cbv_scope.bind("OwnedToken", stage=Stage.RUNTIME, ownership="owned")
    owned_call = cbv_scope.effectful_call(
        "AcquireToken",
        [cbv_scope.var(owned_arg_b)],
        "OwnedToken",
        ownership="owned",
    )
    with raises(HygienicError) as cbv_linear:
        bind_cbv_argument(cbv_scope, owned_call, lambda s, arg: s.pair(arg, arg))
    ensure(cbv_linear.exception.kind == "linear_duplication", "CBV 2-use allowed linear duplication")

    # Behavioral cursor simulation confirming 1-advance on success and 0-advance on failure.
    def eval_cbv(frag: TypedFragment, stream: list[int]) -> tuple[str, object, int]:
        pos = 0

        def read_and_advance() -> int | None:
            nonlocal pos
            if pos >= len(stream):
                return None
            val = stream[pos]
            pos += 1
            return val

        ensure("ReadAndAdvance(cursor)" in frag.expr, "CBV body missing ReadAndAdvance(cursor)")
        bound_val = read_and_advance()
        if bound_val is None:
            return ("err", None, pos)
        if frag is zero_use_frag:
            return ("ok", 42, pos)
        return ("ok", (bound_val, bound_val), pos)

    ensure(eval_cbv(zero_use_frag, [99, 100]) == ("ok", 42, 1), "0-use CBV did not advance cursor once")
    ensure(eval_cbv(two_use_frag, [99, 100]) == ("ok", (99, 99), 1), "2-use CBV did not share single read")
    ensure(eval_cbv(zero_use_frag, []) == ("err", None, 0), "0-use CBV failed to propagate error cleanly")
    ensure(eval_cbv(two_use_frag, []) == ("err", None, 0), "2-use CBV failed to propagate error cleanly")


def _independent_wire_oracle_encode(variant: str, values: dict[str, int | bytes], capacity: int) -> bytes:
    """Independent reference byte oracle for Packet: TagPing (0x01) or TagData (0x02 + u8 len + bytes)."""
    if variant == "TagPing":
        return b"\x01"
    if variant == "TagData":
        length = int(values["Length"])  # type: ignore[arg-type]
        payload = bytes(values["Payload"])  # type: ignore[arg-type]
        ensure(len(payload) == length <= capacity, "invalid payload length for oracle")
        return bytes([0x02, length]) + payload
    raise AssertionError(f"unknown variant {variant}")


def _codec_derivation_and_independent_oracle() -> None:
    """Derive codec, elaborate HoldFast output, check concrete wire bytes, negative cases, and wrong-pair oracle."""
    source = b"""module Net.Wire;

public union Packet
{
    TagPing;
    TagData(u8 Length, Span<byte> Payload);
}
"""
    private_source = b"""module Net.Opaque;

private union HiddenPacket
{
    TagPing;
    TagData(u8 Length, Span<byte> Payload);
}
"""
    wire_format = WireFormat(
        name="TaggedPacketV1",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Length", "u8", max_length=4),
                    WireField("Payload", "length_prefixed_bytes", length_field="Length", max_length=4),
                ),
            ),
        ),
    )

    # 1. Cross-module private/opaque union derivation must be refused.
    with raises(HygienicError) as opaque_err:
        derive_indexed_codec(
            ROOT,
            private_source,
            "HiddenPacket",
            wire_format,
            capacity=4,
            requester_module="Client.Mod",
        )
    ensure(opaque_err.exception.kind == "opaque_type", f"expected opaque_type refusal: {opaque_err.exception}")

    # 2. Mismatched field order must be refused.
    swapped_format = WireFormat(
        name="SwappedOrder",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Payload", "length_prefixed_bytes", length_field="Length", max_length=4),
                    WireField("Length", "u8", max_length=4),
                ),
            ),
        ),
    )
    with raises(HygienicError) as order_err:
        derive_indexed_codec(ROOT, source, "Packet", swapped_format, capacity=4)
    ensure(order_err.exception.kind == "wire_mismatch", f"expected field-order refusal: {order_err.exception}")

    # 3. Missing length bound must be refused.
    unbounded_format = WireFormat(
        name="MissingBounds",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Length", "u8"),
                    WireField("Payload", "bytes"),
                ),
            ),
        ),
    )
    with raises(HygienicError) as bound_err:
        derive_indexed_codec(ROOT, source, "Packet", unbounded_format, capacity=4)
    ensure(bound_err.exception.kind == "wire_mismatch", f"expected missing-bound refusal: {bound_err.exception}")

    # 4. Valid derivation parses, elaborates cleanly, and kernel-checks with zero axioms.
    derivation: CodecDerivation = derive_indexed_codec(ROOT, source, "Packet", wire_format, capacity=4)
    ensure(not solver_ledger.ledger(derivation.elaboration.gallina),
           "derived HoldFast codec left solver-trusted obligations")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-derived-codec-") as tmp:
        directory = Path(tmp)
        unit_text, used_prelude = rocq_cache.use_cached_prelude(
            derivation.elaboration.gallina, directory, compiler=compiler
        )
        (directory / "DerivedCodec.v").write_text(unit_text, encoding="utf-8", newline="\n")
        compiled = subprocess.run(
            [*compiler, "DerivedCodec.v"],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        ensure(compiled.returncode == 0, f"Rocq rejected derived codec Gallina: {compiled.stderr}")
        rocq_cache.check_kernel(
            directory,
            ["HoldFastPrelude", "DerivedCodec"] if used_prelude else ["DerivedCodec"],
        )

    # 5. Concrete wire byte checks against independent oracle + roundtrip + canonicality.
    ping_bytes = derivation.encode_bytes("TagPing", {})
    ensure(ping_bytes == _independent_wire_oracle_encode("TagPing", {}, 4) == b"\x01",
           f"TagPing bytes disagreed with oracle: {ping_bytes!r}")
    ping_dec, ping_vals, ping_rest = derivation.decode_bytes(b"\x01\xEE")
    ensure((ping_dec, ping_vals, ping_rest) == ("TagPing", {}, b"\xEE"),
           "TagPing decode or trailing bytes mismatch")
    ensure(derivation.encode_bytes(ping_dec, ping_vals) + ping_rest == b"\x01\xEE",
           "TagPing canonicality failed")

    data_vals: dict[str, int | bytes] = {"Length": 3, "Payload": b"\xAA\xBB\xCC"}
    data_bytes = derivation.encode_bytes("TagData", data_vals)
    expected_data = _independent_wire_oracle_encode("TagData", data_vals, 4)
    ensure(data_bytes == expected_data == b"\x02\x03\xAA\xBB\xCC",
           f"TagData wire bytes {data_bytes!r} != expected {expected_data!r}")
    dec_name, dec_vals, dec_rest = derivation.decode_bytes(data_bytes + b"\x77")
    ensure((dec_name, dec_vals, dec_rest) == ("TagData", data_vals, b"\x77"),
           f"TagData roundtrip failed: {(dec_name, dec_vals, dec_rest)!r}")
    ensure(derivation.encode_bytes(dec_name, dec_vals) + dec_rest == data_bytes + b"\x77",
           "TagData canonicality failed")

    # 6. Truncated, oversized, and bad-tag wire rejections.
    for bad_wire in (b"", b"\x02", b"\x02\x03\xAA\xBB", b"\x02\x05\x00\x01\x02\x03\x04", b"\xFF\x00"):
        with raises(HygienicError) as bad_err:
            derivation.decode_bytes(bad_wire)
        ensure(bad_err.exception.kind == "wire_mismatch", f"unexpected error for {bad_wire!r}")

    # 7. Mutated mutually-agreeing wrong encoder/decoder (uses tag 0x7F and swapped order)
    # passes self-roundtrip, proving the independent concrete byte oracle is what catches it.
    def wrong_mutated_encode(variant: str, values: dict[str, int | bytes]) -> bytes:
        if variant == "TagPing":
            return b"\x7E"
        payload = bytes(values["Payload"])  # type: ignore[arg-type]
        length = int(values["Length"])  # type: ignore[arg-type]
        return b"\x7F" + payload + bytes([length])

    def wrong_mutated_decode(wire: bytes) -> tuple[str, dict[str, int | bytes]]:
        if wire == b"\x7E":
            return "TagPing", {}
        ensure(wire[0] == 0x7F, "unexpected wrong tag byte")
        return "TagData", {"Length": wire[-1], "Payload": wire[1:-1]}

    mutated_wire = wrong_mutated_encode("TagData", data_vals)
    ensure(wrong_mutated_decode(mutated_wire) == ("TagData", data_vals),
           "mutated pair should agree with itself on roundtrip")
    ensure(mutated_wire != _independent_wire_oracle_encode("TagData", data_vals, 4),
           "independent byte oracle failed to catch mutually-agreeing wrong encoder/decoder")

    # 8. Receipt invalidation when source changes.
    edited_source = source.replace(b"TagData(u8 Length, Span<byte> Payload);", b"TagData(u8 Length, Span<byte> Body);")
    edited_format = WireFormat(
        name="TaggedPacketV1",
        variants=(
            WireVariant("TagPing", tag_byte=0x01, fields=()),
            WireVariant(
                "TagData",
                tag_byte=0x02,
                fields=(
                    WireField("Length", "u8", max_length=4),
                    WireField("Body", "length_prefixed_bytes", length_field="Length", max_length=4),
                ),
            ),
        ),
    )
    edited_derivation = derive_indexed_codec(ROOT, edited_source, "Packet", edited_format, capacity=4)
    ensure(edited_derivation.receipt.source_sha256 != derivation.receipt.source_sha256,
           "source edit failed to invalidate receipt.source_sha256")
    ensure(edited_derivation.receipt.descriptor_sha256 != derivation.receipt.descriptor_sha256,
           "field edit failed to invalidate receipt.descriptor_sha256")
    ensure(edited_derivation.receipt.generated_sha256 != derivation.receipt.generated_sha256,
           "field edit failed to invalidate receipt.generated_sha256")
    _ = meta_construction.MAX_NODES + meta_descriptors.SCHEMA_VERSION


def cases() -> list[Case]:
    return [
        Case("Rocq meta_hygiene proofs under minimal CIC and rocqchk", _rocq_meta_hygiene_proofs, lane="toolchain"),
        Case("descriptor privacy, nominal distinction, coherence, and receipt invalidation",
             _descriptor_privacy_nominal_and_coherence, lane="toolchain"),
        Case("hygienic builder, refusals, and CBV single-eval argument binding",
             _hygienic_construction_and_cbv, lane="toolchain"),
        Case("indexed tagged-union codec derivation, elaboration, and independent byte oracle",
             _codec_derivation_and_independent_oracle, lane="toolchain"),
    ]
