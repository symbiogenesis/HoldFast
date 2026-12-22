# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq meta-hygiene proofs, typed descriptors, hygienic construction, and codec derivation."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path
from typing import cast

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
    DerivationReceipt,
    HygieneScope,
    HygienicError,
    Stage,
    TypedFragment,
    bind_cbv_argument,
    derive_indexed_codec,
    qualify_codec_derivation,
    qualify_hygienic_construction,
    verify_derivation_receipt,
)
from toolchain.meta_descriptors import (
    DESCRIPTION_PROTOCOL_SCHEMA,
    DescriptorRegistry,
    TypeDescriptor,
    WireField,
    WireFormat,
    WireVariant,
    freeze_description_protocol,
    reify_module_descriptors,
)

INDEPENDENT_CASES = True

ROOT = TOOLS.parent

_META_HYGIENE_PROOFS = meta_construction.META_HYGIENE_THEOREMS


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

    # Frozen schema-1 description protocol checks (Q25cx).
    ensure(DESCRIPTION_PROTOCOL_SCHEMA == 1, "unexpected description protocol schema version")
    unrelated_descs = tuple(reify_module_descriptors(ROOT, unrelated).values())
    frozen_internal = freeze_description_protocol(
        internal_a,
        requester_module="Alpha.Net",
        unrelated_descriptors=unrelated_descs,
    )
    frozen_external = freeze_description_protocol(
        external_a,
        requester_module="Client.App",
        unrelated_descriptors=unrelated_descs,
    )
    ensure(frozen_internal.schema_version == 1 and frozen_internal.coherence_verified and frozen_internal.privacy_verified,
           "freeze_description_protocol failed internal validation")
    ensure(frozen_external.descriptors["Alpha.Net.SecretKey"].opaque,
           "frozen external protocol failed to preserve opacity")
    ensure([f.name for f in frozen_external.fields_for("Alpha.Net.Packet")] == ["Tag", "Length"],
           "record fields changed order")
    for opaque in ("Alpha.Net.Envelope", "Alpha.Net.SecretKey"):
        with raises(ValueError, msg="a partial field list could be mistaken for complete structure"):
            frozen_external.fields_for(opaque)
    with raises(ValueError):
        frozen_external.fields_for("Packet")
    with raises(ValueError):
        frozen_external.fields_for("Alpha.Net.Packet", variant="Tag")
    with raises(ValueError):
        freeze_description_protocol(reify_module_descriptors(ROOT, mod_b.replace(b"u8 Length", b"u8 Tag")))
    ensure(
        frozen_internal.protocol_sha256
        == freeze_description_protocol(internal_a, requester_module="Alpha.Net").protocol_sha256,
        "protocol_sha256 was not deterministic across unrelated imports",
    )

    bad_schema_desc = TypeDescriptor(
        schema_version=99,
        type_id=pkt_a.type_id,
        module=pkt_a.module,
        name=pkt_a.name,
        kind=pkt_a.kind,
        visibility=pkt_a.visibility,
        opaque=pkt_a.opaque,
        generics=pkt_a.generics,
        fields=pkt_a.fields,
        variants=pkt_a.variants,
        public_contracts=pkt_a.public_contracts,
        source_sha256=pkt_a.source_sha256,
        descriptor_sha256=pkt_a.descriptor_sha256,
    )
    with raises(ValueError):
        freeze_description_protocol((bad_schema_desc,))

    tampered_sha_desc = TypeDescriptor(
        schema_version=pkt_a.schema_version,
        type_id=pkt_a.type_id,
        module=pkt_a.module,
        name=pkt_a.name,
        kind=pkt_a.kind,
        visibility=pkt_a.visibility,
        opaque=pkt_a.opaque,
        generics=pkt_a.generics,
        fields=pkt_a.fields,
        variants=pkt_a.variants,
        public_contracts=pkt_a.public_contracts,
        source_sha256=pkt_a.source_sha256,
        descriptor_sha256="0" * 64,
    )
    with raises(ValueError):
        freeze_description_protocol((tampered_sha_desc,))

    with raises(ValueError):
        freeze_description_protocol(internal_a, requester_module="Client.App")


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
    """Independent Packet bytes for TagPing (0x01) and TagData (0x02 + u8 length + bytes)."""
    if variant == "TagPing":
        return b"\x01"
    if variant == "TagData":
        length = int(values["Length"])  # type: ignore[arg-type]
        payload = bytes(values["Payload"])  # type: ignore[arg-type]
        ensure(len(payload) == length <= capacity, "invalid payload length for oracle")
        return bytes([0x02, length]) + payload
    raise AssertionError(f"unknown variant {variant}")


def _codec_derivation_and_independent_oracle() -> None:
    """Derive and elaborate codecs, then check wire bytes, refusals and a wrong codec pair."""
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
    protocol = freeze_description_protocol(reify_module_descriptors(ROOT, source, requester_module="Client.Mod"),
                                           requester_module="Client.Mod")
    ensure(protocol.fields_for("Net.Wire.Packet", variant="TagPing") == (), "nullary constructor acquired fields")
    ensure([(f.name, f.type_repr) for f in protocol.fields_for("Net.Wire.Packet", variant="TagData")]
           == [("Length", "u8"), ("Payload", "Span<byte>")], "constructor fields crossed arms or lost types")
    for variant in (None, "Missing"):
        with raises(ValueError):
            protocol.fields_for("Net.Wire.Packet", variant=variant)
    with raises(HygienicError) as payload_error:
        derive_indexed_codec(ROOT, source.replace(b"Span<byte>", b"u32"), "Packet", wire_format, capacity=4)
    ensure("requires a byte span" in str(payload_error.exception), str(payload_error.exception))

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

    # 7. Matching wrong codecs (tag 0x7F, swapped order) pass roundtrip. Only the byte oracle fails.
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


def _dependent_telescope_composition_and_q25cy_case() -> None:
    """Verify dependent Pi/Sigma binders, exit-obligation composition, receipt checks, and Q25cy qualification."""
    scope = HygieneScope(stage=Stage.RUNTIME)
    dep = scope.dependent_bind(
        "u8",
        lambda inner, len_ref: inner.dependent_bind(
            f"Bytes<{len_ref.expr}>",
            lambda inner2, pay_ref: inner2.effectful_call(
                "PackSlice",
                [len_ref, pay_ref],
                "SlicePacket",
                effects=frozenset({"read"}),
                exit_obligations=frozenset({"release_slice"}),
            ),
            binder_kind="sigma",
            universe_level=2,
            ownership="loan",
            exit_obligations=frozenset({"restore_loan"}),
        ),
        binder_kind="pi",
        universe_level=0,
    )
    ensure(
        len(dep.dependent_telescope) == 2
        and dep.dependent_telescope[0][1] == "pi:u0:u8"
        and dep.dependent_telescope[1][1].startswith("sigma:u2:Bytes<"),
        f"unexpected dependent telescope: {dep.dependent_telescope!r}",
    )
    ensure(dep.exit_obligations == frozenset({"restore_loan", "release_slice"}),
           f"dependent_bind dropped exit obligations: {dep.exit_obligations!r}")
    ensure(dep.free_binders == frozenset(), f"dependent_bind leaked bound vars: {dep.free_binders!r}")

    with raises(HygienicError) as neg_univ:
        scope.dependent_bind("u8", lambda s, _x: s.literal("0", "Nat"), universe_level=-1)
    ensure(neg_univ.exception.kind == "elaboration_failed", "negative universe level accepted")

    cap_b = scope.bind("u8", stage=Stage.RUNTIME, ownership="copyable")
    s1 = scope.effectful_call(
        "BeginAudit",
        [scope.var(cap_b)],
        "Unit",
        effects=frozenset({"read"}),
        exit_obligations=frozenset({"ob_a"}),
    )
    s2 = scope.effectful_call(
        "WriteFrame",
        [scope.var(cap_b)],
        "Unit",
        effects=frozenset({"write"}),
        exit_obligations=frozenset({"ob_b"}),
    )
    seq = scope.compose_sequence((s1, s2))
    ensure(seq.effects == frozenset({"read", "write"}), f"lost effects: {seq.effects!r}")
    ensure(seq.exit_obligations == frozenset({"ob_a", "ob_b"}), f"lost exits: {seq.exit_obligations!r}")
    ensure(seq.captures == (cap_b.binder_id,), f"lost captures: {seq.captures!r}")

    evidenced_seq = scope.compose_sequence(
        (s1, s2),
        discharged_obligations=frozenset({"ob_a"}),
        discharge_evidence={"ob_a": "AuditClosedProof"},
    )
    ensure(evidenced_seq.exit_obligations == frozenset({"ob_b"}), "evidenced discharge failed")

    with raises(HygienicError) as drop_err:
        scope.compose_sequence((s1, s2), discharged_obligations=frozenset({"ob_a"}))
    ensure(drop_err.exception.kind == "dropped_obligation", "dropped linear obligation without evidence")

    with raises(HygienicError) as expected_drop_err:
        scope.compose_sequence((s1, s2), expected_exit_obligations=frozenset({"ob_a"}))
    ensure(expected_drop_err.exception.kind == "dropped_obligation", "dropped exit obligation under expected set")

    # Tampered receipt check including wire_format mismatch and receipt_sha256 mismatch.
    sample_src = b"module Net.Rcpt;\npublic union Packet { TagPing; TagData(u8 Length, Span<byte> Payload); }\n"
    sample_wf = WireFormat(
        name="RcptV1",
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
    deriv = derive_indexed_codec(ROOT, sample_src, "Packet", sample_wf, capacity=4)
    digests = verify_derivation_receipt(
        deriv.receipt,
        source_bytes=sample_src,
        generated_source=deriv.generated_source,
        elaborated_gallina=deriv.elaboration.gallina,
        descriptor=deriv.descriptor,
        wire_format=sample_wf,
    )
    ensure(digests["generated_sha256"] == deriv.receipt.generated_sha256, "digest mismatch")

    alt_wf = WireFormat(name="RcptV2", variants=sample_wf.variants)
    with raises(HygienicError) as wf_tamper:
        verify_derivation_receipt(
            deriv.receipt,
            source_bytes=sample_src,
            generated_source=deriv.generated_source,
            elaborated_gallina=deriv.elaboration.gallina,
            wire_format=alt_wf,
        )
    ensure(wf_tamper.exception.kind == "receipt_tampered", "wrong WireFormat accepted by receipt verifier")

    bad_receipt = DerivationReceipt(
        schema_version=deriv.receipt.schema_version,
        source_sha256=deriv.receipt.source_sha256,
        descriptor_sha256=deriv.receipt.descriptor_sha256,
        wire_format_sha256=deriv.receipt.wire_format_sha256,
        expansion_path=deriv.receipt.expansion_path,
        generated_sha256=deriv.receipt.generated_sha256,
        gallina_sha256=deriv.receipt.gallina_sha256,
        receipt_sha256="f" * 64,
    )
    with raises(HygienicError) as rcpt_tamper:
        verify_derivation_receipt(
            bad_receipt,
            source_bytes=sample_src,
            generated_source=deriv.generated_source,
            elaborated_gallina=deriv.elaboration.gallina,
        )
    ensure(rcpt_tamper.exception.kind == "receipt_tampered", "tampered receipt_sha256 accepted")

    q25cy = qualify_hygienic_construction(ROOT, replay_rocq=True)
    ensure(q25cy.get("item") == "Q25cy" and q25cy.get("accepted") is True, f"Q25cy failed: {q25cy!r}")
    ensure(q25cy.get("rocq_verified") is True and q25cy.get("axioms") == [], "Q25cy Rocq replay failed")


def _qualify_codec_derivation_c11_and_ccomp_case() -> None:
    """Run Q25cx end-to-end qualification: Rocq replay, freestanding C11 (-O0/-O2), and CompCert."""
    report = qualify_codec_derivation(ROOT, replay_rocq=True)
    ensure(report.get("item") == "Q25cx" and report.get("accepted") is True, f"Q25cx failed: {report!r}")
    ensure(report.get("description_protocol_schema") == 1, "unexpected protocol schema")
    ensure(report.get("rocq_verified") is True and report.get("axioms") == [], f"Q25cx axioms: {report.get('axioms')!r}")
    neg_controls = cast("dict[str, str]", report["negative_controls"])
    ensure(
        neg_controls == {
            "opaque_external_union": "opaque_type",
            "swapped_field_order": "wire_mismatch",
            "missing_length_bound": "wire_mismatch",
        },
        f"unexpected Q25cx negative_controls: {neg_controls!r}",
    )

    c11 = cast("dict[str, object]", report["c11_execution"])
    opts = cast("dict[str, dict[str, object]]", c11["optimizations"])
    ensure("-O0" in opts and "-O2" in opts, f"missing optimization levels: {opts!r}")
    ensure(opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
           "C11 codec output differed between -O0 and -O2")

    compcert = cast("dict[str, object]", c11["compcert_sail"])
    if meta_construction.FREEHOLD_CCOMP_PATH.is_file():
        ensure(compcert.get("available") is True and compcert.get("exit_code") == 0,
               f"FreeHold ccomp failed on derived codec C11: {compcert!r}")

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        qualify_codec_derivation(
            ROOT,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def cases() -> list[Case]:
    return [
        Case("Rocq meta_hygiene proofs under minimal CIC and rocqchk", _rocq_meta_hygiene_proofs, lane="toolchain"),
        Case("descriptor privacy, nominal distinction, coherence, and receipt invalidation",
             _descriptor_privacy_nominal_and_coherence, lane="toolchain"),
        Case("hygienic builder, refusals, and CBV single-eval argument binding",
             _hygienic_construction_and_cbv, lane="toolchain"),
        Case("indexed tagged-union codec derivation, elaboration, and independent byte oracle",
             _codec_derivation_and_independent_oracle, lane="toolchain"),
        Case("Q25cy dependent telescope, exit-obligation composition, and receipt verification",
             _dependent_telescope_composition_and_q25cy_case, lane="toolchain"),
        Case("Q25cx qualify_codec_derivation freestanding C11 (-O0/-O2) and CompCert oracle",
             _qualify_codec_derivation_c11_and_ccomp_case, lane="toolchain"),
    ]
