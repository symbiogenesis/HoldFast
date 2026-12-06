# SPDX-License-Identifier: Apache-2.0
"""A proof consumer of the packet validator's public outcome contract."""

import re
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, first_slice, parser, proofenv, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True

CLIENT = b"""module Protocol.Consumer;
import HoldFast.FirstSlice;
public definition Span<byte> Destination() => Span.AllocZeroed(64usize, 8usize);
public definition Span<byte> ConflictingHeader() => FirstSlice.MakePacket8(128usize, 0x56u8, 0x05u8, 0x00u8, 0x00u8,
    0x11u8, 0x22u8, 0x33u8, 0x44u8);
public theorem ObserveHeader(ref Span<byte> dst, in Span<byte> pkt)
    requires dst.CanRead
    requires dst.CanWrite
    requires pkt.CanRead
    ensures FirstSlice.PacketOutcome(FirstSlice.PrepareAndValidatePacket(ref dst, in pkt)) == FirstSlice.SpecPacketOutcome(in dst, in pkt)
    proof
    {
        assert FirstSlice.PacketOutcome(FirstSlice.PrepareAndValidatePacket(ref dst, in pkt)) == FirstSlice.SpecPacketOutcome(in dst, in pkt);
    }
"""


def _opaque_error_precedence() -> None:
    root = TOOLS.parent
    source = (root / first_slice.EXAMPLE).read_bytes()
    contract = b"ensures PacketOutcome(result) == SpecPacketOutcome(in old(dst), in pkt)"
    ensure(source.count(contract) == 1, "exact outcome contract moved")
    with parser.cached_build(root) as compiled:
        client = (CLIENT, parser.parse_source(compiled, CLIENT, surface=True))

        def build(provider: bytes) -> str:
            parsed = parser.parse_source(compiled, provider, surface=True)
            package = elaborate.elaborate_package([(provider, parsed), client])
            return package["Protocol.Consumer"].gallina

        gallina = build(source)
        ensure(not solver_ledger.ledger(gallina), "the packet client or its provider needed a solver assumption")
        weak = source.replace(contract, b"")
        with raises(HoldFastError, msg="an opaque caller recovered the unpublished error law") as refusal:
            build(weak)
        error = refusal.exception
        ensure(error.kind == "type" and "module 'Protocol.Consumer': assertion could not be established" in error.message
               and error.line == CLIENT[:CLIENT.index(b"        assert ")].count(b"\n") + 1,
               f"weak contract missed the caller's assertion: {error}")

        # Check the provider law before its scenario theorems enter scope.
        provider = source.split(b"public theorem ValidateEmptyPacketOk(", 1)[0]
        branch = b"return Err(BadMagicOrFlags);"
        ensure(provider.count(branch) == 1, "bad-header exit moved")
        wrong = provider.replace(branch, b"return Err(if (payloadLen > 4) LengthOutOfBounds else BadMagicOrFlags);")
        parsed = parser.parse_source(compiled, wrong, surface=True)
        with raises(HoldFastError, msg="provider law accepted wrong error precedence with identical writes") as refusal:
            elaborate.elaborate(wrong, parsed)
        error = refusal.exception
        ensure(error.kind == "type" and error.line == wrong[:wrong.index(contract)].count(b"\n") + 1,
               f"wrong error missed the provider's public law: {error}")

    def symbol(suffix: str) -> str:
        [match] = re.finditer(rf"^Definition (\w+_{suffix}) :", gallina, re.MULTILINE)
        return str(match[1])

    [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    validate = symbol("PrepareAndValidatePacket")
    ensure(f"Opaque {validate}." in gallina, "client was allowed to unfold the validator")
    fixture = f"""
Import {module}.
Definition dst := {symbol("Destination")} tt.
Definition pkt := {symbol("ConflictingHeader")} tt.
Example bad_flags_before_length :
  {symbol("PacketOutcome")} ({validate} dst pkt) = holdfast_Result_Err _ _ ({symbol("ValidationError_BadMagicOrFlags")} tt)
  := {symbol("ObserveHeader")} dst pkt eq_refl eq_refl eq_refl.
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        unit_text, used_prelude = rocq_cache.use_cached_prelude(gallina + fixture, directory, compiler=compiler)
        (directory / "Consumer.v").write_text(unit_text, encoding="utf-8")
        output = subprocess.run([*compiler, "Consumer.v"], cwd=directory, capture_output=True, timeout=180, check=False)
        ensure(output.returncode == 0, f"rocq c refused the opaque caller: {output.stderr[-1800:]!r}")
        rocq_cache.check_kernel(directory, ["HoldFastPrelude", "Consumer"] if used_prelude else ["Consumer"])


def _framing_backing_layout() -> None:
    unit = "packet_span_layout.v"
    source = (TOOLS / "rocq" / unit).read_bytes()
    solver_ledger.check_kernel_profile(source.decode("utf-8"))
    assumptions, _, _ = rocq_cache.verify_gallina_units(
        [(unit, source)], audit_imports=("packet_span_layout",),
        theorem_refs=[f"PacketSpanLayout.{name}" for name in first_slice.PACKET_LAYOUT_THEOREMS],
        module_name="PacketSpanLayout",
    )
    ensure(not assumptions, f"packet span layout has unexpected kernel assumptions: {assumptions}")


def _classifier_correspondence() -> None:
    root = TOOLS.parent
    gallina = first_slice.packet_gallina(root)
    unit = "packet_source_correspondence.v"
    consumer = (TOOLS / "rocq" / unit).read_text(encoding="utf-8")
    header = "if bad_header pkt then BadMagicOrFlags else"
    length = "if bad_length dst pkt then LengthOutOfBounds else"
    order = f"{header}\n  {length}"
    ensure(consumer.count(order) == 1, "independent classifier error priorities moved")
    swapped = consumer.replace(order, f"{length}\n  {header}")
    theorem = swapped.index("Theorem validator_exit_matches_classifier")
    start = swapped.count("\n", 0, theorem) + 1
    end = swapped.count("\n", 0, swapped.index("Qed.", theorem)) + 1
    payload_read = "read_byte pkt (4 + i)"
    ensure(consumer.count(payload_read) == 1, "independent classifier checksum read moved")
    shifted = consumer.replace(payload_read, "read_byte pkt (5 + i)")
    checksum_proof = shifted.index("Proof. reflexivity. Qed.", shifted.index("Lemma checksum_helper_matches_prefix"))
    checksum_line = shifted.count("\n", 0, checksum_proof) + 1
    compiler = [*proofenv.rocq_command(), "-q", "-R", ".", "HoldFastFirstSlice"]
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        for name, body in (("FirstSlice.v", gallina), (unit, consumer.encode("utf-8"))):
            result = rocq_cache.compile_cached_unit(directory, name, body, compiler=compiler)
            ensure(result.returncode == 0, f"Rocq refused {name}: {result.stderr[-1800:]}")
        result = rocq_cache.compile_cached_unit(directory, "Swapped.v", swapped.encode("utf-8"), compiler=compiler)
        location = re.search(r'File "(?:\./)?Swapped\.v", line (\d+)', result.stderr)
        ensure(result.returncode > 0 and location is not None and start <= int(location[1]) <= end
               and "Unable to unify" in result.stderr and "LengthOutOfBounds" in result.stderr
               and "BadMagicOrFlags" in result.stderr,
               f"swapped error precedence missed the classifier correspondence theorem: {result.stderr[-1800:]}")
        result = rocq_cache.compile_cached_unit(directory, "Shifted.v", shifted.encode("utf-8"), compiler=compiler)
        location = re.search(r'File "(?:\./)?Shifted\.v", line (\d+)', result.stderr)
        ensure(result.returncode > 0 and location is not None and int(location[1]) == checksum_line
               and "Unable to unify" in result.stderr and "ComputePacketChecksum" in result.stderr,
               f"shifted payload read missed the checksum correspondence lemma: {result.stderr[-1800:]}")
        preserved = "descriptor_metadata (destination_after dst pkt) = descriptor_metadata dst."
        ensure(consumer.count(preserved) == 1, "destination metadata statement moved")
        shortened = consumer.replace(preserved, """let s := destination_after dst pkt in
  let truncated := holdfast_mk_span byte (holdfast_Span_Base byte s) (size 8)
    (holdfast_Span_Tag byte s) (holdfast_Span_PermRead byte s)
    (holdfast_Span_PermWrite byte s) (holdfast_Span_Store byte s) in
  descriptor_metadata truncated = descriptor_metadata dst.""")
        # The neighbor retains the complete store but drops the caller's original suffix extent.
        proof_start = shortened.index("Proof.", shortened.index("Theorem destination_metadata_preserved"))
        proof_end = shortened.index("Qed.", proof_start)
        result = rocq_cache.compile_cached_unit(directory, "Shortened.v", shortened.encode(), compiler=compiler)
        location = re.search(r'File "(?:\./)?Shortened\.v", line (\d+)', result.stderr)
        ensure(result.returncode > 0 and location is not None and "Unable to unify" in result.stderr
               and shortened.count("\n", 0, proof_start) + 1 <= int(location[1]) <= shortened.count("\n", 0, proof_end) + 1,
               f"truncated destination missed the metadata theorem: {result.stderr[-1800:]}")


def cases() -> list[Case]:
    return [Case("packet caller derives exact competing error from opaque validator",
                 _opaque_error_precedence, lane="toolchain"),
            Case("packet descriptor field safety and framing agree with the foreign entry layout",
                 _framing_backing_layout, lane="toolchain"),
            Case("packet correspondence refuses swapped errors, shifted checksum reads and a truncated destination",
                 _classifier_correspondence, lane="toolchain")]
