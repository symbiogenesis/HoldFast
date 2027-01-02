# SPDX-License-Identifier: Apache-2.0
"""Replay the encoding client and its locked core modules."""

import re
import shutil

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.test_holdfast_packages import _write
from toolchain import (
    assurance_presets,
    packages,
    parser,
    rocq_cache,
    runtime_primitives,
    sync_lowering,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration

ROOT = TOOLS.parent


def _locked() -> None:
    with temporary_directory() as directory:
        lock = directory / "encoding.lock"
        packages.lock_package(ROOT, ROOT, "encoding", "v1", lock)
        _, closure, modules = packages.checked_modules(ROOT, ROOT, lock, build_findings={})
        _native(closure, modules)
        source = modules["Client.Encoding"].gallina
        module, = re.findall(r"^Module (HoldFastPackage_\w+)\.$", source, re.MULTILINE)
        transcode, = re.findall(r"^Definition (\w+_Transcode) :", source, re.MULTILINE)
        audit = f"""
Import {module}.
Definition size (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Definition octet (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Definition observed (src dst : nat) := {transcode} (size src) (size dst).
Example exact : observed 2 2 = (true, (octet 18, (octet 52, octet 9))).
Proof. vm_compute. reflexivity. Qed.
Example short_read : observed 1 2 = (false, (octet 7, (octet 8, octet 9))).
Proof. vm_compute. reflexivity. Qed.
Example short_write : observed 2 1 = (false, (octet 7, (octet 8, octet 9))).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions exact.
Print Assumptions short_read.
Print Assumptions short_write.
"""
        rocq_cache.replay_gallina("Encoding", source, audit, expected_reports=3, audit_module=module)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"invalid assurance: {report.violations}")
        proved = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        required = {"ConversionCases", "CapacityCases", "TextCases", "MapOptionNone", "MapResultErr",
                    "BindOptionNone", "BindOptionSome", "BindResultOk", "BindResultErr", "FieldCases", "PacketLengthCases",
                    "OptionOrSome", "OptionOrNone", "ResultOrOk", "ResultOrErr",
                    "TransposeNone", "TransposeSomeOk", "TransposeSomeErr", "LookupCases",
                    "MapErrorOk", "MapErrorErr", "FrameCases", "CheckFrameSize",
                    "TryByte", "AddBytes", "WriteBigEndian16", "WriteLittleEndian16", "Transcode16Into", "SwapEndian16", "AppendDecimalField"}
        ensure(required <= proved, f"missing kernel proofs: {sorted(required - proved)}")


def _native(closure: packages.Closure, modules: dict[str, CheckedElaboration]) -> None:
    ensure(sorted(modules["Client.Frames"].runtime.error_maps.values()) == [
        ("FrameError", "FrameTooLarge"), ("FrameError", "InvalidLength"),
    ], "both checked error conversions must reach the executable client")
    expected = {
        "TryByte": ("u8.TryFrom(u16)",),
        "AddBytes": ("u8.CheckedAdd",),
        "CheckFrameSize": ("u8.TryFrom(u16)", "u8.CheckedAdd"),
        "AppendDecimalField": ("TextBuilder.Write", "IFormat<u8>"),
        "ByteOrZero16": ("u8.TryFrom(u16)",),
        "ReadLittleEndian16": ("u16.WrappingShiftLeft",),
        "ReadBigEndian16": ("u16.WrappingShiftLeft",),
        "WriteLittleEndian16": ("u16.CheckedShiftRight",),
        "WriteBigEndian16": ("u16.CheckedShiftRight",),
    }
    units = []
    with parser.cached_build(ROOT) as compiled:
        for name in ("Core.Values", "Core.Text", "Core.UInt16Codec", "Client.Frames"):
            source = closure.sources[name]
            parsed = parser.parse_source(compiled, source, surface=True)
            units.append(sync_lowering.lower_module(source, parsed, checked=modules[name]))

    operations: list[dict[str, object]] = []
    for unit in units:
        rows = unit.receipt["operation_receipts"]
        if not isinstance(rows, list):
            raise TypeError(f"expected a list of operation receipts for {unit.module_name}")
        operations.extend(rows)
    for declaration, keys in expected.items():
        related = [row for row in operations if row["declaration"] == declaration]
        for key in keys:
            law = runtime_primitives.PRIMITIVE_REPRESENTATIONS[key]
            ensure(any(row["holdfast_op"] == law.holdfast_op and row["rocq_theorem"] == law.rocq_theorem
                       for row in related), f"missing {declaration} receipt for {key}")
    for prefix, op in (("Read", "holdfast_span_read"), ("Write", "holdfast_span_write")):
        for declaration in [name for name in expected if name.startswith(prefix)] + ["Transcode16Into", "SwapEndian16"]:
            ensure(sum(row["declaration"] == declaration and row["c_symbol"] == op
                       and row["rocq_theorem"] == "PacketSpanLayout.represented_backing_byte"
                       for row in operations) == 2, f"missing {op} sites in {declaration}")

    driver = (TOOLS / "tests/fixtures/encoding.c").read_text(encoding="utf-8")
    remaining = "\n".join(unit.c_source for unit in units[1:])
    result = sync_lowering.verify_lowered_c(units[0], remaining + "\n" + driver, ccomp_driver_c=remaining)
    ensure(result["stdout"] == "encoding checks passed\n", str(result["stdout"]))


def _refusals() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        for package in ("values", "text", "uint16-codec"):
            shutil.copytree(ROOT / "stdlib/core" / package, workspace / package)
        shutil.copytree(ROOT / "examples/library-clients/encoding", workspace / "encoding")
        lock = directory / "encoding.lock"
        packages.lock_package(ROOT, workspace, "encoding", "v1", lock)
        text = workspace / "text/Text.hf"
        provider = text.read_bytes()
        text.write_bytes(provider.replace(b"else if (!ValidUtf8(bytes.Take(start))) Err(SplitScalar)", b""))
        with raises(ValueError) as stale:
            packages.checked_modules(ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))

        def refuse(module: str) -> None:
            packages.lock_package(ROOT, workspace, "encoding", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            error = failure.exception
            ensure(error.kind == "type" and module in error.message, f"wrong refusal for {module}: {error}")

        refuse("Client.Encoding")
        text.write_bytes(provider)
        values = workspace / "values/Values.hf"
        original = values.read_bytes()
        for old, new in (
            (b"MapResult(entry, value => Some(value))",
             b"Ok<Option<T>, E>(ResultOr(MapResult(entry, value => Some(value)), None<T>))"),
            (b"Some(value) => next(value)", b"Some(value) => None<U>"),
            (b"Some(value) => value,", b"Some(value) => fallback,"),
            (b"Ok(value) => value,", b"Ok(value) => fallback,"),
        ):
            ensure(old in original, f"missing values mutation: {old!r}")
            values.write_bytes(original.replace(old, new))
            refuse("Core.Values")
        values.write_bytes(original)
        lookup = workspace / "encoding/Encoding.hf"
        client = lookup.read_bytes()
        wrong = client.replace(b"Transpose(LookupByte(values, index))", b"Transpose(LookupByte(values, 0))")
        ensure(client != wrong, "missing transposed lookup")
        lookup.write_bytes(wrong)
        refuse("Client.Encoding")
        lookup.write_bytes(client)
        wire = workspace / "uint16-codec/UInt16Codec.hf"
        source = wire.read_bytes()
        wire.write_bytes(source.replace(b"    return false;", b"    return true;", 1))
        refuse("Core.UInt16Codec")
        wire.write_bytes(source.replace(b"dst[0usize] = src[1usize];", b"dst[0usize] = src[0usize];"))
        refuse("Core.UInt16Codec")
        wire.write_bytes(source.replace(b"buffer[1usize] = first;", b"buffer[1usize] = second;"))
        refuse("Core.UInt16Codec")
        wire.write_bytes(source)
        frames = workspace / "encoding/Frames.hf"
        checked = frames.read_bytes()
        for old, new in (
            (b"FrameSize(254u16, 1u8)", b"FrameSize(253u16, 1u8)"),
            (b"FrameTooLarge(Overflow)", b"InvalidLength(OutOfRange)"),
            (b"MapError(u8.TryFrom(raw), reason => InvalidLength(reason))?", b"u8.TryFrom(raw)?"),
            (b"reason => InvalidLength(reason)", b"reason => InvalidLength(OutOfRange)"),
            (b"reason => FrameTooLarge(reason)", b"reason => FrameTooLarge(Overflow)"),
        ):
            ensure(old in checked, f"missing frame mutation: {old!r}")
            frames.write_bytes(checked.replace(old, new))
            refuse("Client.Frames")
        spec, executable = checked.split(b"public Result<u8, FrameError> CheckFrameSize")
        frames.write_bytes(spec + b"public Result<u8, FrameError> CheckFrameSize" +
                           executable.replace(b"length, header", b"length, 1u8"))
        refuse("Client.Frames")
        frames.write_bytes(checked)
        client = workspace / "encoding/Encoding.hf"
        caller = client.read_bytes()
        for old, new in (
            (b"buffer.Slice(3usize, available)", b"buffer.Slice(1usize, available)"),
            (b"LookupU16(words, i)", b"LookupU16(words, 0)"),
            (b"u8.CheckedAdd(size, trailer)", b"u8.CheckedAdd(size, 0u8)"),
            (b"256u16", b"255u16"),
            (b"TextBuilder<5>", b"TextBuilder<6>"),
            (b"255u8, 1u8", b"254u8, 1u8"),
        ):
            ensure(old in caller, f"missing encoding mutation: {old!r}")
            client.write_bytes(caller.replace(old, new))
            refuse("Client.Encoding")


def _transfers() -> None:
    with temporary_directory() as workspace:
        provider = _write(workspace, "provider", "v1", {}, "Provider") / "module.hf"
        client = _write(workspace, "client", "v1", {"provider": "v1"}, "Client") / "module.hf"
        lock = workspace / "client.lock"
        library = """module Provider;
public T Forward<T>(owned T item) => move item;
public definition Result<T, F> Convert<T, E, F>(Result<T, E> item, Fn(E) -> F convert) => match (item)
{
    Err(e) => Err<T, F>(convert(e)), Ok(x) => Ok<T, F>(x),
};
"""
        caller = """module Client;
import Provider;
public union Failure { TooBig(ConversionError reason); }
public record Box<T>(T Pending);
public Result<u8, Failure> Narrow(owned Box<Result<u8, ConversionError>> item)
{
    let box = Provider.Forward(move item);
    return Provider.Convert(box.Pending, e => TooBig(e));
}
"""

        def build(source: str, use: str) -> CheckedElaboration:
            provider.write_text(source, encoding="utf-8")
            client.write_text(use, encoding="utf-8")
            packages.lock_package(ROOT, workspace, "client", "v1", lock)
            _, _, modules = packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            return modules["Client"]

        ensure(list(build(library, caller).runtime.error_maps.values()) == [("Failure", "TooBig")],
               "a renamed mapping or opaque transfer lost the checked signature")
        failure_case = "public union Failure { TooBig(ConversionError reason); }"
        foreign = caller.replace(failure_case, "").replace("import Provider;", "import Provider { Failure, TooBig, Forward, Convert };")
        for source, use, reason in (
            (library + failure_case, foreign.replace("Provider.", ""), "without a checked verdict parameter"),
            (library, caller.replace("TooBig(e)", "TooBig(OutOfRange)"), "without a checked verdict parameter"),
            (library.replace("convert(e)", "if (true) convert(e) else convert(e)"), caller,
             "without a checked verdict parameter"),
            (library, caller.replace("return Provider.Convert", "let ignored = Provider.Convert")
             .replace("TooBig(e));", "TooBig(e)); return Ok<u8, Failure>(0u8);"), "unexamined Result 'ignored'"),
        ):
            with raises(HoldFastError) as failure:
                build(source, use)
            ensure(reason in failure.exception.message, str(failure.exception))


def cases() -> list[Case]:
    return [
        Case("locked encoding laws and represented byte operations", _locked, lane="toolchain"),
        Case("stale helper lock and corrupted encoding cases", _refusals, lane="toolchain"),
        Case("locked generic transfers retain pending verdicts", _transfers, lane="toolchain"),
    ]
