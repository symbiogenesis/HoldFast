# SPDX-License-Identifier: Apache-2.0
"""Qualify the [Rust packet caller](../../docs/language/systems-profile.md#rust-caller-trial)."""

import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import cast

from toolchain import first_slice, parser
from toolchain.hashing import file_sha256, sha256_bytes

_HOST_TRIPLE = "aarch64-unknown-linux-gnu"
_PACKET_SOURCE_SHA256 = "60a0238a1f6cc6436d72e5533671166b317a226676751e599f554e16bd125fd3"
_PACKET_OBJECT_SHA256 = "eddb38c09d73f97a4d7814c71db2b6e7f23c178180490740d0b79ff019cd6341"
_TOOL_SHA256 = {
    "rustc": "d5ade155e9c25a24c8fc2b12fedffe47b9e391ec5a9b22282ca026fb2fdf412b",
    "cargo": "a40626a8ce32cc4caf65ce2d88840f3b6e3ee2851d9e3217cab14fc39e5c3a57",
    "cc": "5b06a5b85cab901e2af3e8f351a6d4e8e6a93af24797bd8c01e5391ac6b4e63b",
    "as": "f967655af3cf9006cb745fc40d9048157281f3bcddd8af2f2dc705dded76eaae",
    "ar": "785e66553eaf51fb43e056b5602d3a97251de1862b8dc350f33bb26f138a2131",
    "ld": "95d27d6b6dc53580345a26f2be30ec0f967633d24d9e475ab323ac81711eb4b5",
    "nm": "5ca1e86477156701d5cbf64351a6b07a82e1111d4da7a06b6944deabe333a678",
    "sha256sum": "ebaaf26ce64d3409229f771954aff321f7d5ef004da77019173132c1f1a9fd91",
    "/usr/lib/aarch64-linux-gnu/librustc_driver-db6116732bb601d9.so":
        "8e733c8841dbb19c028e312228182ce7e9eb9129148f040c4cfdb910fd1f965f",
    "/usr/lib/aarch64-linux-gnu/libLLVM-21.so": "a8d595321c634d717fe5d8a03396837c5631b389698125b93061b7638d5a6e7c",
}
_WORKSPACE_FILES = ("Cargo.toml", "Cargo.lock", "validator/Cargo.toml", "validator/build.rs", "validator/abi.c",
              "validator/src/lib.rs", "client/Cargo.toml", "client/src/main.rs")
_CASES_BY_OUTCOME = {
    "FramingShort": ("short-destination", "short-packet", "overlap-left", "overlap-right", "same-span"),
    "BadMagicOrFlags": ("magic", "flags"),
    "LengthOutOfBounds": ("excess", "truncated"),
    "ChecksumRejected": ("checksum",),
    "Ok": ("empty", "one", "two", "three", "full"),
}


def _run(directory: Path, *args: str, expected_error: str | None = None) -> str:
    env = {"PATH": "/usr/bin:/bin", "HOME": str(directory), "CARGO_HOME": str(directory / ".cargo"),
           "LC_ALL": "C", "RUSTFLAGS": f"-Dwarnings -C linker=/usr/bin/cc --remap-path-prefix={directory}=/packet"}
    result = subprocess.run(args, cwd=directory, env=env, capture_output=True, text=True, encoding="utf-8",
                            stdin=subprocess.DEVNULL, timeout=90, check=False)
    if expected_error is not None:
        if result.returncode <= 0 or expected_error not in result.stderr:
            raise ValueError(f"{args[0]} failed to refuse {expected_error}: {result.stderr[-2000:]}")
    elif result.returncode:
        raise ValueError(f"{args[0]} failed: {result.stderr[-2000:]} {result.stdout[-1000:]}")
    return result.stdout


def _verify_toolchain(directory: Path) -> dict[str, object]:
    for name, digest in _TOOL_SHA256.items():
        if file_sha256(Path("/usr/bin") / name) != digest:
            raise ValueError(f"Rust packet trial requires the selected Ubuntu AArch64 {name}")
    rust = _run(directory, "rustc", "-vV")
    cargo = _run(directory, "cargo", "-Vv")
    gcc = _run(directory, "cc", "--version")
    if (any(f"host: {_HOST_TRIPLE}" not in tool or "release: 1.93.1" not in tool for tool in (rust, cargo))
            or "15.2.0" not in gcc or _run(directory, "cc", "-dumpmachine").strip() != "aarch64-linux-gnu"):
        raise ValueError("Rust packet trial toolchain or ABI drift")
    cc1 = Path(_run(directory, "cc", "-print-prog-name=cc1").strip())
    if file_sha256(cc1) != "4b4806b78c3921f2cefece2531a68e6b0280fb2b3a135a3cff66f298c182fccf":
        raise ValueError("Rust packet trial C frontend changed")
    return {"tools_sha256": {**_TOOL_SHA256, "cc1": file_sha256(cc1)}, "gcc": gcc.splitlines()[0],
            "cargo": cargo.splitlines()[0], "rustc": rust.splitlines()[0], "host": _HOST_TRIPLE,
            "abi": "little-endian LP64, C int32, unsigned long64, Span 40, Success 48, Outcome 56",
            "build": "cargo build --release --workspace --frozen, -Dwarnings -C linker=/usr/bin/cc "
                     "--remap-path-prefix=<workspace>=/packet, baseline ISA, panic=abort, codegen-units=1",
            "c_flags": "-std=c11 -ffreestanding -O2 -Wall -Werror -Wno-unused-function"}


def _prepare_workspace(root: Path, workspace: Path, component: str) -> None:
    for name in _WORKSPACE_FILES:
        target = workspace / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / "tools/rust/packet" / name, target)
    (workspace / "validator/packet.c").write_bytes(component.encode())


def _check_abi_controls(workspace: Path, component: str) -> None:
    # Compile the real ABI assertions against three changed C declarations.
    # None of these objects reaches a linker.
    probe = workspace / "probe"
    probe.mkdir()
    shutil.copyfile(workspace / "validator/abi.c", probe / "abi.c")
    for good, bad, refusal in (
        ("unsigned long cursor;\n    unsigned long base;", "unsigned long base;\n    unsigned long cursor;", "Span.cursor"),
        ("#define VOS_ERR_FramingShort 1", "#define VOS_ERR_FramingShort 2", "error codes"),
        ("unsigned char *arena,", "void *arena,", "entry signature"),
    ):
        if component.count(good) != 1:
            raise ValueError(f"missing packet ABI control: {good}")
        (probe / "packet.c").write_bytes(component.replace(good, bad).encode())
        _run(probe, "cc", "-std=c11", "-fsyntax-only", "abi.c", expected_error=refusal)


def _build_and_check_artifacts(workspace: Path) -> dict[str, object]:
    _run(workspace, "cargo", "build", "--frozen", "--release", "--workspace")
    release = workspace / "target/release"
    packet_object, = release.glob("build/holdfast-packet-*/out/packet.o")
    if file_sha256(packet_object) != _PACKET_OBJECT_SHA256:
        raise ValueError("Rust packet trial compiled a different C object")
    archive = packet_object.with_name("libholdfast_packet.a")
    binding = release / "libholdfast_packet.rlib"
    for library in (archive, binding):
        members = _run(workspace, "ar", "t", str(library)).splitlines()
        if members.count("packet.o") != 1 or (library == archive and len(members) != 1):
            raise ValueError(f"unexpected packet archive members in {library}: {members}")
        _run(workspace, "ar", "x", str(library), "packet.o")
        if (workspace / "packet.o").read_bytes() != packet_object.read_bytes():
            raise ValueError("packet archive and ABI-checked object differ")
    client_executable = release / "packet-client"
    symbols = _run(workspace, "nm", "--defined-only", "--print-size", str(client_executable))
    entry_size_hex, = re.findall(r"^[0-9a-f]+ ([0-9a-f]+) [Tt] __holdfast_packet_raw_entry$", symbols, re.MULTILINE)
    return {"object_sha256": file_sha256(packet_object), "archive_sha256": file_sha256(archive),
            "binding_sha256": file_sha256(binding),
            "executable_sha256": file_sha256(client_executable), "executable_bytes": client_executable.stat().st_size,
            "raw_entry_symbol_bytes": int(entry_size_hex, 16)}


def _check_borrow_controls(workspace: Path) -> list[str]:
    refused = []
    for label, packet, index in (
        ("payload", "[0x56, 1, 0x5a, 1, 1]", 4),
        ("empty", "[0x56, 0, 0x5a, 1]", 4),
        ("disjoint", "[0x56, 1, 0x5a, 1, 1]", 15),
    ):
        prefix = f"""#![forbid(unsafe_code)]
fn main() {{
    let mut arena = [0; 16];
    let packet = {packet};
    arena[8..8+packet.len()].copy_from_slice(&packet);
    let view = holdfast_packet::validate(&mut arena, 0..8, 8..8+packet.len()).unwrap();
"""
        arena_write = f"    arena[{index}] = 17;\n"
        view_read = "    assert_eq!(view, &packet[4..]);\n"
        for accepted in (True, False):
            body = view_read + arena_write if accepted else arena_write + view_read
            (workspace / "borrow.rs").write_text(prefix + body + "}\n", encoding="utf-8")
            _run(workspace, "rustc", "--edition=2024", "--emit=metadata", "--extern",
                 "holdfast_packet=target/release/libholdfast_packet.rlib", "borrow.rs",
                 expected_error=None if accepted else "error[E0506]")
        refused.append(label)
    return refused


def _check_client_observations(workspace: Path) -> list[str]:
    output = _run(workspace, "target/release/packet-client").splitlines()
    expected = [f"{case} {kind} {payload_length if kind == 'Ok' else 0}" for kind, cases in _CASES_BY_OUTCOME.items()
                for payload_length, case in enumerate(cases)]
    if output != [*expected, "empty arena and eight invalid ranges passed"]:
        raise ValueError(f"incomplete Rust packet oracle: {output}")
    tests = _run(workspace, "cargo", "test", "--frozen", "-p", "holdfast-packet", "--lib")
    if "test tests::corrupt_metadata ... ok" not in tests:
        raise ValueError("missing packet metadata refusal tests")
    return output


def _verify_source_receipt(root: Path, receipt: Path | None, component_sha256: str) -> dict[str, object] | None:
    if receipt is None:
        return None
    binding = first_slice.verify_bindings(root, receipt)
    audit = cast("dict[str, object]", binding["source_proof_audit"])
    if binding.get("protected_component_sha256") != component_sha256 or audit.get("solver_trusted_count") != 0:
        raise ValueError("Rust caller needs this component's compiler-backed packet receipt with no solver trust")
    return {"receipt_sha256": binding["receipt_sha256"], "statements_sha256": audit["statements_sha256"],
            "packet_source": audit[first_slice.PACKET_SOURCE_PROOF.unit],
            "span_layout": audit[first_slice.PACKET_SPAN_PROOF.unit],
            "solver_trusted_count": 0, "proof_replayed": False}


def qualify(root: Path, receipt: Path | None) -> dict[str, object]:
    """Build the reviewed component twice, then call it from a separate safe crate."""
    source = (root / first_slice.EXAMPLE).read_bytes()
    if sha256_bytes(source) != _PACKET_SOURCE_SHA256:
        raise ValueError("Rust packet trial source changed")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    component = first_slice.lower_protected_component(source, parsed)
    component_sha256 = sha256_bytes(component.encode())
    proof = _verify_source_receipt(root, receipt, component_sha256)
    with tempfile.TemporaryDirectory(prefix="holdfast-rust-") as tmp:
        work = Path(tmp)
        tools = _verify_toolchain(work)
        primary = work / "first"
        rebuilt = work / "second"
        _prepare_workspace(root, primary, component)
        _prepare_workspace(root, rebuilt, component)
        _check_abi_controls(primary, component)
        first_build = _build_and_check_artifacts(primary)
        second_build = _build_and_check_artifacts(rebuilt)
        if second_build != first_build:
            changed = [name for name in first_build if first_build[name] != second_build[name]]
            raise ValueError(f"Rust caller rebuild changed {changed}")
        refused = _check_borrow_controls(primary)
        observations = _check_client_observations(primary)
        sources = {name: file_sha256(primary / name) for name in _WORKSPACE_FILES}
    return {"schema": 1, "scope": "holdfast-packet-rust-host", "status": "passed" if proof is not None else "unbound",
            "artifact_accepted": False, "production_admission": False, "component_sha256": component_sha256,
            "source_sha256": _PACKET_SOURCE_SHA256, "generator_sha256": file_sha256(root / "tools/toolchain/first_slice.py"),
            "contract_sha256": file_sha256(root / "docs/language/systems-profile.md"),
            "runner_sha256": file_sha256(Path(__file__)),
            "source_proof": proof, "sources_sha256": sources, "toolchain": tools, "build": first_build, "reproduced": True,
            "observations": observations, "premature_writes_refused": refused, "metadata_refusals": 20,
            "abi_refusals": ["field order", "error discriminant", "entry signature"],
            "costs": {"adapter_payload_copies": 0, "adapter_heap_allocations": 0, "descriptor_and_result_bytes": 136,
                      "empty_arena_standin_bytes": 1, "adapter_synchronizations": 0,
                      "storage_scope": "ABI objects only, excludes padding outside those objects and compiler temporaries",
                      "additional_checks": ["two checked ranges and integer conversions", "empty-arena selection",
                                            "framing including overlap and result discriminants",
                                            "invalidated descriptor on rejection", "one packet length read on success",
                                            "copied count and exact read-only extent", "safe slice bounds"],
                      "work_bytes_written_by_validator": {"InvalidRange": 0, "FramingShort": 0, "other_errors": 8,
                                                          "Ok": 8},
                      "method": "source accounting and ABI layouts, nm for linked symbol extent",
                      "unmeasured": ["machine branches", "peak stack", "cycles"]},
            "assumptions": ["selected C compiler and linker preserve the reviewed entry",
                            "C respects both extents, retains no pointers and does not unwind",
                            "the source proof does not cover the wrapper or host executable"],
            "restriction": "even disjoint arena writes wait for the last use of a returned view"}
