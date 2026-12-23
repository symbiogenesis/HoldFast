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

_HOST = "aarch64-unknown-linux-gnu"
_SOURCE = "60a0238a1f6cc6436d72e5533671166b317a226676751e599f554e16bd125fd3"
_OBJECT = "eddb38c09d73f97a4d7814c71db2b6e7f23c178180490740d0b79ff019cd6341"
_TOOLS = {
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
_WORKSPACE = ("Cargo.toml", "Cargo.lock", "validator/Cargo.toml", "validator/build.rs", "validator/abi.c",
              "validator/src/lib.rs", "client/Cargo.toml", "client/src/main.rs")
_EXPECTED = {
    "FramingShort": ("short-destination", "short-packet", "overlap-left", "overlap-right", "same-span"),
    "BadMagicOrFlags": ("magic", "flags"),
    "LengthOutOfBounds": ("excess", "truncated"),
    "ChecksumRejected": ("checksum",),
    "Ok": ("empty", "one", "two", "three", "full"),
}


def _run(directory: Path, *args: str, reject: str | None = None) -> str:
    env = {"PATH": "/usr/bin:/bin", "HOME": str(directory), "CARGO_HOME": str(directory / ".cargo"),
           "LC_ALL": "C", "RUSTFLAGS": f"-Dwarnings -C linker=/usr/bin/cc --remap-path-prefix={directory}=/packet"}
    result = subprocess.run(args, cwd=directory, env=env, capture_output=True, text=True, encoding="utf-8",
                            stdin=subprocess.DEVNULL, timeout=90, check=False)
    if reject is not None:
        if result.returncode <= 0 or reject not in result.stderr:
            raise ValueError(f"{args[0]} failed to refuse {reject}: {result.stderr[-2000:]}")
    elif result.returncode:
        raise ValueError(f"{args[0]} failed: {result.stderr[-2000:]} {result.stdout[-1000:]}")
    return result.stdout


def _toolchain(directory: Path) -> dict[str, object]:
    for name, digest in _TOOLS.items():
        if file_sha256(Path("/usr/bin") / name) != digest:
            raise ValueError(f"Rust packet trial requires the selected Ubuntu AArch64 {name}")
    rust = _run(directory, "rustc", "-vV")
    cargo = _run(directory, "cargo", "-Vv")
    gcc = _run(directory, "cc", "--version")
    if (any(f"host: {_HOST}" not in tool or "release: 1.93.1" not in tool for tool in (rust, cargo))
            or "15.2.0" not in gcc or _run(directory, "cc", "-dumpmachine").strip() != "aarch64-linux-gnu"):
        raise ValueError("Rust packet trial toolchain or ABI drift")
    cc1 = Path(_run(directory, "cc", "-print-prog-name=cc1").strip())
    if file_sha256(cc1) != "4b4806b78c3921f2cefece2531a68e6b0280fb2b3a135a3cff66f298c182fccf":
        raise ValueError("Rust packet trial C frontend changed")
    return {"tools_sha256": {**_TOOLS, "cc1": file_sha256(cc1)}, "gcc": gcc.splitlines()[0],
            "cargo": cargo.splitlines()[0], "rustc": rust.splitlines()[0], "host": _HOST,
            "abi": "little-endian LP64, C int32, unsigned long64, Span 40, Success 48, Outcome 56",
            "build": "cargo build --release --workspace --frozen, -Dwarnings -C linker=/usr/bin/cc "
                     "--remap-path-prefix=<workspace>=/packet, baseline ISA, panic=abort, codegen-units=1",
            "c_flags": "-std=c11 -ffreestanding -O2 -Wall -Werror -Wno-unused-function"}


def _workspace(root: Path, workspace: Path, component: str) -> None:
    for name in _WORKSPACE:
        target = workspace / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / "tools/rust/packet" / name, target)
    (workspace / "validator/packet.c").write_bytes(component.encode())


def _abi_controls(workspace: Path, component: str) -> None:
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
        _run(probe, "cc", "-std=c11", "-fsyntax-only", "abi.c", reject=refusal)


def _build(workspace: Path) -> dict[str, object]:
    _run(workspace, "cargo", "build", "--frozen", "--release", "--workspace")
    release = workspace / "target/release"
    obj, = release.glob("build/holdfast-packet-*/out/packet.o")
    if file_sha256(obj) != _OBJECT:
        raise ValueError("Rust packet trial compiled a different C object")
    archive = obj.with_name("libholdfast_packet.a")
    binding = release / "libholdfast_packet.rlib"
    for library in (archive, binding):
        members = _run(workspace, "ar", "t", str(library)).splitlines()
        if members.count("packet.o") != 1 or (library == archive and len(members) != 1):
            raise ValueError(f"unexpected packet archive members in {library}: {members}")
        _run(workspace, "ar", "x", str(library), "packet.o")
        if (workspace / "packet.o").read_bytes() != obj.read_bytes():
            raise ValueError("packet archive and ABI-checked object differ")
    app = release / "packet-client"
    symbols = _run(workspace, "nm", "--defined-only", "--print-size", str(app))
    entry, = re.findall(r"^[0-9a-f]+ ([0-9a-f]+) [Tt] __holdfast_packet_raw_entry$", symbols, re.MULTILINE)
    return {"object_sha256": file_sha256(obj), "archive_sha256": file_sha256(archive),
            "binding_sha256": file_sha256(binding),
            "executable_sha256": file_sha256(app), "executable_bytes": app.stat().st_size,
            "raw_entry_symbol_bytes": int(entry, 16)}


def _borrow_controls(workspace: Path) -> list[str]:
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
        write = f"    arena[{index}] = 17;\n"
        use = "    assert_eq!(view, &packet[4..]);\n"
        for accepted in (True, False):
            body = use + write if accepted else write + use
            (workspace / "borrow.rs").write_text(prefix + body + "}\n", encoding="utf-8")
            _run(workspace, "rustc", "--edition=2024", "--emit=metadata", "--extern",
                 "holdfast_packet=target/release/libholdfast_packet.rlib", "borrow.rs",
                 reject=None if accepted else "error[E0506]")
        refused.append(label)
    return refused


def _observations(workspace: Path) -> list[str]:
    output = _run(workspace, "target/release/packet-client").splitlines()
    expected = [f"{case} {kind} {i if kind == 'Ok' else 0}" for kind, cases in _EXPECTED.items()
                for i, case in enumerate(cases)]
    if output != [*expected, "empty arena and eight invalid ranges passed"]:
        raise ValueError(f"incomplete Rust packet oracle: {output}")
    tests = _run(workspace, "cargo", "test", "--frozen", "-p", "holdfast-packet", "--lib")
    if "test tests::corrupt_metadata ... ok" not in tests:
        raise ValueError("missing packet metadata refusal tests")
    return output


def _source_proof(root: Path, receipt: Path | None, digest: str) -> dict[str, object] | None:
    if receipt is None:
        return None
    binding = first_slice.verify_bindings(root, receipt)
    audit = cast("dict[str, object]", binding["source_proof_audit"])
    if binding.get("protected_component_sha256") != digest or audit.get("solver_trusted_count") != 0:
        raise ValueError("Rust caller needs this component's compiler-backed packet receipt with no solver trust")
    return {"receipt_sha256": binding["receipt_sha256"], "statements_sha256": audit["statements_sha256"],
            "packet_source": audit[first_slice.PACKET_SOURCE_PROOF.unit],
            "span_layout": audit[first_slice.PACKET_SPAN_PROOF.unit],
            "solver_trusted_count": 0, "proof_replayed": False}


def qualify(root: Path, receipt: Path | None) -> dict[str, object]:
    """Build the reviewed component twice, then call it from a separate safe crate."""
    source = (root / first_slice.EXAMPLE).read_bytes()
    if sha256_bytes(source) != _SOURCE:
        raise ValueError("Rust packet trial source changed")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    component = first_slice.lower_protected_component(source, parsed)
    digest = sha256_bytes(component.encode())
    proof = _source_proof(root, receipt, digest)
    with tempfile.TemporaryDirectory(prefix="holdfast-rust-") as tmp:
        work = Path(tmp)
        tools = _toolchain(work)
        primary = work / "first"
        rebuilt = work / "second"
        _workspace(root, primary, component)
        _workspace(root, rebuilt, component)
        _abi_controls(primary, component)
        image = _build(primary)
        other = _build(rebuilt)
        if other != image:
            changed = [name for name in image if image[name] != other[name]]
            raise ValueError(f"Rust caller rebuild changed {changed}")
        refused = _borrow_controls(primary)
        observations = _observations(primary)
        sources = {name: file_sha256(primary / name) for name in _WORKSPACE}
    return {"schema": 1, "scope": "holdfast-packet-rust-host", "status": "passed" if proof is not None else "unbound",
            "artifact_accepted": False, "production_admission": False, "component_sha256": digest,
            "source_sha256": _SOURCE, "generator_sha256": file_sha256(root / "tools/toolchain/first_slice.py"),
            "contract_sha256": file_sha256(root / "docs/language/systems-profile.md"),
            "runner_sha256": file_sha256(Path(__file__)),
            "source_proof": proof, "sources_sha256": sources, "toolchain": tools, "build": image, "reproduced": True,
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
