# SPDX-License-Identifier: Apache-2.0
"""Join all three mappings to the copy laws and a regular package consumer."""

import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_freehold_inputs import _packet, _registers, _ring
from toolchain import assurance_presets, interface_review, packages
from toolchain.hashing import sha256_bytes

ROOT = TOOLS.parent


def _export(workspace: Path) -> Path:
    provider = workspace / "freehold" / "v1"
    provider.mkdir(parents=True)
    (provider / packages.MANIFEST).write_bytes(b"""name = "freehold"
revision = "v1"
edition = "math-2"
target = "rocq-gallina"
inputs = ["ring-reference.json", "device-registers.json", "holdfast-packet-call.json"]
modules = {}
dependencies = {}
[mappings]
"FreeHold.Ring" = { input = "ring-reference.json", decoder = "freehold-ring-v1" }
"FreeHold.Registers" = { input = "device-registers.json", decoder = "freehold-registers-v1" }
"FreeHold.Packet" = { input = "holdfast-packet-call.json", decoder = "freehold-packet-v1" }
""")
    for path, data in (("ring-reference.json", _ring()), ("device-registers.json", _registers()),
                       ("holdfast-packet-call.json", _packet())):
        (provider / path).write_bytes(json.dumps(data, indent=2).encode())
    return provider


def _origins() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        provider = _export(workspace)
        registers = provider / "device-registers.json"
        raw = registers.read_bytes().replace(b"{", '{"note":"µ \\"status\\" 🧭",'.encode(), 1)
        registers.write_bytes(raw)
        closure = packages.resolve(workspace, "freehold", "v1", {})
        interface_review._profile(closure)
        mapped = closure.mappings["FreeHold.Registers"]
        start, end = mapped.origins["StatusReadable"]
        ensure(raw[start:end] == b'"ro"' and start == raw.index(b'"ro"', raw.index(b'"status"'))
               and mapped.origins["StatusWritable"] == (start, end), "wrong UTF-8 access origin")
        registers.write_bytes(raw[:start] + b'"rw"' + raw[end:])
        with raises(ValueError) as refusal:
            packages.resolve(workspace, "freehold", "v1", {})
        ensure(f"bytes {start}..{end}" in str(refusal.exception) and "access" in str(refusal.exception),
               "malformed register lacks its original range")
        registers.write_bytes(raw)
        manifest = provider / packages.MANIFEST
        manifest.write_bytes(manifest.read_bytes().replace(b"FreeHold.Packet", b"Fake.Packet"))
        with raises(ValueError, msg="a substituted mapping passed interface review"):
            interface_review._profile(packages.resolve(workspace, "freehold", "v1", {}))


def _review() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        provider = _export(workspace)
        lock = workspace / "package.lock"
        packages.lock_package(ROOT, workspace, "freehold", "v1", lock)
        result = interface_review.check(ROOT, workspace, lock)
        ensure(result["claims"] == ["copy_bounds", "slot_modulo", "block_direction", "packet_extent"]
               and result["assumptions"] == [] and result["lock_sha256"] == sha256_bytes(lock.read_bytes()),
               "missing linked, assumption-free interface checks")
        ring = provider / "ring-reference.json"
        raw = ring.read_bytes()
        links = json.loads(json.dumps(result["utf8_byte_links"]))
        copy = (ROOT / "examples/copy_service.hf").read_bytes()
        ensure(copy[slice(*links["SlotIndex"]["copy_span"])] == b"index & 63u32"
               and raw[slice(*links["SlotIndex"]["ring_span"])] == b"64"
               and raw[slice(*links["LIMIT_READ_EXTENT"]["ring_span"])] == b"4096",
               "review lost the mask or operation's exact input origin")
        for edit, expected in ((raw.replace(b'"capacity": 64', b'"capacity": 128'), "SlotIndex(64) returns 0 instead of 64"),
                               (raw.replace(b"4096", b"4095", 1), "LimitReadExtent")):
            ring.write_bytes(edit)
            packages.lock_package(ROOT, workspace, "freehold", "v1", lock)
            with raises(ValueError, msg="an incompatible relocked profile passed interface review") as refusal:
                interface_review.check(ROOT, workspace, lock)
            ensure(expected in str(refusal.exception), f"wrong interface refusal: {refusal.exception}")


def _caller() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        _export(workspace)
        shutil.copytree(ROOT / "examples/interface-packages/review", workspace / "review")
        lock = workspace / "review.lock"
        packages.lock_package(ROOT, workspace, "review", "v1", lock)
        packages.build_package(ROOT, workspace, lock, None)
        report = assurance_presets.evaluate_package_assurance(
            ROOT, workspace, lock, assurance_presets.parse_policy({"preset": "safe"}), replay=True,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"interface caller: {report.violations}")


def cases() -> list[Case]:
    return [
        Case("origin spans and decoder profile", _origins),
        Case("exact ring, block mode and packet comparison", _review, lane="toolchain"),
        Case("linked HoldFast caller of FreeHold declarations", _caller, lane="toolchain"),
    ]
