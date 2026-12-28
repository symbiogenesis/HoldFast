# SPDX-License-Identifier: Apache-2.0
"""Check the caller's effects independently of the memory-free guard."""

import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packet_flow import _images, _mutate
from tests.test_holdfast_packet_history import _traces
from tests.test_holdfast_packet_protected import FRAME
from toolchain import asm, dialect, packet_caller_words, packet_flow, packet_history, rocq_cache


def _linked_traces() -> dict[str, packet_history.Trace]:
    # The independent histories use synthetic addresses. Move them as a unit
    # to the stack constructed from the linked harness instructions.
    difference = 0x8000_C100 - 320 - FRAME
    traces = _traces()
    for trace in traces.values():
        trace.arguments = [x + difference if i % 6 in (2, 3) else x for i, x in enumerate(trace.arguments)]
        trace.caller = [(a + difference, b) for a, b in trace.caller]
        trace.events = [(op, a + difference, b) for op, a, b in trace.events]
    return traces


def _cases(traces: dict[str, packet_history.Trace]) -> dict[str, dict[str, object]]:
    # Independent oracle from the development Sail register writes.
    common = {"c2": "485a04108000bfc0", "c4": "c800000000000000", "c10": "107782408000bfc0",
              "c11": "107d20008000c048", "c12": "107e02808000c080"}
    result: dict[str, dict[str, object]] = {}
    for name in traces:
        packet = "087ea0808000c0a8" if name == "truncated" else "087ea1008000c0a8"
        registers = {r: {"bits": bits} for r, bits in {**common, "c13": packet}.items()}
        result[name] = {"guard_data_authority": {"registers": registers, "spills": {}}}
    return result


def _inventory() -> None:
    traces = _linked_traces()
    reports = _cases(traces)
    _, refs = packet_caller_words.render(traces, reports)
    ensure(len(refs) == len(set(refs)) == 72, "caller theorem coverage")
    ensure("CallerPacket.external_full" in refs, "missing external and scratch read controls")
    for case in traces:
        key = case.replace("-", "_")
        ensure(f"CallerPacket.roots_{key}" in refs, f"unbound live registers {key}")
        ensure(f"CallerPacket.supplied_{key}" in refs, f"unbound caller {key}")
        ensure(f"CallerPacket.switch_{key}" in refs, f"unbound switch {key}")
        if case != "truncated":
            ensure(f"CallerPacket.aliases_{key}" in refs, f"unbound argument capabilities {key}")
            ensure(f"CallerPacket.delivered_{key}" in refs, f"unbound return {key}")
            ensure(f"CallerPacket.return_{key}" in refs, f"unbound switched return {key}")
    traces["truncated"].arguments.append(2)
    with raises(ValueError, msg="invented permission observation"):
        packet_caller_words.render(traces, reports)
    del traces["truncated"]
    with raises(ValueError, msg="missing refusal accepted"):
        packet_caller_words.render(traces, reports)
    for extra in ({"registers": {}}, {"spills": {"0x200": {}}}):
        with raises(ValueError, msg="changed guard root census"):
            packet_caller_words._words({"guard_data_authority": {"spills": {}, **extra}})


def _kernel() -> None:
    traces = _linked_traces()
    generated, _ = packet_history.render(traces)
    reviewed, _ = packet_history._review(traces)
    with tempfile.TemporaryDirectory(prefix="packet-caller-proof-") as work:
        path = Path(work)
        units = packet_history._proof_units(TOOLS.parent, generated, reviewed)
        flow = packet_flow._units(TOOLS.parent, packet_flow.render(_images())[0])
        reports = _cases(traces)
        caller, _ = packet_caller_words.replay_units(TOOLS.parent, path, flow, traces, reports)
        ensure((path / packet_caller_words.GENERATED).read_bytes() == caller[-1][1], "changed retained proof")
        ensure(len(dict(units + caller)) == len(units + caller), "duplicated proof input")
        rocq_cache.materialize_units(path, [*units, *caller])
        # Both images have valid constructors and enter the validator. Only
        # the actual stores distinguish them at the point of the proof.
        binding = caller[-1][1]
        changed = binding.replace(b"LinkedPacket.image_full", b"LinkedPacket.image_checksum").replace(
            b"LinkedPacket.certified_full", b"LinkedPacket.certified_checksum")
        traces["truncated"].caller.pop()
        writable = binding.replace(b"0x087ea0808000c0a8", b"0x107ea0808000c0a8")
        for altered in (changed, writable, packet_caller_words.render(traces, reports)[0]):
            ensure(altered != binding, "mutation failed to change caller binding")
            report = rocq_cache.compile_cached_unit(path, "ChangedBinding.v", altered)
            ensure(report.returncode != 0 and "Unable to unify" in report.stderr,
                   f"mismatched caller history must fail conversion: {report.stderr[:300]}")
        # Both switches hide the same data registers. A policy for an
        # unrelated image cannot supply the [return proof](../rocq/packet_caller_switch.v#return_from_switch).
        wrong = binding.replace(b"exact switch_full", b"exact switch_empty")
        ensure(wrong != binding, "switch substitution no longer changes the binding")
        report = rocq_cache.compile_cached_unit(path, "WrongSwitch.v", wrong)
        ensure(report.returncode != 0 and "switch_empty" in report.stderr and "has type" in report.stderr,
               f"wrong switcher policy must fail at the return: {report.stderr[:300]}")


def _controls() -> None:
    image = _images()["full"]

    def site(op: str, args: list[int]) -> int:
        encoded = dialect.encode(op, args, 0)
        sites = [asm.TEXT_BASE + i * 4 for i, w in enumerate(image.words)
                 if w == encoded and asm.TEXT_BASE + i * 4 < image.resume]
        ensure(len(sites) == 1, f"ambiguous caller instruction {op} {args}")
        return sites[0]

    lines = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_caller_words packet_image_flow.",
        "Import ListNotations PacketImageFlow PacketCallerWords.",
        "Local Open Scope N_scope.",
        f"Definition original := {packet_flow._layout(image)}.",
        "Definition check i := match run i with",
        "  | Some (args, stores) => Some (E.run_entry_guard args,",
        "      B.decode_descriptor stores (E.arg_addr (E.ea_pkt args)) false)",
        "  | None => None end.",
        "Example baseline : check original = Some (E.ReachRaw, Some (B.L.span 128 128 8)).",
        "Proof. vm_compute. reflexivity. Qed.",
    ]
    for name, changed, expected in (
        ("short_stack", _mutate(image, image.main, "cincoffsetimm", [2, 2, -304]), "None"),
        ("misplaced_link", _mutate(image, image.main + 4, "sc", [1, 272, 2]), "None"),
        ("overwrite_link", _mutate(image, site("sd", [5, 232, 2]), "sd", [5, 304, 2]), "None"),
        ("misaligned", _mutate(image, site("sw", [5, 264, 2]), "sw", [5, 263, 2]), "None"),
        ("missing_field", _mutate(image, site("sw", [5, 264, 2]), "sw", [5, 260, 2]),
         "Some (E.ReachRaw, None)"),
        ("missing_byte", _mutate(image, site("sw", [5, 264, 2]), "sb", [5, 264, 2]),
         "Some (E.ReachRaw, None)"),
        ("writable", _mutate(image, site("candperm", [13, 13, 5]) - 4, "addiw", [5, 0, 6]),
         "Some (E.ExitRefuse 1, Some (B.L.span 128 128 8))"),
    ):
        lines.extend((
            f"Example {name} : check ({packet_flow._layout(changed)}) = {expected}.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
    with tempfile.TemporaryDirectory(prefix="packet-caller-controls-") as work:
        units = packet_flow._units(TOOLS.parent, b"")[:-1]
        units.append(("packet_caller_words.v", (TOOLS / "rocq/packet_caller_words.v").read_bytes()))
        units.append(("CallerControls.v", "\n".join(lines).encode()))
        rocq_cache.materialize_units(Path(work), units)


def cases() -> list[Case]:
    return [
        Case("bind every protected call and refuse omitted or invented fields", _inventory),
        Case("check caller instruction effects before the protected entry", _controls, lane="toolchain"),
        Case("derive all protected histories from the linked caller", _kernel, lane="toolchain"),
    ]
