# SPDX-License-Identifier: Apache-2.0
"""Bind the [composed passes](../rocq/native_stage0_pipeline.v) to both client exports."""

from typing import Any, TypedDict

from toolchain import dialect, native_service_replay, native_stage0_ir, native_stage0_projection
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest

type Node = dict[str, Any]


class _Segment(TypedDict):
    address: int
    words: list[int]


PASSES = (
    "native_stage0_loops", "native_stage0_specialize", "native_stage0_inline", "native_stage0_pipeline",
    "native_stage0_layout", "native_stage0_stack", "native_stage0_work", "native_stage0_delivery",
    "native_stage0_fault", "native_stage0_placement", "native_stage0_bank", "native_stage0_machine",
    "native_stage0_realization", "native_stage0_certificate",
    "packet_guard_words", "packet_image_flow", "packet_caller_words", "packet_steps",
    "native_stage0_window", "native_stage0_return", "native_stage0_overflow",
    "native_stage0_arguments", "native_stage0_destination", "native_stage0_activation",
    "native_stage0_path", "native_stage0_unwind", "native_stage0_route", "native_stage0_reuse",
    "native_stage0_link", "native_stage0_link_words", "native_stage0_dispatch", "native_stage0_relocations",
    "native_stage0_branches", "native_stage0_cursors", "native_stage0_invoke", "native_stage0_envelope",
    "native_stage0_representation", "native_stage0_low_byte", "native_stage0_low_call",
    "native_stage0_word", "native_stage0_word_call", "native_stage0_word_image",
    "native_stage0_word_route", "native_stage0_word_guard",
)
THEOREMS = (
    "StagePass.guarded", "StagePass.budget",
    "StageLoops.traces", "StageLoops.verified", "StageLoops.controls",
    "StageSpecialize.learned", "StageSpecialize.traces", "StageSpecialize.peak_unchanged", "StageSpecialize.verified",
    "StageInline.arguments", "StageInline.call", "StageInline.traces", "StageInline.bound", "StageInline.verified",
    "StagePipeline.linked", "StagePipeline.verified", "StagePipeline.guarded_at", "StagePipeline.invoke",
    "StagePipeline.publication", "StagePipeline.exports", "StagePipeline.controls",
    "StageReuse.reproduce", "StageReuse.valid", "StageReuse.exact_rebuild", "StageReuse.replay",
    "StageReuse.controls", "slots_effects.incremental_service",
    "StageLayout.footprint", "StageLayout.geometry", "StageLayout.separate", "StageLayout.suspended",
    "StageLayout.storage", "StageLayout.typed", "StageLayout.peak_bytes",
    "StageStack.init", "StageStack.spill", "StageStack.simulation", "StageStack.guarded", "StageStack.controls",
    "StageWork.exact", "StageWork.bound", "StageWork.controls",
    "StageDelivery.individual", "StageDelivery.resources", "StageDelivery.execution", "StageDelivery.invoke",
    "StageDelivery.publication", "StageDelivery.exports",
    "StageFault.legal", "StageFault.earliest", "StageFault.same_trace", "StageFault.refusal",
    "StageFault.no_publication", "StageFault.controls",
    "StagePlacement.assigned", "StagePlacement.no_padding", "StagePlacement.reserved", "StagePlacement.controls",
    "StageBank.clear_tag", "StageBank.save_cap", "StageBank.distinct", "StageBank.put", "StageBank.locations",
    "StageBank.recovered", "StageBank.update", "StageBank.controls",
    "StageMachine.inverse", "StageMachine.different",
    "StageRealization.expression_ok", "StageRealization.arguments_ok", "StageRealization.returned",
    "StageRealization.simulation", "StageCertificate.execution", "StageCertificate.publication",
    "StageCertificate.refusal", "StageCertificate.exports", "StageCertificate.coverage", "StageCertificate.controls",
    "StageWindow.footprint", "StageWindow.decode_store", "StageWindow.decode_load", "StageWindow.save",
    "StageWindow.restore", "StageWindow.across_call", "StageWindow.selection", "StageWindow.cleanup",
    "StageWindow.wipe_words", "StageWindow.controls",
    "StageReturn.inverse", "StageReturn.reloaded", "StageReturn.charge", "StageReturn.nested",
    "StageReturn.returns", "StageReturn.controls", "packet_effects.words_checked", "slots_effects.words_checked",
    "StageOverflow.decode_store", "StageOverflow.decode_load", "StageOverflow.footprint",
    "StageOverflow.sweep", "StageOverflow.protected", "StageOverflow.spill", "StageOverflow.reload",
    "StageOverflow.prologue", "StageOverflow.charge", "StageOverflow.result", "StageOverflow.epilogue",
    "StageOverflow.call", "StageOverflow.controls", "packet_effects.transfer_words", "slots_effects.transfer_words",
    "packet_effects.calls_3", "packet_effects.calls_9", "slots_effects.calls_0",
    "StageArguments.checked", "StageArguments.decode", "StageArguments.reset", "StageArguments.one",
    "StageArguments.selected", "StageArguments.permutation", "StageArguments.preserve", "StageArguments.prologue",
    "StageDestination.decode_store", "StageDestination.decode_move", "StageDestination.writeback",
    "StageDestination.commit", "StageDestination.epilogue", "StageDestination.controls",
    "packet_effects.exchange_words", "slots_effects.exchange_words", "StageActivation.relocated",
    "StageActivation.descend", "StageActivation.preserved", "StageActivation.dispatch",
    "StageActivation.covered", "StageActivation.stack", "StageActivation.measured", "StageActivation.exact",
    "StageActivation.bound", "StageActivation.suspended", "StageActivation.execution", "StageActivation.coverage",
    "StageActivation.controls", "packet_effects.charged_3", "packet_effects.charged_9", "slots_effects.charged_0",
    "StageLink.relocate", "StageLink.preserve", "StageLink.invoke", "StageLink.resume",
    "StageLinkWords.prefix", "StageLinkWords.suffix",
    "StageDispatch.linked", "StageDispatch.executed", "StageRelocations.resolved",
    "StageRelocations.coverage", "StageRelocations.distinct",
    "StageRelocations.fits", "StageRelocations.controls", "packet_effects.links_3",
    "packet_effects.links_9", "slots_effects.links_0", "StageBranches.returns",
    "StageBranches.bound", "StageBranches.cost", "StageBranches.controls", "packet_effects.nested",
    "packet_effects.branches_3", "packet_effects.branches_9", "slots_effects.branches_0",
    "StageCursors.steps", "StageCursors.advance", "StageCursors.decode", "StageCursors.pair",
    "StageCursors.save", "StageCursors.restore", "StageCursors.controls", "StageCursors.nested",
    "StageInvoke.linked", "StageInvoke.nested", "StageInvoke.compose",
    "StageEnvelope.exact", "StageEnvelope.cost", "StageEnvelope.fits", "StageEnvelope.bound",
    "StageEnvelope.layout", "StageEnvelope.controls", "StageEnvelope.coverage",
    "packet_effects.control_words", "slots_effects.control_words",
    "packet_effects.envelope_3", "packet_effects.envelope_9", "slots_effects.envelope_0",
    "StageRepresentation.exact", "StageRepresentation.flattened", "StageRepresentation.guarantees",
    "StageRepresentation.physical", "StageRepresentation.admission", "StageRepresentation.refusal",
    "StageRepresentation.coverage", "StageRepresentation.controls",
    "StageRepresentation.installation", "StageRepresentation.resident_controls",
    "StageLowByte.source", "StageLowByte.registers", "StageLowByte.moves", "StageLowByte.represents",
    "StageLowByte.loaded", "StageLowCall.dispatch", "StageLowCall.placed", "StageLowCall.select",
    "StageLowCall.installed", "StageLowCall.execute", "StageLowCall.controls", "slots_effects.low_byte",
    "StageWord.source", "StageWord.guarded", "StageWord.stored", "StageWordCall.shift", "StageWordCall.reload",
    "StageWordCall.increment", "StageWordCall.store", "StageWordCall.prepare_arg", "StageWordCall.linked",
    "StageWordCall.publish_byte", "StageWordImage.installed", "StageWordImage.one", "StageWordImage.next",
    "StageWordImage.leave", "StageWordImage.effects", "StageWordImage.execute", "StageWordImage.correspondence",
    "StageWordImage.controls", "slots_effects.writer",
    "StageWordGuard.installed", "StageWordGuard.load", "StageWordGuard.decide", "StageWordGuard.earliest",
    "StageWordGuard.policy", "StageWordGuard.inspect", "StageWordGuard.reject", "StageWordGuard.count",
    "StageWordGuard.preserved", "StageWordGuard.correspondence", "StageWordGuard.shadow_byte",
    "StageWordGuard.projection", "StageWordGuard.conflicts", "StageWordGuard.controls",
    "StageWordRoute.step", "StageWordRoute.follows", "StageWordRoute.complete", "StageWordRoute.placement",
    "StageWordGuard.fetched", "StageWordGuard.visited", "StageWordGuard.cost",
    "StageWordGuard.disclosure", "StageWordGuard.count_controls", "slots_effects.writer_cost",
    "packet_effects.represented_3", "packet_effects.represented_9", "slots_effects.represented_0",
    "StagePath.work", "StagePath.transfers", "StagePath.exact", "StagePath.storage", "StagePath.layout",
    "StagePath.root", "StageUnwind.propagation", "StageUnwind.refund", "StageUnwind.bound", "StageRoute.discount",
    "StageRoute.allowance", "StageRoute.reduced", "StageRoute.realization", "StageRoute.paired",
    "StageRoute.coverage", "StageRoute.controls", "StageRoute.denied_after_return",
    "packet_effects.routes_3", "packet_effects.routes_9",
    "slots_effects.routes_0", "packet_effects.executed_3", "packet_effects.executed_9", "slots_effects.executed_0",
    "packet_effects.windows_3", "packet_effects.windows_9", "slots_effects.windows_0",
    "packet_effects.registers_3", "packet_effects.registers_9", "slots_effects.registers_0",
    "packet_effects.machine_3", "packet_effects.machine_9", "slots_effects.machine_0",
    "packet_effects.placement_3", "packet_effects.placement_9", "slots_effects.placement_0",
    "packet_effects.budgets_3", "packet_effects.budgets_9", "slots_effects.budgets_0",
    "packet_effects.allocated_3", "packet_effects.allocated_9", "slots_effects.allocated_0",
    "packet_effects.client_erasure", "packet_effects.pipeline_checks",
    "packet_effects.pipeline_execution_3", "packet_effects.pipeline_execution_9",
    "slots_effects.client_erasure", "slots_effects.pipeline_checks", "slots_effects.pipeline_execution_0",
)


# Frozen checks against both programs. Each row gives the peak spill bytes before
# and after the passes, then the two upper bounds on statement visits.
_PACKET = {
    "WritePacket8": (80, 80, 16, 16),
    "CopyPacketToDst": (80, 80, 41, 39),
    "ComputePacketChecksum": (48, 48, 36, 34),
    "PrepareAndValidatePacket": (160, 160, 143, 139),
}
_SERVICE = {
    "RingOccupancy": (32, 32, 5, 4),
    "ViewValid": (48, 16, 9, 4),
    "SlotIndex": (16, 16, 5, 4),
    "PayloadLimit": (16, 16, 7, 7),
    "CanTransitionSlot": (32, 32, 8, 8),
    "StepSlotTransition": (64, 64, 13, 13),
    "SlotStateCode": (16, 16, 8, 8),
    "DecodeSlotState": (16, 16, 7, 7),
    "LowByte": (16, 16, 7, 6),
    "WriteU32": (64, 64, 52, 48),
    "ReadU32": (80, 80, 18, 18),
    "UsizeToU32": (16, 16, 7, 7),
    "WriteSlotStateBytes": (64, 64, 6, 6),
    "InitGeneration": (48, 16, 13, 8),
    "HasLiveRequestId": (192, 192, 3664, 2955),
    "CanSubmit": (304, 304, 3715, 2996),
    "Submit": (512, 512, 28624, 27888),
    "CanTake": (160, 160, 61, 51),
    "CopyStagedPrefix": (80, 80, 24582, 24582),
    "Take": (336, 336, 24991, 24964),
}


# Virtual register span and total private bytes with the original numbering,
# then with the two high copy temporaries exchanged with positions 44 and 45.
_REGISTERS = {
    "WritePacket8": (9, 80, 9, 80),
    "PrepareSliceHeader": (3, 48, 3, 48),
    "CopyPacketToDst": (7, 80, 7, 80),
    "ComputePacketChecksum": (6, 48, 6, 48),
    "PrepareAndValidatePacket": (10, 320, 10, 320),
    "RingOccupancy": (7, 32, 7, 32),
    "ViewValid": (7, 16, 7, 16),
    "SlotIndex": (7, 16, 7, 16),
    "PayloadLimit": (7, 16, 7, 16),
    "CanTransitionSlot": (7, 32, 7, 32),
    "StepSlotTransition": (7, 176, 7, 176),
    "SlotStateCode": (7, 16, 7, 16),
    "DecodeSlotState": (7, 16, 7, 16),
    "LowByte": (7, 16, 7, 16),
    "WriteU32": (31, 560, 31, 560),
    "ReadU32": (28, 144, 28, 144),
    "UsizeToU32": (7, 16, 7, 16),
    "WriteSlotStateBytes": (23, 64, 23, 64),
    "InitGeneration": (25, 32, 25, 32),
    "HasLiveRequestId": (26, 672, 26, 672),
    "CanSubmit": (28, 1232, 28, 1232),
    "Submit": (82, 2752, 46, 2176),
    "CanTake": (29, 688, 29, 688),
    "CopyStagedPrefix": (82, 1008, 46, 432),
    "Take": (43, 1872, 43, 1552),
}


# Upper bounds on executed words in the two [call blocks](../rocq/native_stage0_activation.v#measured).
# Every other entry is a leaf after optimization.
_CALL_WORDS = {
    "PrepareAndValidatePacket": (77, 77),
    "StepSlotTransition": (30, 30),
    "WriteU32": (324, 324),
    "HasLiveRequestId": (11968, 11968),
    "CanSubmit": (12232, 12232),
    "Submit": (14497, 14497),
    "CanTake": (187, 187),
    "Take": (2621, 2549),
}


# Differences from the optimized table when all static calls are retained.
# [Comparison](../rocq/native_stage0_route.v#compare) computes and checks
# all four complete sets of limits, including rows with identical bounds.
_PRIOR_PRIVATE = {"ViewValid": (160, 160), "InitGeneration": (448, 448)}
_PRIOR_CALL_WORDS = {
    "ViewValid": (30, 30),
    "InitGeneration": (81, 81),
    "HasLiveRequestId": (17233, 17233),
    "CanSubmit": (17659, 17659),
    "Submit": (20005, 20005),
    "CanTake": (349, 349),
    "Take": (2864, 2792),
}


def _routes(registers: Node, budgets: Node) -> str:
    """Pair the actual entry and caller budgets across both passes and assignments."""
    rows = []
    for name, register in registers.items():
        terms = []
        for stage, visits in zip((register["before_optimization"], register),
                                 budgets[name]["statement_visit_bound"], strict=True):
            for n, room, words in zip(register["register_span"], stage["peak_private_bytes"],
                                      stage["call_word_bound"], strict=True):
                terms.append(f"StageRoute.Limits {n} {room} {visits}%N {words}%N")
        rows.append(f'("{name}", Some ({", ".join(terms)}))')
    return "[\n    " + ";\n    ".join(rows) + "]"


def _registers(ir: Node) -> tuple[str, Node]:
    """Replay the same terms with and without register compaction."""
    rows = []
    report = {}
    for function in ir["functions"]:
        name = function["name"]
        n, before, m, after = _REGISTERS[name]
        rows.append(f'("{name}", Some (({n},{before}),({m},{after})))')
        words = _CALL_WORDS.get(name, (0, 0))
        report[name] = {
            "register_span": [n, m], "peak_private_bytes": [before, after], "call_word_bound": list(words),
            "before_optimization": {
                "peak_private_bytes": list(_PRIOR_PRIVATE.get(name, (before, after))),
                "call_word_bound": list(_PRIOR_CALL_WORDS.get(name, words)),
            },
        }
    return "[\n    " + ";\n    ".join(rows) + "]", report


def _windows(registers: Node) -> tuple[str, str, Node]:
    """Assemble each [transfer](../rocq/native_stage0_window.v#selection) for both possible register kinds."""
    instructions = []
    terms = []
    for r in range(8, 32):
        offset = 16 * (r - 8)
        words = {op: dialect.encode(op, [r, offset, 2], 0) for op in ("sd", "sc", "ld", "lc")}
        words["clear"] = dialect.encode("sd", [0, offset, 2], 0)
        instructions.append({"register": r, "offset": offset, **words})
        terms.append(f"({r}%N, " + ", ".join(f"{word:#x}%N" for word in words.values()) + ")")
    prefixes = {}
    rows = []
    for name, info in registers.items():
        before, after = (min(n, len(instructions)) for n in info["register_span"])
        prefixes[name] = [before, after]
        rows.append(f'("{name}", Some (firstn {before} transfers, firstn {after} transfers))')
    return ("[\n  " + ";\n  ".join(terms) + "]", "[\n  " + ";\n  ".join(rows) + "]",
            {"transfers": instructions, "prefix_lengths": prefixes})


def _overflow(registers: Node) -> tuple[list[str], Node]:
    """Assemble [callee transfers](../rocq/native_stage0_overflow.v#call) relative to the caller's c2."""
    slots = []
    for offset in range(0, 82 * 16, 16):
        words = {op: dialect.encode(op, [5, offset, 2], 0) for op in ("sd", "sc", "ld", "lc")}
        slots.append({"offset": offset, "clear": dialect.encode("sd", [0, offset, 2], 0), **words})
    moves = [
        {"register": r, "addi": dialect.encode("addi", [5, r, 0], 0), "cmove": dialect.encode("cmove", [5, r], 0)}
        for r in range(8, 32)
    ]
    errors = [dialect.encode("addi", [5, 0, e], 0) for e in range(32)]
    counts = {}
    terms = []
    bounds = []
    for name, info in registers.items():
        n, m = info["register_span"]
        if not 0 <= m <= n <= 82:
            raise ValueError(f"unsupported Stage 0 register span for {name}")
        before, after = info["call_word_bound"]
        bounds.append(f'("{name}", ({before}%N,{after}%N))')
        counts[name] = [max(0, n - 24), max(0, m - 24)]
        terms.append(f'("{name}", Some ({counts[name][0]},{counts[name][1]}))')

    def literals(rows: list[dict[str, int]], fields: tuple[str, ...]) -> str:
        return "[\n  " + ";\n  ".join(
            "(" + ", ".join(f"{row[key]:#x}%N" for key in fields) + ")" for row in rows
        ) + "]"

    proof = [
        f"Definition overflow_sizes := [{'; '.join(terms)}].",
        f"Definition transfer_bounds := [{'; '.join(bounds)}].",
        "Theorem transfer_words :",
        "  StageOverflow.table = " + literals(slots, ("clear", "sd", "sc", "ld", "lc")) + " /\\",
        "  StageOverflow.moves = " + literals(moves, ("addi", "cmove")) + " /\\",
        "  StageOverflow.errors = [" + "; ".join(f"{word:#x}%N" for word in errors) + "].",
        "Proof. vm_compute. split; [reflexivity|split; reflexivity]. Qed.",
    ]
    return proof, {"slots": slots, "moves": moves, "errors": errors, "overflow_counts": counts}


def _exchange() -> tuple[list[str], Node]:
    """Match every scalar/capability pair in the [selector](../rocq/native_stage0_destination.v#table)."""
    def location(i: int) -> tuple[int, int]:
        return (16 * i, 2) if i < 24 else (16 * (i - 24), 6)

    def literals(pairs: list[list[int]]) -> str:
        return "[" + "; ".join(f"({a:#x}%N,{b:#x}%N)" for a, b in pairs) + "]"

    arguments = []
    rows = []
    for r in range(8, 32):
        zero = dialect.encode("addi", [r, 0, 0], 0)
        pairs = [[dialect.encode(op, [r, *location(i)], 0) for op in ("ld", "lc")] for i in range(82)]
        arguments.append({"register": r, "zero": zero, "loads": pairs})
        rows.append(f"({zero:#x}%N, {literals(pairs)})")
    destinations = [
        [dialect.encode("addi", [8 + i, 5, 0], 0), dialect.encode("cmove", [8 + i, 5], 0)]
        if i < 24 else [dialect.encode(op, [5, *location(i)], 0) for op in ("sd", "sc")]
        for i in range(82)
    ]
    return [
        "Theorem exchange_words : StageDestination.table =",
        "  ([" + ";\n    ".join(rows) + "], " + literals(destinations) + ").",
        "Proof. vm_compute. reflexivity. Qed.",
    ], {"arguments": arguments, "destinations": destinations}


def _nested() -> tuple[list[str], list[int]]:
    """Assemble the [two-level control](../rocq/native_stage0_dispatch.v#control) as one text."""
    base = 0x80000000
    program = [
        ("sc", [8, 0, 2]), ("sd", [9, 16, 2]), ("ld", [8, 16, 2]), ("lc", [9, 0, 2]),
        ("cjal", [1, base + 48]),
        ("cmove", [5, 9]), ("lc", [8, 0, 2]), ("ld", [9, 16, 2]), ("sd", [0, 0, 2]),
        ("sd", [0, 16, 2]), ("cmove", [9, 5]), ("addi", [0, 0, 0]),
        ("sc", [1, 32, 2]), ("sc", [6, 40, 2]), ("cincoffsetimm", [6, 2, 32]),
        ("cincoffsetimm", [2, 2, 48]), ("cjal", [1, base + 92]),
        ("cincoffsetimm", [2, 2, -48]), ("lc", [6, 40, 2]), ("lc", [1, 32, 2]),
        ("sd", [0, 32, 2]), ("sd", [0, 40, 2]), ("cjalr", [0, 1, 0]),
        ("sc", [9, 0, 2]), ("addi", [9, 0, 0]), ("lc", [9, 0, 2]), ("sd", [0, 0, 2]),
        ("cjalr", [0, 1, 0]),
    ]
    words = [dialect.encode(op, args, base + 4 * i) for i, (op, args) in enumerate(program)]
    text = "; ".join(f"{word:#x}%N" for word in words)
    return [
        f"Theorem nested : StageDispatch.control [{text}].",
        "Proof. unfold StageDispatch.control. vm_compute. repeat split. Qed.",
    ], words


def _relocations(ir: Node, packet: bool) -> tuple[str, Node]:
    """Check nested calls in operand evaluation order against the optimized terms."""
    names = [row["name"] for row in ir["functions"]]
    symbols = ("ComputePacketChecksum", "CopyPacketToDst") if packet else native_service_replay._FUNCTIONS
    entries = {name: 0x80010000 + 32768 * i for i, name in enumerate(names)}
    if len(entries) != len(names) or len(names) > 32:
        raise ValueError("invalid Stage 0 relocation inventory")
    calls = []
    terms = []
    for row in ir["functions"]:
        caller = row["name"]
        # In these exports only the two scalar projections disappear after specialization.
        sites: list[Node] = [op for op in native_stage0_ir._collect_ir_nodes(row["frame"])
                             if op["op"] == "call_static" and op["callee"] not in ("RingOccupancy", "SlotIndex")]
        for j, op in enumerate(sorted(sites, key=lambda item: item["span"][1])):
            name = op["callee"]
            if j >= 32 or name not in symbols or name not in entries:
                raise ValueError(f"unresolved Stage 0 relocation in {caller}")
            target = entries[name]
            pc = entries[caller] + j * 1024 + 512
            index = symbols.index(name)
            word = dialect.encode("cjal", [1, target], pc)
            calls.append({"caller": caller, "ordinal": j, "callee": name, "dispatch_id": index,
                          "address": pc, "target": target, "word": word})
            terms.append(f'(("{caller}", {j}, {index}, "{name}", {pc:#x}%N, {target:#x}%N), {word:#x}%N)')
    ret = dialect.encode("cjalr", [0, 1, 0], 0)
    lines = ";\n    ".join(terms)
    return f"[\n    {lines}]", {"entries": entries, "calls": calls, "return_word": ret}


def _branches(registers: Node) -> str:
    """Bind dynamic call bounds including each callee and the 64-iteration scan."""
    counts = {
        "PrepareAndValidatePacket": 2, "StepSlotTransition": 1, "WriteU32": 4, "HasLiveRequestId": 128,
        "CanSubmit": 131, "Submit": 159, "CanTake": 2, "Take": 30,
    }
    terms = []
    for name, register in registers.items():
        count = counts.get(name, 0)
        register["call_count_bound"] = count
        terms.append(f'("{name}", {count}%N)')
    return "[" + "; ".join(terms) + "]"


def _controls() -> tuple[list[str], Node]:
    """Assemble both tagged stores, both loads and scrub, and each signed cursor adjustment."""
    pushes = [dialect.encode("sc", [1, -16, 2], 0), dialect.encode("sc", [6, -8, 2], 0)]
    pops = [dialect.encode(op, [r, offset, 2], 0)
            for op, r, offset in (("lc", 1, -16), ("lc", 6, -8), ("sd", 0, -16), ("sd", 0, -8))]
    rows = [
        [dialect.encode("cincoffsetimm", [r, 2, delta], 0) for r, delta in ((2, n), (6, -n), (2, -n))]
        for n in range(16, 1329, 16)
    ]

    def words(values: list[int], separator: str = "; ") -> str:
        return separator.join(f"{word:#x}%N" for word in values)

    table = ";\n    ".join(f"({words(row, ', ')})" for row in rows)
    return [
        "Theorem control_words :",
        f"  StageCursors.pushes = [{words(pushes)}] /\\",
        f"  StageCursors.pops = [{words(pops)}] /\\",
        f"  StageCursors.table = [{table}].",
        "Proof. vm_compute. repeat split. Qed.",
    ], {"pushes": pushes, "pops": pops, "adjustments": rows}


def _fragments(parts: list[_Segment]) -> str:
    segments = []
    for part in parts:
        address = part["address"]
        if address < 0x80000000 or address % 4:
            raise ValueError("invalid Stage 0 fragment address")
        code = "; ".join(f"{word:#x}%N" for word in part["words"])
        segments.append(f"({(address - 0x80000000) // 4}%N, [{code}])")
    return ";\n    ".join(segments)


def _writer(relocations: Node, parts: list[_Segment]) -> list[str]:
    """Assemble the surrounding caller words at the same sites as the individual call proofs."""
    leaf, *blocks = parts
    entry = relocations["entries"]["WriteU32"]
    # Read the four loan bytes in order. No prologue or data store may run before the last check.
    image: list[_Segment] = [leaf, {"address": entry, "words": [dialect.encode("cincoffset", [7, 3, 9], entry)]}]
    denied = entry + 40
    for j in range(4):
        pc = entry + 4 + 8 * j
        image.extend((
            {"address": pc, "words": [dialect.encode("lbu", [5, j, 7], pc)]},
            {"address": pc + 4, "words": [dialect.encode("bne", [5, 0, denied], pc + 4)]},
        ))
    image.extend((
        {"address": entry + 36, "words": [dialect.encode("cjal", [0, blocks[0]["address"]], entry + 36)]},
        {"address": denied, "words": [dialect.encode("addi", [7, 0, 0], denied),
                                      dialect.encode("addi", [30, 0, 1], denied + 4), relocations["return_word"]]},
    ))
    for j, block in enumerate(blocks):
        pc = block["address"]
        words = block["words"]
        setup = [] if not j else [
            dialect.encode("srli", [5, 10, 8 * j], pc - 8),
            dialect.encode("sd", [5, 32 * j, 6], pc - 4),
        ]
        result = 16 * (2 * j - 1) if j else 0
        end = pc + 4 * len(words)
        publish = [
            dialect.encode("ld", [5, result, 6], end),
            dialect.encode("cincoffset", [7, 8, 9], end + 4),
            dialect.encode("sb", [5, j, 7], end + 8),
        ]
        after = end + 4 * len(publish)
        if j < 3:
            tail = [dialect.encode("cjal", [0, blocks[j + 1]["address"] - 8], after)]
        else:
            tail = [dialect.encode("addi", [7, 0, 0], after), dialect.encode("addi", [30, 0, 0], after + 4),
                    relocations["return_word"]]
        image.extend((
            {"address": pc - 4 * len(setup), "words": setup},
            {"address": pc, "words": words[:35]},
            {"address": pc + 140, "words": words[35:36]},
            {"address": pc + 144, "words": words[36:]},
            {"address": end, "words": publish},
            {"address": after, "words": tail},
        ))
    relocations["write_u32"] = image
    # The four dynamic calls share the same leaf. The failure stub is skipped on success.
    selected = sum(len(segment["words"]) for segment in image)
    admitted = selected + (len(blocks) - 1) * len(leaf["words"]) - 3
    refusals = [1 + 2 * (j + 1) + 3 for j in range(4)]
    relocations["writer_cost"] = {
        "selected_words": selected, "admitted_instructions": admitted, "first_conflict_instructions": refusals,
    }
    counts = "; ".join(str(n) for n in [*refusals, admitted])
    return [
        "Require Import native_stage0_word native_stage0_word_call native_stage0_word_image.",
        "Require Import native_stage0_word_route native_stage0_word_guard.",
        "Theorem writer :",
        "  StageDelivery.output emitted_service.service_calls emitted_service.service_WriteU32 = StageWord.caller /\\",
        f"  StageWordImage.parts = [{_fragments(image)}].",
        "Proof. vm_compute. repeat split. Qed.",
        "Theorem writer_cost :",
        "  StageWordRoute.charged (StageDelivery.target emitted_service.service_calls) /\\",
        f"  List.length (flat_map snd StageWordImage.parts) = {selected} /\\",
        f"  StageWordGuard.counts = [{counts}].",
        "Proof. vm_compute. repeat split. Qed.",
    ]


def _low_byte(relocations: Node, saves: Node, exchange: Node, controls: Node) -> list[str]:
    """Place the specialized LowByte routine and each call from WriteU32 at the relocated PCs."""
    leaf = [dialect.encode("andi", [13, 8, 255], 0), dialect.encode("addi", [9, 13, 0], 0),
            dialect.encode("addi", [14, 9, 0], 0), relocations["return_word"]]
    head = [row["sc" if row["register"] == 8 else "sd"] for row in saves["transfers"]]
    tail = [row["lc" if row["register"] == 8 else "ld"] for row in saves["transfers"]]
    tail.extend(row["clear"] for row in saves["transfers"])
    arguments = exchange["arguments"]
    setup = [controls["adjustments"][24][0], *controls["pushes"], controls["adjustments"][0][1]]
    finish = [*controls["pops"], controls["adjustments"][24][2], dialect.encode("addi", [5, 14, 0], 0)]
    sites = [row for row in relocations["calls"] if row["caller"] == "WriteU32"]
    operations = []
    parts: list[_Segment] = [{"address": relocations["entries"]["LowByte"], "words": leaf}]
    for row, (src, dst) in zip(sites, ((2, 24), (26, 25), (28, 27), (30, 29)), strict=True):
        args = [arguments[0]["loads"][src][0], *(entry["zero"] for entry in arguments[1:7])]
        words = [*head, *args, *setup, row["word"], *finish, *tail, exchange["destinations"][dst][0]]
        parts.append({"address": row["address"] - 140, "words": words})
        operations.append(f"({row['ordinal']}, {src}, {dst}, {row['word']:#x}%N)")
    relocations["low_byte"] = parts
    return [
        "Require Import native_stage0_low_byte native_stage0_low_call.",
        f"Definition low_sites := [{'; '.join(operations)}].",
        "Theorem low_byte :",
        "  StageDelivery.target emitted_service.service_calls 4 = ([],StageLowByte.body,6) /\\",
        "  StageReuse.sites (StageDelivery.output emitted_service.service_calls emitted_service.service_WriteU32) =",
        "    map (fun '(_,src,dst,_) => (4,[src],dst)) low_sites /\\",
        f"  StageLowCall.fragments low_sites = [{_fragments(parts)}] /\\",
        "  StageLowCall.checked low_sites = true.",
        "Proof. vm_compute. repeat split. Qed.",
        *_writer(relocations, parts),
    ]


def _envelope(registers: Node) -> str:
    """Check simultaneous depth separately from total calls, including repeated serial iterations."""
    nested = {"CanSubmit": 2, "Submit": 3, "Take": 2}
    terms = []
    for name, row in registers.items():
        calls = row["call_count_bound"]
        depth = nested.get(name, int(calls > 0))
        private = [room + 16 * depth for room in row["peak_private_bytes"]]
        transfers = [words + 11 * calls for words in row["call_word_bound"]]
        row["linked_calls"] = {"depth_bound": depth, "private_byte_bound": private, "word_bound": transfers}
        pairs = ", ".join(f"Some ({size}%N,{cost}%N)" for size, cost in zip(private, transfers, strict=True))
        terms.append(f'("{name}", {depth}%N, {pairs})')
    return "[" + ";\n    ".join(terms) + "]"


def _budgets(ir: Node, capacity: int) -> tuple[str, Node]:
    """Make the reported numbers the exact subject of the Rocq equality."""
    visits = 14 + 4 * capacity
    table = _SERVICE if capacity == 0 else {**_PACKET, "PrepareSliceHeader": (48, 48, visits, visits)}
    names = [row["name"] for row in ir["functions"]]
    if len(names) != len(table) or set(names) != table.keys():
        raise ValueError("unexpected Stage 0 budget inventory")
    rows = []
    report = {}
    for name in names:
        a, b, i, j = table[name]
        rows.append(f'("{name}", Some (StageDelivery.Bounds {a} {b} {i}%N {j}%N))')
        report[name] = {"peak_spill_bytes": [a, b], "statement_visit_bound": [i, j]}
    return "[\n    " + ";\n    ".join(rows) + "]", report


def _placements(ir: Node) -> tuple[str, Node]:
    """Allocate two contiguous banks in slot order for comparison with the transformed frames."""
    rows = []
    report = {}
    for function in ir["functions"]:
        name = function["name"]
        slots = function["frame"]["spill_slots"]
        cursors = {"cap": 0, "int": 16 * sum(row["slot_kind"] == "cap" for row in slots)}
        positions = []
        terms = []
        for i, row in enumerate(slots):
            kind = row["slot_kind"]
            if row["slot"] != i or kind not in cursors:
                raise ValueError(f"invalid spill layout in {name} at slot {i}")
            offset = cursors[kind]
            positions.append({"kind": kind, "byte_offset": offset})
            terms.append(f"({'SlotCap' if kind == 'cap' else 'SlotInt'}, {offset})")
            cursors[kind] += 16 if kind == "cap" else 8
        size = ((cursors["int"] + 15) // 16) * 16
        report[name] = {"local_spill_bytes": size, "slots": positions}
        rows.append(f'("{name}", Some ({size}, [{"; ".join(terms)}]))')
    return "[\n    " + ";\n    ".join(rows) + "]", report


def _site(node: Node) -> Node:
    return {"site_id": node["site_id"], "span": node["span"]}


def _provider(ir: Node, name: str) -> Node:
    provider, = [row for row in ir["functions"] if row["name"] == name]
    return {
        "declaration": f"{ir['module']}.{name}", "dispatch_id": native_service_replay._FUNCTIONS.index(name),
        "signature_sha256": json_digest([provider["parameters"], provider["result_type"]]),
        "frame_sha256": json_digest(provider["frame"]),
    }


def _calls(ir: Node, source: bytes, name: str) -> list[Node]:
    sites = [
        {"function": row["name"], **_site(op)}
        for row in ir["functions"] for op in native_stage0_ir._collect_ir_nodes(row["frame"])
        if op["op"] == "call_static" and op["callee"] == name
    ]
    for site in sites:
        start, end = site["span"]
        owner = site["function"]
        text = source[start:end]
        if (not 0 <= start < end <= len(source) or not text.startswith(f"{name}(".encode())
                or not text.endswith(b")")
                or not site["site_id"].startswith(f"{ir['module']}.{owner}@{start}:{end}#call_{name}:")):
            raise ValueError(f"stale {name} operation for {owner}")
    return sites


def _index(ir: Node, mask: int, source: bytes) -> Node:
    """Tie each index operation and caller to the current source revision."""
    functions = {row["name"]: row["frame"] for row in ir["functions"]}
    binding, branch, _ = functions["SlotIndex"]["body"]["stmts"]
    expr, condition = binding["expr"], branch["cond"]
    if (expr.get("operator") != "&" or expr["right"].get("literal") != str(mask)
            or condition.get("operator") != "<" or condition["right"].get("literal") != "64"):
        raise ValueError("stale SlotIndex range probe")
    sites = _calls(ir, source, "SlotIndex")
    if (len(sites) != 5 or len({s["site_id"] for s in sites}) != len(sites)
            or {s["function"] for s in sites} != {"HasLiveRequestId", "CanSubmit", "Submit", "CanTake", "Take"}):
        raise ValueError("changed SlotIndex caller inventory")
    if sha256_bytes(source) != ir["source_sha256"]:
        raise ValueError("stale SlotIndex source")
    for node, expected in ((expr, f"index & {mask}u32"), (condition, "raw < CAPACITY")):
        start, end = node["span"]
        if (not 0 <= start < end <= len(source) or source[start:end] != expected.encode()
                or not node["site_id"].startswith(f"{ir['module']}.SlotIndex@{start}:{end}#")):
            raise ValueError("stale SlotIndex operation for SlotIndex")
    return {
        "source_sha256": ir["source_sha256"], "ir_sha256": json_digest(ir),
        "provider": _provider(ir, "SlotIndex"),
        "mask": mask, "mask_expression": _site(expr), "guard": _site(condition), "capacity": 64,
        "decision": "eliminated" if mask == 63 else "retained",
        "call_decision": "inlined" if mask == 63 else "retained", "calls": sites,
        **{f"index_{n}": {"raw": raw, "guard": raw < 64, "result": raw if raw < 64 else 0}
           for n, raw in ((64, 64 & mask), (65, 65 & mask))},
    }


def _package_reuse(env: str, alternate: str) -> tuple[list[str], Node]:
    """Connect both re-exported leaves to the projected service dispatch entries."""
    rows = []
    paths = [
        (8, ["Public.Index", "Adapter.Index"]),
        (5, ["Library.Slot", "Bridge.Slot", "Provider.Slot"]),
    ]
    lineage = "; ".join(str(index) for index, _ in paths)
    checks = [
        f"  StageProviders.linked StageProviders.original 5 = {env} 5",
        f"  StageProviders.linked StageProviders.changed 5 = {alternate} 5",
        f"  StageProviders.lineage (StageProviders.linked StageProviders.original) StageProviders.client = [{lineage}]",
    ]
    for index, names in paths:
        path = "; ".join(f'"{name}"' for name in names)
        checks.extend(f"  option_map fst (StageProviders.provider StageProviders.{version} {index}) = Some [{path}]"
                      for version in ("original", "changed"))
    for policy, reuse, remaining, stale in (("TwoPass", False, 0, 1), ("OpaqueCall", True, 1, 0)):
        mode = f"StageProviders.{policy}"
        old, fresh, code = "StageProviders.original", "StageProviders.changed", "StageProviders.client"
        build = f"(StageProviders.compile {mode} (StageProviders.linked {old}) {code})"
        rebuild = f"(StageProviders.rebuild_one {mode} {old} {fresh} {code} {code})"
        checks.extend((
            f"  StageProviders.reusable {mode} {old} {fresh} {code} {code} = {str(reuse).lower()}",
            f"  List.length (StageReuse.sites {build}) = {remaining}",
            f"  StageProviders.probe {mode} {fresh} {build} = Some (VInt {stale})",
            f"  StageProviders.probe {mode} {fresh} {rebuild} = Some (VInt 0)",
        ))
        rows.append({"policy": policy, "reuse": reuse, "original_calls_remaining": remaining,
                     "old_caller_with_changed_provider": stale, "rebuilt_result": 0})
    providers = [{"id": index, "path": names} for index, names in paths]
    return checks, {"argument": 65, "copied_providers": providers, "policies": rows}


def _service(ir: Node, neighbor: Node, env: str, entries: dict[str, str], source: bytes) -> tuple[list[str], Node]:
    good = _index(ir, 63, source)
    bad = _index(neighbor, 127, source.replace(b"index & 63u32", b"index & 127u32"))
    original, changed = good["provider"], bad["provider"]
    if (original["frame_sha256"] == changed["frame_sha256"]
            or {**original, "frame_sha256": changed["frame_sha256"]} != changed):
        raise ValueError("expected a change to the SlotIndex body alone")
    occupancy = _provider(ir, "RingOccupancy")
    if occupancy != _provider(neighbor, "RingOccupancy"):
        raise ValueError("stale RingOccupancy provider")
    callers = {row["function"] for row in good["calls"]}
    occupancy_sites = _calls(ir, source, "RingOccupancy")
    wide = {**entries, "SlotIndex": "(StagePipeline.slot 127)"}
    raw, loaded = native_stage0_projection.module(neighbor, "wide", wide, "0")
    lines = [
        raw, f"Definition alternate : FuncEnv := fun id => if Nat.eqb id 5 then ([], slot 127, 6) else {env} id.",
        f"Definition wide_table := {native_stage0_projection.rows(neighbor, 'wide', wide)}.",
    ]
    checks = [
        loaded, "  table alternate 4256 4256 wide_table = true",
        f'  nth_error service_names {original["dispatch_id"]} = Some "SlotIndex"',
        f'  nth_error service_names {occupancy["dispatch_id"]} = Some "RingOccupancy"',
        f"  {env} 5 = ([],slot 63,6)",
        f"  emit {env} {entries['SlotIndex']} = unchecked 63",
        "  emit alternate (slot 127) = slot 127",
        f"  branches (emit {env} {entries['RingOccupancy']}) = 0",
        f"  branches (emit {env} {entries['LowByte']}) = 0",
        f"  branches (emit {env} {entries['UsizeToU32']}) = 1",
        f"  StageFrames.peak {env} StageFrames.frame 32 {entries['ViewValid']} = Some 2",
        f"  StageFrames.peak (dispatch {env}) StageFrames.frame 32 (emit {env} {entries['ViewValid']}) = Some 1",
        f"  StageDepth.within (dispatch {env}) (emit {env} {entries['Submit']}) 4096 = false",
    ]
    call = "(IRCall 5 [0] 2)"
    for n in (64, 65):
        for probe, provider in ((good, env), (bad, "alternate")):
            value = probe[f"index_{n}"]["result"]
            checks.append(f"  StageReuse.answer alternate (emit {provider} {call}) {n}%N = Some (VInt {value})")
    reuse = {}
    for name, term in entries.items():
        reuse[name] = name != "SlotIndex" and name not in callers
        ids = [str(occupancy["dispatch_id"]) for row in occupancy_sites if row["function"] == name]
        old_ids = ids + ([str(original["dispatch_id"])] if name in callers else [])
        checks.extend((
            f"  StageReuse.copied {env} {term} = [{'; '.join(old_ids)}]",
            f"  StageReuse.copied alternate {wide[name]} = [{'; '.join(ids)}]",
            f"  StageReuse.reuse {env} alternate {term} {wide[name]} = {str(reuse[name]).lower()}",
        ))
        if name == "SlotIndex":
            continue
        count = sum(row["function"] == name for row in good["calls"])
        checks.extend((
            f"  List.length (calls 5 {term}) = {count}",
            f"  copies {term} = []",
            f"  copies (emit {env} {term}) = calls 5 {term}",
            f"  calls 5 (emit {env} {term}) = []",
            f"  calls 5 (emit alternate {term}) = calls 5 {term}",
            f"  copies (emit alternate {term}) = []",
        ))
    package_checks, comparison = _package_reuse(env, "alternate")
    checks.extend(package_checks)
    lines.append("Theorem pipeline_checks :\n" + " /\\\n".join(checks) + ".")
    return lines, {"slot_index": [good, bad], "view_valid_frame_peak": [2, 1],
                   "ring_occupancy": {"provider": occupancy, "calls": occupancy_sites},
                   "reuse_after_mask_change": reuse, "package_reuse": comparison}


def proof(
    source: Node, env: str, entries: dict[str, str], neighbor: Node | None, frozen_proof: str, authored: bytes,
) -> tuple[list[str], Node]:
    """Replay all rows at fixed depths and compare named entries against annotated bytes."""
    ir = source["erased_ir"]
    packet = neighbor is None
    limit = 48 if packet else 4256
    lines = [
        "Require Import native_stage0_pipeline native_stage0_erasure native_stage0_frames native_stage0_depth.",
        "Require Import native_stage0_delivery native_stage0_placement native_stage0_certificate.",
        "Require Import native_stage0_bank native_stage0_window native_stage0_overflow native_stage0_reuse.",
        "Require Import native_stage0_activation native_stage0_destination native_stage0_guard native_stage0_route.",
        "Require Import native_stage0_link native_stage0_dispatch native_stage0_relocations native_stage0_branches.",
        "Require Import native_stage0_cursors native_stage0_invoke native_stage0_envelope.",
        "Import StagePipeline.",
        native_stage0_projection.erasure(source, after="frozen_json"),
    ]
    if neighbor is None:
        name = entries["ComputePacketChecksum"]
        lines.extend((
            "Theorem pipeline_checks :",
            f"  reads (emit {env} {name}) = [EConst 4; EConst 5; EConst 6; EConst 7] /\\",
            f"  branches (emit {env} {name}) = 4.",
        ))
        report: Node = {"checksum_offsets": [4, 5, 6, 7], "checksum_guards": 4}
    else:
        checks, report = _service(ir, neighbor, env, entries, authored)
        lines.extend(checks)
    lines.append("Proof. vm_compute. repeat split. Qed.")
    layout, placements = _placements(ir)
    register_terms, registers = _registers(ir)
    transfers, windows, saves = _windows(registers)
    overflow_proof, overflow = _overflow(registers)
    exchange_proof, exchange = _exchange()
    links, relocations = _relocations(ir, packet)
    branch_bounds = _branches(registers)
    control_words, relocations["control_frame"] = _controls()
    envelope = _envelope(registers)
    if packet:
        nested, relocations["nested_text"] = _nested()
        lines.extend(nested)
    else:
        lines.extend(_low_byte(relocations, saves, exchange, relocations["control_frame"]))
    symbols = "packet_names" if packet else "service_names"
    lines.extend((
        *overflow_proof,
        *exchange_proof,
        *control_words,
        f"Definition relocations := {links}.",
        f"Definition transfers := {transfers}.",
        "Theorem words_checked : StageWindow.table 24 = transfers.",
        "Proof. vm_compute. reflexivity. Qed.",
    ))
    budgets = {}
    for capacity in ((3, 9) if packet else (0,)):
        expected, budgets[str(capacity)] = _budgets(ir, capacity)
        terms = {fn: t.replace(" capacity)", f" {capacity})") for fn, t in entries.items()}
        rows = native_stage0_projection.rows(ir, "frozen", terms)
        bound = frozen_proof.replace("packet_bindings", f"(packet_bindings {capacity})")
        lines.extend((
            f"Definition inputs_{capacity} := {rows}.",
            f"Theorem links_{capacity} : StageLink.ret = {relocations['return_word']:#x}%N /\\",
            f"  StageRelocations.accepts {symbols} {env} inputs_{capacity} relocations.",
            "Proof. unfold StageRelocations.accepts. vm_compute. repeat split. Qed.",
            f"Theorem branches_{capacity} : StageBranches.report {env} inputs_{capacity} = {branch_bounds}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem placement_{capacity} : StagePlacement.manifest {env} inputs_{capacity} = {layout}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem budgets_{capacity} : StageDelivery.report {env} {limit} inputs_{capacity} = {expected}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem registers_{capacity} : StageCertificate.report {env} inputs_{capacity} = {register_terms}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem windows_{capacity} :",
            "  map (fun row => (fst row, option_map (fun '((n,_),(m,_)) =>",
            "    (StageWindow.table n,StageWindow.table m)) (snd row)))",
            f"    (StageCertificate.report {env} inputs_{capacity}) = {windows}.",
            f"Proof. rewrite registers_{capacity}. vm_compute. reflexivity. Qed.",
            f"Theorem calls_{capacity} :",
            "  map (fun row => (fst row, option_map (fun '((n,_),(m,_)) =>",
            "    (n-StageBank.window,m-StageBank.window)) (snd row)))",
            f"    (StageCertificate.report {env} inputs_{capacity}) = overflow_sizes /\\",
            f"  forallb (fun row => StageOverflow.both (StageDelivery.target {env})",
            f"    (StageDelivery.output {env} (snd row))) inputs_{capacity} = true.",
            f"Proof. rewrite registers_{capacity}. vm_compute. split; reflexivity. Qed.",
            f"Theorem charges_{capacity} :",
            f"  StageActivation.report {env} inputs_{capacity} = transfer_bounds /\\",
            f"  forallb (fun row => StageActivation.certified {env} (snd row)) inputs_{capacity} = true.",
            "Proof. vm_compute. split; reflexivity. Qed.",
            f"Theorem envelope_{capacity} : StageEnvelope.report {env} inputs_{capacity} = {envelope}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem charged_{capacity} name code p st :",
            f"  find (fun row => String.eqb (fst row) name) inputs_{capacity} = Some (name,code) ->",
            "  exists n x m y,",
            f"    In (name,Some ((n,x),(m,y))) (StageCertificate.report {env} inputs_{capacity}) /\\",
            f"    In (name,(StageActivation.cost false {env} code,StageActivation.cost true {env} code))",
            "      transfer_bounds /\\",
            f"    let original := StageGuard.run p {limit} {env} code st [] in",
            f"    StageActivation.accounted false {env} {limit} code p st n x original /\\",
            f"    StageActivation.accounted true {env} {limit} code p st m y original.",
            "Proof.",
            f"  intro found. rewrite <- (proj1 charges_{capacity}).",
            f"  eapply StageActivation.coverage; [| |exact (proj2 charges_{capacity})|exact found].",
            f"  - apply StageDelivery.accepted. rewrite budgets_{capacity}. repeat constructor; discriminate.",
            f"  - rewrite registers_{capacity}. repeat constructor; discriminate.",
            "Qed.",
            f"Theorem routes_{capacity} : StageRoute.report {env} inputs_{capacity} =",
            f"  {_routes(registers, budgets[str(capacity)])}.",
            "Proof. vm_compute. reflexivity. Qed.",
            f"Theorem executed_{capacity} name code p st :",
            f"  find (fun row => String.eqb (fst row) name) inputs_{capacity} = Some (name,code) ->",
            f"  StageRoute.covered {env} {limit} inputs_{capacity} name code p st",
            f"    (StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)}",
            f"      {capacity}) name p {limit} {env} st).",
            "Proof.",
            "  intro found. eapply StageRoute.coverage; [exact client_erasure| | | |exact found].",
            f"  - exact {bound}.",
            f"  - apply StageDelivery.accepted. rewrite budgets_{capacity}. repeat constructor; discriminate.",
            f"  - rewrite routes_{capacity}. repeat constructor; discriminate.",
            "Qed.",
            f"Theorem machine_{capacity} name code p st :",
            f"  find (fun row => String.eqb (fst row) name) inputs_{capacity} = Some (name,code) ->",
            f"  StageCertificate.matched {env} {limit} name code inputs_{capacity} p st",
            f"    (StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)}",
            f"      {capacity}) name p {limit} {env} st).",
            "Proof.",
            "  intro found. eapply StageCertificate.coverage; [exact client_erasure| | | |exact found].",
            f"  - exact {bound}.",
            f"  - apply StageDelivery.accepted. rewrite budgets_{capacity}. repeat constructor; discriminate.",
            f"  - rewrite registers_{capacity}. repeat constructor; discriminate.",
            "Qed.",
            f"Theorem allocated_{capacity} name p st :",
            f"  StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)}",
            f"    {capacity}) name p {limit} {env} st =",
            f"  StageErasure.observe (Some (StageDelivery.image {env} inputs_{capacity}))",
            f"    name p {limit} (StageDelivery.target {env}) st.",
            "Proof.",
            "  eapply StageDelivery.exports; [exact client_erasure| |].",
            f"  - exact {bound}.",
            f"  - apply StageDelivery.accepted. rewrite budgets_{capacity}. repeat constructor; discriminate.",
            "Qed.",
            f"Theorem pipeline_execution_{capacity} name p st :",
            f"  StageErasure.observe (StageErasure.load_before annotated_json {native_stage0_projection.identity(ir)}",
            f"    {capacity}) name p {limit} {env} st =",
            f"  StageErasure.observe (Some (optimized {env} inputs_{capacity}))",
            f"    name p {limit} (dispatch {env}) st.",
            "Proof.",
            "  eapply exports; [exact client_erasure| |].",
            f"  - exact {bound}.",
            "  - vm_compute. reflexivity.",
            "Qed.",
        ))
    if neighbor is not None:
        lines.extend((
            "Theorem incremental_service name p st :",
            f"  StageErasure.observe (StageExport.load wide_json {native_stage0_projection.identity(neighbor)} 0)",
            f"    name p {limit} alternate st =",
            f"  StageErasure.observe (Some (StageReuse.rebuild {env} alternate inputs_0 wide_table))",
            f"    name p {limit} (dispatch alternate) st.",
            "Proof. apply StageReuse.replay; [exact (proj1 pipeline_checks)|exact (proj1 (proj2 pipeline_checks))]. Qed.",
        ))
    return lines, {**report, "annotated_sha256": json_digest(source["pre_erasure_ir"]), "depth": limit,
                   "ir_budgets": budgets, "spill_layouts": placements, "registers": registers,
                   "relocations": relocations, "caller_saves": saves, "callee_transfers": overflow, "call_registers": exchange}
