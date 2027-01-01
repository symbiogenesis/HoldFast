# SPDX-License-Identifier: Apache-2.0
"""Controls for [execution from linked words](../rocq/packet_execution.v)."""

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from tests.test_holdfast_packet_flow import _assembly, _mutate
from toolchain import (
    asm,
    dialect,
    packet_execution,
    packet_flow,
    packet_history,
    packet_protected,
    rocq_cache,
)


def _transcripts() -> None:
    records = {name: ["I 0000000080000000 FEA0825B", "X 4 1 C800000000000000"]
               for name in packet_protected.ALL_CASES}
    records["full"] += [
        "I 0000000080000058 00128293", "R 000000008000C000 1 0 FF", "X 5 0 00000000000000FF",
        "I 000000008000005C 005FB023", "W 0000000080008000 8 0 0000000000000001",
    ]
    visits = {name: [1] for name in records}
    visits["full"] = [1, *([0] * 21), 1, 1]
    with temporary_directory(prefix="packet-statements-") as work:
        units, refs = packet_execution.units(TOOLS.parent, work, records, visits)
        proof = (work / packet_execution.GENERATED).read_bytes()
        stored = (work / packet_execution.STORED).read_bytes()
        ensure(units[-2:] == [(packet_execution.GENERATED, proof), (packet_execution.STORED, stored)],
               "retained execution proof changed")
        ensure("PacketStorageCall.before_metadata" in refs and "packet_storage_call.v" in dict(units),
               "missing stored argument proof")
        ensure("PacketStorageReader.confinement" in refs and "PacketStorageOwner.through" in refs
               and "packet_storage_reader.v" in dict(units) and "packet_storage_owner.v" in dict(units),
               "missing stored reader or owner proof")
        ensure("PacketStorage.instruction" in refs and "packet_storage.v" in dict(units),
               "missing packed register and tag reconstruction proof")
        ensure("PacketStorageReplay.agreement" in refs and "packet_storage_replay.v" in dict(units),
               "missing instruction refusal or finite prefix agreement")
        ensure("PacketStorageCleanup.continuation" in refs and "packet_storage_cleanup.v" in dict(units),
               "missing suspended register wipe")
        ensure("PacketStorageDispatch.histories" in refs and "PacketStorageDispatch.privacy" in refs
               and "packet_storage_dispatch.v" in dict(units), "missing packed dispatcher evidence")
        ensure("PacketStorageSharing.through" in refs and "packet_storage_sharing.v" in dict(units),
               "missing packed loan restoration proof")
        ensure("PacketStorageSwitch.resume" in refs and "packet_storage_switch.v" in dict(units),
               "missing packed context restoration proof")
    for name in records:
        key = name.replace("-", "_")
        ensure(f"StoredPacket.entry_{key}" in refs and f"boundary_{key}".encode() in stored,
               f"missing stored entry evidence for {name}")
        ensure((f"StoredPacket.returned_{key}" in refs) == (name != "truncated"),
               f"wrong stored return case {name}")
        ensure((f"StoredPacket.shared_{key}" in refs) == (name != "truncated")
               and (f"PacketStorageSharing.through _ _ _ _ _ _ _ _ returned_{key}".encode() in stored)
               == (name != "truncated"), f"wrong stored reader composition for {name}")
        ensure(f"ExecutedPacket.guard_{key}" in refs and f"ExecutedPacket.sentry_{key}" in refs
               and f"ExecutedPacket.metadata_{key}" in refs and f"ExecutedPacket.callbacks_{key}" in refs
               and f"ExecutedPacket.resumed_metadata_{key}" in refs
               and f"ExecutedPacket.startup_{key}" in refs and f"ExecutedPacket.boundary_{key}" in refs
               and f"ExecutedPacket.order_{key}" in refs and f"ExecutedPacket.schedule_{key}" in refs
               and f"ExecutedPacket.progress_{key}" in refs and f"ExecutedPacket.control_{key}" in refs
               and f"ExecutedPacket.resumed_control_{key}" in refs
               and f"ExecutedPacket.physical_{key}" in refs and f"ExecutedPacket.verdict_{key}" in refs
               and f"ExecutedPacket.execution_{key}" in refs and f"ExecutedPacket.independent_{key}" in refs
               and f"ExecutedPacket.observations_{key}" in refs
               and f"ExecutedPacket.storage_{key}" in refs
               and f"PacketStorageReplay.certify _ _ _ _ _ _ independent_{key}.".encode() in proof
               and f"transcript_{key} visits_{key}".encode() in proof,
               f"missing packet retirement evidence for {name}")
        for result in ("view", "confined", "private", "reuse", "readers", "dispatch", "lifetime", "scratch",
                       "interrupted", "funded", "roundtrip", "footprint", "handoff"):
            ensure((f"ExecutedPacket.{result}_{key}" in refs) == (name != "truncated"),
                   f"wrong {result} case {name}")
    ensure(b"retired 0x80000058 0x128293 [Load 0x8000c000 1 0 0xff; Register 5 0 0xff]" in proof
           and b"Store 0x80008000 8 0 0x1" in proof, "simulator fields or effect order changed")
    for wrong in ([], [3, -1, 1], [1, 1], [True, 1, 1]):
        with raises(ValueError, msg="malformed or incomplete coverage accepted"):
            packet_execution.render(records, {**visits, "full": wrong})
    records["full"].append("T 0 2")
    with raises(ValueError, msg="trap accepted as a packet retirement"):
        packet_execution.render(records, visits)
    records["full"] = []
    with raises(ValueError, msg="empty validator run"):
        packet_execution.render(records, visits)
    del records["truncated"]
    with raises(ValueError, msg="omitted descriptor refusal"):
        packet_execution.render(records, visits)


def _storage() -> list[str]:
    """Reload a tagged spill, then overwrite its unchanged low byte through a scalar store."""
    load = dialect.encode("lc", [4, 0, 2], 0)
    save = dialect.encode("sc", [1, 0, 2], 0)
    clear = dialect.encode("sb", [0, 0, 2], 0)
    return [
        "Require Import packet_storage packet_storage_replay.",
        "Module Encoded.",
        "Import PacketStorage.",
        "Definition root := 0xc800000000000000.",
        "Definition regs r : Word := if r =? 0 then Some (false, 0) else",
        "  if r =? 1 then Some (true, root) else if r =? 2 then Some (true, root + C.stack)",
        "  else Some (true, 0xe980000080000044).",
        "Definition initial := state F.base regs [] (fun _ => false) [] false.",
        f"Definition spill := match step initial {save} with Some (_, p) => p | None => initial end.",
        f"Definition cleared := match step spill {clear} with Some (_, p) => p | None => spill end.",
        "Definition reload p : Word :=",
        f"  match step p {load} with Some (_, q) => registers q 4 | None => None end.",
        "Example full_word : reload initial = None /\\ reload spill = Some (true, root) /\\",
        "  registers spill 5 = Some (true, 0xe980000080000044).",
        "Proof. vm_compute. repeat split. Qed.",
        "Example same_bits : B.little_endian (bytes cleared) C.stack 8 = Some root /\\",
        "  marks cleared (C.stack/8) = false /\\ reload cleared = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition supplied bits := state F.base regs (C.store_bytes 8 C.stack bits [])",
        "  (fun _ => true) [] false.",
        "Example raw : reload (supplied root) = Some (true, root) /\\",
        "  reload (supplied 0xe980000080000044) = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Import PacketStorageReplay.",
        f"Definition code := [{save}; {clear}; {load}].",
        "Definition attempt n := replay code n initial.",
        "Example stops : snd (fst (attempt 2)) = Exhausted /\\",
        f"  snd (fst (attempt 3)) = Refused {load} /\\ address (snd (attempt 3)) = F.base + 8 /\\",
        "  fst (fst (attempt 2)) = fst (fst (attempt 3)) /\\",
        "  snd (fst (replay (firstn 2 code) 3 initial)) = NoFetch.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition run_image i := fst (replay (F.linked i) 2000",
        "  (reset regs (C.store_bytes 8 C.stack root []) (fun _ => true))).",
        "Definition compare i entered := match project i entered with",
        "  | Some r => run_image i = (rows r, Halted) | None => False end.",
        "Example returned : compare good true. Proof. vm_compute. reflexivity. Qed.",
        "Example denied : compare bad false. Proof. vm_compute. reflexivity. Qed.",
        "End Encoded.",
    ]


def _reader() -> list[str]:
    frame = 0x8000_C100 - 320
    case = packet_protected.SCENARIOS["full"]
    stores: list[tuple[int, int | None]] = [
        *enumerate(bytes.fromhex(case.after), frame + 64),
        *enumerate(case.result_bytes(), frame + 136),
    ]
    code = packet_execution.reader()
    mask = dialect.encode("addi", [6, 0, 2], 0)
    wider = tuple(dialect.encode("addi", [6, 0, 6], 0) if word == mask else word for word in code)
    ensure(code != wider, "view permission mutation missed its target")
    return [
        "Require Import packet_view packet_consumer packet_privacy.",
        "Import PacketView.",
        f"Definition reader := {packet_flow._vector(code)}.",
        f"Definition writable := {packet_flow._vector(wider)}.",
        f"Definition published : B.Stores := {packet_history._stores(stores)}.",
        "Definition readback code edits := let s := machine F.base (fun r => match r with",
        " | 0 => C.Scalar 0 | 10 => C.Data C.frame C.frame (C.frame + 136) 6",
        " | 11 => C.Data (C.frame + 136) (C.frame + 136) (C.frame + 192) 6 | _ => C.Unknown end)",
        " (edits ++ published) (fun _ => C.Unknown) [] false in",
        " match run code (F.base + F.extent code) 32 s with",
        " | Some (_, t) => Some (bound t (C.frame + 68) (C.frame + 72), map (lookup t) [0;1;2;3;4])",
        " | None => None end.",
        "Example bytes : readback reader [] = Some (true, [Some 16; Some 32; Some 48; Some 64; None]).",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example leaked_write : readback writable [] = Some (false, [Some 16; Some 32; Some 48; Some 64; None]).",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example inconsistent : forallb (fun change => match readback reader [change] with",
        "  | None => true | Some _ => false end)",
        "  [(C.frame + 144, Some 3); (C.frame + 160, Some 69); (C.frame + 176, Some 0);",
        "   (C.frame + 180, Some 0); (C.frame + 184, Some 1)] = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition probe rights word := let s := machine F.base (fun _ => C.Data C.frame C.frame (C.frame+8) rights)",
        "  (C.store_bytes 8 C.frame (packed (C.Link F.base)) []) (fun _ => C.Link F.base) [] false in",
        f"  let copy := {dialect.encode('cmove', [13, 14], 0)} in",
        "  match run [copy; word] (F.base+8) 2 (PacketConsumer.isolated s 16) with",
        "  | Some _ => true | _ => false end.",
        f"Example copy_read : probe 2 {dialect.encode('lbu', [7, 0, 13], 0)} = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        f"Example no_tag : probe 2 {dialect.encode('lc', [7, 0, 13], 0)} = false /\\",
        f"  probe 254 {dialect.encode('lc', [7, 0, 13], 0)} = true.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        f"Example no_write : probe 2 {dialect.encode('sb', [9, 0, 13], 0)} = false /\\",
        f"  probe 6 {dialect.encode('sb', [9, 0, 13], 0)} = true.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        f"Example no_growth : probe 2 {dialect.encode('csetbounds', [13, 13, 9], 0)} = false.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition peek limit changes := let mem := changes ++ published in",
        "  let s := machine F.base (fun _ => C.Data (C.frame+68) (C.frame+68) (C.frame+limit) 2)",
        "    mem (fun _ => C.Unknown) [] false in",
        f"  option_map fst (run [{dialect.encode('lbu', [7, 4, 14], 0)}] (F.base+4) 1",
        "    (PacketConsumer.isolated s 0)).",
        "Definition outside := [(C.frame+72, Some 41)].",
        "Example hidden : peek 72 [] = None /\\ peek 72 outside = None.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        "Example wider_discloses : peek 73 [] <> peek 73 outside.",
        "Proof. vm_compute. discriminate. Qed.",
    ]


def _reuse() -> list[str]:
    code = packet_execution.owner()
    unsafe = (dialect.encode("addi", [0, 0, 0], 0), *code[1:])
    clear = tuple(dialect.encode("addi", [reg, 0, 0], 0) for reg in range(1, 32))
    return [
        "Require Import packet_owner packet_revocation packet_readers sync_core packet_caller.",
        "Module O := PacketOwner. Module V := PacketRevocation.",
        f"Definition owner := {packet_flow._vector(code)}.",
        f"Definition unlocked := {packet_flow._vector(unsafe)}.",
        "Example guard_word : owner = O.lock :: tl owner. Proof. reflexivity. Qed.",
        f"Example encoded_store : O.store = {dialect.encode('sb', [9, 0, 14], 0)}. Proof. reflexivity. Qed.",
        f"Example encoded_wipe : V.wipe = {packet_flow._vector(clear)}. Proof. reflexivity. Qed.",
        "Definition desc := C.frame + 192.",
        "Definition state := machine F.base (fun r => match r with",
        " | 10 => C.Data C.frame C.frame (C.frame + 136) 6",
        " | 11 => C.Data (C.frame+136) (C.frame+136) (C.frame+192) 6",
        " | 12 => C.Data desc desc (desc + 40) 6",
        " | 31 => C.Data (C.frame+68) (C.frame+68) (C.frame+72) 2 | _ => C.Unknown end)",
        " (C.store_bytes 8 desc 64 (C.store_bytes 8 (desc+16) 8 published)) (fun _ => C.Unknown) [] false.",
        "Definition fixture := path [] state [] state [] state [] state.",
        "Definition update code live i := match run code (F.base+24) 8",
        "  (O.restore fixture i (C.Scalar live)) with",
        "  | Some (_,s) => option_map fst (execute (O.writer s 255) O.store) | None => None end.",
        "Example resumed : update owner 0 7 = Some [Store (C.frame+71) 1 0 255] /\\",
        "  update owner 0 8 = None /\\ update owner 1 0 = None /\\",
        "  update unlocked 1 0 = Some [Store (C.frame+64) 1 0 255].",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition stale code := match V.clear code state with",
        f"  | Some (_,s) => option_map fst (execute (V.resume s) {dialect.encode('lbu', [7, 0, 31], 0)})",
        "  | None => None end.",
        "Example missed_copy : stale V.wipe = None /\\ stale (firstn 30 V.wipe) <> None.",
        "Proof. vm_compute. split; [reflexivity|discriminate]. Qed.",
        "Module D := PacketReaders.",
        "Definition loans := D.state [2%nat;1%nat;0%nat].",
        "Example arbitrary_close : D.cleanup [0%nat;2%nat;1%nat] loans = Some PacketCaller.restored /\\",
        "  D.cleanup [1%nat;0%nat;2%nat] loans = Some PacketCaller.restored /\\",
        "  D.cleanup [0%nat;2%nat;0%nat] loans = None /\\",
        "  D.cleanup [3%nat] loans = None /\\ SyncCore.can_acquire (D.loan 1) loans = false.",
        "Proof. vm_compute. repeat split. Qed.",
        "Example sibling_live : forall sig st, D.cleanup [0%nat;1%nat] loans = Some (D.state [2%nat]) /\\",
        "  SyncCore.eval_cmd sig st (D.state [2%nat]) (SyncCore.CWrite 1%nat (SyncCore.VNat 42)) = None.",
        "Proof. intros. now split. Qed.",
    ]


def _stored_owner() -> list[str]:
    """Carry the raw grant through consumption, denial, register clearing and a byte write."""
    copy = dialect.encode("cmove", [31, 14], 0)
    store = dialect.encode("sb", [9, 0, 31], 0)
    return [
        "Require Import packet_storage_reader packet_storage_owner packet_storage_cleanup.",
        "Module StoredOwner.",
        "Import PacketStorageReader PacketStorageOwner.",
        "Definition incoming := S.state F.base",
        "  (fun r => K.slot (K.V.register (bank state r))) (memory state) (fun _ => true) [] false.",
        "Definition reply changes := S.state F.base (fun _ => None)",
        "  (changes ++ S.bytes incoming) (fun _ => true) [] false.",
        "Definition readback code edits := snd (R.replay code 32 (caller incoming (reply edits))).",
        "Definition full := readback reader [].",
        "Definition empty := readback reader [(C.frame+144,Some 0); (C.frame+168,Some 0)].",
        "Definition refused := readback reader [(C.frame+136,Some 0)].",
        "Example reads : map (PacketStorageReader.lookup full) [0;1;2;3;4] =",
        "  [Some 16; Some 32; Some 48; Some 64; None] /\\",
        "  PacketStorageReader.lookup empty 0 = None /\\ PacketStorageReader.lookup refused 0 = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition grant_word rights := packed (C.Data (C.frame+68) (C.frame+68) (C.frame+72) rights).",
        "Example recover : S.registers full 14 = Some (true,grant_word 2) /\\",
        "  S.registers empty 14 = None /\\ S.registers empty 15 = Some (false,1) /\\",
        "  S.registers refused 14 = None /\\ S.registers refused 15 = Some (false,0).",
        "Proof. vm_compute. repeat split. Qed.",
        f"Definition attempt p := R.replay [{copy};{store}] 2 (isolate p 42).",
        f"Example no_store : snd (fst (attempt full)) = R.Refused {store} /\\",
        "  S.registers (snd (attempt full)) 31 = Some (true,grant_word 2) /\\",
        "  S.marks (snd (attempt full)) ((C.frame+68)/8) = true /\\",
        "  B.last_write (S.bytes (snd (attempt (readback writable [])))) (C.frame+68) = Some 42.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition cleared n := snd (R.replay W.wipe n (gate (snd (attempt full)))).",
        "Example last_slot : S.registers (cleared 30) 31 = Some (true,grant_word 2) /\\",
        "  S.registers (cleared 31) 31 = Some (false,0).",
        "Proof. vm_compute. now split. Qed.",
        "Module Cleanup := PacketStorageCleanup.",
        "Definition split_close quanta := Cleanup.publish quanta (snd (attempt full)).",
        "Example short_close : split_close [0%nat;14%nat;0%nat;16%nat] = None /\\",
        "  split_close [32%nat] = None /\\",
        "  option_map (fun t => S.registers t 31) (split_close [30%nat;0%nat;1%nat]) = Some (Some (false,0)).",
        "Proof. vm_compute. repeat split. Qed.",
        f"Example split_store : Cleanup.slices [{copy};{store}] [1%nat;1%nat;9%nat] (isolate full 42) =",
        "  attempt full.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition write code p index := let ptr := snd (R.replay code 6 (restore incoming p index)) in",
        "  option_map (fun result => let next := snd result in",
        "    (B.last_write (S.bytes next) (C.frame+71),S.marks next ((C.frame+71)/8),",
        "     S.marks next ((C.frame+72)/8))) (S.step (writer ptr 255) O.store).",
        "Example recover_owner : write owner full 7 = None /\\ write owner empty 7 = None /\\",
        "  write unlocked empty 7 = Some (Some 255,false,true) /\\",
        "  write owner refused 7 = Some (Some 255,false,true) /\\",
        "  write owner (cleared 31) 7 = Some (Some 255,false,true) /\\ write owner (cleared 31) 8 = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "End StoredOwner.",
    ]


def _handoff() -> list[str]:
    return [
        "Require Import packet_abi packet_handoff.",
        "Module J := PacketHandoff.",
        "Example footprint : J.footprint reader owner fixture call_args destination = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Definition sample e := PacketABI.allowed call_args e.",
        "Example forbidden_access : sample (Load (C.frame+136) 8 0 1) = true /\\",
        "  sample (Load (C.frame+136) 8 1 1) = false /\\",
        "  sample (Store (C.frame+136) 8 0 1) = false /\\",
        "  sample (Load (C.frame+264) 16 0 1) = false.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition edit q v := PacketPrivacy.install ((C.frame+q,Some v) :: memory state)",
        "  (fun _ => C.Link 42) state.",
        "Definition inspect_again w := match inspect reader (J.resume fixture w) with",
        "  | Some (_,t) => Some (O.status t,lookup t 0,tags t 0) | _ => None end.",
        "Example retained : inspect_again (edit 42 255) = Some (Some true,Some 16,C.Link 42) /\\",
        "  inspect_again (edit 68 255) = Some (Some true,Some 255,C.Link 42) /\\",
        "  inspect_again (edit 184 1) = None /\\",
        "  O.ready owner (J.resume fixture (edit 42 255)) call_args destination = true /\\",
        "  O.ready owner (J.resume fixture (edit 192 65)) call_args destination = false.",
        "Proof. vm_compute. repeat split. Qed.",
        "Require Import packet_session packet_dispatch.",
        "Module Sessions := PacketSession.",
        "Definition session_budget := Sessions.budget 2 1 1.",
        "Definition old := PacketDispatch.handle 1 0.",
        "Definition fresh := PacketDispatch.handle 2 0.",
        "Definition acquire previous byte := Sessions.publish reader session_budget previous 0",
        "  (J.resume fixture (edit 42 byte)).",
        "Definition first_bank := snd (acquire Sessions.initial 255).",
        "Definition close_bank s h := Sessions.advance reader session_budget s (Sessions.Ask h PacketDispatch.Close).",
        "Definition empty_bank := snd (close_bank first_bank old).",
        "Definition next_bank := snd (acquire empty_bank 1).",
        "Example attempts : Sessions.ready session_budget first_bank = false /\\",
        "  Sessions.ready session_budget empty_bank = true /\\",
        "  fst (close_bank next_bank old) = None /\\",
        "  fst (close_bank next_bank fresh) = Some (Sessions.Answer PacketDispatch.Closed) /\\",
        "  fst (close_bank (snd (acquire Sessions.initial 1)) old) = Some (Sessions.Answer PacketDispatch.Closed).",
        "Proof. vm_compute. repeat split. Qed.",
    ]


def _dispatch() -> list[str]:
    copy = dialect.encode("cmove", [31, 14], 0)
    read = dialect.encode("lbu", [7, 0, 31], 0)
    write = dialect.encode("sb", [9, 0, 14], 0)
    return [
        "Require Import packet_dispatch.",
        "Module T := PacketDispatch.",
        "Definition cfg := T.limits 17 2 3.",
        "Definition ticket := T.handle 17.",
        f"Definition consumer := T.Resume [{copy}; {read}].",
        f"Definition denied := T.Resume [{write}].",
        "Definition grant := C.Data (C.frame+68) (C.frame+68) (C.frame+72) 2.",
        "Definition trusted changes := machine F.base (fun r => match r with",
        "  | 14 => grant | 15 => C.Scalar 1 | _ => C.Unknown end)",
        "  (changes ++ published) (fun _ => C.Unknown) [] false.",
        "Definition events := [(ticket 0,T.Share 7); (ticket 0,consumer); (ticket 1,denied);",
        "  (ticket 1,T.Share 4); (T.handle 16 1,T.Close); (ticket 1,T.Close);",
        "  (ticket 0,T.Share 9); (ticket 1,consumer); (ticket 0,consumer); (ticket 2,T.Close);",
        "  (ticket 0,T.Share 5); (ticket 0,T.Close); (ticket 0,T.Share 0); (ticket 0,T.Close)].",
        "Definition observed changes := option_map (fun b => T.replies cfg b events)",
        "  (T.begin cfg (trusted changes) 0).",
        "Example schedule : observed [] = Some [Some (T.Issued (ticket 1));",
        f"  Some (T.Executed (retired F.base {copy} [Register 31 1 (packed grant)]));",
        "  None; None; None; Some T.Closed; Some (T.Issued (ticket 2)); None;",
        f"  Some (T.Executed (retired (F.base+4) {read} [Load (C.frame+68) 1 0 16; Register 7 0 16]));",
        "  Some T.Closed; None; Some T.Closed; None; None].",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example private_bytes : observed [] = observed [(C.frame+67,Some 19); (C.frame+72,Some 20)] /\\",
        "  observed [] <> observed [(C.frame+68,Some 19)].",
        "Proof. vm_compute. split; [reflexivity|discriminate]. Qed.",
        "Definition gate requests := option_map (fun b => let t := T.history cfg b requests in",
        "  (O.status (T.latch t), V.zero (T.latch t), T.delta t)) (T.begin cfg (trusted []) 0).",
        "Example ownership : gate (firstn 6 events) = Some (Some true,false,PacketCaller.returned) /\\",
        "  gate (firstn 8 events) = Some (Some true,false,D.state [2%nat;0%nat]) /\\",
        "  gate events = Some (Some false,true,PacketCaller.restored).",
        "Proof. vm_compute. repeat split. Qed.",
        "Example capacity : T.begin (T.limits 17 0 3) (trusted []) 0 = None /\\",
        "  T.begin (T.limits 17 2 0) (trusted []) 0 = None.",
        "Proof. vm_compute. repeat split. Qed.",
    ]


def _packed_dispatch() -> list[str]:
    return [
        "Require Import packet_storage_dispatch packet_storage_sharing packet_storage_switch.",
        "Module PackedSchedule.",
        "Import PacketStorageReader StoredOwner.",
        "Module P := PacketStorageDispatch.",
        "Definition cuts := [0%nat;5%nat;14%nat;0%nat;12%nat].",
        "Definition planned := map (fun pair => (cuts,fst pair,snd pair)) events.",
        "Definition play src plan := option_map (fun b => P.dispatch cfg b plan) (P.begin cfg src 0).",
        "Definition replies src := option_map fst (play src planned).",
        "Example same_replies : replies full = observed [] /\\ replies refused = None /\\",
        "  P.begin cfg full (2^64) = None /\\ P.begin (T.limits 17 0 1) full 0 = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition edit offset := P.replace_data full ((C.frame+offset,Some 99) :: S.bytes full)",
        "  (fun _ => false).",
        "Example independent : replies (edit 67) = replies full /\\ replies (edit 68) <> replies full.",
        "Proof. vm_compute. split; [reflexivity|discriminate]. Qed.",
        "Definition close (n : nat) id := ([n],ticket id,T.Close).",
        "Definition decisions src plan := option_map (fun pair => let t := snd pair in",
        "  (fst pair,map fst (P.active t),StoredOwner.write owner (P.latch t) 7)) (play src plan).",
        "Definition early := [(cuts,ticket 0,T.Share (2^64)); (cuts,ticket 0,T.Share 0);",
        "  close 31 0; close 31 0; close 30 1; close 32 1].",
        "Definition denied_replies := [None;Some (T.Issued (ticket 1));Some T.Closed;None;None;None].",
        "Example still_locked : decisions full early = Some (denied_replies,[1%nat],None) /\\",
        "  decisions empty early = Some (denied_replies,[1%nat],None) /\\",
        "  decisions full (early ++ [close 31 1;close 31 1]) =",
        "    Some (denied_replies ++ [Some T.Closed;None],[],Some (Some 255,false,true)).",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition sweep order := match play full (firstn 3 planned) with",
        "  | Some (_,b) => option_map (fun last => (map fst (P.active last),",
        "      StoredOwner.write owner (P.latch last) 7))",
        "      (PacketStorageSharing.drain cfg (fun k => if Nat.eqb k 0 then cuts else [30%nat;1%nat]) b order)",
        "  | None => None end.",
        "Example any_order : sweep [0%nat;1%nat] = Some ([],Some (Some 255,false,true)) /\\",
        "  sweep [1%nat;0%nat] = sweep [0%nat;1%nat] /\\ sweep [0%nat] = Some ([1%nat],None) /\\",
        "  sweep [0%nat;0%nat] = None /\\ sweep [2%nat;1%nat] = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Module Switch := PacketStorageSwitch.",
        "Definition resumed := option_map (fun b => Switch.batches cfg b",
        "  [firstn 2 planned; []; firstn 5 (skipn 2 planned); []; skipn 7 planned]) (P.begin cfg full 0).",
        "Example pause_after_copy : option_map fst resumed = observed [] /\\",
        "  option_map (fun pair => StoredOwner.write owner (P.latch (snd pair)) 7) resumed =",
        "    Some (Some (Some 255,false,true)).",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition saved := Switch.save (snd (attempt full)).",
        "Definition reload slots := Switch.restore full",
        "  (Switch.slot (Switch.address saved) slots (Switch.returns_to saved) (Switch.halted saved)).",
        "Definition try_load slots := match consumer with",
        "  | T.Resume text => option_map (fun pair => S.registers (snd pair) 7)",
        "      (S.step (reload slots) (nth 1 text 0)) | _ => None end.",
        "Example lost_tag : let first := firstn 31 (Switch.words saved) in",
        "  try_load (Switch.words saved) = Some (Some (false,16)) /\\ try_load first = None /\\",
        "  try_load (first ++ [Some (false,StoredOwner.grant_word 2)]) = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "End PackedSchedule.",
    ]


def _sessions() -> list[str]:
    # Link independent return stubs for the [session oracle](../toolchain/packet_execution.py#_session).
    # Each store comes from the frozen ABI fixture. The expected loads come from the input packet.
    statements = [
        "Require Import packet_session.",
        "Module LinkedPacket.",
        "Definition image_truncated := bad.",
    ]
    for name, case in packet_protected.SCENARIOS.items():
        writes = [
            f"li x5, {value}\n    sb x5, {offset}(c{register})"
            for register, start, data in ((10, 64, bytes.fromhex(case.after)), (11, 0, case.result_bytes()))
            for offset, value in enumerate(data, start)
        ]
        stub = _assembly().replace("call ComputePacketChecksum\n    call CopyPacketToDst", "\n    ".join(writes))
        image = packet_flow.project(packet_protected._history_image(name, stub)[1])
        statements.append(f"Definition image_{name.replace('-', '_')} := {packet_flow._layout(image)}.")
    statements.append("End LinkedPacket.")
    statements.extend(packet_execution._session())
    return statements


def _guard() -> list[str]:
    # Different argument addresses and tag store from the [compiled caller](../toolchain/packet_protected.py).
    # The last argument reaches the comparison with each earlier extent already checked.
    return [
        "Require Import packet_guard_execution packet_sentry packet_sentry_switch packet_startup packet_roundtrip.",
        *packet_execution._sentry("fixture", "good"),
        "Definition from_image i := match C.run i with",
        "  | Some (a, _) => a | None => B.control_args end.",
        *packet_execution._bootstrap("fixture", "good", "(from_image good)"),
        *packet_execution._bootstrap("short", "bad", "(from_image bad)"),
        "Definition alien pkt := machine (guard good) (fun q => match q with",
        "  | 0 => C.Scalar 0 | 1 => C.Link (resume good)",
        "  | 10 => C.Data 16 16 152 6 | 11 => C.Data 152 152 208 6",
        "  | 12 => C.Data 208 208 248 6 | 13 => pkt | _ => C.Sentry 77 end)",
        "  [] (fun _ => C.Link 42) [resume good; 256] false.",
        "Definition admitted := C.Data 248 248 288 2.",
        "Example supplied : PacketGuardExecution.starts good (alien admitted) (C.E.valid_entry_args 16) [256].",
        "Proof. repeat split; destruct a; reflexivity. Qed.",
        "Definition arrives pkt stop := match run (linked good) stop 70 (alien pkt) with",
        "  | Some (rows, t) => Some (length rows, transfers rows, bank t 10, returns t, tags t 0)",
        "  | None => None end.",
        "Definition refused_at pkt n := arrives pkt (resume good) =",
        "  Some (n, [], C.Scalar 1, [256], C.Link 42).",
        "Example authorized : arrives admitted (raw good) =",
        "  Some (68%nat, [], C.Data 16 16 152 6, [resume good; 256], C.Link 42).",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example guard_neighbors :",
        "  refused_at (C.Scalar (packed admitted)) 54%nat /\\",
        "  refused_at (C.Sentry 248) 56%nat /\\",
        "  refused_at (C.Link 248) 56%nat /\\",
        "  refused_at (C.Data 248 249 288 2) 59%nat /\\",
        "  refused_at (C.Data 249 249 289 2) 61%nat /\\",
        "  refused_at (C.Data 248 248 280 2) 64%nat /\\",
        "  refused_at (C.Data 248 248 288 6) 67%nat /\\",
        "  refused_at (C.Data 240 240 280 2) 68%nat.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition displaced := layout (before good) (after good) (component good) (raw good + 2^20).",
        "Example too_far : PacketGuardExecution.check displaced = false. Proof. vm_compute. reflexivity. Qed.",
        "Definition wrap := layout (before good) (after good ++ repeat 0x13 512)",
        "  (component good) (raw good + 2048).",
        "Example offset_wrap : PacketGuardExecution.check wrap = true /\\ PacketSentry.check wrap = false.",
        "Proof. vm_compute. split; reflexivity. Qed.",
        "Definition calling pkt stores := machine (site good) (replace (bank (alien pkt)) 1 (C.Link 256))",
        "  stores (tags (alien pkt)) [256] false.",
        "Definition reached pkt stop stores := match run (linked good) stop 74 (calling pkt stores) with",
        "  | Some (rows, t) => Some (length rows, transfers rows, bank t 1, bank t 14, returns t,",
        "      B.decode_descriptor (memory t) 248 false)",
        "  | None => None end.",
        "Example entry_fields :",
        "  reached admitted (raw good) B.short_stores = Some (72%nat, [], C.Link (resume good),",
        "    C.Sentry (guard good), [resume good; 256], Some B.control_short_pkt) /\\",
        "  reached admitted (raw good) ((283, None) :: B.short_stores) = Some (72%nat, [],",
        "    C.Link (resume good), C.Sentry (guard good), [resume good; 256], None) /\\",
        "  reached (C.Data 248 248 280 2) (resume good) [] = Some (68%nat, [], C.Link (resume good),",
        "    C.Sentry (guard good), [256], None).",
        "Proof. vm_compute. repeat split. Qed.",
    ]


def _startup(image: packet_flow.Projection) -> list[str]:
    # Remove only the last permission store or one packet byte. Both
    # still pass the bound checks. A premature load of an initialized
    # field instead violates the write-only setup policy.
    def changed(store: str, offset: int, op: str, operands: list[int]) -> str:
        word = dialect.encode(store, [5, offset, 2], 0)
        pc = asm.TEXT_BASE + 4 * image.words.index(word)
        return packet_flow._layout(_mutate(image, pc, op, operands))

    return [
        f"Definition lost_field := {changed('sw', 264, 'addi', [0, 0, 0])}.",
        f"Definition lost_data := {changed('sb', 128, 'addi', [0, 0, 0])}.",
        f"Definition premature := {changed('sw', 264, 'lw', [5, 260, 2])}.",
        "Module U := PacketStartup.",
        "Definition prepared i := let a := from_image good in",
        "  match U.before i a with Some m => U.R.prepare a m | None => None end.",
        "Example initialized_spans : prepared good = Some (B.L.span 64 64 8, B.L.span 128 128 8).",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example incomplete : U.witness lost_field = U.witness good /\\ prepared lost_field = None /\\",
        "  U.witness lost_data = U.witness good /\\ prepared lost_data = None /\\",
        "  U.before lost_field (from_image good) <> None /\\ U.before lost_data (from_image good) <> None.",
        "Proof. vm_compute. repeat split; discriminate. Qed.",
        "Example pre_guard_read : U.before premature (from_image good) <> None /\\ U.witness premature = None.",
        "Proof. vm_compute. split; [discriminate|reflexivity]. Qed.",
        "Definition truncated_log := match project bad false with Some r => rows r | _ => [] end.",
        "Definition truncated_mem := match C.run bad with Some (_,m) => m | _ => [] end.",
        "Example untrusted : U.refused bad truncated_log (from_image bad) truncated_mem.",
        "Proof. apply U.refusal; vm_compute; reflexivity. Qed.",
        "Require Import packet_storage_call.",
        "Example denied_words : PacketStorageCall.denied bad truncated_log (from_image bad) truncated_mem.",
        "Proof. exact (PacketStorageCall.refusal _ _ _ _ untrusted). Qed.",
        "Module EntryWords.",
        "Import PacketStorage PacketStorageReplay.",
        "Definition initial := reset Encoded.regs [] (fun _ => true).",
        "Definition delivered i := match evaluate i true with",
        "  | Some p => snd (replay (F.linked i) (length (PacketExecution.prefix p ++ PacketExecution.checks p)) initial)",
        "  | None => initial end.",
        "Example raw_registers : address (delivered good) = F.raw good /\\",
        "  PacketStorageCall.arguments (delivered good) (from_image good).",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition fields i := U.R.prepare (from_image good) (bytes (delivered i)).",
        "Example missing_word : fields good <> None /\\ fields lost_field = None /\\",
        "  PacketStorageCall.arguments (delivered lost_field) (from_image good).",
        "Proof. vm_compute. repeat split; discriminate. Qed.",
        "End EntryWords.",
    ]


def _roundtrip() -> list[str]:
    return [
        "Require Import packet_authored_core.",
        "Import PacketAuthoredCore.",
        "Local Open Scope N_scope.",
        "Module Trip := PacketRoundtrip.",
        "Definition call_args := from_image good.",
        "Definition accepted := ExitAccepted 4.",
        "Definition destination := B.L.span 64 64 8.",
        "Definition fields := Trip.Q.fields call_args destination accepted.",
        "Definition result := H.P.publish call_args [] destination accepted.",
        "Lemma correct : fields result.",
        "Proof. apply H.P.published_fields. vm_compute. repeat split; reflexivity || discriminate. Qed.",
        "Example old_output old : fields (result ++ old).",
        "Proof. assert (same : U.includes call_args result (result ++ old)).",
        "  { intros q value _ defined. now apply PacketResidue.byte. }",
        "  exact (proj1 (Trip.result_fields _ _ _ same _ _ correct)). Qed.",
        "Example clobbered_permission : ~ fields ((C.frame+184, Some 1) :: result).",
        "Proof. intros [values _]. specialize (values (B.L.ResultViewField B.L.WritePermissionField)).",
        "  vm_compute in values. discriminate. Qed.",
        "Example clobbered_payload : ~ U.includes call_args published ((C.frame+68,None) :: published).",
        "Proof. intro preserved. specialize (preserved (C.frame+68) 16 eq_refl eq_refl).",
        "  vm_compute in preserved. discriminate. Qed.",
    ]


def _schedule() -> list[str]:
    """Put two callbacks at entry and a third at return. Only the first writes the external byte."""
    store = dialect.encode("sb", [6, 0, 5], 0)
    read = dialect.encode("lbu", [7, 0, 5], 0)
    linked = dialect.encode("addi", [7, 0, 13], 0)
    return [
        "Require Import packet_schedule packet_callback_order packet_registers packet_scrub.",
        "Module ScheduledControls.",
        "Import PacketCallbackOrder PacketSchedule.",
        "Definition before hidden := machine F.base (fun _ => C.Scalar 0)",
        "  [(4096, Some 7); (C.stack, Some hidden)] (fun _ => C.Unknown) [] false.",
        "Definition regs r := if r =? 5 then C.Data 4096 4096 4104 6",
        "  else if r =? 6 then C.Scalar 42 else C.Scalar 0.",
        f"Definition put := call regs [] [{store}] [retired F.base {store} [Store 4096 1 0 42]].",
        f"Definition get waiting value := call regs waiting [{read}]",
        f"  [retired F.base {read} [Load 4096 1 0 value; Register 7 0 value]].",
        "Definition blocked := [[C.E.mkCapArg 1 0 C.stack C.stack 8 2]].",
        "Definition plan := [(0%nat,put); (0%nat,get [] 42); (1%nat,get [] 42)].",
        "Definition observe h p := option_map (fun s => bank s 7) (check 1 (before h) p).",
        "Definition near q := call (replace regs 5 (C.Data q q (q+1) 6)) []",
        f"  [{store}] [retired F.base {store} [Store q 1 0 42]].",
        "Definition isolated_plan q := option_map (fun s => bank s 6)",
        "  (PacketVerdict.check_plan 1 (before 77) [(1%nat,near q)]).",
        "Example protect_verdict : observe 77 [(1%nat,near (host + 7))] <> None /\\",
        "  isolated_plan (host - 1) = Some (C.Scalar 42) /\\ isolated_plan host = None /\\",
        "  isolated_plan (host + 7) = None /\\ isolated_plan (host + 8) = Some (C.Scalar 42).",
        "Proof. vm_compute. repeat split; discriminate. Qed.",
        "Example repeated : observe 77 plan = Some (C.Scalar 42) /\\ observe 78 plan = Some (C.Scalar 42) /\\",
        "  observe 77 (rev plan) = None /\\ observe 77 (tl plan) = None /\\",
        "  observe 77 [(1%nat,put); (0%nat,get [] 7)] = None /\\",
        "  observe 77 [(1%nat,put); (1%nat,get [] 42)] = None /\\",
        "  observe 77 [(1%nat,put); (0%nat,get blocked 42)] = None.",
        "Proof. vm_compute. repeat split. Qed.",
        "Definition across n m value := option_map (fun s => bank s 7)",
        "  (both (before 77) n m [(1%nat,put)] [(0%nat,get [] value); (2%nat,get [] value)]).",
        "Example boundary : across 1 2 42 = Some (C.Scalar 42) /\\ across 1 2 7 = None /\\",
        "  across 0 3 42 = None /\\ across 2 1 42 = None /\\",
        "  observe 77 [(0%nat,get [] 7)] = Some (C.Scalar 7).",
        "Proof. vm_compute. repeat split. Qed.",
        f"Definition program := [{linked}].",
        f"Definition rows := [retired F.base {linked} [Register 7 0 13]].",
        "Example switched : exists log v, visit program plan (before 77) rows log v /\\",
        "  length log = 373%nat /\\ bank v 7 = C.Scalar 13 /\\ PacketScrub.blank v /\\",
        "  B.last_write (memory v) 4096 = Some 42.",
        "Proof.",
        "  set (last := machine (F.base+4) (replace (bank (before 77)) 7 (C.Scalar 13))",
        "    (memory (before 77)) (tags (before 77)) [] false).",
        "  assert (ran : Steps program (before 77) rows last).",
        "  { unfold rows. econstructor; [reflexivity|reflexivity|reflexivity|constructor]. }",
        "  assert (ok : PacketRegisters.legal (before 77)) by (split; [reflexivity|intros; reflexivity]).",
        "  assert (outside : P.external (before 77) (before 77)) by (intros; now split).",
        "  pose proof (scheduled _ _ _ _ (fun v => bank v 7 = C.Scalar 13) ok ran (Forall_nil _)",
        "    (fun v aligned => I.registers _ _ aligned 7 eq_refl)) as policy.",
        "  destruct (decision _ _ _ _ policy plan _ outside) as [exists_run every].",
        "  assert (admitted : exists y, check (length rows) (before 77) plan = Some y) by",
        "    (vm_compute; eexists; reflexivity).",
        "  destruct (proj1 exists_run admitted) as [seen [log [v [count actual]]]].",
        "  destruct (every _ _ _ count actual) as [-> [cost [cleaned [answer [y [verify kept]]]]]].",
        "  exists log,v. split; [exact actual|]. split; [exact cost|]. split; [exact answer|].",
        "  split; [apply cleaned; left; discriminate|].",
        "  rewrite <- (proj1 (kept 4096 (or_introl eq_refl))).",
        "  vm_compute in verify. injection verify as <-. reflexivity.",
        "Qed.",
        "Require Import packet_progress packet_transport.",
        "Module Run := PacketProgress.",
        "Definition clock := Run.phase program plan 1 (before 77) (@Run.Return Machine).",
        "Fixpoint advance n (state : Run.Execution Machine) :=",
        "  match n, state with S k, Run.Retire _ next => advance k (next tt) | _,_ => state end.",
        "Definition next_effect n := match advance n clock with",
        "  | Run.Retire row _ => effects row | _ => [] end.",
        "Example save_then_store : next_effect 61 = [Store 4096 1 0 42] /\\",
        "  next_effect 185 = [Load 4096 1 0 42; Register 7 0 42] /\\",
        "  next_effect 248 = [Register 7 0 13] /\\",
        "  next_effect 310 = [Load 4096 1 0 42; Register 7 0 42].",
        "Proof. vm_compute. repeat split. Qed.",
        "Example last_scrub : match advance 372 clock with",
        "  | Run.Retire _ next => match next tt with",
        "    | Run.Return v => bank v 7 = C.Scalar 13 /\\ B.last_write (memory v) 4096 = Some 42",
        "    | _ => False end | _ => False end.",
        "Proof. vm_compute. now split. Qed.",
        "Example reserve : Run.phase program [(2%nat,put)] 1 (before 77) (@Run.Return Machine) = Run.Fault.",
        "Proof. reflexivity. Qed.",
        "Example no_code : Run.phase [] [] 1 (before 77) (@Run.Return Machine) = Run.Fault.",
        "Proof. reflexivity. Qed.",
        "Example pause_anywhere : exists log v, length log = 373%nat /\\ Run.guaranteed clock log v.",
        "Proof. destruct switched as [log [v [path [size _]]]]. exists log,v. split; [exact size|].",
        "  apply Run.progress. exact (Run.replay _ _ _ _ _ _ path (@Run.Return Machine)). Qed.",
        "Module Tgt := PacketTransport.",
        "Example five_extra : exists log v, length log = 373%nat /\\",
        "  Tgt.total Tgt.Tick Tgt.result snd (clock,5%nat) log v /\\",
        "  ~ Tgt.total Tgt.looping Tgt.result snd (clock,5%nat) log v /\\",
        "  ~ Tgt.total Tgt.abort Tgt.result snd (clock,5%nat) log v.",
        "Proof.",
        "  destruct pause_anywhere as [log [v [count good]]]. exists log,v.",
        "  split; [exact count|]. split; [now apply Tgt.delayed|].",
        "  exact (conj (proj2 (Tgt.divergent _ _ _ _ good)) (proj2 (Tgt.aborted _ _ _ _ good))).",
        "Qed.",
        "Example extra_at_cut : exists row next, clock = Run.Retire row next /\\",
        "  Tgt.Path Tgt.Tick (clock,5%nat) 2 [row] (next tt,4%nat).",
        "Proof. vm_compute. do 2 eexists. split; [reflexivity|].",
        "  eapply Tgt.Via with (event:=None); [constructor|].",
        "  eapply Tgt.Via with (event:=Some _) (rest:=[]); constructor. Qed.",
        "End ScheduledControls.",
    ]


def _kernel() -> None:
    # The [caller](../toolchain/packet_protected.py#assembly) checks only
    # status and error. The independent oracle below also checks overwritten
    # data, the load value, and the exact order of the result stores.
    stub = _assembly().replace("call ComputePacketChecksum\n    call CopyPacketToDst", """
    lbu x7, 0(c13)
    sb x7, 64(c10)
    sb x0, 64(c10)
    addi x6, x0, 1
    sw x6, 0(c11)
    sw x0, 4(c11)""")
    image = packet_flow.project(packet_protected._history_image("full", stub)[1])
    truncated = packet_flow.project(packet_protected._history_image("truncated", stub)[1])
    first = image.procedures[9][0] + 16
    statements = [
        "From Stdlib Require Import Lists.List NArith.NArith.",
        "Require Import packet_steps packet_execution packet_image_flow packet_history packet_residue.",
        "Require Import packet_scratch.",
        "Import ListNotations PacketSteps PacketExecution PacketImageFlow.",
        "Local Open Scope N_scope.",
        "Definition outcome i entered := option_map events (project i entered).",
        f"Definition good := {packet_flow._layout(image)}.",
        f"Definition bad := {packet_flow._layout(truncated)}.",
        "Definition expected byte := Some ([PacketHistory.Read (C.frame + 232) 128;",
        "  PacketHistory.Write (C.frame + 64) byte; PacketHistory.Write (C.frame + 64) 0] ++",
        "  expand PacketHistory.Write (C.frame + 136) 4 1 ++ expand PacketHistory.Write (C.frame + 140) 4 0).",
        "Example baseline : outcome good true = expected 128. Proof. vm_compute. reflexivity. Qed.",
        "Module ProgressControl.",
        "Import PacketResidue.",
        "Example returned : exists p, evaluate good true = Some p /\\ stopped (final p) = true.",
        "Proof. vm_compute. eexists. split; reflexivity. Qed.",
        "Example same_image : exists log last, total (linked good) start log last /\\",
        "  may_abort (linked good) start log (Some last) /\\",
        "  ~ total_for (linked good) (may_abort (linked good) start) log last.",
        "Proof.",
        "  destruct returned as [p [path done]].",
        "  destruct (evaluated _ _ _ path) as (_ & _ & _ & _ & _ & _ & _ & _ & ran).",
        "  pose proof (progress _ _ _ _ ran done) as complete.",
        "  destruct (abort_control _ _ _ _ complete) as [_ [[still_returns _] rejected]].",
        "  exists (transcript p), (final p). now split; auto.",
        "Qed.",
        "End ProgressControl.",
        "Definition initial_effect := option_map (fun r => firstn 1 (rows r)) (project good true).",
        "Example root : initial_effect = Some [retired F.base 0xfea0825b [Register 4 1 0xc800000000000000]].",
        "Proof. vm_compute. reflexivity. Qed.",
        "Example refusal : outcome bad false = Some []. Proof. vm_compute. reflexivity. Qed.",
        "Example wrong_path : outcome bad true = None. Proof. vm_compute. reflexivity. Qed.",
        "Example spills : let store := PacketHistory.Write C.stack 1 in",
        "  let load := PacketHistory.Read C.stack in",
        "  PacketScratch.initialized [] [store; load 1] = true /\\",
        "  PacketScratch.initialized [] [load 1; store] = false /\\",
        "  PacketScratch.initialized [] [store; load 0] = false.",
        "Proof. repeat split. Qed.",
        "Definition prior byte := PacketResidue.previous (fun _ => C.Scalar 42)",
        "  [(C.frame + 268, Some byte)] (fun _ => C.Link 0).",
        "Definition resume_with i byte := match run (linked i) (resume i) 2000 (prior byte) with",
        "  | Some (_, s) => bank s 7 | None => C.Unknown end.",
        "Example prior_ignored : resume_with good 71 = C.Scalar 128 /\\ resume_with good 72 = C.Scalar 128.",
        "Proof. vm_compute. split; reflexivity. Qed.",
    ]
    for name, pc, op, operands, expected in (
        ("transient", first + 4, "sb", [0, 64, 10], "expected 0"),
        ("permission", first + 4, "sb", [7, 0, 13], "None"),
        ("uninitialized", first, "lbu", [7, 36, 13], "None"),
        ("out_of_bounds", first, "lbu", [7, 40, 13], "None"),
        ("misaligned", first, "lw", [7, 1, 13], "None"),
        ("missing_tag", first + 4, "sb", [0, 8, 2], "None"),
        ("wrong_link", first + 4, "sc", [2, 8, 2], "None"),
        ("host_failure", first + 16, "sw", [0, 0, 11], "None"),
    ):
        changed = _mutate(image, pc, op, operands)
        statements.extend((
            f"Example {name} : outcome ({packet_flow._layout(changed)}) true = {expected}.",
            "Proof. vm_compute. reflexivity. Qed.",
        ))
        if name == "uninitialized":
            statements.extend((
                f"Definition depends := {packet_flow._layout(changed)}.",
                "Example stale_byte : resume_with depends 71 <> resume_with depends 72.",
                "Proof. vm_compute. discriminate. Qed.",
            ))

    with temporary_directory(prefix="packet-execution-") as path:
        units = packet_history._proof_units(TOOLS.parent, b"", b"")[:-2]
        known = {name for name, _ in units}
        units.extend((name, data) for name, data in packet_flow._units(TOOLS.parent, b"")[:-1] if name not in known)
        units.extend((name, (TOOLS / "rocq" / name).read_bytes()) for name in (
            "packet_caller_words.v", "packet_caller_projection.v", "packet_steps.v", "packet_execution.v",
            "packet_residue.v", "packet_view.v", "packet_scratch.v", "packet_capability_bits.v",
            "packet_storage.v", "packet_storage_replay.v", "packet_observation.v", "packet_consumer.v",
            "packet_privacy.v", "packet_revocation.v", "packet_owner.v", "packet_readers.v", "packet_dispatch.v",
            "packet_session.v", "packet_guard_execution.v", "packet_sentry.v",
            "packet_caller_switch.v", "packet_registers.v", "packet_scrub.v", "packet_callback.v",
            "packet_callback_privacy.v", "packet_callback_context.v", "packet_interruption.v",
            "packet_sentry_switch.v", "packet_startup.v", "packet_roundtrip.v", "packet_storage_call.v",
            "packet_abi.v", "packet_handoff.v",
            "packet_storage_reader.v", "packet_storage_owner.v", "packet_storage_cleanup.v",
            "packet_storage_dispatch.v", "packet_storage_sharing.v", "packet_storage_switch.v",
            "packet_restart.v", "packet_callback_order.v", "packet_schedule.v", "packet_progress.v",
            "packet_transport.v", "packet_control.v", "packet_resumed_control.v",
            "packet_physical_stack.v", "packet_verdict.v",
        ))
        statements.extend([
            "Require Import packet_observation.",
            "Module Visited.",
            "Definition loop := [retired F.base 0 []; retired (F.base+8) 0 []; retired F.base 0 []].",
            "Example exact : PacketObservation.coverage [0;0;0;0] loop = [2;0;1;0].",
            "Proof. vm_compute. reflexivity. Qed.",
            "Example changed : PacketObservation.coverage [0;0;0;0] loop <> [1;0;2;0].",
            "Proof. vm_compute. discriminate. Qed.",
            "Definition state := fold_left (PacketObservation.update 4 513)",
            "  [Register 4 1 0xc800000000000000; Store 4104 8 1 33; Store 4111 1 0 0; Load 4104 8 0 33]",
            "  (None, C.Unknown, false).",
            "Example tag_clear : state = (Some (1,0xc800000000000000),C.Data 0 0 (2^36) 255,false).",
            "Proof. vm_compute. reflexivity. Qed.",
            "End Visited.",
        ])
        statements.extend(_storage())
        statements.extend(_guard())
        statements.extend([
            "Require Import packet_control packet_frame_bound packet_frame_integrity.",
            "Require Import packet_resumed_control packet_physical_stack packet_verdict.",
            "Module FlowControls.",
            "Import PacketFrameBound.",
            f"Definition regions := {packet_flow._frames(image)}.",
            "Lemma image_checks : PacketFrameIntegrity.checked good regions 560 = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            "Definition evidence := PacketFrameIntegrity.checked_components _ _ _ image_checks.",
            *packet_execution._control("fixture", "good", "(from_image good)", "regions", "evidence", entered=True),
            "Definition count i entered := match evaluate i entered with",
            "  | Some p => Nat.pred (length (transcript p)) | None => O end.",
            *packet_execution._physical("fixture", "good", "regions", "count good true"),
            f"Definition refusal_regions := {packet_flow._frames(truncated)}.",
            *packet_execution._physical("denied", "bad", "refusal_regions", "count bad false"),
            "Definition audit i n := PacketPhysicalStack.audit (F.linked i) regions 560 n PacketSteps.start.",
            "Example short : audit good (Nat.pred (count good true)) = false.",
            "Proof. vm_compute. reflexivity. Qed.",
            "Example refused_prefix : PacketResumedControl.check bad false = true /\\",
            "  PacketResumedControl.check bad true = false. Proof. vm_compute. now split. Qed.",
            "Definition hidden := layout (before bad) (after bad) (component bad ++ [0x700e7]) (raw bad).",
            "Example dormant : PacketControl.audit (from_image bad) hidden 2000 PacketSteps.start = true /\\",
            "  PacketControl.check hidden = false /\\ PacketControl.check bad = true.",
            "Proof. vm_compute. repeat split. Qed.",
            "Example audit_controls : PacketControl.audit (from_image good) bad 2000 PacketSteps.start = false /\\",
            "  PacketControl.audit (from_image good) good 1 PacketSteps.start = false.",
            "Proof. vm_compute. now split. Qed.",
        ])
        for label, body in (
            ("cursor_excursion", "cincoffsetimm c2, c2, -16\n    cincoffsetimm c2, c2, 16"),
            ("unallocated", "sb x0, -8(c2)"),
            ("lost_link", "sb x0, 8(c2)\n    sc c1, 8(c2)"),
            ("wrong_tagged_link", "sc c2, 8(c2)\n    sc c1, 8(c2)"),
            ("lost_ancestor", "lc c7, 88(c2)\n    sb x0, 88(c2)\n    sc c7, 88(c2)"),
        ):
            # Rebuild the layout so every changed program is checked against its own region boundaries.
            changed = stub.replace("    lbu x7, 0(c13)", f"    {body}\n    lbu x7, 0(c13)")
            altered = packet_flow.project(packet_protected._history_image("full", changed)[1])
            statements.extend((
                f"Definition {label} := {packet_flow._layout(altered)}.",
                f"Example {label}_refused : outcome {label} true = expected 128 /\\",
                f"  PacketPhysicalStack.audit (F.linked {label}) {packet_flow._frames(altered)} 560",
                f"    (count {label} true) PacketSteps.start = false.",
                "Proof. vm_compute. now split. Qed.",
            ))
        statements.append("End FlowControls.")
        statements.extend(_startup(image))
        statements.extend(_reader())
        statements.extend(_roundtrip())
        statements.extend(_reuse())
        statements.extend(_stored_owner())
        statements.extend(_handoff())
        statements.extend(_dispatch())
        statements.extend(_packed_dispatch())
        statements.extend(_sessions())
        statements.extend(_schedule())
        units.append(("ExecutionControls.v", ("\n".join(statements) + "\n").encode()))
        rocq_cache.materialize_units(path, units)
        check = b"""From Stdlib Require Import NArith.NArith.
Require Import ExecutionControls.
Local Open Scope N_scope.
Example forged : outcome good true = expected 0. Proof. vm_compute. reflexivity. Qed.
"""
        result = rocq_cache.compile_cached_unit(path, "WrongValue.v", check)
        ensure(result.returncode != 0 and "Unable to unify" in result.stderr,
               f"forged access was not rejected at the comparison: {result.stderr[:300]}")
        changed = b"""From Stdlib Require Import Lists.List NArith.NArith.
Require Import packet_steps ExecutionControls.
Import ListNotations PacketSteps.
Local Open Scope N_scope.
Example forged : initial_effect = Some [retired F.base 0xfea0825b [Register 4 0 0xc800000000000000]].
Proof. vm_compute. reflexivity. Qed.
"""
        result = rocq_cache.compile_cached_unit(path, "WrongTag.v", changed)
        ensure(result.returncode != 0 and "Unable to unify" in result.stderr,
               f"forged root tag was not rejected at the comparison: {result.stderr[:300]}")


def cases() -> list[Case]:
    return [
        Case("keep the exact simulator effect inventory for linked execution", _transcripts),
        Case("execute linked words and reject missing initialization, tags, bounds and changed bytes",
             _kernel, lane="toolchain"),
    ]
