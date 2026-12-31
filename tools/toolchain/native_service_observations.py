# SPDX-License-Identifier: Apache-2.0
"""Replay the [frozen caller](../tests/fixtures/q25bb-copy-client.c) in the extracted evaluator.

The [independent record](../../docs/extensions/unified-source-contract.md#stage-0-ordered-accesses)
commits separately to the inputs and to the ordered arena events for each campaign.
No FreeHold installation or network connection is needed.
"""

import json
import subprocess
import tempfile
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path

from toolchain import proofenv, rocq_cache
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

# [The export control](../tests/test_holdfast_native_stage0_ir.py) connects the
# current contract locations to the independent replay's frozen service.
IR_SHA256 = "028c8a6c9f591537f234e726ff13d379b31cb25657602aa05d62622012976787"
_CALLER = {
    "q25bb-copy-client.c": "c7aa335602bc1512892c571459226a6d9d164eda8e4f6e057414a67dfb683e44",
    "q25bb-copy-client.h": "7820ab3f57345e0d3c5bb0abc360e470493e572dfde9e2309c78b6b050c2c41d",
}
_EXPECTED = {
    "frozen": (
        "d38f78a4ccf5581e2d2c2953073dfb44560b6b9a0c3f7196b29ee7f5edc7b82c",
        "6b1636e746da19527b8ee3deb9cffdfba56ad72cc810602e1c20e70eedf626ac",
    ),
    "controls": (
        "f4848d0d4e27ca9ffe9d8090c0f2dd8c97402a70643d55ea18ee54c7baa2edbc",
        "fa3e5cfd02af3b658cbed7c8d7173d00feba5fb7455de307d6d2dbd5cd09b9bc",
    ),
}

# These extraction mappings are used only for the finite differential replay.
_EXTRACT = b"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt
  Lists.List NArith.NArith Bool.Bool Arith.PeanoNat.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard emitted_service.
Import NativeStage0IR StageTrace ListNotations.
Local Open Scope nat_scope.
Definition run_call m command g p c gen id op extent n :=
  let cap b len w := VCap (mkCapVal true b len b true w) in
  let meta := cap 0 1024 true in
  let stage := cap 1024 (N.to_nat 262144) true in
  let src := cap (N.to_nat 263169) 4097 false in
  let dst := cap (N.to_nat 267267) 4097 true in
  let '(frame, args, outputs) :=
    match command with
    | 0 => (service_InitGeneration, [VInt gen], [])
    | 1 => (service_Submit, [meta;stage;VInt gen;VInt id;VInt op;src;VInt extent;VInt n;VInt 92], [11])
    | _ => (service_Take, [meta;stage;dst;VInt extent;VInt 93;VInt 91], [7;8])
    end in
  let regs i := nth i (VInt g :: VInt p :: VInt c :: args) (VInt 0) in
  let protected i := (N.to_nat 263169 <=? i) && (i <? N.to_nat 267266) in
  let initial := mkState m regs (init_frame_slots []) protected in
  match StageGuard.execute 4096%N (fun i => i) 4256 service_calls frame initial with
  | Some (ResOk t, log) =>
    let read r := match st_regs t r with VInt v => v | VCap _ => 4294967296%N end in
    Some (map read (0 :: 1 :: 2 :: 22 :: outputs), log)
  | _ => None
  end.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extract Inlined Constant N.of_nat => "(fun x -> x)".
Extract Inlined Constant N.to_nat => "(fun x -> x)".
Extraction "replay.ml" run_call.
"""


@dataclass(frozen=True)
class Request:
    operation: str
    label: str
    accept: bool
    gen: int = 1
    key: int = 0
    code: int = 0
    width: int = 4097
    count: int = 0
    prepare: bytes = b""
    result: bytes = b""
    readers: int = 0

    def record(self) -> bytes:
        return canonical_bytes((self.operation, self.label, self.accept, self.gen, self.key, self.code,
                                self.width, self.count, self.prepare.hex(), self.result.hex(), self.readers)) + b"\n"

    def command(self) -> str:
        return (f"{self.operation} {self.gen} {self.key} {self.code} {self.width} {self.count} "
                f"{self.readers} {self.prepare.hex()}\n")


def _frozen() -> Iterator[Request]:
    # Caller-owned setup, oracle bytes and names follow the consumer's frozen case encoding.
    sample = bytes.fromhex("123456")
    yield Request("InitGeneration", "initialize", True)
    yield Request("Take", "empty", False)
    yield Request("Submit", "stale", False, gen=2, key=41, width=3, count=3, prepare=sample)
    yield Request("Submit", "short-source", False, key=41, width=2, count=3)
    yield Request("Submit", "submit", True, key=41, width=3, count=3)
    yield Request("Submit", "duplicate", False, key=41, width=1, count=1)
    yield Request("Take", "too-small", False, width=2)
    yield Request("Take", "snapshot", True, key=41, prepare=bytes([242]) * 3, result=sample)
    yield Request("Take", "drain", False)
    for gen, label, phase in ((0, "zero-generation", "reuse"), (2, "renew", "new-generation")):
        yield Request("InitGeneration", label, gen == 2, gen=gen)
        if gen:
            yield Request("Submit", "old-generation", False, key=41, width=1, count=1)
        yield Request("Submit", phase, True, gen=gen or 1, key=41, width=1, count=1)
        yield Request("Take", phase, True, key=41, width=1, result=b"\xf2")

    yield Request("InitGeneration", "capacity", True)
    for window in range(9):
        payloads = {100 + i: bytes([(11 * window + 3 * i) & 255]) for i in range(64)}
        for key, value in payloads.items():
            yield Request("Submit", "fill", True, key=key, width=1, count=1, prepare=value)
        yield Request("Submit", "full", False, key=164, width=1, count=1)
        for key, value in payloads.items():
            yield Request("Take", "fifo", True, key=key, prepare=b"\xff", result=value)
    yield Request("Take", "drain", False)

    yield Request("InitGeneration", "payload", True)
    for op, limit in enumerate((4096, 4096, 0, 64, 0)):
        data = bytes([21 + op]) * 4097
        yield Request("Submit", "over-limit", False, key=op, code=op, width=limit + 1, count=limit + 1, prepare=data)
        yield Request("Take", "over-limit", False)
        yield Request("Submit", "limit", True, key=op, code=op, width=limit, count=limit)
        yield Request("Take", "limit", True, key=op, width=limit, result=data[:limit])


def _wrap() -> Iterator[Request]:
    keys = (0x12345678, 0xFFFFFFFF)
    for key in keys:
        yield Request("Submit", "wrap", True, key=key, width=1, count=1, prepare=b"Z")
    yield Request("Submit", "duplicate-across-wrap", False, key=keys[0], width=1, count=1)
    yield Request("Take", "live-reader", False, readers=1)
    for key in keys:
        yield Request("Take", "wrap", True, key=key, result=b"Z")


def _check(name: str, start: int, calls: list[Request], rows: Iterator[bytes]) -> dict[str, object]:
    generation, producer, consumer = int(start != 0), start, start
    events = bytearray()
    total = 0
    for call in calls:
        row = next(rows, None)
        if row is None:
            raise ValueError("missing Stage 0 service response")
        scalars, trace = json.loads(row)
        returned = []
        if call.operation == "InitGeneration":
            if call.accept:
                generation = call.gen
        elif call.operation == "Submit":
            producer = (producer + int(call.accept)) % 256
            returned = [0 if call.accept else 92]
        else:
            consumer = (consumer + int(call.accept)) % 256
            returned = [len(call.result), call.key] if call.accept else [93, 91]
        if scalars != [generation, producer, consumer, int(call.accept), *returned]:
            raise ValueError(f"Stage 0 {call.operation} {call.label} scalar response differs")
        total += len(trace)
        events.extend(canonical_bytes(trace) + b"\n")
    digest = sha256_bytes(b"".join(call.record() for call in calls))
    if digest != _EXPECTED[name][0]:
        raise ValueError(f"Stage 0 {name} case inventory differs from the independent replay")
    observed = sha256_bytes(events)
    if observed != _EXPECTED[name][1]:
        raise ValueError(f"Stage 0 {name} ordered arena accesses differ from the independent replay")
    return {"calls": len(calls), "cases_sha256": digest, "arena_accesses": total, "arena_accesses_sha256": observed}


def _execute(work: Path, command: list[str], data: bytes = b"") -> bytes:
    run = subprocess.run(command, input=data, cwd=work, capture_output=True, timeout=120, check=False)
    if run.returncode:
        raise RuntimeError(f"Stage 0 service {command[0]} failed: {run.stderr.decode(errors='replace')}")
    return run.stdout


def compare(root: Path, units: Sequence[tuple[str, bytes]]) -> dict[str, object]:
    for name, digest in _CALLER.items():
        if sha256_bytes((root / "tools/tests/fixtures" / name).read_bytes()) != digest:
            raise ValueError(f"Stage 0 frozen caller changed: {name}")
    campaigns = {"frozen": (0, list(_frozen())), "controls": (255, list(_wrap()))}
    script = "".join(f"reset {start}\n" + "".join(call.command() for call in calls)
                     for start, calls in campaigns.values())
    ocaml = proofenv.switch_bin(proofenv.ROCQ_SWITCH)
    if ocaml is None:
        raise RuntimeError("Stage 0 service replay requires the pinned Rocq switch")
    driver = Path(__file__).with_name("native_service_driver.ml").read_bytes()
    with tempfile.TemporaryDirectory(prefix="holdfast-service-trace-") as temp:
        work = Path(temp)
        rocq_cache.materialize_units(work, units)
        (work / "extract_service.v").write_bytes(_EXTRACT)
        (work / "driver.ml").write_bytes(driver)
        _execute(work, [*proofenv.rocq_command(), "-q", "extract_service.v"])
        _execute(work, [str(ocaml / "ocamlopt"), "-o", "trial", "replay.mli", "replay.ml", "driver.ml"])
        rows = iter(_execute(work, ["./trial"], script.encode()).splitlines())
        report = {name: _check(name, start, calls, rows) for name, (start, calls) in campaigns.items()}
        if next(rows, None) is not None:
            raise ValueError("extra Stage 0 service responses")
        return {**report, "driver_sha256": sha256_bytes(driver), "extraction_sha256": sha256_bytes(_EXTRACT),
                "extracted_ml_sha256": sha256_bytes((work / "replay.ml").read_bytes()), "caller_sha256": _CALLER}
