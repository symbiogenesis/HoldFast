# SPDX-License-Identifier: Apache-2.0
"""Replay the [sample rack](../../docs/language/loan-analysis.md#held-out-sample-rack) in the mathematical frontend."""

import re
from dataclasses import dataclass
from pathlib import Path
from time import perf_counter_ns

from toolchain import parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate import elaborate
from toolchain.hashing import sha256_bytes

INITIAL = (6, 17, 39, 84)
FIXTURE = "sample-rack.hf"


@dataclass(frozen=True)
class Edit:
    name: str
    before: str
    after: str
    line: str
    message: str


STALE = "cannot prove Span view read is disjoint from an update to 'rack'"
EDITS = (
    Edit("late_peek", "let original = sample[0usize];\n        rack[i] = 115u8;",
         "rack[i] = 115u8;\n        let original = sample[0usize];", "let original =", STALE),
    Edit("rotate_overlap", "rack[j] = 115u8;", "rack[i] = 115u8;", "return sample[0usize];", STALE),
    Edit("stale_result", "return Ok(Reading", "rack[i] = 115u8;\n        return Ok(Reading",
         "return Ok(Reading", "cannot prove returned slice is disjoint from an update to 'rack'"),
    Edit("retained_item", "let byte prior = second;", "let byte prior = first;",
         "let second = RackCursor.Lend", "borrow conflicts with a live exclusive loan of 'rack'"),
    Edit("live_owner", "let byte prior = second;", "rack = RackCursor(6u8, 17u8, 115u8, 84u8, true);\n    let byte prior = second;",
         "let byte prior = second;", "cannot use returned borrow 'second' after owner 'rack' was mutated"),
)


def _control(build: parser.Build, source: str, edit: Edit) -> dict[str, object]:
    if source.count(edit.before) != 1:
        raise ValueError(f"{edit.name}: ambiguous edit")
    changed = source.replace(edit.before, edit.after)
    [site] = [n for n, row in enumerate(changed.splitlines(), 1) if edit.line in row]
    encoded = changed.encode()
    start = perf_counter_ns()
    parsed = parser.parse_source(build, encoded, surface=True)
    try:
        elaborate(encoded, parsed)
    except HoldFastError as error:
        elapsed = perf_counter_ns() - start
        if (error.kind != "type" or error.budget_exhausted or error.line != site
                or edit.message not in error.message):
            raise ValueError(f"{edit.name}: expected conflict on line {site}, got {error.line}: {error}") from error
        return {"name": edit.name, "source_sha256": sha256_bytes(encoded), "line": site,
                "column": error.column, "diagnostic": error.message, "checking_ns": elapsed}
    raise ValueError(f"{edit.name}: accepted invalid sample rack")


def _observations() -> dict[str, list[str]]:
    groups: dict[str, list[str]] = {"rack_samples": [], "rack_selections": [], "rack_pairs": []}

    def owner(target: int | None, reuse: int | None = None) -> str:
        bins = list(INITIAL)
        if target is not None:
            bins[target] = 115
        if reuse is not None:
            bins[reuse] = 222
        return f"(descriptor, {tuple(bins)})"

    for i, original in enumerate(INITIAL):
        for j in range(len(INITIAL)):
            if i == j:
                continue
            for peek, target in (("true", i), ("false", j)):
                groups["rack_samples"].append(
                    f"sample {i} {j} {peek} = ({original}, {owner(target)}, {owner(target, i)})"
                )
        for keep, write in (("true", None), ("false", i)):
            view = f"inr ({original}, {11 + i}, 1, true, false)" if write is None else "inl false"
            groups["rack_selections"].append(
                f"selection {i} {keep} = ({view}, {owner(write)}, {owner(write, i)})"
            )
    for limit in (1, 2, 3):
        for duplicate in ("true", "false"):
            result = "inr (byte 39)" if limit == 3 else "inl false"
            second = 17 if limit == 3 and duplicate == "true" else 39
            started = "true" if limit > 1 else "false"
            groups["rack_pairs"].append(
                f"pair_run {limit} {duplicate} = ({result}, cursor {second} {started}, cursor 222 {started})"
            )
    return groups


def _proof(gallina: str, groups: dict[str, list[str]]) -> str:
    def symbol(label: str) -> str:
        [match] = re.finditer(rf"^Definition (holdfast_d\d+_{label}) :", gallina, re.MULTILINE)
        return str(match[1])

    body = rf"""
Import HoldFast_SampleRack.
Local Definition byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition idx n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition word := holdfast_int_to_nat 4.
Local Definition read s n := holdfast_int_to_nat 0 (holdfast_Span_Read (holdfast_int 0) s (idx n)).
Local Definition put s n b := holdfast_Span_Write (holdfast_int 0) s (idx n) (byte b).
Local Definition empty := holdfast_mk_span (holdfast_int 0) (idx 11) (idx 4) true true true holdfast_bs_empty.
Local Definition initial := put (put (put (put empty 0 6) 1 17) 2 39) 3 84.
Local Definition descriptor := (11, 4, true, true).
Local Definition owner (s : holdfast_Span (holdfast_int 0)) :=
  ((word (holdfast_Span_Base _ s), word (holdfast_Span_Length _ s),
    holdfast_Span_CanRead _ s, holdfast_Span_CanWrite _ s),
   (read s 0, read s 1, read s 2, read s 3)).
Local Definition sample i j peek :=
  let s := {symbol("Sample_post_rack")} initial (idx i) (idx j) peek in
  (holdfast_int_to_nat 0 ({symbol("Sample")} initial (idx i) (idx j) peek),
   owner s, owner ({symbol("ReuseBin_post_rack")} s (idx i))).
Local Definition selection i keep :=
  let s := {symbol("SelectOrReset_post_rack")} initial (idx i) keep in
  let result := match {symbol("SelectOrReset")} initial (idx i) keep with
  | inl e => inl e
  | inr loan =>
      let v := {symbol("Reading_Bin")} loan in
      inr (read v 0, word (holdfast_Span_Base _ v), word (holdfast_Span_Length _ v),
           holdfast_Span_CanRead _ v, holdfast_Span_CanWrite _ v)
  end in (result, owner s, owner ({symbol("ReuseBin_post_rack")} s (idx i))).
Local Definition cursor n := {symbol("RackCursor_ctor")} (byte 6) (byte 17) (byte n) (byte 84).
Local Definition pair_run limit duplicate :=
  let c := cursor 39 false in
  let s := {symbol("SamplePair_post_rack")} c (byte limit) duplicate in
  ({symbol("SamplePair")} c (byte limit) duplicate, s, {symbol("ReuseCursor_post_rack")} s).
"""
    for theorem, goals in groups.items():
        statement = " /\\\n  ".join(goals)
        body += f"Theorem {theorem} :\n  {statement}.\nProof. vm_compute. repeat split; reflexivity. Qed.\n"
    return body


def _span_replay(build: parser.Build, source: bytes, driver: bytes) -> dict[str, object]:
    # The associated-item cursor has a separate mathematical endpoint.
    prefix, _ = source.split(b"public record RackCursor")
    parsed = parser.parse_source(build, prefix, surface=True)
    lowered = sync_lowering.lower_module(prefix, parsed)
    start = perf_counter_ns()
    native = sync_lowering.verify_lowered_c(lowered, driver.decode())
    if native["stdout"] != "32 cases\n":
        raise ValueError("incomplete span observations")
    return {"source_sha256": sha256_bytes(prefix), "driver_sha256": sha256_bytes(driver),
            "c_sha256": sha256_bytes(lowered.c_source.encode()), "build_and_run_ns": perf_counter_ns() - start,
            "optimizations": native["optimizations"], "observations": 32}


def replay(root: Path) -> dict[str, object]:
    path = root / "tools" / "tests" / "fixtures" / FIXTURE
    source = path.read_bytes()
    with parser.cached_build(root) as compiled:
        start = perf_counter_ns()
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        elapsed = perf_counter_ns() - start
        controls = [_control(compiled, source.decode(), edit) for edit in EDITS]
        represented = _span_replay(compiled, source, path.with_name("sample_rack.c").read_bytes())
    groups = _observations()
    proof = _proof(gallina, groups)
    exports = [*solver_ledger.math_exports(gallina), *groups]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    start = perf_counter_ns()
    rocq_cache.replay_gallina("SampleRack", gallina, proof + audit,
                              expected_reports=len(exports), audit_module="HoldFast_SampleRack")
    return {"fixture": FIXTURE, "source_sha256": sha256_bytes(source),
            "gallina_sha256": sha256_bytes(gallina.encode()), "proof_sha256": sha256_bytes(proof.encode()),
            "endpoint": "mathematical model", "span_c11": represented,
            "controls": controls, "checking_ns": elapsed,
            "observations": {name: len(rows) for name, rows in groups.items()},
            "kernel_replay_ns": perf_counter_ns() - start, "assumption_reports": len(exports)}
