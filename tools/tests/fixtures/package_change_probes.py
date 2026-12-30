# SPDX-License-Identifier: Apache-2.0
"""Frozen independent edits and expected case names for the package selection trial."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Probe:
    name: str
    file: str
    before: str
    after: str
    selected: tuple[str, ...]
    failure: str = ""


NATIVE = "copy-service-observations"
PROOF = "copy-service-replay"
REFUSAL = "overlapping-spans"
LOCKED = "scale-proof"
ALL = (NATIVE, PROOF, REFUSAL, LOCKED)
SOURCE = "copy_service.hf"
HARNESS = "copy_service_cases/observations.c"
PROVIDER = "workspace/weights/v1/Measure.hf"
MANIFEST = "copy_service.cases.toml"
EXTRA_CASE = """
[[case]]
name = "scale-proof"
kind = "replay"
workspace = "workspace"
lock = "scale.lock"
"""

PROBES = (
    Probe("private body", SOURCE, "return (b0 | b1) | (b2 | b3);",
          "return b0 | (b1 | (b2 | b3));", (NATIVE, PROOF)),
    Probe("public law", SOURCE, "    ensures result < CAPACITY\n", "", (NATIVE, PROOF)),
    Probe("unresolved public law", SOURCE, "ensures result < CAPACITY",
          "ensures result < CAPACITY\n    ensures result <= 63u32", (NATIVE, PROOF), "unresolved solver obligations"),
    Probe("proof", SOURCE, "assert !(readers == 0u32);",
          "assert readers != 0u32;", (PROOF,)),
    Probe("provider", PROVIDER, "value.Units + 2", "value.Units + 1 + 1", (LOCKED,)),
    Probe("documentation", SOURCE, "public u32 SlotIndex",
          "/// Return the slot for a wire index.\npublic u32 SlotIndex", (PROOF,)),
    Probe("harness", HARNESS, "SlotIndex(255u) == 63u", "SlotIndex(64u) == 0u", (NATIVE,)),
    Probe("removed dependency", SOURCE, "RingOccupancy(produced, consumed) <= CAPACITY",
          "RingOccupancy(produced, consumed) <= 64u32", (NATIVE, PROOF)),
    Probe("native bug", HARNESS, "SlotIndex(255u) == 63u", "SlotIndex(255u) == 62u",
          (NATIVE,), "failed observation: wire-wrap"),
    Probe("omitted refusal", HARNESS, """    holdfast_expect("short-buffer-refused",
        !Take(backing, &ring, &meta, &staging, &output, 2ul, &length, &request));""", "",
          (NATIVE,), "C11 observations at -O0: missing ['short-buffer-refused']"),
    Probe("changed expectation", MANIFEST, '"wire-wrap"', '"new-boundary"',
          (NATIVE,), "missing ['new-boundary'], unexpected ['wire-wrap']"),
    Probe("diagnostic drift", MANIFEST, "column = 26", "column = 27",
          (REFUSAL,), "observed {'kind': 'type', 'line': 15, 'column': 26, 'rule': 'loan.span-argument-disjointness'}"),
    Probe("broken proof", SOURCE, "assert !(readers == 0u32);",
          "assert readers == 0u32;", (NATIVE, PROOF), "copy-service-observations"),
)
