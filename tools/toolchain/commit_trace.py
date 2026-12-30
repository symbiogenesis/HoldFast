# SPDX-License-Identifier: Apache-2.0
"""Commit-trace normalization and fingerprinting for simulator runs."""

import re

from toolchain.hashing import sha256_bytes

# The simulator emits these records with `--trace-commit`.
#   I <order> <pc> <insn>                  instruction retired
#   X <reg> <tag> <value>                  register write (with capability tag)
#   S <scr> <tag> <value>                  special capability register write
#   C <csr> <value>                        CSR write
#   R <addr> <width> <tag> <value>         memory read
#   W <addr> <width> <tag> <value>         memory write
#   T <interrupt> <cause>                  trap
RECORD_RE = re.compile(r"^(?:I \d+ [0-9A-F]{16} [0-9A-F]{8}"
                       r"|X \d+ [01] [0-9A-F]{16}"
                       r"|S \d+ [01] [0-9A-F]{16}"
                       r"|C [0-9A-F]{3} [0-9A-F]{16}"
                       r"|[RW] [0-9A-F]+ \d+ [01] [0-9A-F]+"
                       r"|T [01] \d+)$")

# Different reset sequences can shift the instruction numbers.
_RETIREMENT_ORDER_RE = re.compile(r"^I \d+ ")


def normalize_records(lines: list[str]) -> list[str]:
    """Keep trace records in order and remove instruction numbers."""
    records: list[str] = []
    for raw in lines:
        line = raw.rstrip("\n").rstrip()
        if RECORD_RE.match(line):
            records.append(_RETIREMENT_ORDER_RE.sub("I ", line))
    return records


def digest(records: list[str]) -> str:
    """Return the first 16 hex digits of SHA-256 for FreeHold reports. Compare records directly for equality."""
    return sha256_bytes("\n".join(records).encode())[:16]
