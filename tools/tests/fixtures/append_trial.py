# SPDX-License-Identifier: Apache-2.0
"""Frozen [append and recovery trial](../../../docs/language/application-profile.md#testing-recovery-across-providers)."""

from tests.fixtures.hosted_recovery import Committed, Indeterminate, KeyConflict

# Handles index these immutable (request key, byte contents) pairs.
REQUESTS = (("first", b"one"), ("second", b"two"), ("second", b"other"))
PREFIX = ((1, "first", b"one"),)
CALLS = (("Append", 1), ("Recover", 1), ("Append", 1), ("Append", 2))
FAULTS = {"memory": (), "sqlite": (), "lost-reply": ("drop-first-ack-after-commit",)}

# Both operations borrow a single store for one synchronous call. Each exit
# returns the store and retains the key until the end of this trial.
EXITS = frozenset({"store-returned", "replay-key-retained", "conflict-preserves-event"})
FINAL = ((1, "first", b"one"), (2, "second", b"two"))
ACKNOWLEDGED = (Committed(2), Committed(2), Committed(2), KeyConflict())
EXPECTED = {
    "memory": ACKNOWLEDGED,
    "sqlite": ACKNOWLEDGED,
    "lost-reply": (Indeterminate("second"), Committed(2), Committed(2), KeyConflict()),
}
