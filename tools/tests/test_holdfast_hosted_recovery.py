# SPDX-License-Identifier: Apache-2.0
"""Check the hosted append contract across the provider boundary."""

from __future__ import annotations

import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing
from pathlib import Path
from typing import cast

from tests.fixtures.hosted_recovery import (
    Cancelled,
    Committed,
    Indeterminate,
    Interruption,
    KeyConflict,
    open_provider,
)
from tests.harness import TOOLS, Case, ensure, raises

INDEPENDENT_CASES = True


def _effects(path: Path) -> list[tuple[int, bytes]]:
    with closing(sqlite3.connect(path)) as db:
        return cast("list[tuple[int, bytes]]", db.execute("SELECT id, contents FROM effects ORDER BY id").fetchall())


def _recovery_across_restart() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-hosted-recovery-") as temporary:
        database = Path(temporary) / "events.db"
        with open_provider(database) as provider:
            ensure(provider.append("first", b"one") == Committed(1), "first append was not acknowledged")
            cancelled = provider.append("second", b"two", Interruption.BEFORE_SUBMISSION)
            ensure(cancelled == Cancelled(), "pre-submission interruption was not cancelled")
            ensure(provider.recover("second", b"two") is None, "cancelled request acquired a durable identity")
            ensure(_effects(database) == [(1, b"one")], "cancelled request changed the confirmed prefix")

            lost = provider.append("second", b"two", Interruption.AFTER_COMMIT)
            ensure(lost == Indeterminate("second"), "lost reply did not return the uncertain identity")
            ensure(_effects(database) == [(1, b"one"), (2, b"two")], "commit did not survive the lost reply")

        restarted = subprocess.run(
            [sys.executable, "-c", _RESTART, str(database)],
            cwd=TOOLS,
            capture_output=True,
            text=True,
            check=False,
            timeout=15,
        )
        ensure(restarted.returncode == 0, f"restart recovery failed: {restarted.stderr}")
        ensure(_effects(database) == [(1, b"one"), (2, b"two")], "recovery or replay duplicated an effect")
        with open_provider(database) as provider:
            ensure(provider.append("third", b"three") == Committed(3), "third append did not extend the prefix")
            ensure(provider.append("third", b"other") == KeyConflict(), "conflicting content reused a durable identity")
        ensure(_effects(database) == [(1, b"one"), (2, b"two"), (3, b"three")], "conflict changed durable effects")


def _commit_is_atomic() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-hosted-rollback-") as temporary:
        database = Path(temporary) / "events.db"
        with open_provider(database) as provider:
            with closing(sqlite3.connect(database)) as db:
                db.execute("""
                    CREATE TRIGGER reject_identity BEFORE INSERT ON requests WHEN NEW.key = 'fail'
                    BEGIN SELECT RAISE(ABORT, 'injected identity write failure'); END
                """)
            with raises(sqlite3.IntegrityError) as failure:
                provider.append("fail", b"discarded")
            ensure(str(failure.exception) == "injected identity write failure", "unrelated provider failure")
            ensure(provider.recover("fail", b"discarded") is None, "failed commit recorded a replay identity")
            ensure(_effects(database) == [], "failed commit left the append visible")
            ensure(provider.append("ok", b"stored") == Committed(1), "provider could not write after rollback")
        ensure(_effects(database) == [(1, b"stored")], "rollback changed the next successful result")


_RESTART = """
import sys
from pathlib import Path

from tests.fixtures.hosted_recovery import Committed, KeyConflict, open_provider
from tests.harness import ensure

with open_provider(Path(sys.argv[1])) as provider:
    ensure(provider.recover("second", b"other") == KeyConflict(), "recovery accepted conflicting content")
    ensure(provider.recover("second", b"two") == Committed(2), "recovery lost the original committed result")
    ensure(provider.append("second", b"two") == Committed(2), "same request did not recover its result")
"""


def cases() -> list[Case]:
    return [
        Case("hosted durable append cancellation, lost reply, and replay after restart", _recovery_across_restart),
        Case("hosted append and replay identity commit atomically", _commit_is_atomic),
    ]
