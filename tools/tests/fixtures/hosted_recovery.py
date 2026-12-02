# SPDX-License-Identifier: Apache-2.0
"""SQLite fixture for the [hosted replay contract](../../../docs/language/application-profile.md#cancellation-and-transactions)."""

from __future__ import annotations

import sqlite3
from collections.abc import Iterator
from contextlib import closing, contextmanager
from dataclasses import dataclass
from enum import Enum, auto
from pathlib import Path


class Interruption(Enum):
    NONE = auto()
    BEFORE_SUBMISSION = auto()
    AFTER_COMMIT = auto()


@dataclass(frozen=True)
class Committed:
    event: int


@dataclass(frozen=True)
class Indeterminate:
    key: str


@dataclass(frozen=True)
class Cancelled:
    pass


@dataclass(frozen=True)
class KeyConflict:
    pass


class SQLiteAppendProvider:
    """Record each append and its replay identity in the same transaction."""

    def __init__(self, db: sqlite3.Connection) -> None:
        self._db = db

    def recover(self, key: str, contents: bytes) -> Committed | KeyConflict | None:
        entry = self._db.execute(
            "SELECT effects.id, effects.contents FROM requests"
            " JOIN effects ON effects.id = requests.effect WHERE requests.key = ?",
            (key,),
        ).fetchone()
        if entry is None:
            return None
        event, old_contents = entry
        if contents != old_contents:
            return KeyConflict()
        return Committed(event)

    def append(
        self, key: str, contents: bytes, interruption: Interruption = Interruption.NONE,
    ) -> Committed | KeyConflict | Cancelled | Indeterminate:
        if interruption is Interruption.BEFORE_SUBMISSION:
            return Cancelled()
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            previous = self.recover(key, contents)
            if isinstance(previous, KeyConflict):
                return previous
            if previous is None:
                event = self._db.execute("INSERT INTO effects(contents) VALUES (?)", (contents,)).lastrowid
                if event is None:
                    raise RuntimeError("SQLite append did not return an event identity")
                self._db.execute("INSERT INTO requests(key, effect) VALUES (?, ?)", (key, event))
                previous = Committed(event)
        if interruption is Interruption.AFTER_COMMIT:
            return Indeterminate(key)
        return previous


@contextmanager
def open_provider(path: Path) -> Iterator[SQLiteAppendProvider]:
    with closing(sqlite3.connect(path, autocommit=sqlite3.LEGACY_TRANSACTION_CONTROL)) as db:
        db.execute("PRAGMA foreign_keys = ON")
        db.executescript("""
            CREATE TABLE IF NOT EXISTS effects(id INTEGER PRIMARY KEY, contents BLOB NOT NULL);
            CREATE TABLE IF NOT EXISTS requests(
                key TEXT PRIMARY KEY NOT NULL,
                effect INTEGER NOT NULL UNIQUE REFERENCES effects(id)
            );
        """)
        yield SQLiteAppendProvider(db)
