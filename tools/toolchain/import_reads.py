# SPDX-License-Identifier: Apache-2.0
"""Validate a [diagnostic client's import reads](../../docs/tooling/tooling-protocols.md#rechecking-after-an-edit)."""

from collections.abc import Iterable, Iterator, MutableMapping
from dataclasses import dataclass, fields, is_dataclass, replace
from typing import TYPE_CHECKING, Literal, cast, override

from toolchain.elaborate_types import _BINARY_PRELUDE, _DECIMAL_PRELUDE, CheckedElaboration, _Term

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import _Binding


_WATCHED = ("globals", "constants", "definitions", "inaccessible_private_symbols")
_MAX_READS = 8192
_MAX_NODES = 65536


class _UnsupportedError(Exception):
    """An input could not be compared completely within the reuse budget."""


class _Snapshot:
    """Freeze the whole remaining environment, including contracts and binder tables.

    Keep term sharing observable because reduction caches use object identity.
    Unknown state, oversized inputs and deep structures disable reuse.
    """

    def __init__(self) -> None:
        self.terms: dict[int, int] = {}
        self.remaining = _MAX_NODES

    def fork(self) -> _Snapshot:
        other = _Snapshot()
        other.terms = self.terms.copy()
        other.remaining = self.remaining
        return other

    def freeze(self, value: object) -> object:
        self.remaining -= 1
        if self.remaining < 0:
            raise _UnsupportedError
        if value is None or type(value) in (str, int, bool, bytes):
            return type(value), value
        if isinstance(value, _Term):
            if id(value) in self.terms:
                return "reference", self.terms[id(value)]
            self.terms[id(value)] = len(self.terms)
            return _Term, value.kind, value.value, self.freeze(value.args)
        if type(value) is dict:
            return dict, tuple((self.freeze(k), self.freeze(v)) for k, v in value.items())
        if type(value) in (tuple, list, set, frozenset):
            return type(value), tuple(self.freeze(item) for item in cast("Iterable[object]", value))
        if is_dataclass(value) and not isinstance(value, type):
            return type(value), tuple(self.freeze(getattr(value, f.name)) for f in fields(value))
        raise _UnsupportedError


@dataclass(frozen=True, slots=True)
class Read:
    table: str
    key: str
    access: Literal["missing", "exists", "signature", "body"]


class _Watch[V](MutableMapping[str, V]):
    """Observe lookups before a client write, including misses and presence tests."""

    def __init__(self, table: str, data: MutableMapping[str, V]) -> None:
        self.table = table
        self.data = data
        self.reads: dict[str, Read] = {}
        self.observed: dict[str, object] = {}
        self.written: set[str] = set()
        self.unsafe = False

    def _observe(self, key: object, *, value: bool) -> None:
        if self.unsafe or key in self.written:
            return
        if not isinstance(key, str) or (key not in self.reads and len(self.reads) >= _MAX_READS):
            self.unsafe = True
            return
        if key not in self.data:
            self.reads[key] = Read(self.table, key, "missing")
        elif value:
            self.reads[key] = Read(self.table, key, "body" if self.table == "definitions" else "signature")
            self.observed[key] = self.data[key]
        elif key not in self.reads:
            self.reads[key] = Read(self.table, key, "exists")

    @override
    def __getitem__(self, key: str) -> V:
        self._observe(key, value=True)
        return self.data[key]

    @override
    def __contains__(self, key: object) -> bool:
        self._observe(key, value=False)
        return key in self.data

    @override
    def __setitem__(self, key: str, value: V) -> None:
        self.written.add(key)
        self.data[key] = value

    @override
    def __delitem__(self, key: str) -> None:
        self._observe(key, value=False)
        self.written.add(key)
        del self.data[key]

    @override
    def __iter__(self) -> Iterator[str]:
        self.unsafe = True
        return iter(self.data)

    @override
    def __len__(self) -> int:
        self.unsafe = True
        return len(self.data)


@dataclass(frozen=True)
class Revision:
    source: bytes
    profile: object
    environment: object
    reads: tuple[Read, ...]
    values: object
    checked: CheckedElaboration
    header: str
    local_chunks: tuple[str, ...]

    def matches(self, checker: _Elaborator, snapshot: _Snapshot) -> bool:
        values: list[object] = []
        for read in self.reads:
            table = getattr(checker, read.table)
            if (read.key in table) != (read.access != "missing"):
                return False
            if read.access in ("body", "signature"):
                values.append(table[read.key])
        return snapshot.freeze(values) == self.values


class ClientRun:
    """Worker-local transaction. Only a successful current generation publishes its revision."""

    def __init__(self, module: str, profile: object, previous: Revision | None) -> None:
        self.module = module
        self.profile = profile
        self.previous = previous
        self.revision: Revision | None = None
        self.kinds: dict[str, tuple[str, ...]] = {}
        self._snapshot = _Snapshot()
        self._environment: object = None
        self._tables: tuple[_Watch[_Binding] | _Watch[_Term] | _Watch[str], ...] = ()
        self._prefix = 0

    def begin(self, checker: _Elaborator, syntax: object) -> Revision | None:
        if not checker.imported_modules or checker.unfolding_trace is not None:
            return None
        if any(mod.grade_exports or mod.graded_record_exports or mod.graded_box_export is not None
               for mod in checker.available_modules.values()):
            return None
        self._prefix = len(checker.output)
        # Only leading imports are allowed. Their output is spliced in afresh.
        # The remaining declarations can see its length and these two helper definitions.
        context = {name: value for name, value in vars(checker).items()
                   if name not in (*_WATCHED, "output", "available_modules", "protocol")}
        old = self.previous
        try:
            self._environment = self._snapshot.freeze((
                context, self.kinds, checker.protocol.synchronous_controls, self._prefix,
                _BINARY_PRELUDE in checker.output, _DECIMAL_PRELUDE in checker.output,
            ))
            if (old is not None and len(old.reads) <= _MAX_READS and old.profile == self.profile
                    and old.source == checker.protocol.source
                    and old.checked.syntax == CheckedElaboration.encode_syntax(syntax)
                    and old.environment == self._environment and old.matches(checker, self._snapshot.fork())):
                return old
        except (_UnsupportedError, RecursionError):
            return None
        tables = (_Watch("globals", checker.globals), _Watch("constants", checker.constants),
                  _Watch("definitions", checker.definitions),
                  _Watch("inaccessible_private_symbols", checker.inaccessible_private_symbols))
        self._tables = tables
        checker.globals, checker.constants, checker.definitions, checker.inaccessible_private_symbols = tables
        return None

    def finish(self, checker: _Elaborator, checked: CheckedElaboration, header: str) -> None:
        if not self._tables or any(t.unsafe or getattr(checker, t.table) is not t for t in self._tables):
            return
        reads = tuple(read for table in self._tables for read in table.reads.values())
        if len(reads) > _MAX_READS:
            return
        try:
            values = self._snapshot.freeze([
                table.observed[key] for table in self._tables for key in table.reads if key in table.observed
            ])
        except (_UnsupportedError, RecursionError):
            return
        self.revision = Revision(checker.protocol.source, self.profile, self._environment, reads, values,
                                 replace(checked, gallina=""), header, tuple(checker.output[self._prefix:]))
