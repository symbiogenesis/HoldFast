# SPDX-License-Identifier: Apache-2.0
"""Lazy JSON Schema validation with Python integers and caller-owned schemas."""

import json
import os
import re
import threading
import time
from pathlib import Path
from typing import TYPE_CHECKING

from toolchain.hashing import is_racily_clean, notify_path_read
from toolchain.jsonutil import unique_object

if TYPE_CHECKING:
    from jsonschema_rs import Validator

_VALIDATOR_CACHE_MAX = 256
_VALIDATOR_CACHE_LOCK = threading.Lock()
_VALIDATOR_CACHE: dict[tuple[str, int, int, int, int, int], Validator] = {}


class _PythonType:
    """Keep Python integer semantics for the type keyword, including unions."""

    def __init__(self, _parent: object, value: str | list[str], _path: object) -> None:
        from jsonschema_rs import Draft202012Validator

        # Draft 2020-12 also accepts 1.0 as an integer. Check that alternative
        # here and leave every other type, including number, to the engine.
        names = [value] if isinstance(value, str) else value
        self._integer = "integer" in names
        self._expected = " or ".join(names)
        others = [name for name in names if name != "integer"]
        self._other = Draft202012Validator({"type": others}, offline=True) if others else None

    def validate(self, instance: object) -> None:
        if self._integer and type(instance) is int:
            return
        if self._other is None or not self._other.is_valid(instance):
            raise ValueError(f"expected {self._expected}")


def _json_path(parts: list[str | int]) -> str:
    path = "$"
    for part in parts:
        if isinstance(part, int):
            path += f"[{part}]"
        elif re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", part):
            path += f".{part}"
        else:
            escaped = part.replace("\\", "\\\\").replace("'", "\\'")
            path += f"['{escaped}']"
    return path


def _schema_cache_key(schema_path: Path, info: os.stat_result) -> tuple[str, int, int, int, int, int]:
    key_path = schema_path if schema_path.is_absolute() else schema_path.resolve()
    return (
        str(key_path),
        info.st_dev,
        info.st_ino,
        info.st_size,
        info.st_mtime_ns,
        info.st_ctime_ns,
    )


def _compiled_validator(schema_path: Path) -> Validator:
    from jsonschema_rs import validator_for

    notify_path_read(schema_path)
    before = schema_path.stat()
    now_ns = time.time_ns()
    if is_racily_clean(before, now_ns):
        key = _schema_cache_key(schema_path, before)
        with _VALIDATOR_CACHE_LOCK:
            cached = _VALIDATOR_CACHE.get(key)
        if cached is not None:
            return cached

    schema = json.loads(schema_path.read_text(encoding="utf-8"),
                        object_pairs_hook=unique_object)
    # The binding also accepts JSON text. Never parse a string-valued schema twice.
    if not isinstance(schema, dict | bool):
        raise TypeError("expected an object or boolean schema")
    compiled = validator_for(schema, offline=True, validate_formats=False,
                             keywords={"type": _PythonType})
    after = schema_path.stat()
    if (
        is_racily_clean(after, time.time_ns())
        and os.path.samestat(before, after)
        and (before.st_size, before.st_mtime_ns, before.st_ctime_ns)
        == (after.st_size, after.st_mtime_ns, after.st_ctime_ns)
    ):
        key = _schema_cache_key(schema_path, after)
        with _VALIDATOR_CACHE_LOCK:
            if len(_VALIDATOR_CACHE) >= _VALIDATOR_CACHE_MAX:
                _VALIDATOR_CACHE.clear()
            _VALIDATOR_CACHE[key] = compiled
    return compiled


def validate(schema_path: Path, value: object) -> None:
    """Validate `value` against the JSON Schema at `schema_path` with offline reference resolution."""
    from jsonschema_rs import ReferencingError

    try:
        validator = _compiled_validator(schema_path)
        errors = sorted((_json_path(error.instance_path), error.message)
                        for error in validator.iter_errors(value))
    except (OSError, TypeError, ValueError, ReferencingError) as error:
        raise ValueError(f"{schema_path}: cannot read a valid schema: {error}") from error
    if errors:
        raise ValueError(f"{schema_path}: " + "; ".join(
            f"{path}: {message}" for path, message in errors))
