# SPDX-License-Identifier: Apache-2.0
"""Lazy JSON Schema validation with Python integers and caller-owned schemas."""

import json
import os
import threading
import time
from functools import cache
from pathlib import Path
from typing import TYPE_CHECKING

from toolchain.hashing import is_racily_clean
from toolchain.jsonutil import unique_object

if TYPE_CHECKING:
    from jsonschema.protocols import Validator

_VALIDATOR_CACHE_MAX = 256
_VALIDATOR_CACHE_LOCK = threading.Lock()
_VALIDATOR_CACHE: dict[tuple[str, int, int, int, int, int], Validator] = {}


def _is_integer(_checker: object, value: object) -> bool:
    return type(value) is int


@cache
def _validator_class() -> type[Validator]:
    # Defer importing jsonschema until validation is requested.
    from jsonschema import Draft202012Validator, validators  # noqa: PLC0415

    checker = Draft202012Validator.TYPE_CHECKER.redefine("integer", _is_integer)
    return validators.extend(Draft202012Validator, type_checker=checker)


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
    from referencing import Registry  # noqa: PLC0415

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
    validator_cls = _validator_class()
    validator_cls.check_schema(schema)
    compiled = validator_cls(schema, registry=Registry())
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
    from jsonschema.exceptions import SchemaError  # noqa: PLC0415
    from referencing.exceptions import Unresolvable  # noqa: PLC0415

    try:
        validator = _compiled_validator(schema_path)
        errors = sorted(validator.iter_errors(value),
                        key=lambda error: error.json_path)
    except (OSError, ValueError, SchemaError, Unresolvable) as error:
        raise ValueError(f"{schema_path}: cannot read a valid schema: {error}") from error
    if errors:
        raise ValueError(f"{schema_path}: " + "; ".join(
            f"{error.json_path}: {error.message}" for error in errors))
