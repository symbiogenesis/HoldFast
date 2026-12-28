# SPDX-License-Identifier: Apache-2.0
"""Exercise the shared offline JSON Schema validator through its public interface."""

import json
import tempfile
from decimal import Decimal
from pathlib import Path

from tests.harness import Case, ensure, raises
from toolchain.schema import validate

INDEPENDENT_CASES = True


def _numbers() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-schema-") as temporary:
        path = Path(temporary) / "schema.json"
        path.write_text(json.dumps({
            "$defs": {"index": {"type": ["integer", "null"]}},
            "prefixItems": [{"type": "integer"}, {"$ref": "#/$defs/index"}, {"type": "number"}],
        }), encoding="utf-8")
        validate(path, [2**100, None, 1.0])
        validate(path, [0, 1, 1.25])
        for value in (True, 1.0, 1.25, Decimal(1)):
            for row in ([value, None, 1], [0, value, 1]):
                with raises(ValueError, msg=f"accepted a non-integer in {row!r}"):
                    validate(path, row)


def _paths() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-schema-") as temporary:
        path = Path(temporary) / "schema.json"
        path.write_text(json.dumps({"properties": {
            "a.b": {"type": "string"}, "1": {"type": "string"}, "a": {"items": {"type": "string"}},
        }}), encoding="utf-8")
        with raises(ValueError) as caught:
            validate(path, {"a.b": False, "1": None, "a": ["ok", 5]})
        message = str(caught.exception)
        paths = [error.partition(": ")[0] for error in message.removeprefix(f"{path}: ").split("; ")]
        ensure(message.startswith(f"{path}: ") and paths == ["$.a[1]", "$['1']", "$['a.b']"],
               f"expected sorted JSON paths in the diagnostic, got {message!r}")


def _schema_refusals() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-schema-") as temporary:
        path = Path(temporary) / "schema.json"
        other = path.with_name("other.json")
        other.write_text('{"type":"string"}', encoding="utf-8")
        for contents in ('{"type":"string","type":"string"}', '{"type":"unknown"}',
                         json.dumps('{"type":"string"}'), json.dumps({"$ref": other.as_uri()})):
            path.write_text(contents, encoding="utf-8")
            with raises(ValueError, msg=f"accepted invalid or external schema {contents}") as caught:
                validate(path, "ok")
            ensure(str(path) in str(caught.exception), "schema failure omitted the source file")


def cases() -> list[Case]:
    return [Case("schema-python-integers", _numbers), Case("schema-sorted-paths", _paths),
            Case("schema-invalid-and-external", _schema_refusals)]
