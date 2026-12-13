# SPDX-License-Identifier: Apache-2.0
"""Project a validated canonical document as a single full-buffer edit."""

from toolchain.compiler_services import format_document as format_document
from toolchain.compiler_services import validate_format
from toolchain.source import SourceSnapshot


def formatting_edits(snapshot: SourceSnapshot, raw: dict[str, object]) -> list[dict[str, object]]:
    """Offer edits only for successful formatting that changes the overlay."""
    formatted = validate_format(snapshot, raw)
    if formatted is None or formatted == snapshot.text:
        return []
    return [{"range": {"start": {"line": 0, "character": 0},
                       "end": snapshot.byte_position(len(snapshot.source))},
             "newText": formatted}]
