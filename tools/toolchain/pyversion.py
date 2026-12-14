# SPDX-License-Identifier: Apache-2.0
"""The project's Python interpreter pin, read from its package metadata."""

import platform
import re
import tomllib
from pathlib import Path

PROJECT = "tools/pyproject.toml"
_EXACT_VERSION = re.compile(r"==[1-9][0-9]*(?:\.(?:0|[1-9][0-9]*)){2}")


def supported_version(root: Path) -> str:
    """Require a single canonical major.minor.patch release."""
    project = tomllib.loads((root / PROJECT).read_text(encoding="utf-8"))
    try:
        required = project["project"]["requires-python"]
    except (KeyError, TypeError) as error:
        raise ValueError(f"{PROJECT} must declare project.requires-python") from error
    match = _EXACT_VERSION.fullmatch(required) if isinstance(required, str) else None
    if match is None:
        raise ValueError(f"{PROJECT} requires-python must pin an exact release as ==major.minor.patch")
    return match.group().removeprefix("==")


def supported_minor(root: Path) -> str:
    """Derive the language and wheel target from the interpreter pin."""
    return supported_version(root).rsplit(".", 1)[0]


def require_supported(root: Path) -> None:
    """Refuse a different interpreter before loading tools or synchronizing packages."""
    required = supported_version(root)
    found = platform.python_version()
    if found != required:
        raise ValueError(f"the tools require Python {required} from {PROJECT}; found {found}")
