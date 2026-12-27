# SPDX-License-Identifier: Apache-2.0
"""Require whole-wheel SHA-256 pins for installs outside the [project lock](../uv.lock)."""

import json
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path
from typing import cast

from toolchain import pyversion
from toolchain.jsonutil import unique_object

INVENTORY = Path("tools/qualified-wheels.json")
type Inventory = dict[str, dict[str, str]]


def read(root: Path) -> Inventory:
    data = json.loads((root / INVENTORY).read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if not isinstance(data, dict) or set(data) != {"uv", "hypothesis", "sortedcontainers"}:
        raise ValueError(f"unexpected package set in {INVENTORY}")
    for name, files in data.items():
        if not isinstance(files, dict) or not files:
            raise ValueError(f"no reviewed wheels for {name}")
        for filename, digest in files.items():
            if (not re.fullmatch(r"[A-Za-z0-9_.+-]+\.whl", filename)
                    or not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest)):
                raise ValueError(f"invalid wheel filename or SHA-256 for {name}")
    return cast("Inventory", data)


def requirements(inventory: Inventory, versions: dict[str, str]) -> str:
    """Use one requirement per package with all supported wheel hashes."""
    lines: list[str] = []
    for name, version in versions.items():
        files = inventory[name]
        if not files or any(not filename.startswith(f"{name}-{version}-") for filename in files):
            raise ValueError(f"reviewed wheels do not match {name}=={version}")
        hashes = " ".join(f"--hash=sha256:{digest}" for digest in files.values())
        lines.append(f"{name}=={version} {hashes}\n")
    return "".join(lines)


def install_uv(root: Path) -> None:
    """Install the CI bootstrap tool with pip from a fresh, hash-checked wheel."""
    pyversion.require_supported(root)
    project = tomllib.loads((root / pyversion.PROJECT).read_text(encoding="utf-8"))
    release = project["tool"]["uv"]["required-version"]
    if not re.fullmatch(r"==\d+\.\d+\.\d+", release):
        raise ValueError("uv needs an exact release pin")
    text = requirements(read(root), {"uv": release[2:]})
    with tempfile.TemporaryDirectory(prefix="holdfast-uv-") as directory:
        path = Path(directory) / "requirements.txt"
        path.write_text(text, encoding="ascii")
        subprocess.run([sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                        "--only-binary=:all:", "--no-deps", "--force-reinstall",
                        "--require-hashes", "-r", str(path)], check=True)
