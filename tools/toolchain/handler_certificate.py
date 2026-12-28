# SPDX-License-Identifier: Apache-2.0
"""Common input and kernel boundary for handler execution certificates."""

import json
import subprocess
from pathlib import Path
from typing import cast

from toolchain import jsonutil, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes


def fields(value: object, keys: set[str], label: str) -> dict[str, object]:
    if not isinstance(value, dict) or set(value) != keys:
        raise ValueError(f"{label} requires exactly {sorted(keys)}")
    return cast("dict[str, object]", value)


def natural(value: object, label: str, maximum: int = 1024) -> int:
    if type(value) is not int or not 0 <= value <= maximum:
        raise ValueError(f"{label} requires a natural number up to {maximum}")
    return value


def sequence(value: object, label: str, maximum: int = 64) -> list[object]:
    if not isinstance(value, list) or len(value) > maximum:
        raise ValueError(f"{label} requires a list with at most {maximum} entries")
    return cast("list[object]", value)


def read(path: Path) -> tuple[object, str]:
    with path.open("rb") as stream:
        raw = stream.read(65537)
    if len(raw) > 65536 or jsonutil.exceeds_nesting(raw, 64):
        raise ValueError("handler input exceeds 64 KiB or 64 nesting levels")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=jsonutil.unique_object), sha256_bytes(raw)


def audit(root: Path, dependencies: tuple[str, ...], theorem_refs: tuple[str, ...],
          source: str, digest: str) -> dict[str, object]:
    units = [(name + ".v", (root / "tools" / "rocq" / (name + ".v")).read_bytes()) for name in dependencies]
    units.append(("HandlerWitness.v", source.encode("utf-8")))
    for name, data in units:
        text = data.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError(f"unexpected assumption in {name}")
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=(*dependencies, "HandlerWitness"), theorem_refs=theorem_refs,
            module_name="HandlerWitness", prefix="holdfast-handler-witness-",
        )
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"handler witness replay failed {exc.stderr or exc.stdout}") from exc
    if axioms:
        raise ValueError(f"unexpected kernel assumptions {axioms}")
    return {
        "accepted": True, "input_sha256": digest, "rocqchk_axioms": axioms,
        "units": {name: sha256_bytes(data) for name, data in units}, "theorems": list(theorem_refs),
    }
