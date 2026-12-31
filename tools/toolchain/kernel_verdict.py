# SPDX-License-Identifier: Apache-2.0
"""Shared dual replay contract for [verification statements](../../docs/assurance/workflow-contract.md#dual-kernel-replay)."""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from time import perf_counter_ns
from typing import cast

from toolchain import minicic_checker
from toolchain.hashing import file_sha256, sha256_bytes

SCHEMA = "holdfast-kernel-replay/1"
_SHA256 = re.compile("[0-9a-f]{64}")
_FIELDS = {
    "schema", "minicic_status", "rocq_status", "minicic_ok", "rocqchk_ok", "agreed", "accepted",
    "rocq_verified", "assumptions", "error", "checker_sha256", "source_sha256", "root_unit",
    "checked_units", "digest_sha256", "checked_declarations",
}


def outcomes(minicic_ok: bool, rocqchk_ok: bool) -> dict[str, bool]:
    return {"minicic_ok": minicic_ok, "rocqchk_ok": rocqchk_ok, "agreed": minicic_ok and rocqchk_ok}


def _summary(record: dict[str, object]) -> dict[str, object]:
    """Read a boolean summary supplied by a receipt without inventing a replay identity."""
    if record.keys() - {"minicic_ok", "rocqchk_ok", "rocq_ok", "accepted", "agreed"}:
        raise ValueError("unrecognized dual-kernel summary fields")
    mini = record.get("minicic_ok", record.get("accepted"))
    rocq = record.get("rocqchk_ok", record.get("rocq_ok"))
    if not isinstance(mini, bool) or not isinstance(rocq, bool):
        raise TypeError("dual-kernel summary requires two boolean results")
    flags = outcomes(mini, rocq)
    for name, value in {**flags, "accepted": mini, "rocq_ok": rocq}.items():
        if name in record and record[name] is not value:
            raise ValueError(f"inconsistent dual-kernel summary field {name}")
    return dict(flags)


def _digests(value: object) -> dict[str, str]:
    if not isinstance(value, dict) or not all(
        isinstance(name, str) and name and isinstance(digest, str) and _SHA256.fullmatch(digest) for name, digest in value.items()
    ):
        raise ValueError("invalid dual-kernel SHA-256 inventory")
    return cast("dict[str, str]", value)


def validate(value: object) -> dict[str, object]:
    """Validate producer output or an embedded summary. Derive agreement at every read."""
    if not isinstance(value, dict):
        raise TypeError("dual-kernel result must be an object")
    record = cast("dict[str, object]", value)
    if "schema" not in record:
        return _summary(record)
    if record.get("schema") != SCHEMA or record.keys() != _FIELDS:
        raise ValueError("unsupported dual-kernel replay schema")
    mini = record.get("minicic_status")
    rocq = record.get("rocq_status")
    if mini not in ("accepted", "rejected", "unsupported", "exhausted") or rocq not in (
        "accepted", "failed", "exhausted", "not_run",
    ):
        raise ValueError("invalid dual-kernel checker status")
    if (mini == "accepted") != (rocq != "not_run"):
        raise ValueError("Rocq replay requires successful independent checking")
    flags = outcomes(mini == "accepted", rocq == "accepted")
    for name, result in {**flags, "accepted": flags["agreed"], "rocq_verified": flags["rocqchk_ok"]}.items():
        if record.get(name) is not result:
            raise ValueError(f"missing or inconsistent dual-kernel field {name}")
    if record.get("assumptions") != []:
        raise ValueError("dual replay requires an empty assumption allowance")
    declarations = record["checked_declarations"]
    if not isinstance(declarations, list) or not all(isinstance(declaration, str) and declaration for declaration in declarations):
        raise ValueError("malformed dual-kernel declaration inventory")
    error = record.get("error")
    if not isinstance(error, str) or bool(error) == flags["agreed"]:
        raise ValueError("dual-kernel diagnostic disagrees with result")

    checkers = _digests(record.get("checker_sha256"))
    expected = {"minicic", "rocq", "rocqchk"} if flags["rocqchk_ok"] else {"minicic"}
    if checkers.keys() != expected:
        raise ValueError("missing or unexpected dual-kernel checker identity")
    sources = _digests(record.get("source_sha256"))
    root = record.get("root_unit")
    order = record.get("checked_units")
    if not isinstance(root, str) or root not in sources or len(sources) > 64:
        raise ValueError("invalid dual-kernel package root or size")
    if len({unit.casefold() for unit in sources}) != len(sources):
        raise ValueError("duplicate dual-kernel unit")
    if flags["minicic_ok"]:
        if (not isinstance(order, list) or len(order) != len(sources)
                or not all(isinstance(unit_name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", unit_name) for unit_name in order)
                or set(order) != sources.keys() or order[-1] != root):
            raise ValueError("dual-kernel closure differs from source inventory")
        if minicic_checker.package_digest(order, sources) != record.get("digest_sha256"):
            raise ValueError("dual-kernel closure digest mismatch")
    elif order != [] or declarations or record.get("digest_sha256") != "":
        raise ValueError("unchecked package claims a checked closure")
    return {**record, **flags}


def independent_report(verdict: minicic_checker.MiniCicVerdict, units: dict[str, bytes]) -> dict[str, object]:
    report: dict[str, object] = {
        "accepted": verdict.accepted,
        "minicic_status": verdict.status,
        "checked_declarations": list(verdict.checked_declarations),
        "assumptions": list(verdict.assumptions),
        "digest_sha256": verdict.digest_sha256,
        "error": verdict.error,
    }
    if units:
        report["checked_units"] = list(verdict.checked_units)
        report["source_sha256"] = {unit: sha256_bytes(data) for unit, data in units.items()}
    return report


def _replay_rocq(directory: Path, units: list[tuple[str, bytes]]) -> dict[str, str]:
    from toolchain import proofenv, rocq_cache

    compiler = [*proofenv.rocq_command(), "-q"]
    compiler_digest = rocq_cache.compiler_sha256(compiler)
    checker_digest = rocq_cache.compiler_sha256(proofenv.rocqchk_command())
    if compiler_digest is None or checker_digest is None:
        raise RuntimeError("cannot identify the Rocq compiler and checker")
    rocq_cache.materialize_units(
        directory, [(f"{name}.v", data) for name, data in units],
        compiler=compiler, compile_fn=rocq_cache.compile_minicic_unit, use_default_cache=False,
    )
    if rocq_cache.check_kernel(directory, [name for name, _ in units], use_cache=False):
        raise RuntimeError("Rocq replay reported assumptions")
    return {"rocq": compiler_digest, "rocqchk": checker_digest}


@dataclass(frozen=True)
class Replay:
    report: dict[str, object]
    verdict: minicic_checker.MiniCicVerdict
    minicic_ns: int
    rocq_and_rocqchk_ns: int

    @property
    def declarations(self) -> tuple[str, ...]:
        return self.verdict.checked_declarations


def minicic_digest() -> str:
    """Bind the independent checker and its guarded arithmetic implementation in order."""
    paths = (Path(minicic_checker.__file__), Path(__file__).with_name("minicic_arithmetic.py"))
    sources = {path.name: file_sha256(path) for path in paths}
    return minicic_checker.package_digest(tuple(sources), sources)


def replay(
    root: str, units: dict[str, bytes], directory: Path, *, jobs: int = 1, reference: bool = False,
    shadow: bool = False, folds: list[minicic_checker.ArithmeticFold] | None = None,
) -> Replay:
    """Check both kernels once, leaving compiled units in the caller's fresh directory."""
    started = perf_counter_ns()
    verdict = minicic_checker.check_gallina_package(root, units, jobs=jobs, reference=reference, shadow=shadow, folds=folds)
    checked = perf_counter_ns()
    report = independent_report(verdict, units)
    checkers = {"minicic": minicic_digest()}
    rocq_status = "not_run"
    rocq_ns = 0
    if verdict.accepted:
        before_rocq = perf_counter_ns()
        try:
            checkers.update(_replay_rocq(directory, [(unit, units[unit]) for unit in verdict.checked_units]))
        except (subprocess.TimeoutExpired, TimeoutError) as error:
            rocq_status = "exhausted"
            report["error"] = str(error) or "Rocq replay timed out"
        except (OSError, RuntimeError, ValueError, SystemExit) as error:
            rocq_status = "failed"
            report["error"] = str(error) or "Rocq replay failed"
        else:
            rocq_status = "accepted"
        rocq_ns = perf_counter_ns() - before_rocq
    flags = outcomes(verdict.accepted, rocq_status == "accepted")
    report.update(flags)
    report.update(schema=SCHEMA, root_unit=root, checker_sha256=checkers,
                  rocq_status=rocq_status, accepted=flags["agreed"], rocq_verified=flags["rocqchk_ok"])
    return Replay(validate(report), verdict, checked - started, rocq_ns)
