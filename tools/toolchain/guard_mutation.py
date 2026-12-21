# SPDX-License-Identifier: Apache-2.0
"""Run single-guard mutation checks against HoldFast's soundness and policy gates."""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import textwrap
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from toolchain import proofenv

DEFAULT_CATALOG = Path(__file__).resolve().with_name("guard_mutation_catalog.toml")
_ROCQ_THEOREM_RE_TEMPLATE = r"(?ms)^(?:Theorem|Lemma|Example)\s+{name}\b.*?^(?:Qed|Defined)\.\s*"


@dataclass(frozen=True)
class GuardEntry:
    """One cataloged single-guard mutation target."""

    guard_id: str
    suite: Literal["python", "rocq"]
    file: str
    description: str
    anchor: str
    replacement: str
    positive_code: str = ""
    negative_code: str = ""
    negative_theorem: str = ""
    positive_snippet: str = ""


def load_catalog(path: Path) -> tuple[GuardEntry, ...]:
    """Load and validate guard mutation entries from a TOML catalog."""
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    entries = raw.get("guard")
    if not isinstance(entries, list) or not entries:
        raise ValueError(f"guard mutation catalog {path} has no [[guard]] entries")
    seen: set[str] = set()
    parsed: list[GuardEntry] = []
    for idx, item in enumerate(entries):
        if not isinstance(item, dict):
            raise TypeError(f"guard[{idx}] must be a table")
        guard_id = str(item.get("id", "")).strip()
        suite_raw = str(item.get("suite", "")).strip()
        file_rel = str(item.get("file", "")).strip()
        description = str(item.get("description", "")).strip()
        anchor = item.get("anchor")
        replacement = item.get("replacement")
        if not guard_id or guard_id in seen:
            raise ValueError(f"guard[{idx}] has missing or duplicate id {guard_id!r}")
        if suite_raw not in ("python", "rocq"):
            raise ValueError(f"guard {guard_id!r} has unsupported suite {suite_raw!r}")
        if not file_rel or Path(file_rel).is_absolute() or ".." in Path(file_rel).parts:
            raise ValueError(f"guard {guard_id!r} has invalid repository-relative file {file_rel!r}")
        if not isinstance(anchor, str) or not anchor:
            raise ValueError(f"guard {guard_id!r} requires a non-empty string anchor")
        if not isinstance(replacement, str):
            raise TypeError(f"guard {guard_id!r} requires a string replacement")
        seen.add(guard_id)
        if suite_raw == "python":
            pos = str(item.get("positive_code", "")).strip()
            neg = str(item.get("negative_code", "")).strip()
            if not pos or not neg:
                raise ValueError(f"python guard {guard_id!r} requires positive_code and negative_code")
            parsed.append(GuardEntry(
                guard_id=guard_id,
                suite="python",
                file=file_rel,
                description=description,
                anchor=anchor,
                replacement=replacement,
                positive_code=pos,
                negative_code=neg,
            ))
        else:
            thm = str(item.get("negative_theorem", "")).strip()
            snip = str(item.get("positive_snippet", "")).strip()
            if not thm or not snip:
                raise ValueError(f"rocq guard {guard_id!r} requires negative_theorem and positive_snippet")
            parsed.append(GuardEntry(
                guard_id=guard_id,
                suite="rocq",
                file=file_rel,
                description=description,
                anchor=anchor,
                replacement=replacement,
                negative_theorem=thm,
                positive_snippet=snip,
            ))
    return tuple(parsed)


def _validate_anchor(root: Path, entry: GuardEntry) -> str:
    target = (root / entry.file).resolve()
    resolved_root = root.resolve()
    if not target.is_relative_to(resolved_root) or not target.is_file():
        raise ValueError(f"guard {entry.guard_id!r} target missing: {entry.file}")
    text = target.read_text(encoding="utf-8")
    count = text.count(entry.anchor)
    if count != 1:
        raise ValueError(
            f"guard {entry.guard_id!r} anchor must appear exactly once in {entry.file}, found {count}",
        )
    return text


def substitute_at[T: (str, bytes)](source: T, start: int, before: T, after: T) -> T:
    """Change one validated site, retaining every other input byte."""
    stop = start + len(before)
    if start < 0 or not before or source[start:stop] != before:
        raise ValueError("missing or stale mutation site")
    return source[:start] + after + source[stop:]


def _run_python_probe(tools_dir: Path, override_rel_to_tools: str | None, mutated_source: str | None, code: str) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        search_paths = [str(tools_dir)]
        if override_rel_to_tools is not None and mutated_source is not None:
            overlay = work / "overlay"
            dest = overlay / override_rel_to_tools
            dest.parent.mkdir(parents=True, exist_ok=True)
            # Shadow only the single mutated module by mirroring package __init__.py files as re-export shims
            parts = Path(override_rel_to_tools).parts
            cur_overlay = overlay
            cur_real = tools_dir
            for pkg in parts[:-1]:
                cur_overlay = cur_overlay / pkg
                cur_real = cur_real / pkg
                cur_overlay.mkdir(parents=True, exist_ok=True)
                init_real = cur_real / "__init__.py"
                init_overlay = cur_overlay / "__init__.py"
                if init_real.is_file():
                    init_lines = init_real.read_text(encoding="utf-8").splitlines(keepends=True)
                    insert_at = 0
                    for idx, line in enumerate(init_lines):
                        stripped_line = line.strip()
                        if stripped_line.startswith("from __future__ import "):
                            insert_at = idx + 1
                    path_stmt = f"__path__ = [{str(cur_overlay)!r}, {str(cur_real)!r}]\n"
                    init_lines.insert(insert_at, path_stmt)
                    init_overlay.write_text("".join(init_lines), encoding="utf-8")
            dest.write_text(mutated_source, encoding="utf-8")
            search_paths.insert(0, str(overlay))
        runner = work / "probe.py"
        indented_code = textwrap.indent(textwrap.dedent(code).strip(), "    ")
        script = (
            "import sys\n"
            f"for p in reversed({search_paths!r}):\n"
            "    sys.path.insert(0, p)\n"
            "try:\n"
            f"{indented_code}\n"
            "except Exception as exc:\n"
            "    sys.stderr.write(f'{type(exc).__name__}: {exc}\\n')\n"
            "    raise SystemExit(1)\n"
        )
        runner.write_text(script, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-I", str(runner)],
            cwd=work,
            capture_output=True,
            text=True,
            check=False,
            timeout=30,
        )
        output = (proc.stdout + proc.stderr).strip()
        return proc.returncode == 0, output


def _strip_rocq_theorem(source: str, theorem_name: str, snippet: str) -> str:
    pattern = re.compile(_ROCQ_THEOREM_RE_TEMPLATE.format(name=re.escape(theorem_name)))
    stripped, count = pattern.subn("", source)
    if count != 1:
        raise ValueError(f"expected theorem {theorem_name!r} once for Rocq sanity check, found {count}")
    return f"{stripped.rstrip()}\n\n{snippet}\n" if snippet else stripped


def _run_rocq_file(rocq_cmd: list[str], source: str, stem: str) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        v_path = work / f"{stem}.v"
        v_path.write_text(source, encoding="utf-8")
        proc = subprocess.run(
            [*rocq_cmd, "-q", v_path.name],
            cwd=work,
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        return proc.returncode == 0, (proc.stdout + proc.stderr).strip()


def _rocq_available() -> list[str] | None:
    if proofenv.switch_bin(proofenv.ROCQ_SWITCH) is None:
        return None
    try:
        return proofenv.rocq_command()
    except SystemExit:
        return None


def _evaluate_python_guard(root: Path, entry: GuardEntry, original: str) -> dict[str, object]:
    tools_dir = (root / "tools").resolve()
    rel_to_tools = Path(entry.file).relative_to("tools").as_posix()
    base_pos_ok, base_pos_err = _run_python_probe(tools_dir, None, None, entry.positive_code)
    if not base_pos_ok:
        return {
            "id": entry.guard_id,
            "suite": "python",
            "file": entry.file,
            "status": "baseline_error",
            "detail": f"unmodified positive check failed: {base_pos_err}",
        }
    base_neg_ok, _ = _run_python_probe(tools_dir, None, None, entry.negative_code)
    if base_neg_ok:
        return {
            "id": entry.guard_id,
            "suite": "python",
            "file": entry.file,
            "status": "baseline_error",
            "detail": "unmodified negative probe unexpectedly succeeded",
        }
    mutated = substitute_at(original, original.index(entry.anchor), entry.anchor, entry.replacement)
    mut_pos_ok, mut_pos_err = _run_python_probe(tools_dir, rel_to_tools, mutated, entry.positive_code)
    if not mut_pos_ok:
        return {
            "id": entry.guard_id,
            "suite": "python",
            "file": entry.file,
            "status": "stillborn",
            "detail": f"mutated module failed positive check: {mut_pos_err}",
        }
    mut_neg_ok, mut_neg_err = _run_python_probe(tools_dir, rel_to_tools, mutated, entry.negative_code)
    if not mut_neg_ok:
        return {
            "id": entry.guard_id,
            "suite": "python",
            "file": entry.file,
            "status": "survived",
            "detail": f"negative probe still rejected after mutation: {mut_neg_err}",
        }
    return {
        "id": entry.guard_id,
        "suite": "python",
        "file": entry.file,
        "status": "killed",
        "detail": entry.description,
    }


def _evaluate_rocq_guard(entry: GuardEntry, original: str, rocq_cmd: list[str]) -> dict[str, object]:
    base_ok, base_err = _run_rocq_file(rocq_cmd, original, "Baseline")
    if not base_ok:
        return {
            "id": entry.guard_id,
            "suite": "rocq",
            "file": entry.file,
            "status": "baseline_error",
            "detail": f"unmodified Rocq file failed: {base_err}",
        }
    mutated = substitute_at(original, original.index(entry.anchor), entry.anchor, entry.replacement)
    # Remove the targeted refutation theorem (plus any subsequent theorem in the same module section
    # that relies on the weakened helper) and verify positive sanity snippet still compiles cleanly.
    pos_source = _strip_rocq_theorem(mutated, entry.negative_theorem, entry.positive_snippet)
    if entry.guard_id == "rocq_minicic_strict_positivity":
        pos_source = _strip_rocq_theorem(pos_source, "strict_positivity_rejects_nested_negative", "")
    pos_ok, pos_err = _run_rocq_file(rocq_cmd, pos_source, "MutatedPos")
    if not pos_ok:
        return {
            "id": entry.guard_id,
            "suite": "rocq",
            "file": entry.file,
            "status": "stillborn",
            "detail": f"mutated Rocq positive check failed: {pos_err}",
        }
    neg_ok, _ = _run_rocq_file(rocq_cmd, mutated, "MutatedNeg")
    if neg_ok:
        return {
            "id": entry.guard_id,
            "suite": "rocq",
            "file": entry.file,
            "status": "survived",
            "detail": f"negative theorem {entry.negative_theorem} unexpectedly passed after mutation",
        }
    return {
        "id": entry.guard_id,
        "suite": "rocq",
        "file": entry.file,
        "status": "killed",
        "detail": entry.description,
    }


def evaluate_catalog(
    root: Path,
    *,
    catalog_path: Path | None = None,
    suite: Literal["all", "python", "rocq"] = "all",
    require_rocq: bool = False,
) -> dict[str, object]:
    """Run all selected guard-mutation checks and return a structured verdict."""
    resolved_catalog = (catalog_path or DEFAULT_CATALOG).resolve()
    entries = load_catalog(resolved_catalog)
    selected = [entry for entry in entries if suite in {"all", entry.suite}]
    sources = {entry.guard_id: _validate_anchor(root, entry) for entry in selected}

    rocq_cmd: list[str] | None = None
    skipped_suites: list[str] = []
    if any(entry.suite == "rocq" for entry in selected):
        rocq_cmd = _rocq_available()
        if rocq_cmd is None:
            if require_rocq or suite == "rocq":
                raise RuntimeError("Rocq toolchain is required for the rocq guard-mutation suite")
            skipped_suites.append("rocq")

    results: list[dict[str, object]] = []
    for entry in selected:
        original = sources[entry.guard_id]
        if entry.suite == "python":
            results.append(_evaluate_python_guard(root, entry, original))
        elif rocq_cmd is not None:
            results.append(_evaluate_rocq_guard(entry, original, rocq_cmd))

    killed = sum(1 for row in results if row["status"] == "killed")
    survived = sum(1 for row in results if row["status"] == "survived")
    stillborn = sum(1 for row in results if row["status"] == "stillborn")
    baseline_errors = sum(1 for row in results if row["status"] == "baseline_error")
    total = len(results)
    accepted = total > 0 and killed == total and survived == 0 and stillborn == 0 and baseline_errors == 0
    return {
        "schema": 1,
        "catalog": str(resolved_catalog),
        "suite": suite,
        "status": "passed" if accepted else "failed",
        "accepted": accepted,
        "total": total,
        "killed": killed,
        "survived": survived,
        "stillborn": stillborn,
        "baseline_errors": baseline_errors,
        "skipped_suites": skipped_suites,
        "results": results,
    }
