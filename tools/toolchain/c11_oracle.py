# SPDX-License-Identifier: Apache-2.0
"""Run a freestanding C11 oracle against its own drivers and expected observations."""

import subprocess
import tempfile
from collections.abc import Callable
from pathlib import Path

from toolchain import compiler_diff
from toolchain.hashing import sha256_bytes


def _compile(source: Path, output: Path, opt: str, failure: str, *, freestanding: bool = False) -> None:
    flags = ["-ffreestanding"] if freestanding else []
    flags.extend((opt, "-Wall", "-Wextra", "-Werror"))
    if freestanding:
        flags.append("-c")
    result = subprocess.run(
        ["cc", "-std=c11", *flags, str(source), "-o", str(output)],
        capture_output=True, text=True, check=False, timeout=60,
    )
    if result.returncode != 0:
        raise RuntimeError(f"{failure}:\n{result.stderr.strip()}")


def _run(exe: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(exe)], cwd=exe.parent, capture_output=True, text=True, check=False, timeout=60)


def replay(
    *,
    label: str,
    stem: str,
    prefix: str,
    oracle: str,
    positive_driver: str,
    expected_stdout: str,
    controls: tuple[tuple[str, str, int], ...],
    fault_body: Callable[[str], str],
    ccomp: Path | None,
    ccomp_driver: str,
    include_macro: bool = True,
    trace_events: int | None = None,
) -> dict[str, object]:
    """Check both optimization levels, every fault exit and optional CompCert assembly."""
    with tempfile.TemporaryDirectory(prefix=prefix) as tmp:
        directory = Path(tmp)

        def write_source(name: str, driver: str | None = None) -> Path:
            source = directory / f"{stem}_{name}.c"
            text = f"{oracle}\n" if driver is None else f"{oracle}\n{driver}\n"
            source.write_text(text, encoding="utf-8", newline="\n")
            return source

        standalone = write_source("freestanding")
        _compile(
            standalone, standalone.with_suffix(".o"), "-O2",
            f"{label} freestanding C11 compilation failed", freestanding=True,
        )

        positive = write_source("pos", positive_driver)
        optimizations: dict[str, dict[str, object]] = {}
        for opt in ("-O0", "-O2"):
            exe = directory / f"{stem}_pos_{opt[1:]}"
            _compile(positive, exe, opt, f"{label} C11 compilation failed at {opt}")
            run = _run(exe)
            if run.returncode != 0:
                raise RuntimeError(f"{label} C11 oracle exited {run.returncode} at {opt}: {run.stderr.strip()}")
            if run.stdout != expected_stdout:
                raise ValueError(
                    f"{label} C11 stdout mismatch at {opt}: expected {expected_stdout!r}, got {run.stdout!r}"
                )
            optimizations[opt] = {
                "returncode": run.returncode,
                "stdout": run.stdout,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }

        fault_reports: list[dict[str, object]] = []
        seen_exit_codes: set[int] = set()
        for name, macro, expected_exit in controls:
            source = write_source(f"fault_{name}", f"int main(void) {{ {fault_body(macro)} }}")
            exe = source.with_suffix("")
            _compile(source, exe, "-O2", f"{label} fault control {name} compile failed")
            code = _run(exe).returncode
            if code != expected_exit or code == 0:
                raise ValueError(f"{label} fault control {name}: expected exit {expected_exit}, got {code}")
            if code in seen_exit_codes:
                raise ValueError(f"duplicate fault exit code {code} for {name}")
            seen_exit_codes.add(code)
            fault_reports.append({
                "name": name,
                **({"macro": macro} if include_macro else {}),
                "caught": True,
                "exit_code": code,
                "expected_exit": expected_exit,
            })

        if ccomp is not None:
            source = write_source("ccomp", ccomp_driver)
            result = compiler_diff.compile_c([str(ccomp)], source, directory / "ccomp_out")
            if result.exit_code != 0:
                raise RuntimeError(f"FreeHold CompCert failed on {label} oracle: {result.output}")
            compcert: dict[str, object] = {
                "available": True,
                "ccomp": str(ccomp),
                "exit_code": result.exit_code,
                "assembly_sha256": result.stream_sha256,
                "assembly_line_count": result.assembly_line_count,
            }
        else:
            compcert = {"available": False, "reason": "FreeHold ccomp executable not available"}

    return {
        "freestanding_c11_checked": True,
        "stdout": optimizations["-O0"]["stdout"],
        **({"trace_events": trace_events} if trace_events is not None else {}),
        "optimizations": optimizations,
        "fault_controls": fault_reports,
        "compcert_sail": compcert,
    }
