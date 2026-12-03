# SPDX-License-Identifier: Apache-2.0
"""Purecap compiler differential harness, assembly composer, and simulator runner."""

import json
import re
import shutil
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Final

from filelock import FileLock

from toolchain import asm, commit_trace, dialect, image, proofenv
from toolchain.atomic import atomic_path, publish_report
from toolchain.dialect import AsmError
from toolchain.hashing import file_sha256, sha256_bytes

_ORIG_SUBPROCESS_RUN_ID = id(subprocess.run)

# Harness stack size in bytes in `.data`.
STACK_BYTES: Final = 16384

# HTIF exit-code offset distinguishing traps (`TRAP_BASE | mcause`) from `main` return values (`0..255`).
TRAP_BASE: Final = 0x100

INST_LIMIT: Final = 1_000_000
COMPILE_TIMEOUT: Final = 120
RUN_TIMEOUT: Final = 60


def _observe_process(command: list[str], done: subprocess.CompletedProcess[str], log: Path,
                     observations: list[dict[str, object]] | None, cwd: Path | None = None) -> None:
    """Retain complete decoded streams only when an evidence consumer requests them."""
    if observations is None:
        return
    stdout, stderr = done.stdout.encode("utf-8"), done.stderr.encode("utf-8")
    raw = stdout + stderr
    log.write_bytes(raw)
    observation: dict[str, object] = {
        "command": command, "returncode": done.returncode,
        "log": str(log), "log_sha256": sha256_bytes(raw),
        "stdout_bytes": len(stdout), "stdout_sha256": sha256_bytes(stdout),
        "stderr_bytes": len(stderr), "stderr_sha256": sha256_bytes(stderr),
    }
    if cwd is not None:
        observation["cwd"] = str(cwd)
    observations.append(observation)


@dataclass(frozen=True)
class Refusal:
    """Assembly refusal with a one-based stream line, or zero for a stream-level failure."""

    kind: str
    name: str
    line: int
    detail: str = ""


_NUMERIC_LABEL_RE = re.compile(r"(\d+)\s*:")
_RELOCATION_RE = re.compile(r"%[A-Za-z_]+\(")
_ASM_ERROR_RE = re.compile(r"^(.*?):(\d+): (.*)$", re.DOTALL)


def normalize(stream: str) -> str:
    """Normalize CompCert tabs to spaces. Its string literals contain no tabs."""
    return stream.replace("\t", " ")


def _split(raw: str) -> tuple[list[str], str]:
    """Isolate the instruction. Keep numeric label colons for refusals."""
    text = raw.split("#", 1)[0].split("//", 1)[0].strip()
    labels: list[str] = []
    while text:
        label = asm.LABEL_RE.match(text) or _NUMERIC_LABEL_RE.match(text)
        if not label:
            break
        labels.append(label.group(1) + (":" if label.re is _NUMERIC_LABEL_RE else ""))
        text = text[label.end():].strip()
    return labels, text


def _head(raw: str) -> tuple[str, str] | None:
    """Mnemonic or directive plus operands, or None."""
    _, text = _split(raw)
    if not text:
        return None
    head, _, rest = text.partition(" ")
    return head.lower(), rest.strip()


def _directive_refusal(head: str, rest: str, number: int) -> Refusal | None:
    """Ask the parser whether it accepts this directive line alone, returning any refusal wording."""
    try:
        asm.Assembler(f"{head} {rest}".strip(), "stream")
    except AsmError as exc:
        message = str(exc).partition(": ")[2] or str(exc)
        if message.startswith("no directive"):
            return Refusal("directive", head, number)
        if message.startswith("no section"):
            return Refusal("section", rest.partition(",")[0].strip(), number)
        return Refusal("operand", head, number, message)
    return None


def refusals(stream: str) -> list[Refusal]:
    """Refuse unknown mnemonics or directives before layout. Assemble checks operands."""
    found: list[Refusal] = []
    for number, raw in enumerate(normalize(stream).splitlines(), 1):
        labels, text = _split(raw)
        found += [Refusal("label", label, number) for label in labels if label[0].isdigit()]
        found += [Refusal("relocation", found_at.group()[:-1], number)
                  for found_at in _RELOCATION_RE.finditer(text)]
        parsed = _head(raw)
        if parsed is None:
            continue
        head, rest = parsed
        if head.startswith("."):
            refused = _directive_refusal(head, rest, number)
            if refused is not None:
                found.append(refused)
        elif head not in asm.PSEUDO_INSTRUCTIONS and head not in dialect.TABLE:
            found.append(Refusal("mnemonic", head, number))
    return found


# =====================================================================================
# The harness, and assembling a stream under it
# =====================================================================================

_SETUP: Final = f"""\
        .text
        .globl _start
_start:
        cmove   c4, c1
        la      c9, __holdfast_handler
        cspecialrw cnull, mtcc, c9
        li      t0, __holdfast_stack
        csetaddr csp, c4, t0
        li      t1, {STACK_BYTES}
__holdfast_stack_bounds:
        csetbounds csp, csp, t1
        li      t1, 0xFFE
        candperm csp, csp, t1
        li      t0, __holdfast_stack_top
        csetaddr csp, csp, t0
        call    main
"""

PROLOGUE: Final = f"""\
# The harness derives authority from the store-side root capability.
# The scalar ABI reserves c4 across main. Allocatable registers may be overwritten.
# Clearing permission bit 0 makes the stack capability local while preserving
# its store-local permission.
{_SETUP}\
        beqz    a0, __holdfast_pass
        andi    gp, a0, 0xFF
        bnez    gp, __holdfast_fail
        li      gp, 0xFF
__holdfast_fail:
        slli    t0, gp, 1
        ori     t0, t0, 1
        j       __holdfast_exit
__holdfast_pass:
        li      t0, 1
__holdfast_exit:
        li      t1, tohost
        csetaddr c31, c4, t1
        sd      t0, 0(c31)
__holdfast_halt:
        j       __holdfast_halt
__holdfast_handler:
        csrr    t0, mcause
        andi    t0, t0, 0xFF
        ori     gp, t0, 0x100
        j       __holdfast_fail
# --- the emitted stream follows ---
"""

EPILOGUE: Final = f"""\
# --- the emitted stream ends ---
        .data
        .align  3
tohost:
        .dword  0
        .align  8
__holdfast_stack:
        .space  {STACK_BYTES}
__holdfast_stack_top:
"""


def compose(stream: str, prologue: str = PROLOGUE) -> str:
    """The composite the assembler is handed: the harness around the normalized stream."""
    body = normalize(stream)
    if body and not body.endswith("\n"):
        body += "\n"
    return prologue + body + EPILOGUE


def assemble_bytes(
    stream: str,
    name: str,
    prologue: str = PROLOGUE,
    *,
    section_limit: int | None = None,
) -> tuple[list[Refusal], bytes, dict[str, tuple[str, int]], int]:
    """Assemble prologue plus stream in memory and return ``(refusals, elf_bytes, symbols, byte_count)``."""
    found = refusals(stream)
    if found:
        return found, b"", {}, 0
    main_line = next((line for line, raw in enumerate(stream.splitlines(), 1) if "main" in _split(raw)[0]), None)
    if main_line is None:
        return [Refusal("symbol", "main", 0, "the stream defines no `main`")], b"", {}, 0
    try:
        assembler = asm.Assembler(compose(stream, prologue), name, section_limit=section_limit)
        sections, symbols, entry = assembler.assemble()
    except AsmError as exc:
        return [_layout_refusal(exc, stream, prologue.count("\n"))], b"", {}, 0
    text = next(s for s in sections if s.name == ".text")
    section, address = symbols["main"]
    if (section != text.name or address % 4 or address < text.addr
            or address + 4 > text.addr + len(text.data)):
        return [Refusal("symbol", "main", main_line,
                        "main must identify a complete aligned word in the executable text")], b"", {}, 0
    if len(text.data) > asm.DATA_BASE - asm.TEXT_BASE:
        return [Refusal("layout", ".text", 0,
                        f"{len(text.data)} bytes of text reach the data section at "
                        f"{asm.DATA_BASE:#x}")], b"", {}, 0
    return [], image.build_elf_bytes(sections, symbols, entry), symbols, sum(len(s.data) for s in sections)


@lru_cache(maxsize=64)
def assemble_bytes_cached(
    stream: str,
    name: str,
    prologue: str = PROLOGUE,
    section_limit: int | None = None,
) -> tuple[tuple[Refusal, ...], bytes, tuple[tuple[str, tuple[str, int]], ...], int]:
    """Assemble prologue plus stream in memory, returning immutable cached artifacts."""
    refused, elf_bytes, symbols, image_bytes = assemble_bytes(
        stream, name, prologue, section_limit=section_limit,
    )
    return tuple(refused), elf_bytes, tuple(symbols.items()), image_bytes


def assemble(stream: str, name: str, elf: Path, prologue: str = PROLOGUE, *,
             labels: dict[str, tuple[str, int]] | None = None,
             section_limit: int | None = None) -> tuple[list[Refusal], int]:
    """Assemble prologue plus stream and return (refusals, byte_count).
    Collect all dialect/directive refusals before layout and operand checks. Write ELF only on success.
    """
    refused, elf_bytes, symbols, image_bytes = assemble_bytes(
        stream, name, prologue, section_limit=section_limit,
    )
    if refused:
        return refused, 0
    elf.write_bytes(elf_bytes)
    if labels is not None:
        labels.update(symbols)
    return [], image_bytes


def _layout_refusal(exc: AsmError, stream: str, offset: int) -> Refusal:
    """Report a composite diagnostic at its stream-relative line, excluding offset prologue lines."""
    message = str(exc)
    matched = _ASM_ERROR_RE.match(message)
    if matched is None:
        return Refusal("operand", "?", 0, message)
    number = int(matched.group(2)) - offset
    message = matched.group(3)
    lines = normalize(stream).splitlines()
    if 1 <= number <= len(lines):
        parsed = _head(lines[number - 1])
        return Refusal("operand", parsed[0] if parsed else "?", number, message)
    # Report errors outside the stream against the harness's composite line number.
    return Refusal("operand", "harness", 0, f"line {matched.group(2)} of the composite: "
                                            f"{message}")


# =====================================================================================
# The compiler, and the emulator
# =====================================================================================


@dataclass(frozen=True)
class PreprocessingResult:
    """Run ccomp -E on .c in its source directory or copy .i verbatim. Digest all includes."""

    argv: tuple[str, ...]
    cwd: str
    exit_code: int
    output: str
    path: Path
    source_sha256: str
    sha256: str


def preprocess_c(ccomp: list[str], source: Path, fresh: Path,
                 timeout: int = COMPILE_TIMEOUT, *,
                 observations: list[dict[str, object]] | None = None) -> PreprocessingResult:
    source, fresh = source.resolve(), fresh.resolve()
    fresh.mkdir(parents=True, exist_ok=True)
    unit = fresh / f"{source.stem}.i"
    argv = (*ccomp, "-E", source.name, "-o", str(unit))
    digest = ""
    try:
        raw = source.read_bytes()
        digest = sha256_bytes(raw)
        if source.suffix == ".i":
            if source != unit:
                unit.unlink(missing_ok=True)
                unit.write_bytes(raw)
            return PreprocessingResult((), str(source.parent), 0, "already preprocessed", unit, digest, digest)
        unit.unlink(missing_ok=True)
        done = subprocess.run(argv, cwd=source.parent, capture_output=True, encoding="utf-8",
                              errors="replace", timeout=timeout, check=False)
        _observe_process(list(argv), done, fresh / f"{source.stem}.preprocess.log",
                         observations, source.parent)
        output = (done.stderr + done.stdout).strip()[:600]
        if done.returncode != 0 or not unit.is_file():
            return PreprocessingResult(argv, str(source.parent), done.returncode,
                                       output or "preprocessor wrote nothing", unit, digest, "")
        if source.read_bytes() != raw:
            return PreprocessingResult(argv, str(source.parent), -1,
                                       "source changed during preprocessing", unit, digest, "")
        return PreprocessingResult(argv, str(source.parent), 0, output, unit, digest,
                                   file_sha256(unit))
    except subprocess.TimeoutExpired:
        output = f"preprocessor had no exit within {timeout}s"
    except (OSError, ValueError) as err:
        output = f"could not preprocess: {err}"
    return PreprocessingResult(argv, str(source.parent), -1, output, unit, digest, "")


@dataclass(frozen=True)
class CompilationResult:
    """Command, process output and assembly from one CompCert compilation."""

    argv: tuple[str, ...]
    exit_code: int
    output: str
    stream: str | None
    stream_sha256: str
    assembly_line_count: int
    preprocessed: PreprocessingResult


def _ccomp_cache_root() -> Path | None:
    cache = proofenv.build_root() / "ccomp-cache"
    kind = proofenv.filesystem(cache)
    if not kind or kind in proofenv.CROSS_OS_FILESYSTEMS | proofenv.VOLATILE_FILESYSTEMS:
        return None
    return cache


def _ccomp_cache_info(ccomp: Sequence[str], observations: object) -> tuple[Path, str] | None:
    if observations is not None or id(subprocess.run) != _ORIG_SUBPROCESS_RUN_ID or not ccomp:
        return None
    if any(arg.startswith("-d") for arg in ccomp[1:]):
        return None
    cache_root = _ccomp_cache_root()
    if cache_root is None:
        return None
    candidate = Path(ccomp[0])
    executable = str(candidate) if candidate.is_file() else shutil.which(ccomp[0])
    if executable is None:
        return None
    exe_path = Path(executable)
    return (cache_root, file_sha256(exe_path)) if exe_path.is_file() else None


def _ccomp_cache_key(ccomp: Sequence[str], ccomp_sha256: str, prepared: PreprocessingResult, out_name: str) -> str:
    identity = json.dumps({
        "schema": 1,
        "ccomp_sha256": ccomp_sha256,
        "args": list(ccomp[1:]),
        "unit_name": prepared.path.name,
        "out_name": out_name,
        "preprocessed_sha256": prepared.sha256,
    }, sort_keys=True, separators=(",", ":"))
    return sha256_bytes(identity.encode("utf-8"))


def _read_ccomp_cache(entry: Path, key: str) -> tuple[bytes, str, str] | None:
    receipt_path = entry / "receipt.json"
    out_path = entry / "out.s"
    if not receipt_path.is_file() or not out_path.is_file():
        return None
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("schema") != 1 or receipt.get("key") != key:
        return None
    expected_sha = receipt.get("stream_sha256")
    output = receipt.get("output")
    if not isinstance(expected_sha, str) or not isinstance(output, str):
        return None
    try:
        raw = out_path.read_bytes()
    except OSError:
        return None
    return (raw, expected_sha, output) if sha256_bytes(raw) == expected_sha else None


def _compile_uncached(argv: list[str], fresh: Path, out: Path,
                      timeout: int, observations: list[dict[str, object]] | None) -> tuple[int, str]:
    output = ""
    exit_code = -1
    try:
        done = subprocess.run(argv, cwd=fresh, capture_output=True, encoding="utf-8",
                              errors="replace", timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        output = f"no exit within {timeout}s"
    except OSError as err:
        output = f"could not run: {err}"
    else:
        _observe_process(argv, done, out.with_suffix(".compile.log"), observations, fresh)
        exit_code = done.returncode
        output = (done.stderr + done.stdout).strip()[:600]
    return exit_code, output


def _store_ccomp_cache(entry: Path, key: str, raw: bytes, stream_sha: str, output: str) -> None:
    if entry.is_symlink():
        raise ValueError(f"ccomp cache entry is a symlink: {entry}")
    entry.mkdir(exist_ok=True)
    with atomic_path(entry / "out.s") as pending:
        pending.write_bytes(raw)
    publish_report(entry / "receipt.json", {
        "schema": 1, "key": key, "stream_sha256": stream_sha, "output": output,
    })


def compile_c(ccomp: list[str], source: Path, fresh: Path,
              timeout: int = COMPILE_TIMEOUT, *,
              observations: list[dict[str, object]] | None = None) -> CompilationResult:
    """Preprocess in the source directory, then run ccomp -S with paths relative to fresh.
    This is directory isolation. Remove stale or partial .s files for exclusive creation.
    """
    fresh = fresh.resolve()
    fresh.mkdir(parents=True, exist_ok=True)
    out = fresh / f"{source.stem}.s"
    out.unlink(missing_ok=True)
    out.with_name(f"{out.name}.partial").unlink(missing_ok=True)
    prepared = preprocess_c(ccomp, source, fresh, timeout, observations=observations)
    argv = [*ccomp, "-S", prepared.path.name, "-o", out.name]
    if not prepared.sha256:
        return CompilationResult(tuple(argv), prepared.exit_code, prepared.output, None, "", 0, prepared)

    def finish_from_bytes(raw: bytes, stream_sha: str, output: str) -> CompilationResult:
        stream = raw.decode("utf-8", errors="replace")
        return CompilationResult(tuple(argv), 0, output, stream, stream_sha, len(stream.splitlines()), prepared)

    def check_prepared() -> CompilationResult | None:
        try:
            if file_sha256(prepared.path) != prepared.sha256:
                return CompilationResult(tuple(argv), -1, "preprocessed input changed during compilation",
                                         None, "", 0, prepared)
        except (OSError, ValueError) as err:
            return CompilationResult(tuple(argv), -1, str(err), None, "", 0, prepared)
        return None

    cache_info = _ccomp_cache_info(ccomp, observations)
    if cache_info is None:
        exit_code, output = _compile_uncached(argv, fresh, out, timeout, observations)
        if (err := check_prepared()) is not None:
            return err
        if exit_code != 0 or not out.is_file():
            return CompilationResult(tuple(argv), exit_code, output or "(wrote nothing)", None, "", 0, prepared)
        raw = out.read_bytes()
        return finish_from_bytes(raw, sha256_bytes(raw), output)

    cache_root, ccomp_sha = cache_info
    key = _ccomp_cache_key(ccomp, ccomp_sha, prepared, out.name)
    entry = cache_root / key
    if (hit := _read_ccomp_cache(entry, key)) is not None:
        if (err := check_prepared()) is not None:
            return err
        raw, cached_sha, cached_output = hit
        out.write_bytes(raw)
        return finish_from_bytes(raw, cached_sha, cached_output)

    cache_root.mkdir(parents=True, exist_ok=True)
    with FileLock(cache_root / f"{key}.lock", timeout=timeout):
        if (hit := _read_ccomp_cache(entry, key)) is not None:
            if (err := check_prepared()) is not None:
                return err
            raw, cached_sha, cached_output = hit
            out.write_bytes(raw)
            return finish_from_bytes(raw, cached_sha, cached_output)
        exit_code, output = _compile_uncached(argv, fresh, out, timeout, observations)
        if (err := check_prepared()) is not None:
            return err
        if exit_code != 0 or not out.is_file():
            return CompilationResult(tuple(argv), exit_code, output or "(wrote nothing)", None, "", 0, prepared)
        raw = out.read_bytes()
        stream_sha = sha256_bytes(raw)
        _store_ccomp_cache(entry, key, raw, stream_sha, output)
        return finish_from_bytes(raw, stream_sha, output)


@dataclass(frozen=True)
class SimulatorResult:
    """The simulator verdict, commit-trace summary and terminal output."""

    verdict: str
    htif_code: int | None
    record_count: int
    trace_digest: str
    cap_roundtrip: bool
    terminal_output: bytes
    detail: str


_FAILURE_RE = re.compile(r"FAILURE: (\d+)")


def htif_verdict(output: str, returncode: int) -> tuple[str, int | None, str]:
    """Decode simulator verdicts below TRAP_BASE as returns and the rest as traps."""
    failed = _FAILURE_RE.search(output)
    if failed:
        code = int(failed.group(1))
        if code >= TRAP_BASE:
            return "trap", code, f"HTIF {code}: cause {code - TRAP_BASE} reached the handler"
        return "fail", code, f"HTIF {code}: main returned {code}"
    if returncode == 0 and re.search(r"^SUCCESS\s*$", output, re.MULTILINE):
        return "pass", 0, "HTIF 0"
    if "trap loop" in output:
        return "no-verdict", None, "the emulator detected a trap loop"
    return "no-verdict", None, f"rc={returncode}, no HTIF verdict"


def cap_roundtrip(records: list[str]) -> bool:
    """Find an intact capability store/read pair in normalized commits.
    A write to its eight-byte granule invalidates the candidate. Refuse malformed memory records
    that could hide such writes.
    """
    written: dict[int, str] = {}
    for record in records:
        parts = record.split()
        if not parts or parts[0] not in ("W", "R"):
            continue
        if commit_trace.RECORD_RE.fullmatch(record) is None:
            return False
        address, width = int(parts[1], 16), int(parts[2])
        if width <= 0 or len(parts[4]) != width * 2:
            return False
        capability = width == 8 and address % 8 == 0 and parts[3] == "1"
        if parts[0] == "W":
            for granule in range(address // 8, (address + width - 1) // 8 + 1):
                written.pop(granule * 8, None)
            if capability:
                written[address] = parts[4]
        elif capability and written.get(address) == parts[4]:
            return True
    return False


def run_image(simulator: list[str], profile: Path, elf: Path, workdir: Path,
              timeout: int = RUN_TIMEOUT, inst_limit: int = INST_LIMIT, *,
              observations: list[dict[str, object]] | None = None) -> SimulatorResult:
    """Simulate elf as run.py model corpus does, separating HTIF from commit traces.
    Optional observations retain the command and separate and combined process streams.
    """
    term = workdir / f"{elf.stem}.term"
    term.unlink(missing_ok=True)
    argv = [*simulator, "--config", str(profile), "--trace-commit",
            "--inst-limit", str(inst_limit), "--terminal-log", str(term), str(elf)]
    try:
        done = subprocess.run(argv, capture_output=True, encoding="utf-8",
                              errors="replace", timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return SimulatorResult("no-verdict", None, 0, "", False, b"",
                               f"no HTIF write within {timeout}s")
    except OSError as err:
        return SimulatorResult("no-verdict", None, 0, "", False, b"", f"the emulator could not run: {err}")
    output = done.stdout + done.stderr
    _observe_process(argv, done, workdir / f"{elf.stem}.sail.log", observations)
    records = commit_trace.normalize_records(output.splitlines())
    terminal_output = term.read_bytes() if term.is_file() else b""
    verdict, code, detail = htif_verdict(output, done.returncode)
    if verdict == "pass" and not records:
        verdict, code, detail = "no-verdict", None, "HTIF 0 without a commit trace"
    return SimulatorResult(verdict, code, len(records), commit_trace.digest(records), cap_roundtrip(records),
                           terminal_output, detail)


# =====================================================================================
# The program-level loop over one input
# =====================================================================================


@dataclass(frozen=True)
class Program:
    """Failing checks return a one-based index. Set expect to zero normally and to the perturbed
    check's index for an off-by-one control.
    """

    name: str
    pattern: str
    source: str
    checks: int
    expect: int = 0


@dataclass(frozen=True)
class InterpreterResult:
    """The CompCert process status and interpreted program exit code."""

    argv: tuple[str, ...]
    exit_code: int
    program_exit_code: int | None
    output: str


_TERMINATED_RE = re.compile(
    r"^Time \d+: program terminated \(exit code = (-?\d+)\)\s*$", re.MULTILINE)


def interpret_c(ccomp: list[str], source: Path, fresh: Path,
                timeout: int = COMPILE_TIMEOUT, *, expected_sha256: str = "",
                observations: list[dict[str, object]] | None = None) -> InterpreterResult:
    """Return ccomp -interp's exit code only for a single termination."""
    fresh = fresh.resolve()
    prepared = preprocess_c(ccomp, source, fresh, timeout, observations=observations)
    argv = [*ccomp, "-interp", prepared.path.name]
    if not prepared.sha256 or (expected_sha256 and prepared.sha256 != expected_sha256):
        return InterpreterResult(tuple(argv), -1, None,
                                 prepared.output if not prepared.sha256 else "preprocessed input changed")
    try:
        done = subprocess.run(argv, cwd=fresh, capture_output=True, encoding="utf-8",
                              errors="replace", timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return InterpreterResult(tuple(argv), -1, None, f"no exit within {timeout}s")
    except OSError as err:
        return InterpreterResult(tuple(argv), -1, None, f"could not run: {err}")
    _observe_process(argv, done, fresh / f"{source.stem}.interpret.log", observations, fresh)
    output = done.stdout + done.stderr
    if (not prepared.path.is_file()
            or file_sha256(prepared.path) != prepared.sha256):
        return InterpreterResult(tuple(argv), -1, None, "preprocessed input changed during interpretation")
    ended = _TERMINATED_RE.findall(done.stdout)
    code = int(ended[0]) if len(ended) == 1 else None
    if code is not None and done.returncode != (code & 0xFF):
        code = None
    return InterpreterResult(tuple(argv), done.returncode, code, output.strip()[-600:])


@dataclass(frozen=True)
class Report:
    """One program through the loop, as far as it got."""

    name: str
    pattern: str
    source_sha256: str
    checks: int
    compiled: CompilationResult | None
    refusals: tuple[Refusal, ...]
    image_bytes: int
    simulation: SimulatorResult | None
    verdict: str
    detail: str
    expect: int = 0
    interpreted: InterpreterResult | None = None


def target_program_exit_code(simulation: SimulatorResult | None) -> int | None:
    """Observed main result: zero on success, a failure code below TRAP_BASE,
    or None for a trap or missing verdict.
    """
    if simulation is None:
        return None
    if simulation.verdict == "pass":
        return 0
    if simulation.verdict == "fail" and simulation.htif_code is not None and simulation.htif_code < TRAP_BASE:
        return simulation.htif_code
    return None


def as_expected(report: Report) -> bool:
    """All checks held for a normal program or only the perturbed check failed."""
    if report.expect == 0:
        return report.verdict == "pass"
    return report.verdict == "fail" and target_program_exit_code(report.simulation) == report.expect


def run_program(program: Program, ccomp: list[str], workdir: Path,
                simulator: list[str] | None, profile: Path, waits: str, *,
                compile_timeout: int = COMPILE_TIMEOUT, run_timeout: int = RUN_TIMEOUT,
                inst_limit: int = INST_LIMIT, interp: bool = False,
                observations: list[dict[str, object]] | None = None) -> Report:
    """Return the first failure in compile, scan, assembly or simulation.
    With interp, a differing ccomp -interp main result gives source-disagrees.
    """
    source = workdir / f"{program.name}.c"
    source.write_text(program.source, encoding="utf-8", newline="\n")
    compiled = compile_c(ccomp, source, workdir / program.name, compile_timeout,
                         observations=observations)
    digest = compiled.preprocessed.source_sha256
    interpreted = (interpret_c(ccomp, compiled.preprocessed.path,
                               workdir / f"{program.name}.interp", compile_timeout,
                               expected_sha256=compiled.preprocessed.sha256, observations=observations)
                   if interp and compiled.stream is not None else None)

    def report(compiled: CompilationResult | None, found: tuple[Refusal, ...], size: int,
               simulation: SimulatorResult | None, verdict: str, detail: str) -> Report:
        return Report(program.name, program.pattern, digest, program.checks, compiled,
                      found, size, simulation, verdict, detail, program.expect, interpreted)

    if compiled.stream is None:
        return report(compiled, (), 0, None, "ccomp-refused",
                      f"ccomp exited {compiled.exit_code}: {compiled.output}")
    elf = workdir / f"{program.name}.elf"
    found, size = assemble(compiled.stream, program.name, elf)
    if found:
        mnemonics = sum(1 for r in found if r.kind == "mnemonic")
        return report(compiled, tuple(found), 0, None, "dialect-refused",
                      f"{len(found)} refusal(s) the dialect does not assemble, "
                      f"{mnemonics} of them mnemonics")
    if simulator is None:
        return report(compiled, (), size, None, "assembled",
                      f"{size} bytes of image; {waits}")
    simulation = run_image(simulator, profile, elf, workdir, run_timeout, inst_limit,
                    observations=observations)
    target = target_program_exit_code(simulation)
    if interpreted is not None and target is not None and interpreted.program_exit_code != target:
        return report(compiled, (), size, simulation, "source-disagrees",
                      f"the image's main returned {target}; the interpreter reports "
                      f"{interpreted.program_exit_code}")
    return report(compiled, (), size, simulation, simulation.verdict, simulation.detail)
