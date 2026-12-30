# SPDX-License-Identifier: Apache-2.0
"""Run locked `ty` (per platform) and Ruff with explicit paths against JSON-schema-validated configs, plus bounded execution, suppression, and platform-import checks."""

import argparse
import ast
import importlib.util
import io
import os
import re
import subprocess
import sys
import sysconfig
import threading
import time
import tokenize
import tomllib
import unicodedata
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

import gitfanout_bootstrap
from toolchain import corpus as corpus_mod
from toolchain import hashing, markguard_pin, pyversion, toolenv
from toolchain.report import Reporter
from toolchain.schema import validate

_PROJECT_ROOT = Path(__file__).resolve().parents[3]
_PINS = toolenv.checker_pins(_PROJECT_ROOT)
PYTHON_VERSION = pyversion.supported_minor(_PROJECT_ROOT)
TY_VERSION = _PINS["ty"]
RUFF_VERSION = _PINS["ruff"]

# Both platforms must be typed: each can make different branches unreachable.
TY_PLATFORMS = ("linux", "win32")

# Limit printed examples per rule while retaining the total finding count.
PER_RULE = 8

# Bound every subprocess, including version probes, so a stalled checker is reported.
TIMEOUT_SECONDS = 120

# Bound commands within CreateProcess's 32,767 UTF-16 units, including executable and quotes.
# The same cap fits supported Linux hosts.
COMMAND_LIMIT = 30_000
TY_UNSET = frozenset({"TY_LOG", "TY_LOG_PROFILE"})

# Both checkers must cover every indexed Python source and stub under this prefix.
TOOLS = "tools/"
MODULE_SUFFIXES = (".py", ".pyi")
type Sources = Mapping[str, str | OSError | UnicodeDecodeError]

# TOML path in `ruff.toml` listing modules banned from unguarded module-level imports (TID253).
BANNED = ("lint", "flake8-tidy-imports", "banned-module-level-imports")

# File-level `ruff` or `flake8` colon-`noqa` suppression comment.
FILE_NOQA = re.compile(r"#\s*(?:ruff|flake8)\s*:\s*(?i:noqa)")
# Rules allowed in a file-level noqa comment (N999 applies to the filename, not lines).
FILE_SCOPED = frozenset({"N999"})
# Match multiline/file-wide Ruff (file-ignore, disable, enable) and isort (skip_file, off, on)
# directives. Single-line ignore and skip stay outside this match.
FILE_RANGE = re.compile(r"#\s*(?:ruff\s*:\s*(?:disable|enable|file-ignore)\b"
                        r"|(?:ruff\s*:\s*)?isort\s*:\s*(?:skip_file|off|on)\b)")


_ORIG_SUBPROCESS_RUN_ID = id(subprocess.run)
_VERSION_CACHE_LOCK = threading.Lock()
_VERSION_CACHE: dict[tuple[str, int, int, int, int, int], str] = {}


def _find_executable(name: str) -> str | None:
    """Only the running interpreter's checker, never a global shim or PATH fallback."""
    suffix = ".exe" if sys.platform == "win32" else ""
    candidate = Path(sysconfig.get_path("scripts")) / (name + suffix)
    return str(candidate) if candidate.is_file() else None


def _read_tool_version(exe: str) -> str:
    """Return the version token reported by `<exe> --version`."""
    unpatched = id(subprocess.run) == _ORIG_SUBPROCESS_RUN_ID
    info: os.stat_result | None = None
    if unpatched:
        try:
            info = Path(exe).stat()
        except OSError:
            info = None
        if info is not None and hashing.is_racily_clean(info, time.time_ns()):
            key = (exe, info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
            with _VERSION_CACHE_LOCK:
                cached = _VERSION_CACHE.get(key)
            if cached is not None:
                return cached
    done = subprocess.run([exe, "--version"], capture_output=True, encoding="utf-8",
                          errors="replace", check=False, timeout=TIMEOUT_SECONDS)
    parts = (done.stdout.strip() or done.stderr.strip()).split()
    version = parts[1] if len(parts) > 1 else "unknown"
    if unpatched and info is not None and done.returncode == 0 and version != "unknown":
        try:
            after = Path(exe).stat()
        except OSError:
            after = None
        if (after is not None and os.path.samestat(info, after)
                and (info.st_size, info.st_mtime_ns, info.st_ctime_ns)
                == (after.st_size, after.st_mtime_ns, after.st_ctime_ns)
                and hashing.is_racily_clean(after, time.time_ns())):
            key = (exe, after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
            with _VERSION_CACHE_LOCK:
                _VERSION_CACHE[key] = version
    return version


def _require_pinned_tool(reporter: Reporter, name: str, pin: str) -> str | None:
    """Resolve `name` in the running environment and verify that its version matches `pin`."""
    exe = _find_executable(name)
    if exe is None:
        reporter.report(name, "not installed:",
                        [f"{name} {pin} is not in {sysconfig.get_path('scripts')}: "
                         "rerun python tools/run.py typecheck to synchronize tools/uv.lock"])
        return None
    try:
        found = _read_tool_version(exe)
    except subprocess.TimeoutExpired:
        reporter.report(name, "checker error(s):",
                        [f"{exe} answered no --version within {TIMEOUT_SECONDS}s"])
        return None
    except OSError as err:
        reporter.report(name, "checker error(s):", [f"{exe} could not be run: {err}"])
        return None
    if found != pin:
        reporter.report(name, "version(s) other than the pinned one:",
                        [f"{name} {found} is installed and this tree pins {pin}: "
                         "rerun python tools/run.py typecheck to synchronize tools/uv.lock"])
        return None
    return exe


def _summarize(reporter: Reporter, rule: str, label: str, findings: list[tuple[str, str]],
               success_message: str) -> None:
    """Group checker diagnostics by rule code and report up to `PER_RULE` samples per rule."""
    if not findings:
        reporter.report(rule, label, [], success_message)
        return

    by_rule: dict[str, list[str]] = defaultdict(list)
    for code, text in findings:
        by_rule[code].append(text)

    lines = []
    for code in sorted(by_rule, key=lambda rule_code: (-len(by_rule[rule_code]), rule_code)):
        hits = by_rule[code]
        lines.append(f"{code}: {len(hits)}")
        lines.extend(f"  {finding}" for finding in hits[:PER_RULE])
        if len(hits) > PER_RULE:
            lines.append(f"  ... and {len(hits) - PER_RULE} more")
    # Pass `count=len(findings)` because `lines` contains per-rule headers and truncated samples.
    reporter.report(rule, label, lines, success_message, count=len(findings))


def _parse_ty(text: str) -> list[tuple[str, str]]:
    """Parse `ty` concise output (`path:line:col: error[rule-name] message`)."""
    findings: list[tuple[str, str]] = []
    for line in text.splitlines():
        if "] " not in line or (": error[" not in line and ": warning[" not in line):
            continue
        where, _, rest = line.partition(": ")
        code = rest.partition("[")[2].partition("]")[0]
        findings.append((code, f"{where} {rest.partition('] ')[2]}"))
    return findings


def _parse_ruff(text: str) -> list[tuple[str, str]]:
    """Parse `ruff` concise output (`path:line:col: CODE message`)."""
    findings: list[tuple[str, str]] = []
    for line in text.splitlines():
        head, _, rest = line.partition(": ")
        code, _, message = rest.partition(" ")
        if not head or not code or not code[0].isalpha() or not code[-1].isdigit():
            continue
        findings.append((code, f"{head} {message}"))
    return findings


class CheckerPass(NamedTuple):
    """A pinned checker run, its explicit input files and its combined verdict."""
    args: list[str]
    display_name: str
    failure_label: str
    success_message: str
    targets: frozenset[str] | None = None
    excluded_env_vars: frozenset[str] = frozenset[str]()


def _target_commands(exe: str, args: list[str], targets: frozenset[str]) -> Iterator[list[str]]:
    """Bound explicit filenames using Windows' actual quoting and UTF-16 sizing."""
    if not targets:
        raise ValueError("the index supplies no Python modules to check")
    base: list[str] = [exe, *args, "--"]
    command: list[str] = base.copy()
    base_bytes = len(subprocess.list2cmdline(base).encode("utf-16-le"))
    command_bytes = base_bytes
    limit_bytes = 2 * COMMAND_LIMIT
    for target in sorted(targets):
        # list2cmdline quotes each argument independently and joins them with spaces.
        argument_bytes = 2 + len(subprocess.list2cmdline([target]).encode("utf-16-le"))
        if command_bytes + argument_bytes > limit_bytes:
            if len(command) > len(base):
                yield command
                command = base.copy()
                command_bytes = base_bytes
            if command_bytes + argument_bytes > limit_bytes:
                raise ValueError(f"checker arguments exceed the command limit at {target!r}")
        command.append(target)
        command_bytes += argument_bytes
    yield command


def _run_checker(reporter: Reporter, name: str, pin: str, passes: list[CheckerPass], cwd: Path,
                 with_stderr: bool, parse: Callable[[str], list[tuple[str, str]]]) -> None:
    """Verify `name`'s pinned version once, then execute each configured pass."""
    exe = _require_pinned_tool(reporter, name, pin)
    if exe is None:
        return
    if len(passes) == 1:
        _run_pass(reporter, name, exe, passes[0], cwd, with_stderr, parse)
        return
    pass_reporters = [Reporter() for _ in passes]
    with ThreadPoolExecutor(max_workers=len(passes)) as pool:
        futures = [
            pool.submit(_run_pass, pass_reporter, name, exe, checker_pass, cwd, with_stderr, parse)
            for pass_reporter, checker_pass in zip(pass_reporters, passes, strict=True)
        ]
        for done in futures:
            done.result()
    for pass_reporter in pass_reporters:
        reporter.extend(pass_reporter)


def _run_pass(reporter: Reporter, name: str, exe: str, checker_pass: CheckerPass, cwd: Path,
              with_stderr: bool, parse: Callable[[str], list[tuple[str, str]]]) -> None:
    """Run all filename batches, preserving findings and refusing every failed batch."""
    if checker_pass.targets is not None:
        present = hashing.probe_many(sorted(checker_pass.targets), lambda target: (cwd / target).is_file())
        missing = [target for target, exists in present.items() if not exists]
        if missing:
            reporter.report(name, "checker input error(s):",
                            [f"{checker_pass.display_name}: {target} is not a regular source file" for target in missing])
            return
    env = None if not checker_pass.excluded_env_vars else {
        key: value for key, value in os.environ.items() if key not in checker_pass.excluded_env_vars}
    try:
        commands = (list(_target_commands(exe, checker_pass.args, checker_pass.targets))
                    if checker_pass.targets is not None else [[exe, *checker_pass.args]])
    except ValueError as err:
        reporter.report(name, "checker input error(s):", [f"{checker_pass.display_name}: {err}"])
        return
    findings: list[tuple[str, str]] = []
    failed = False
    for command in commands:
        try:
            completed = subprocess.run(command, capture_output=True, encoding="utf-8",
                                  errors="replace", cwd=cwd, env=env, check=False,
                                  timeout=TIMEOUT_SECONDS)
        except subprocess.TimeoutExpired:
            reporter.report(name, "checker error(s):",
                            [f"{checker_pass.display_name} gave no verdict within {TIMEOUT_SECONDS}s"])
            failed = True
            continue
        except OSError as err:
            reporter.report(name, "checker error(s):", [f"{exe} could not be run: {err}"])
            failed = True
            continue
        parsed = parse(completed.stdout + completed.stderr if with_stderr else completed.stdout)
        findings.extend(parsed)
        if completed.returncode == 1 and not parsed:
            reporter.report(name, "checker error(s):",
                            [f"{checker_pass.display_name} exited 1 but no diagnostic was recognized: "
                             f"{(completed.stdout + completed.stderr).strip()[:400] or '(no output)'}"])
            failed = True
        elif completed.returncode not in (0, 1):
            reporter.report(name, "checker error(s):",
                            [f"{checker_pass.display_name} exited {completed.returncode}: "
                             f"{(completed.stderr or completed.stdout).strip()[:400]}"])
            failed = True
    if findings or not failed:
        _summarize(reporter, name, checker_pass.failure_label, findings, checker_pass.success_message)


def _settings(config: Path) -> list[str]:
    """Decode TOML and apply its authored policy, retaining refusal beside linting."""
    try:
        settings = tomllib.loads(config.read_text(encoding="utf-8"))
        validate(_PROJECT_ROOT / "tools" / f"{config.stem}-config.schema.json", settings)
    except (OSError, ValueError) as error:
        return [f"tools/{config.name} cannot be read under its policy: {error}"]
    return []


def _user_config() -> Path | None:
    """Locate user ty.toml.
    Windows uses %APPDATA%\\ty\\ty.toml or ~/AppData/Roaming/ty/ty.toml.
    Linux and macOS use $XDG_CONFIG_HOME/ty/ty.toml or ~/.config/ty/ty.toml.
    """
    if sys.platform == "win32":
        base = os.environ.get("APPDATA", "")
        fallback = ("AppData", "Roaming")
    else:
        base = os.environ.get("XDG_CONFIG_HOME", "")
        base = base if Path(base).is_absolute() else ""
        fallback = (".config",)
    if base:
        directory = Path(base)
    else:
        try:
            directory = Path.home().joinpath(*fallback)
        except RuntimeError:
            return None
    candidate = directory / "ty" / "ty.toml"
    return candidate if candidate.is_file() else None


def _module_paths(paths: Iterable[str]) -> list[str]:
    return [path for path in paths if path.startswith(TOOLS) and path.endswith(MODULE_SUFFIXES)]


def _tracked(root: Path) -> frozenset[str]:
    """Existing indexed Python files relative to the tools directory."""
    candidates = _module_paths(corpus_mod.read_index(root).files)
    present = hashing.probe_many(candidates, lambda path: (root / path).is_file())
    return frozenset(path.removeprefix(TOOLS) for path, exists in present.items() if exists)


def _read_source(path: Path) -> str | OSError | UnicodeDecodeError:
    try:
        return path.read_text(encoding="utf-8", newline="")
    except (OSError, UnicodeDecodeError) as err:
        return err


def _read_sources(tools: Path, tracked: Iterable[str]) -> Sources:
    return hashing.probe_many(sorted(tracked), lambda module: _read_source(tools / module))


def module_sources(root: Path, listing: corpus_mod.Checkout) -> Sources:
    """Read the gate's Python sources once, retaining original line endings and read failures."""
    return _read_sources(root / "tools", (path.removeprefix(TOOLS) for path in _module_paths(listing.tracked)))


def _run_ty(reporter: Reporter, root: Path, tracked: frozenset[str] | None) -> None:
    """Run ty per TY_PLATFORMS after validating [ty.toml](../../ty.toml) and clearing TY_UNSET user overrides."""
    tools = root / "tools"
    held = ", all rules at error"
    if refused := _settings(tools / "ty.toml"):
        reporter.report("ty", "ty.toml setting(s) the gate refuses:", refused)
        held = " under the settings refused above"
    if (user := _user_config()) is not None:
        reporter.report("ty", "user-level configuration(s) the gate refuses:",
                        [f"a user-level ty configuration at {user} merges into the gate's run"])
        held = " under the settings refused above"
    if (search := os.environ.get("PYTHONPATH")) is not None:
        reporter.report("ty", "environment variable(s) the gate refuses:",
                        [f"PYTHONPATH is set to {search!r}, and ty searches each directory it "
                         "names ahead of the standard library in the gate's run"])
        held = " under the settings refused above"
    extra: list[str] = []
    if (root / markguard_pin.MANIFEST).is_file():
        try:
            extra = ["--extra-search-path", str(markguard_pin.prepare(root))]
        except (OSError, ValueError) as error:
            reporter.report("ty", "cannot resolve the MarkGuard pin:", [error])
            return
    if (root / "tools/gitfanout-pin.json").is_file():
        try:
            extra.extend(["--extra-search-path", str(gitfanout_bootstrap.prepare(root))])
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            reporter.report("ty", "cannot resolve the GitFanout pin:", [str(error)])
            return
    _run_checker(
        reporter, "ty", TY_VERSION,
        [CheckerPass(["check", "--config-file", str(tools / "ty.toml"), "--error", "all",
                      "--python", sys.executable, "--python-version", PYTHON_VERSION,
                      "--python-platform", platform, *extra,
                      "--output-format", "concise", "--color", "never"],
                     f"ty under python-platform {platform}",
                     f"type error(s) under python-platform {platform}:",
                     f"every expression reachable under python-platform {platform} typechecks "
                     f"under ty {TY_VERSION}{held}", tracked, TY_UNSET)
         for platform in TY_PLATFORMS],
        tools, with_stderr=True, parse=_parse_ty)


def _file_suppressions(tools: Path, tracked: frozenset[str], *,
                       sources: Sources | None = None) -> list[str]:
    """Tokenize tracked tools modules. Refuse unreadable sources and FILE_RANGE or unrestricted
    FILE_NOQA outside FILE_SCOPED. Ignore strings.
    """
    findings: list[str] = []
    for module in sorted(tracked):
        loaded = sources[module] if sources is not None and module in sources else _read_source(tools / module)
        if not isinstance(loaded, str):
            findings.append(f"{module} cannot be read: {loaded}")
            continue
        text = loaded
        if not (FILE_NOQA.search(text) or FILE_RANGE.search(text)):
            continue
        try:
            comments = [(token.start[0], token.string)
                        for token in tokenize.generate_tokens(io.StringIO(text).readline)
                        if token.type == tokenize.COMMENT]
        except (tokenize.TokenError, SyntaxError) as err:
            findings.append(f"{module} cannot be tokenized: {err}")
            continue
        findings.extend(f"{module}:{line} {comment}" for line, comment in comments
                        if FILE_RANGE.search(comment)
                        or any(not _names_file_scoped(comment[found.end():])
                               for found in FILE_NOQA.finditer(comment)))
    return findings


def _names_file_scoped(rest: str) -> bool:
    """Whether the text following `noqa` specifies only rule codes in `FILE_SCOPED`."""
    named = re.match(r"\s*:([A-Z0-9,\s]*)", rest)
    codes = set(re.findall(r"[A-Z]+[0-9]+", named.group(1))) if named else set()
    return bool(codes) and codes <= FILE_SCOPED


def _run_ruff(reporter: Reporter, root: Path, tracked: frozenset[str] | None, *,
              sources: Sources | None = None) -> None:
    """Lint explicit indexed filenames, retaining configuration and suppression policy."""
    tools = root / "tools"
    held = ""
    if refused := _settings(tools / "ruff.toml"):
        reporter.report("ruff", "ruff.toml setting(s) the gate refuses:", refused)
        held = " under the suppressions refused above"
    if tracked is not None and (suppressed := _file_suppressions(tools, tracked, sources=sources)):
        reporter.report("ruff", "file-level or range suppression(s) the gate refuses:",
                        suppressed)
        held = " under the suppressions refused above"
    _run_checker(
        reporter, "ruff", RUFF_VERSION,
        [CheckerPass(["check", "--config", str(tools / "ruff.toml"), "--no-cache",
                      "--no-respect-gitignore", "--no-force-exclude",
                      "--target-version", "py" + PYTHON_VERSION.replace(".", ""),
                      "--output-format", "concise", "--no-fix"],
                     "ruff", "lint finding(s):",
                     f"every function is annotated and ruff {RUFF_VERSION} is clean{held}",
                     tracked)],
        tools, with_stderr=False, parse=_parse_ruff)


def _load_banned_imports(config: Path) -> tuple[frozenset[str], list[str]]:
    """Read the `banned-module-level-imports` list from `ruff.toml`, failing closed if missing or invalid."""
    name = f"tools/{config.name}"
    none = frozenset[str]()
    try:
        settings = tomllib.loads(config.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as err:
        return none, [f"{name} cannot be read: {err}"]
    listed: object = settings
    for key in BANNED:
        listed = listed.get(key) if isinstance(listed, dict) else None
    modules = [module for module in listed if isinstance(module, str) and module] \
        if isinstance(listed, list) else []
    if not modules or not isinstance(listed, list) or len(modules) != len(listed):
        return none, [f"{name} sets {'.'.join(BANNED)} to {listed!r}; the gate holds "
                      "imports to a non-empty list of module names"]
    return frozenset(modules), []


def _banned_names(node: ast.Import | ast.ImportFrom, banned: frozenset[str]) -> list[str]:
    """Return modules imported by `node` that match or lie under `banned`."""
    def listed(module: str) -> bool:
        return any(module == banned_module or module.startswith(banned_module + ".") for banned_module in banned)

    if isinstance(node, ast.Import):
        return [alias.name for alias in node.names if listed(alias.name)]
    if node.level or node.module is None:
        return []
    if listed(node.module):
        return [node.module]
    return [member for alias in node.names
            if alias.name != "*" and listed(member := f"{node.module}.{alias.name}")]


def _is_platform(node: ast.AST) -> bool:
    """Whether `node` is the attribute expression `sys.platform`."""
    return (isinstance(node, ast.Attribute) and node.attr == "platform"
            and isinstance(node.value, ast.Name) and node.value.id == "sys")


def _reads_platform(test: ast.expr) -> bool:
    """Whether an `if` condition reads `sys.platform` anywhere in it."""
    return any(_is_platform(node) for node in ast.walk(test))


def _literal(node: ast.expr) -> str | None:
    """Return `node`'s string value if it is a string literal, else `None`."""
    return node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) \
        else None


def _literals(node: ast.expr, kinds: tuple[type[ast.Tuple | ast.List | ast.Set], ...]
              ) -> list[str] | None:
    """Extract literal tuple/list/set strings, or return None."""
    if not isinstance(node, kinds):
        return None
    values = [element.value for element in node.elts
              if isinstance(element, ast.Constant) and isinstance(element.value, str)]
    return values if len(values) == len(node.elts) else None


def _platform_value(test: ast.expr, platform: str) -> bool | None:
    """Evaluate a supported sys.platform guard or return None.
    Allow literal-string equality and inequality, membership in literal string tuples/lists/sets,
    startswith with a string or string tuple, and not/and/or combinations.
    """
    match test:
        case ast.UnaryOp(op=ast.Not(), operand=operand):
            value = _platform_value(operand, platform)
            return None if value is None else not value
        case ast.BoolOp(op=op, values=operands):
            values = [_platform_value(operand, platform) for operand in operands]
            if None in values:
                return None
            return all(values) if isinstance(op, ast.And) else any(values)
        case ast.Compare(left=left, ops=[ast.Eq() | ast.NotEq() as op],
                         comparators=[right]) if _is_platform(left):
            literal = _literal(right)
            return None if literal is None else (platform == literal) == isinstance(op, ast.Eq)
        case ast.Compare(left=left, ops=[ast.In() | ast.NotIn() as op],
                         comparators=[right]) if _is_platform(left):
            listed = _literals(right, (ast.Tuple, ast.List, ast.Set))
            return None if listed is None else (platform in listed) == isinstance(op, ast.In)
        case ast.Call(func=ast.Attribute(value=value, attr="startswith"), args=[prefix],
                      keywords=[]) if _is_platform(value):
            literal = _literal(prefix)
            prefixes = [literal] if literal is not None else _literals(prefix, (ast.Tuple,))
            return None if prefixes is None else platform.startswith(tuple(prefixes))
        case _:
            return None


class ImportSite(NamedTuple):
    """Banned import outside functions, reachable platforms and nearest sys.platform guard."""
    line: int
    names: list[str]
    reachable_platforms: frozenset[str]
    platform_guard: ast.expr | None


def _platform_imports(tree: ast.Module, banned: frozenset[str]) -> list[ImportSite]:
    """Collect banned imports outside functions and lambdas with their reachable TY_PLATFORMS.
    Narrow reachability for recognized sys.platform guards and propagate it elsewhere.
    """
    found: list[ImportSite] = []
    stack: list[tuple[ast.AST, frozenset[str], ast.expr | None]] = [
        (tree, frozenset(TY_PLATFORMS), None)]
    while stack:
        node, reachable_platforms, platform_guard = stack.pop()
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                continue
            if isinstance(child, ast.If) and _reads_platform(child.test):
                values = {platform: _platform_value(child.test, platform)
                          for platform in reachable_platforms}
                if None in values.values():
                    stack.append((child, reachable_platforms, child.test))
                    continue
                true_platforms = frozenset(platform for platform, value in values.items() if bool(value))
                for branch, platforms in ((child.body, true_platforms), (child.orelse, reachable_platforms - true_platforms)):
                    if platforms:
                        stack.append((ast.Module(body=branch, type_ignores=[]), platforms,
                                      child.test))
            elif isinstance(child, (ast.Import, ast.ImportFrom)):
                if names := _banned_names(child, banned):
                    found.append(ImportSite(child.lineno, names, reachable_platforms, platform_guard))
            else:
                stack.append((child, reachable_platforms, platform_guard))
    return sorted(found, key=lambda site: (site.line, site.names))


def _missing_modules(names: list[str]) -> list[str]:
    """Return module names whose top-level package cannot be located by `importlib.util.find_spec`."""
    unfound: list[str] = []
    for name in names:
        try:
            found = importlib.util.find_spec(name.partition(".")[0]) is not None
        except ImportError, ValueError:
            found = False
        if not found:
            unfound.append(name)
    return unfound


def _run_imports(reporter: Reporter, root: Path, tracked: frozenset[str], *,
                 sources: Sources | None = None,
                 on_parse: Callable[[str, ast.Module], None] | None = None) -> None:
    """Check banned imports outside functions, including class and if bodies missed by TID253/PLC0415.
    Recognized guards can exclude a platform.
    """
    tools = root / "tools"
    banned, unread = _load_banned_imports(tools / "ruff.toml")
    if unread:
        reporter.report("imports", "ruff.toml list(s) the gate cannot read:", unread)
        return
    spelled = re.compile(r"\b(?:" + "|".join(sorted(re.escape(banned_module.rpartition(".")[2])
                                                    for banned_module in banned)) + r")\b")
    all_platforms, current_platform = frozenset(TY_PLATFORMS), sys.platform
    findings: list[str] = []
    for module in sorted(tracked):
        loaded = sources[module] if sources is not None and module in sources else _read_source(tools / module)
        if not isinstance(loaded, str):
            findings.append(f"{module} cannot be read: {loaded}")
            continue
        text = loaded
        normalized = text if text.isascii() else unicodedata.normalize("NFKC", text)
        if not spelled.search(normalized):
            continue
        try:
            tree = ast.parse(text, module)
        except (SyntaxError, ValueError) as err:
            findings.append(f"{module} cannot be parsed: {err}")
            continue
        if on_parse is not None:
            on_parse(text, tree)
        for site in _platform_imports(tree, banned):
            guard_description = "no sys.platform check" if site.platform_guard is None else \
                f"`{ast.unparse(site.platform_guard)}`"
            if site.reachable_platforms == all_platforms:
                findings.append(
                    f"{module}:{site.line} imports {', '.join(site.names)} outside a function "
                    f"body, behind {guard_description}"
                    + ("" if site.platform_guard is None else ", a sys.platform test the scan does not "
                       "admit as separating platforms"))
            elif current_platform in site.reachable_platforms and (unfound := _missing_modules(site.names)):
                findings.append(
                    f"{module}:{site.line} imports {', '.join(unfound)} outside a function "
                    f"body, behind {guard_description}, on a branch {current_platform} takes, where this "
                    "interpreter cannot find it")
    reporter.report("imports", "import(s) of a module ruff.toml bans at module level outside a "
                    "function body:", findings,
                    "every import of a module ruff.toml bans at module level sits in a function "
                    "body or where a sys.platform check keeps a platform from it")


def run(root: Path, *, sources: Sources | None = None,
        on_parse: Callable[[str, ast.Module], None] | None = None) -> Reporter:
    """Run `ty`, `ruff`, and the platform-import scan concurrently across `root` and merge their reports."""
    reporter = Reporter()
    reporter.line("=== tools ===")

    tracked: frozenset[str] | None = None
    try:
        tracked = _tracked(root) if sources is None else frozenset(sources)
    except (RuntimeError, OSError, ValueError) as err:
        reporter.report("coverage", "tracked module listing error(s):",
                        [f"the index cannot be read, so no run is held to the modules it "
                         f"tracks: {err}"])

    if tracked is not None and (missing := {"toolchain/cli/typecheck.py", "tests/test_typecheck.py"} - tracked):
        reporter.report("coverage", "missing checker input(s):",
                        [f"{TOOLS}{owner} must be tracked" for owner in sorted(missing)])

    ty_report, ruff_report, imports_report = Reporter(), Reporter(), Reporter()
    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = [pool.submit(_run_ty, ty_report, root, tracked)]
        if sources is None and tracked is not None:
            sources = _read_sources(root / "tools", tracked)
        tasks.append(pool.submit(_run_ruff, ruff_report, root, tracked, sources=sources))
        if tracked is not None:
            tasks.append(pool.submit(_run_imports, imports_report, root, tracked, sources=sources,
                                     on_parse=on_parse))
        for done in tasks:
            done.result()
    for part in (ty_report, ruff_report, imports_report):
        reporter.extend(part)

    if reporter.findings:
        reporter.line(f"{reporter.findings} finding(s).")
    else:
        reporter.line("the tools hold to their own discipline.")
    return reporter


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        suggest_on_error=True, description="Typecheck and lint this repository's own tools.")
    parser.parse_args(argv)

    report = run(corpus_mod.find_root())
    print("\n".join(report.lines))
    return 1 if report.findings else 0
