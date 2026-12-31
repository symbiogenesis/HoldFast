# SPDX-License-Identifier: Apache-2.0
"""Static gates share one indexed corpus and bounded environment probes."""

import subprocess
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import checks, corpus, highlight, markdown, proofenv
from toolchain.cli import gate
from toolchain.report import Reporter

INDEPENDENT_CASES = True


def _shared_corpus_and_verdicts() -> None:
    root = Path("checkout")
    loaded = corpus.Corpus(root, [], {}, [])
    listing = corpus.Checkout(corpus.Index((), {}, frozenset()), [])
    check_report, markdown_report, type_report = Reporter(), Reporter(), Reporter()
    check_report.report("check-fixture", "findings:", ["first"])
    markdown_report.report("markdown-fixture", "findings:", ["second"])
    type_report.report("type-fixture", "findings:", ["third"])
    expected = [*check_report.lines, *markdown_report.lines, *type_report.lines]
    with patch.object(corpus, "checkout", return_value=listing), \
            patch.object(corpus, "load", return_value=loaded) as load, \
            patch.object(checks, "run", return_value=check_report) as check, \
            patch.object(markdown, "run", return_value=markdown_report) as lint, \
            patch.object(checks.typecheck, "run", return_value=type_report) as analyze:
        report = checks.run_gate(root, native_examples=False)
    load.assert_called_once_with(root, listing=listing)
    shared = check.call_args.kwargs["docstrings"]
    check.assert_called_once_with(root, loaded=loaded, native_examples=False, docstrings=shared, modules={})
    lint.assert_called_once_with(root, loaded=loaded)
    ensure(report.findings == 3 and report.lines == expected,
           "sharing the corpus lost an independent verdict or changed report ordering")
    ensure("first" in report.lines[1] and "second" in report.lines[3] and "third" in report.lines[5],
           "the static gate must retain all three components' findings in order")

    # Supply the same callbacks in a fixed order so this tests reuse even under load.
    text = ('import fcntl\n'
            'try:\n    pass\nfinally:\n'
            '    class Guard:\n        """[doc](old.md)"""\n'
            '# [comment](also.md)\n')
    imports = Reporter()
    with patch.object(checks.typecheck, "_load_banned_imports", return_value=(frozenset({"fcntl"}), [])):
        checks.typecheck._run_imports(imports, root, frozenset({"guard.py"}),
                                     sources={"guard.py": text}, on_parse=analyze.call_args.kwargs["on_parse"])
    ensure(imports.findings == 1, "sharing the parse lost the banned import")
    name = "tools/guard.py"
    source = corpus.Corpus(root, [], {}, [name])
    with patch.object(checks.ast, "parse", side_effect=AssertionError("reparsed shared source")):
        links = checks.source_ref_findings(root, source, text_cache={name: text}, docstrings=shared)
    ensure(len(links) == 2 and ":6:" in links[0] and "old.md" in links[0] and "also.md" in links[1],
           f"sharing docstrings lost locations or comments: {links!r}")
    current = {name: text.replace("old.md", "new.md")}
    changed = checks.source_ref_findings(root, source, text_cache=current, docstrings=shared)
    ensure(changed == checks.source_ref_findings(root, source, text_cache=current) and "new.md" in changed[0],
           "a changed source reused stale docstrings")


def _shared_gate_sources() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-gate-snapshot-") as td:
        root = Path(td)
        files = {"README.md": b"# Title\r\n", "tools/toolchain/cli/typecheck.py": b"value = 1\r\n",
                 "tools/tests/test_typecheck.py": b"", "tools/stub.pyi": b"\xff", "other.py": b"other\n"}
        for name, content in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        index = corpus.Index((*files, "tools/deleted.py"), {}, frozenset(files))
        with patch.object(corpus, "read_index", return_value=index) as read, \
                patch.object(checks, "run", return_value=Reporter()) as check, \
                patch.object(markdown, "run", return_value=Reporter()), \
                patch.object(checks.typecheck, "_run_ty") as ty, \
                patch.object(checks.typecheck, "_run_ruff") as ruff, \
                patch.object(checks.typecheck, "_run_imports") as imports:
            checks.run_gate(root)
        read.assert_called_once_with(root)
        modules = check.call_args.kwargs["modules"]
        ensure(modules is ruff.call_args.kwargs["sources"] is imports.call_args.kwargs["sources"]
               and set(modules) == ty.call_args.args[2] == {"toolchain/cli/typecheck.py", "tests/test_typecheck.py", "stub.pyi"}
               and isinstance(modules["stub.pyi"], UnicodeDecodeError),
               "the static gate lost a module, read failure or shared source")
        with patch.object(checks, "_read_optional_bytes", wraps=checks._read_optional_bytes) as read_bytes:
            raw, texts = checks._load_tracked_caches(root, check.call_args.kwargs["loaded"], modules)
        ensure(raw == files and "tools/stub.pyi" not in texts
               and {call.args[0] for call in read_bytes.call_args_list} == {root / "other.py", root / "tools/stub.pyi"},
               "sharing the gate inputs changed the original bytes or reread successfully decoded files")

        (root / "tools/stub.pyi").write_bytes(b"name: str\n")
        (root / "README.md").write_bytes(b"\xff")
        with patch.object(corpus, "read_index", return_value=index) as read, \
                patch.object(markdown, "settings_findings", return_value=[]), \
                patch.object(checks.typecheck, "run", return_value=Reporter()) as analyze:
            report = checks.run_gate(root)
        read.assert_called_once_with(root)
        fresh = analyze.call_args.kwargs["sources"]["stub.pyi"]
        ensure(report.findings == 2 and fresh == "name: str\n",
               f"invalid Markdown hid the fresh Python input or lost a corpus failure: {fresh!r} {report.lines!r}")


def _shared_load_failure() -> None:
    root = Path("checkout")
    type_report = Reporter()
    type_report.report("type-fixture", "findings:", ["independent failure"])
    with patch.object(corpus, "checkout", side_effect=RuntimeError("index unavailable")) as load, \
            patch.object(markdown, "settings_findings", return_value=["bad Markdown config"]), \
            patch.object(checks.typecheck, "run", return_value=type_report) as analyze:
        report = checks.run_gate(root)
    load.assert_called_once_with(root)
    analyze.assert_called_once_with(root)
    ensure(report.findings == 4, "corpus failure hid a checker, Markdown configuration, or Python failure")
    ensure(sum("index unavailable" in line for line in report.lines) == 2,
           "both corpus-dependent gate components must explain their unavailable input")
    ensure(any("independent failure" in line for line in report.lines),
           "a failed corpus load prevented independent Python checking")


def _portable_cli_selection() -> None:
    root = Path("checkout")
    for args, native_examples in (([], True), (["--portable"], False)):
        report = Reporter()
        report.report("fixture", "finding(s):", ["failed check"])
        with patch.object(corpus, "find_root", return_value=root), \
                patch.object(checks, "run_gate", return_value=report) as run, redirect_stdout(StringIO()):
            ensure(gate.main(args) == 1, "gate CLI lost the failed verdict")
        run.assert_called_once_with(root, native_examples=native_examples)


def _portable_playground_checks() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-portable-playground-") as directory:
        root = Path(directory)
        (root / "docs").mkdir()
        tracked = ["docs/app.mjs", "docs/index.html"]
        (root / tracked[0]).write_text(
            "export const EXAMPLES = {\n"
            "  example: { source: `module Example;` },\n"
            "};\n"
            "const unrelated = 0;\n",
            encoding="utf-8",
        )
        (root / tracked[1]).write_text(
            '<select id="examples"><option value="missing">A</option><option value="missing">B</option></select>\n',
            encoding="utf-8",
        )
        loaded = corpus.Corpus(root, [], {}, tracked)
        with patch.object(checks.holdfast, "check_source") as parse, \
                patch.object(checks.authoring, "format_checked") as format_checked:
            format_checked.return_value.source = b"module Example;\n"
            portable = checks._playground_asset_findings(root, loaded, native_examples=False)
            parse.assert_not_called()
            format_checked.assert_not_called()
            full = checks._playground_asset_findings(root, loaded, native_examples=True)
            parse.assert_called_once_with(b"module Example;")
            format_checked.assert_called_once_with(parse.return_value)
        ensure(any("option value='missing'" in finding for finding in portable)
               and any("duplicate #examples option" in finding for finding in portable)
               and any("EXAMPLES.example has no #examples option" in finding for finding in portable),
               "portable checks skipped playground catalog consistency")
        ensure(full == [*portable, "docs/app.mjs: EXAMPLES.example is not canonically formatted"],
               "the native gate lost its playground source format check")


def _playground_literals() -> None:
    script = """export const EXAMPLES = {
  first: {
    summary: ";;,} source: 'decoy'",
    ranges: { nested: { value: [0, 9] } },
    source: `module First;
};
`,
  },
  "second": {source: "module Second;\\n"},
};
export const outside = { source: "ignored" };
"""
    ensure(checks._playground_sources(script) == {"first": b"module First;\n};\n", "second": b"module Second;\n"},
           "catalog sources must retain literal bytes and ignore unrelated properties")
    for edit in (
        script.replace('"second"', "first"),
        script.replace('source: "module Second;', 'source: "a", source: "module Second;'),
        script.replace("source: `", "other: `"),
        script.replace("module First;", "${dynamic}"),
        script.replace('"module Second;\\n"', "loadExample()"),
        script.replace("export const", "const"),
    ):
        with raises(ValueError, msg="ambiguous or computed catalog passed the portable gate"):
            checks._playground_sources(edit)


def _playground_keyword_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-keywords-") as directory:
        root = Path(directory)
        tracked = ["docs/app.mjs", "docs/index.html", highlight.LEXER]
        loaded = corpus.Corpus(root, [], {}, tracked)
        lexer = root / highlight.LEXER
        lexer.parent.mkdir(parents=True)
        lexer.write_text(
            "let identifier state lexbuf =\n"
            '| "public" -> PUBLIC | "true" -> TRUE\n'
            '| "Nat" -> if annotation_name lexbuf then ANNOTATION_NAME word else NAT\n'
            '| "old" -> refuse "syntax" lexbuf "retired"\n'
            "let digit_run lexbuf = 0\n", encoding="utf-8")
        (root / "docs").mkdir()
        (root / tracked[1]).write_text('<select id="examples"><option value="ok">OK</option></select>', encoding="utf-8")
        script = """export const EXAMPLES = {ok: {source: "module Ok;"}};
export const HOLDFAST_GRAMMAR = Object.freeze({
  keywords: Object.freeze(["public"]),
  typeKeywords: Object.freeze(["Nat", "byte"]),
  constants: Object.freeze(["true"]),
  retiredKeywords: Object.freeze(["old"]),
});
"""

        def findings(text: str) -> list[str]:
            (root / tracked[0]).write_text(text, encoding="utf-8")
            return checks._playground_asset_findings(root, loaded, native_examples=False)

        ensure(not findings(script), "a synchronized keyword inventory was refused")
        for before, after, diagnostic in (
            ("HOLDFAST_GRAMMAR", "OTHER", "expected one exported"),
            ('"Nat", ', "", "omitted lexer keyword 'Nat'"),
            ('"old"', '"gone"', "retiredKeywords drifted"),
            ('"byte"', '"old"', "repeats 'old'"),
            ('"byte"', '"public"', "repeats 'public'"),
            ('"byte"', '"Nat"', "repeats 'Nat'"),
            ('"true"', '"byte2"', "omitted lexer keyword 'true'"),
        ):
            found = findings(script.replace(before, after))
            ensure(len(found) == 1 and diagnostic in found[0], f"{diagnostic} lost: {found!r}")


def _documentation_examples() -> None:
    document = corpus.from_text(
        """````text
```holdfast-check
illustrative only
```
````
```holdfast-check
module M; public Nat One() => 1;
```
```holdfast-reject type
module M; public Nat Wrong() => true;
```
```holdfast-reject type
module M; public Nat Wrong() => ;
```
```holdfast-reject type
module M; public Nat One() => 1;
```
```holdfast-reject
module M; public Nat One() => 1;
```
""", "example.md",
    )
    findings = checks.holdfast_documentation_findings([document])
    ensure(len(findings) == 3 and findings[0].startswith("example.md:12: expected type, got syntax")
           and findings[1] == "example.md:15: expected type, but the example checked"
           and findings[2] == "example.md:18: expected holdfast-check or holdfast-reject CATEGORY",
           f"documentation did not discriminate accepted examples and intended refusals: {findings}")
    for operator, rule in (("-", "nat-subtraction-bound"), ("/", "nonzero-divisor"), ("%", "nonzero-divisor")):
        text = (f"```holdfast-reject type refinement.{rule}\n"
                f"module M; public Nat Wrong(Nat n, Nat m) => n {operator} m;\n```\n")
        for marker, failure in ((rule, ""), ("unknown", "unknown diagnostic rule"),
                                ("other", f"got refinement.{rule}")):
            alternate = "nonzero-divisor" if operator == "-" else "nat-subtraction-bound"
            changed = text.replace(rule, alternate if marker == "other" else marker)
            results = checks.holdfast_documentation_findings([corpus.from_text(changed, "rule.md")])
            ensure((len(results) == 1 and failure in results[0]) if failure else not results, str(results))


def _documentation_values() -> None:
    def findings(probes: str) -> list[str]:
        text = ("# Example\n\n```holdfast-check\nmodule M;\npublic Nat Twice(Nat n) => n + n;\n"
                f"{probes}\n```\n")
        return checks.holdfast_documentation_findings([corpus.from_text(text, "example.md")])

    value = "// expect Nat Twice(16) => 32"
    ensure(not findings(value + "\n  // expect bool Twice(n: 3) == 5 => false"), "correct probe failed")
    ensure(findings(value + "\n// expect Nat Twice(16) => 31")
           == ["example.md:7: expected Twice(16) to return 31, got 32"], "wrong result or source line")
    for probe, issue in (
        ("// expect Nat true => 1", "got type"),
        ("// expect bool Twice(1) => true", "got type"),
        ("// expect Nat Missing() => 2", "got name"),
        ("// expect Nat Twice(1) => true", "expected // expect"),
        ("// expect Nat Twice(1)", "expected // expect"),
        ("// expect Nat " + "0" * 4097 + " => 0", "got limit"),
    ):
        errors = findings(probe)
        ensure(len(errors) == 1 and errors[0].startswith("example.md:6:") and issue in errors[0], str(errors))
    ensure(findings("\n".join([value] * 9)) == ["example.md:14: at most eight expected results per example"],
           "probe limit changed")
    # Each module defines Runtime differently. Check both expectations against their own source.
    for path, answer in (("docs/tooling/pure-prototype.md", 32), ("docs/language/surface-grammar.md", 256)):
        raw = (TOOLS.parent / path).read_text(encoding="utf-8")
        ensure(not checks.holdfast_documentation_findings([corpus.from_text(raw, path)]), path)
        changed = raw.replace(f"// expect Nat Runtime(1) => {answer}", "// expect Nat Runtime(1) => 31")
        errors = checks.holdfast_documentation_findings([corpus.from_text(changed, path)])
        ensure(len(errors) == 1 and f"expected Runtime(1) to return 31, got {answer}" in errors[0], str(errors))


def _git_deadline() -> None:
    with patch.object(corpus, "git_environment", return_value=None), \
            patch.object(corpus.subprocess, "run", side_effect=subprocess.TimeoutExpired("git", 30)) as run:
        with raises(RuntimeError, msg="a stalled Git index probe was accepted") as raised:
            corpus._git(Path("checkout"), "ls-files", "-z")
        ensure("git ls-files -z exceeded" in str(raised.exception), "Git timeout lost its command context")
    ensure(run.call_args.kwargs["timeout"] == corpus.GIT_TIMEOUT
           and run.call_args.kwargs["stdin"] == subprocess.DEVNULL,
           "the Git index probe must have a deadline and cannot wait for interactive input")


def _git_worktree_environment() -> None:
    root = Path("checkout")
    overlay = {"GIT_DIR": "git-admin", "GIT_WORK_TREE": str(root)}
    listed = subprocess.CompletedProcess(["git", "ls-files", "-z"], 0, b"some.md\x00", b"")
    for binding in ({}, overlay):
        with patch.dict(proofenv.os.environ, {"PATH": "checker-path"}, clear=True), \
                patch.object(proofenv, "git_env", return_value=binding) as translate, \
                patch.object(corpus.subprocess, "run", return_value=listed) as run:
            ensure(corpus._git(root, "ls-files", "-z") == ["some.md"], "Git lost a tracked path")
            translate.assert_called_once_with(root)
            expected = {"PATH": "checker-path", **binding} if binding else None
            ensure(run.call_args.kwargs["env"] == expected, "Git used the wrong linked-worktree environment")
            ensure("GIT_DIR" not in proofenv.os.environ, "the Git probe redirected later subprocesses")


def _translation_deadline() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-path-probe-") as directory:
        root = Path(directory)
        (root / ".git").write_text("gitdir: C:/missing-holdfast-checkout/.git/worktrees/review\n", encoding="utf-8")
        with patch.dict(proofenv.os.environ, {}, clear=True), \
                patch.object(proofenv.shutil, "which", return_value="wslpath"), \
                patch.object(proofenv.subprocess, "run",
                             side_effect=subprocess.TimeoutExpired("wslpath", 10)) as run:
            with raises(RuntimeError, msg="a stalled worktree path translation was accepted") as raised:
                proofenv.git_dir(root)
            ensure("path translation exceeded" in str(raised.exception), "WSL timeout lost its purpose")
        ensure(run.call_args.kwargs["timeout"] == proofenv.PATH_TIMEOUT,
               "worktree translation must have a finite deadline")


def cases() -> list[Case]:
    return [Case("static gate shares corpus and preserves verdicts", _shared_corpus_and_verdicts),
            Case("gate preserves Python and Markdown input bytes across a shared listing", _shared_gate_sources),
            Case("static gate shares load failure without hiding independent checks", _shared_load_failure),
            Case("gate CLI selects portable or native checks", _portable_cli_selection),
            Case("portable playground checks preserve catalog consistency", _portable_playground_checks),
            Case("playground catalog is unambiguous literal data", _playground_literals),
            Case("playground keyword categories follow the lexer", _playground_keyword_controls),
            Case("marked documentation examples retain their intended verdicts", _documentation_examples),
            Case("marked examples evaluate bounded typed results in place", _documentation_values),
            Case("Git index probe has a deadline", _git_deadline),
            Case("Git discovers the tracked worktree without leaking environment overrides", _git_worktree_environment),
            Case("WSL worktree translation has a deadline", _translation_deadline)]
