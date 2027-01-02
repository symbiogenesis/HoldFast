# SPDX-License-Identifier: Apache-2.0
"""Independent asset drift, lexical-consumer and publication refusal controls."""

import json
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import highlight, javascript, node_runtime
from toolchain import highlight_qualification as qualification

ROOT = Path(__file__).resolve().parents[2]


def _reject(fn: Callable[[], object]) -> None:
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("expected refusal")


def _generated() -> None:
    grammar = (ROOT / highlight.ASSETS / "tree-sitter/grammar.js").read_text(encoding="utf-8")
    ensure("s_decl" not in grammar and "declaration:" in grammar, "canonical rule translation disappeared")
    ensure('"record"' in grammar and '"effect"' in grammar and '"machine"' in grammar,
           "secondary grammar omitted wider syntax owners")
    ensure("seq(\"'\"" in grammar, "character delimiters drifted")


def _higher_order_rules() -> None:
    with temporary_directory(prefix="holdfast-higher-order-") as root:
        directory = root / "tools/toolchain/parser"
        directory.mkdir(parents=True)
        shutil.copyfile(ROOT / "tools/toolchain/parser/lexer.mll", directory / "lexer.mll")
        grammar = directory / "parser.mly"
        grammar.write_text("""
%%
surface_file: apply(pair, LPAREN) EOF { () }
apply(item, opening): item(opening) { () }
pair(opening): opening RPAREN { () }
""", encoding="utf-8")
        with patch.object(highlight, "TREE_SITTER_CONFLICTS", [["pair(LPAREN)"]]):
            projection = highlight.tree_sitter_grammar(root)
            pair = next(line.strip().split(":")[0] for line in projection.splitlines() if line.strip().startswith("pair_"))
            ensure(f'{pair}: $ => seq("(", ")")' in projection and f"conflicts: $ => [[$.{pair}]]" in projection,
                   "higher-order application and conflict resolved to different rules")
        with patch.object(highlight, "TREE_SITTER_CONFLICTS", [["pair(LBRACKET)"]]):
            _reject(lambda: highlight.tree_sitter_grammar(root))
            with (patch.object(highlight, "sha256_bytes", return_value="a" * 64),
                  raises(ValueError, msg="colliding conflict member reused another rule") as failure):
                highlight.tree_sitter_grammar(root)
            ensure("rule name collision: pair_aaaaaaaaaa" in str(failure.exception),
                   f"wrong collision refusal: {failure.exception}")


def _owner_drift() -> None:
    with temporary_directory(prefix="holdfast-highlight-test-") as root:
        shutil.copytree(ROOT / "tools/editor", root / "tools/editor", ignore=shutil.ignore_patterns("parser.c", "tree_sitter"))
        shutil.copytree(ROOT / "tools/toolchain/parser", root / "tools/toolchain/parser")
        lexer = root / "tools/toolchain/parser/lexer.mll"
        lexer.write_text(lexer.read_text(encoding="utf-8").replace('"public" -> PUBLIC', '"exposed" -> PUBLIC'), encoding="utf-8")
        findings = qualification.check_generated(root)
        ensure(len(findings) == 3, "lexer edit did not invalidate both grammars and query inventory")
        generated = highlight.generated_assets(root)
        ensure('"exposed"' in generated["tree-sitter/grammar.js"], "syntax token mapping retained old owner")
        ensure("exposed" in generated["textmate/holdfast.tmLanguage.json"], "lexical grammar retained old owner")


def _example_sources() -> None:
    with temporary_directory() as root:
        names = ("Entry.hf", "clients/Lookup.hf", "clients/v2/Lookup.hf")
        for name in (*names, "clients/README.md"):
            path = root / "examples" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        ensure(qualification._example_sources(root) == {name: root / "examples" / name for name in names},
               "highlight qualification missed a source or merged distinct package revisions")


def _output_refusals() -> None:
    with temporary_directory(prefix="holdfast-highlight-output-") as root:
        (root / "out").mkdir()
        consumer = root / "out/consumer"
        textmate, oniguruma = root / "out/textmate", root / "out/oniguruma"
        for requested in (root / "examples/first_slice.hf", root / "README.md", root / "out/bad.hf",
                          textmate / "package.json", oniguruma / "package.json"):
            _reject(lambda requested=requested: qualification.qualification_report_path(
                root, requested, consumer, textmate, oniguruma, consumer))
        report = root / "out/report.json"
        ensure(qualification.qualification_report_path(root, report, consumer, textmate, oniguruma, consumer) == report.resolve(),
               "regular ignored report was refused")
        selected = root / "out/selected.json"
        _reject(lambda: qualification.qualification_report_path(root, selected, selected, textmate, oniguruma, consumer))


def _stale_publication() -> None:
    with temporary_directory(prefix="holdfast-highlight-stale-") as root:
        source, engine, node = root / "source", root / "engine", root / "node"
        for path in (source, engine, node):
            path.write_text("initial", encoding="utf-8")
        original = qualification.digest(node)
        report: dict[str, object] = {"inputs": {"source": qualification.digest(source)},
                                     "tree_sitter": {"sha256": qualification.digest(engine)},
                                     "node": {"version": node_runtime.VERSION, "sha256": original}}
        with patch.object(node_runtime, "LINUX_ARM64_SHA256", original):
            node.write_text("changed", encoding="utf-8")
            _reject(lambda: qualification.recheck_input_bindings(root, report, engine, root, root, node))
            node.write_text("initial", encoding="utf-8")
            source.write_text("changed", encoding="utf-8")
            _reject(lambda: qualification.recheck_input_bindings(root, report, engine, root, root, node))


def _node_admission() -> None:
    with temporary_directory() as root:
        engine, node = root / "tree-sitter", root / "node"
        engine.write_bytes(b"engine")
        node.write_bytes(node_runtime.VERSION.encode())
        engine_version = subprocess.CompletedProcess([], 0, qualification.TREE_SITTER_VERSION, "")
        with (patch.object(qualification, "TREE_SITTER_SHA256", qualification.digest(engine)),
              patch.object(qualification, "_run_consumer", return_value=engine_version) as run,
              raises(ValueError, msg="unapproved Node binary reached syntax qualification") as raised):
            qualification.qualify(ROOT, engine, root, root, node)
        ensure("pinned Node.js" in str(raised.exception), "wrong executable pin refusal")
        run.assert_called_once_with([str(engine.resolve()), "--version"], ROOT.resolve())


def _package_corruption() -> None:
    with temporary_directory(prefix="holdfast-highlight-pin-") as root:
        (root / "package.json").write_text(json.dumps({"version": "9.2.0"}), encoding="utf-8")
        (root / "engine.js").write_text("changed", encoding="utf-8")
        _reject(lambda: qualification._verify_package(root, {"engine.js": "0" * 64}, "9.2.0"))
        _reject(lambda: qualification._verify_package(root, {}, "2.0.1"))


def _html_and_coordinates() -> None:
    reader = qualification.TreeSitterHighlightReader()
    reader.feed("<tr><td class=line-number>1</td><td class=line><span class='string'>&quot;🧭&amp;&quot;</span>\n</td></tr>")
    ensure(reader.spans == [('"🧭&"', ("string",)), ("\n", ())], "stock HTML Unicode/escaping was misread")
    first = subprocess.CompletedProcess([], 1, "(ERROR [0, 0] - [0, 1])\nbefore\tParse: 1 ms\n\tEdit: 2 ms\n")
    second = subprocess.CompletedProcess([], 1, "(ERROR [0, 0] - [0, 1])\nafter\tParse: 3 ms\n")
    ensure(qualification._parse_tree_text(first) == qualification._parse_tree_text(second),
           "timing labels entered tree comparison")
    ensure(qualification._has_recovery_markers(first), "actual recovery marker was lost")
    _reject(lambda: qualification._has_recovery_markers(subprocess.CompletedProcess([], 0, "(ERROR [0, 0] - [0, 1])")))


def _javascript_dsl() -> None:
    grammar = (ROOT / highlight.ASSETS / "tree-sitter/grammar.js").read_text(encoding="utf-8")
    executable = javascript.executable(ROOT)
    with (temporary_directory(prefix="holdfast-grammar-lint-") as root,
          patch.object(javascript, "executable", return_value=executable)):
        shutil.copyfile(ROOT / ".oxlintrc.json", root / ".oxlintrc.json")
        path = "tools/editor/tree-sitter/grammar.js"
        source = root / path
        source.parent.mkdir(parents=True)
        source.write_text(grammar, encoding="utf-8")
        clean = javascript.lint_findings(root, [path])
        ensure(clean == [], f"real DSL globals were refused: {clean!r}")

        source.write_text(grammar + "\nunknownHook();\n", encoding="utf-8")
        findings = javascript.lint_findings(root, [path])
        ensure(any("unknownHook" in finding for finding in findings),
               f"DSL allowance hid an undeclared identifier: {findings!r}")

        other = source.with_name("other.js")
        other.write_text("grammar();\n", encoding="utf-8")
        found_outside = javascript.lint_findings(root, [other.relative_to(root).as_posix()])
        ensure(any("no-undef" in finding for finding in found_outside),
               f"DSL globals escaped their grammar owner: {found_outside!r}")


def cases() -> list[Case]:
    return [Case("generated assets bind canonical syntax", _generated),
            Case("higher-order rules and conflicts share specializations", _higher_order_rules),
            Case("canonical keyword changes invalidate all projections", _owner_drift),
            Case("nested examples keep distinct source paths", _example_sources),
            Case("reports refuse source and consumer aliases", _output_refusals),
            Case("publication refuses changed Node and source bytes", _stale_publication),
            Case("syntax qualification refuses an unapproved Node binary before launching it", _node_admission),
            Case("consumer code and metadata pins refuse corruption", _package_corruption),
            Case("independent HTML and full incremental tree comparison", _html_and_coordinates),
            Case("grammar DSL globals have an exact owner", _javascript_dsl)]
