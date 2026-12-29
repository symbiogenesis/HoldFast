# SPDX-License-Identifier: Apache-2.0
"""Behavioral controls for Markdown, licensing, EditorConfig, glyph, and source-reference gates."""

import json
import os
import shutil
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure
from toolchain import checks, corpus, javascript, licensing, markdown, markguard_pin
from toolchain.cli import prepare

INDEPENDENT_CASES = True


def _rumdl_settings_policy() -> None:
    root = corpus.find_root()
    committed = root / markdown.CONFIG
    ensure(markdown.settings_findings(committed) == [],
           "the committed tools/rumdl.toml must pass its schema and disabled-rule policy")
    valid_text = committed.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-rumdl-cfg-") as td:
        cfg = Path(td) / "rumdl.toml"
        for mutated in (
            valid_text.replace('"MD013"', '"MD013", "MD001"'),
            valid_text.replace("editorconfig = true", "editorconfig = false"),
            valid_text + '\n[per-file-ignores]\n"README.md" = ["MD001"]\n',
            "[broken\n",
        ):
            cfg.write_text(mutated, encoding="utf-8", newline="\n")
            findings = markdown.settings_findings(cfg)
            ensure(bool(findings), f"invalid rumdl.toml was accepted: {mutated!r}")


def _markdown_suppression_and_batch_controls() -> None:
    root = corpus.find_root()
    list_overrides = (
        "<!-- prettier-ignore -->",
        '<!-- rumdl-configure-file {"MD004": {"style": "asterisk"}} -->',
        '<!--\nmarkdownlint-configure-file {"MD004": {"style": "asterisk"}} -->',
    )
    for comment in ("<!-- markdownlint-disable MD001 -->", "<!-- rumdl-disable MD001 -->", *list_overrides):
        fenced_ok = corpus.from_text(f"# Title\n\n```markdown\n{comment}\n```\n", "docs/ok.md")
        ensure(markdown.suppression_findings([fenced_ok]) == [],
               f"a suppression example inside a fenced code block was refused: {comment}")
        bad_doc = corpus.from_text(f"# Title\n\n{comment}\n", "docs/bad.md")
        found = markdown.suppression_findings([bad_doc])
        ensure(len(found) == 1 and found[0].startswith("docs/bad.md:3:"),
               f"an unfenced suppression comment must be refused at its opener: {comment}\n{found!r}")

    bad_list = corpus.from_text("# Heading\n\n* Item\n", "README.md")
    list_findings = markdown.batch_findings(root, [bad_list], [bad_list.name])
    ensure(any("MD004" in item for item in list_findings),
           f"the pinned linter must detect the noncanonical list marker: {list_findings!r}")

    override_docs = [corpus.from_text(f"# Heading\n\n{comment}\n* Item\n", f"docs/override-{index}.md")
                     for index, comment in enumerate(list_overrides)]
    loaded = corpus.Corpus(root, override_docs, {}, [document.name for document in override_docs])
    reporter = markdown.run(root, loaded=loaded)
    ensure(reporter.findings == len(override_docs) and any(line.startswith("ok rumdl:") for line in reporter.lines),
           f"the gate must catch each override that the pinned linter honors: {reporter.lines!r}")

    clean_doc = corpus.from_text(
        "# Heading\n\nSee [tool](tools/run.py) and [self](#heading).\n",
        "README.md",
    )
    ensure(markdown.batch_findings(root, [clean_doc], ["README.md", "tools/run.py"]) == [],
           "clean closed-world Markdown document must pass rumdl batch validation")

    broken_link = corpus.from_text("# Heading\n\nSee [missing](untracked.md).\n", "README.md")
    link_findings = markdown.batch_findings(root, [broken_link], ["README.md"])
    ensure(any("MD057" in item for item in link_findings),
           f"closed-world batch must refuse links to untracked files: {link_findings!r}")

    broken_frag = corpus.from_text("# Heading\n\nSee [missing](#absent).\n", "README.md")
    frag_findings = markdown.batch_findings(root, [broken_frag], ["README.md"])
    ensure(any("MD051" in item for item in frag_findings),
           f"closed-world batch must refuse missing heading fragments: {frag_findings!r}")


def _markguard_source() -> None:
    revision = "a" * 40
    with tempfile.TemporaryDirectory(prefix="holdfast-source-") as temp, \
            patch.dict(os.environ), patch("subprocess.run") as run:
        scratch = Path(temp)
        run.return_value.stdout = b"commit"
        os.environ.pop("MARKGUARD_REPO", None)
        os.environ.pop("MARKGUARD_OFFLINE", None)
        markguard_pin._archive(scratch, revision)
        clones = [call.args[0][-4:] for call in run.call_args_list if "clone" in call.args[0]]
        ensure(clones == [[f"--revision={revision}", "--", markguard_pin.REPOSITORY, str(scratch / "git")]],
               "a cache miss must clone the exact commit from GitHub")

        run.reset_mock()
        os.environ["MARKGUARD_OFFLINE"] = "1"
        try:
            markguard_pin._archive(scratch, revision)
        except ValueError as error:
            ensure("MARKGUARD_REPO" in str(error), "missing offline checkout guidance")
        else:
            raise AssertionError("accepted an offline cache miss without a local checkout")
        run.assert_not_called()

        local = str(scratch / "local")
        os.environ["MARKGUARD_REPO"] = local
        markguard_pin._archive(scratch, revision)
        ensure(all(local in call.args[0] and "clone" not in call.args[0] for call in run.call_args_list),
               "an explicit checkout must supply the commit without fetching")


def _external_markguard() -> None:
    repo = corpus.find_root()
    manifest = markguard_pin.MANIFEST
    package = markguard_pin.prepare(repo)
    markguard_pin.activate()
    import markguard

    ensure(Path(markguard.__file__).resolve().parent == (package / "markguard").resolve(),
           "licensing must load the verified external package")
    with tempfile.TemporaryDirectory(prefix="holdfast-markguard-") as temp, \
            patch.dict(os.environ, {"MARKGUARD_OFFLINE": "1"}):
        root = Path(temp)
        pin = root / manifest
        pin.parent.mkdir()
        shutil.copyfile(repo / manifest, pin)
        indexed = frozenset({manifest})
        ensure(not checks.markguard_findings(root, indexed), "rejected the verified cache offline")
        ensure(bool(checks.markguard_findings(root, frozenset())), "accepted an untracked pin")
        for old in ("tools/markguard/policy.py", "tools/markguard-pin.json"):
            ensure(bool(checks.markguard_findings(root, indexed | {old})), f"accepted a vendored file: {old}")
        changed = json.loads(pin.read_bytes())
        changed["files"]["policy.py"] = "0" * 64
        pin.write_text(json.dumps(changed), encoding="utf-8")
        ensure(bool(checks.markguard_findings(root, indexed)), "accepted a different module digest")


def _spdx_marks_controls() -> None:
    tag = "SPDX-License-" + "Identifier: Apache-2.0"
    bad_tag = "SPDX-License-" + "Identifier: MIT"
    copyright_doc = corpus.from_text(
        (corpus.find_root() / "COPYRIGHT.md").read_text(encoding="utf-8"),
        "COPYRIGHT.md",
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-marks-") as td:
        root = Path(td)
        shutil.copyfile(corpus.find_root() / "licensing.toml", root / "licensing.toml")
        (root / "ok.py").write_text(f"# {tag}\nx = 1\n", encoding="utf-8")
        (root / "script.py").write_text(f"#!/usr/bin/env python3\n# {tag}\n", encoding="utf-8")
        (root / "ok.yml").write_text(f"# {tag}\nname: pages\n", encoding="utf-8")
        (root / "ok.ml").write_text(f"(* {tag} *)\n", encoding="utf-8")
        (root / "ok.hf").write_text(f"// {tag}\nmodule M;\n", encoding="utf-8")
        (root / "ok.mts").write_text(f"// {tag}\nexport const x: number = 1;\n", encoding="utf-8")
        (root / "data.json").write_text("{}\n", encoding="utf-8")
        (root / "docs").mkdir()
        icon = root / "docs/github.svg"
        icon.write_text(f"<!-- {bad_tag} -->\n<svg/>\n", encoding="utf-8")
        clean_corpus = corpus.Corpus(
            root, [copyright_doc], {},
            ["COPYRIGHT.md", "licensing.toml", "data.json", "docs/github.svg", "ok.ml", "ok.py", "ok.hf", "ok.mts", "ok.yml", "script.py"],
        )
        ensure(licensing.marks_findings(root, clean_corpus, strict=False) == [],
               "valid SPDX marks across file kinds must pass")

        ensure(any("unused exempt ruling" in item for item in licensing.marks_findings(root, clean_corpus)),
               "strict checking must reject unused exemptions")
        missing = corpus.Corpus(root, clean_corpus.docs, {}, clean_corpus.tracked,
                                set(clean_corpus.tracked) | {"missing.py"})
        ensure(any("missing.py:" in item for item in licensing.marks_findings(root, missing)),
               "a missing indexed file must fail licensing")

        icon.write_text(f"<!-- {tag} -->\n<svg/>\n", encoding="utf-8")
        (root / "docs/index.html").write_text(f"<!-- {tag} -->\n<!-- {bad_tag} -->\n", encoding="utf-8")
        (root / "bad.py").write_text(f"# {bad_tag}\n", encoding="utf-8")
        (root / "unknown.xyz").write_text(f"# {tag}\n", encoding="utf-8")
        (root / "conflict.py").write_text(f"# {tag}\n## {bad_tag}\n", encoding="utf-8")
        conflicting_prose = corpus.from_text(f"# Heading\n\n<!-- {tag} -->\n", "conflict.md")
        bad_corpus = corpus.Corpus(
            root, [copyright_doc, conflicting_prose], {},
            ["COPYRIGHT.md", "licensing.toml", "bad.py", "unknown.xyz", "conflict.py", "conflict.md", "docs/github.svg", "docs/index.html"],
        )
        found = licensing.marks_findings(root, bad_corpus, strict=False)
        ensure(len(found) == 6, f"wrong or conflicting identifiers and unknown suffix must refuse: {found!r}")
        ensure(any("conflict.py:2: expected Apache-2.0" in item for item in found),
               "a later conflicting code mark was accepted")
        ensure(any("conflict.md:3: expected CC-BY-4.0" in item for item in found),
               "a Markdown tag overriding its assigned license was accepted")
        ensure(any("docs/github.svg: expected opening mark" in item and "MIT" in item for item in found),
               "the standalone icon requires an MIT opening mark")
        ensure(any("docs/index.html:2: expected Apache-2.0" in item for item in found),
               "an MIT mark in the original HTML was accepted")


def _license_policy_controls() -> None:
    repo = corpus.find_root()
    license_names = ["LICENSES/Apache-2.0.txt", "LICENSES/CC-BY-4.0.txt", "LICENSES/MIT.txt"]
    files = ["REUSE.toml", "licensing.toml", "docs/index.html", "docs/github.svg", *license_names]
    with tempfile.TemporaryDirectory(prefix="holdfast-licensing-") as td:
        root = Path(td)
        for name in files:
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((repo / name).read_bytes())
        tracked = [*files, "README.md", "tools/README.md", "tools/uv.lock", "docs/evidence/sample.json"]
        loaded = corpus.Corpus(root, [], {}, tracked)
        ensure(licensing.findings(root, loaded, strict=False) == [], "the existing annotations and SVG MIT notice must pass")

        manifest = root / "REUSE.toml"
        original = manifest.read_text(encoding="utf-8")
        prefix, apache, prose, mit = original.split("[[annotations]]")
        for changed, expected in (
            ("[broken", "REUSE.toml"),
            (original.replace("2026 Edward Miller", "2026 Another"), "expected copyright"),
            (original.replace("2026 Edward Miller", ""), "requires nonempty copyright"),
            (original.replace('"CC-BY-4.0"', '"False-License"'), "unsupported SPDX license"),
            (original.replace('"tools/**",', ""), "tools/uv.lock: no copyright and license assignment"),
            (f"{prefix}[[annotations]]{prose}[[annotations]]{apache}[[annotations]]{mit}",
             "tools/README.md: expected CC-BY-4.0"),
            (original.replace('"MIT"', '"Apache-2.0"'), "docs/github.svg: expected MIT"),
            (original.replace('"docs/github.svg"', '"docs/index.html"'), "docs/index.html: expected Apache-2.0"),
        ):
            manifest.write_text(changed, encoding="utf-8")
            found = licensing.findings(root, loaded)
            ensure(any(expected in item for item in found), f"missing annotation finding {expected}: {found}")
        manifest.write_text(original, encoding="utf-8")

        index = set(tracked) - {"licensing.toml"}
        found = licensing.findings(root, corpus.Corpus(root, [], {}, tracked, index))
        ensure(any("repository policy must be tracked" in item for item in found),
               "an untracked marking policy was accepted")
        apache_text = root / license_names[0]
        saved = apache_text.read_bytes()
        apache_text.write_bytes(saved + b"changed")
        ensure(any("reviewed SHA-256" in item for item in licensing.findings(root, loaded)),
               "a nonempty but altered license text was accepted")
        apache_text.write_bytes(saved)
        index = set(tracked) - {"LICENSES/MIT.txt"}
        found = licensing.findings(root, corpus.Corpus(root, [], {}, tracked, index))
        ensure(any("MIT.txt: required license text must be tracked" in item for item in found),
               "an untracked license text was accepted")
        index = set(tracked) - {"docs/github.svg"}
        found = licensing.findings(root, corpus.Corpus(root, [], {}, tracked, index))
        ensure(any("github.svg: MIT-licensed SVG must be in a tracked file" in item for item in found),
               "an untracked MIT-licensed icon was accepted")
        found = licensing.findings(root, corpus.Corpus(root, [], {}, [*tracked, "LICENSES/ISC.txt"]))
        ensure(any("ISC.txt: license text is outside" in item for item in found),
               "an extra license text outside the repository policy was accepted")

        icon = root / "docs/github.svg"
        svg = icon.read_text(encoding="utf-8")
        for old, new, expected in (
            ("<!--\nPrimer Octicons", "<!-- Primer Octicons", "expected MIT notice comment"),
            # REUSE-IgnoreStart
            ("SPDX-FileCopyrightText: 2026 GitHub Inc.", "missing copyright", "must match LICENSES/MIT.txt"),
            # REUSE-IgnoreEnd
            ("Permission is hereby granted", "Permission is withheld", "must match LICENSES/MIT.txt"),
        ):
            icon.write_text(svg.replace(old, new), encoding="utf-8")
            found = licensing.findings(root, loaded)
            ensure(any(expected in item for item in found), f"missing MIT notice finding {expected}: {found}")


def _editorconfig_and_glyph_controls() -> None:
    tag = "SPDX-License-" + "Identifier: Apache-2.0"
    with tempfile.TemporaryDirectory(prefix="holdfast-ec-") as td:
        root = Path(td)
        (root / ".editorconfig").write_text(
            f"# {tag}\nroot = true\n\n[*]\nend_of_line = lf\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "clean.py").write_bytes(b"x = 1\n")
        ensure(checks.editorconfig_findings(root, [".editorconfig", "clean.py"]) == [],
               "compliant UTF-8 LF files must pass editorconfig_findings")
        ensure(checks.glyph_findings(root, [".editorconfig", "clean.py"]) == [],
               "compliant files must pass glyph_findings")

        (root / "bom.py").write_bytes(b"\xef\xbb\xbfx = 1\n")
        (root / "crlf.py").write_bytes(b"x = 1\r\n")
        (root / "trail.py").write_bytes(b"x = 1 \n")
        (root / "tab.py").write_bytes(b"\tx = 1\n")
        (root / "double_nl.py").write_bytes(b"x = 1\n\n")
        ec_found = checks.editorconfig_findings(
            root, ["bom.py", "crlf.py", "trail.py", "tab.py", "double_nl.py"]
        )
        ensure(len(ec_found) == 5, f"every EditorConfig violation must be reported: {ec_found!r}")

        (root / "bidi.py").write_text("x = '\u202e'\n", encoding="utf-8", newline="\n")
        (root / "mojibake.py").write_text("# \u00e2\u20ac\u201d\n", encoding="utf-8", newline="\n")
        glyph_found = checks.glyph_findings(
            root, ["clean.py", "bidi.py", "mojibake.py"], text_cache={"clean.py": "x = 1\n"},
        )
        ensure(len(glyph_found) == 2 and "clean.py" not in "\n".join(glyph_found),
               f"bidi and mojibake must both be reported: {glyph_found!r}")
        for token in checks._MOJIBAKE_TOKENS:
            mixed = f"{token[0]}\nA\tB\u200b{token}\n"
            found = checks.glyph_findings(root, ["mix.py"], text_cache={"mix.py": mixed})
            ensure(found == [
                "mix.py:2:2: forbidden control or formatting character U+0009",
                "mix.py:2:4: forbidden control or formatting character U+200B",
                f"mix.py:2: suspected UTF-8/CP1252 mojibake {token!r}",
            ], f"report full tokens and control locations while allowing isolated initials: {found!r}")


def _source_reference_controls() -> None:
    doc = corpus.from_text("# Guide\n\n## Section One\n\nText.\n", "docs/guide.md")
    with tempfile.TemporaryDirectory(prefix="holdfast-refs-") as td:
        root = Path(td)
        (root / "docs").mkdir()
        (root / "tools").mkdir()
        (root / "docs" / "guide.md").write_text(doc.raw, encoding="utf-8", newline="\n")
        (root / "tools" / "good.py").write_text(
            '"""See [guide](../docs/guide.md#section-one)."""\n',
            encoding="utf-8",
            newline="\n",
        )
        good_corpus = corpus.Corpus(
            root, [doc], {}, ["docs/guide.md", "tools/good.py"], {"docs/guide.md", "tools/good.py"}
        )
        ensure(checks.source_ref_findings(root, good_corpus) == [],
               "valid relative docstring link and fragment must pass")

        (root / "tools" / "bad.py").write_text(
            'marker = "# [decoy](../docs/decoy.md)"\n'
            '# Earlier hash # [comment](../docs/comment.md)\n'
            'try:\n'
            '    match 1:\n'
            '        case 1:\n'
            '            async def missing_file():\n'
            '                """See [missing](../docs/missing.md)."""\n'
            'except Exception:\n'
            '    def missing_fragment():\n'
            '        """See [frag](../docs/guide.md#absent)."""\n',
            encoding="utf-8",
            newline="\n",
        )
        bad_corpus = corpus.Corpus(
            root, [doc], {}, ["docs/guide.md", "tools/bad.py"], {"docs/guide.md", "tools/bad.py"}
        )
        found = checks.source_ref_findings(root, bad_corpus)
        ensure(len(found) == 3 and any(item.startswith("tools/bad.py:2: relative link") for item in found),
               f"report both docstring links and the comment link while ignoring the string: {found!r}")

        (root / "tools" / "escaped.py").write_text(
            '"""See [escaped]\\x28../docs/escaped.md)."""\n'
            'marker = "]("\n',
            encoding="utf-8",
            newline="\n",
        )
        escaped_corpus = corpus.Corpus(root, [], {}, ["tools/escaped.py"])
        found = checks.source_ref_findings(root, escaped_corpus)
        ensure(len(found) == 1 and "../docs/escaped.md" in found[0],
               f"decode docstring links even when no source comment can contain a link: {found!r}")
        (root / "tools" / "bad.mts").write_text("// [missing](missing.hf)\n", encoding="utf-8")
        modules = corpus.Corpus(root, [], {}, ["tools/bad.mts"])
        found = checks.source_ref_findings(root, modules)
        ensure(len(found) == 1 and "missing.hf" in found[0], "missed TypeScript comment link")


def _prepare_selection_controls() -> None:
    root = corpus.find_root()
    ensure(prepare.selected(root, ["tools/run.py"], "python") == ["tools/run.py"],
           "prepare python must accept tools/*.py")
    ensure(prepare.selected(root, ["README.md"], "markdown") == ["README.md"],
           "prepare markdown must accept tracked *.md")
    for scope, bad in (("python", ["README.md"]), ("markdown", ["tools/run.py"]), ("unknown", ["README.md"])):
        try:
            prepare.selected(root, bad, scope)
        except ValueError:
            continue
        raise AssertionError(f"invalid prepare selection accepted: {scope} {bad!r}")


def _javascript_and_playground_controls() -> None:
    repo_root = corpus.find_root()
    repo_corpus = corpus.load(repo_root)
    committed = checks.javascript_findings(repo_root, repo_corpus, native_examples=False)
    ensure(
        committed == [],
        f"committed JavaScript modules and playground assets must pass: {committed!r}",
    )
    executable = javascript.executable(repo_root)

    with tempfile.TemporaryDirectory(prefix="holdfast-js-check-") as td:
        root = Path(td)
        shutil.copyfile(repo_root / ".oxlintrc.json", root / ".oxlintrc.json")
        app = "docs/app.mjs"
        node = "tools/editor/textmate/qualify.mjs"
        (root / app).parent.mkdir(parents=True)
        (root / node).parent.mkdir(parents=True)

        clean_js = (
            'export const EXAMPLES = {\n'
            '  squares: { source: "module Playground;" },\n'
            '};\n'
            'const HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET = new Set(["byte"]);\n'
            'const HOLDFAST_GRAMMAR_CONSTANT_SET = new Set(["true"]);\n'
            'export function highlight(word = "byte") {\n'
            '  const $ = (id) => document.getElementById(id);\n'
            '  const selectTab = (tab) => $(`${tab}-panel`);\n'
            '  selectTab("problems");\n'
            '  $("editor");\n'
            '  return HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET.has(word) || HOLDFAST_GRAMMAR_CONSTANT_SET.has(word);\n'
            '}\n'
        )
        clean_html = (
            '<!doctype html>\n'
            '<div id="editor"></div>\n'
            '<button data-tab="problems" aria-controls="problems-panel"></button>\n'
            '<section id="problems-panel"></section>\n'
            '<details id="guide-card"></details>\n'
            '<a data-expand-target="guide-card"></a>\n'
            '<button data-load-example="squares"></button>\n'
            '<select id="examples"><option value="squares">Squares</option></select>\n'
        )
        tracked = [app, "docs/index.html"]
        for rel, content in (
            (app, clean_js),
            (node, "process.stdout.write('ready');\n"),
            ("docs/index.html", clean_html),
        ):
            (root / rel).write_text(content, encoding="utf-8", newline="\n")

        undeclared_js = clean_js.replace("const HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET", "const HOLDFAST_GRAMMAR_TYPE_SET")
        template_js = clean_js + "export const message = `${MISSING_TPL_VAR}`;\n"
        block_js = "if (true) { const LOCAL_SCOPE = 1; }\nexport const value = LOCAL_SCOPE;\n"
        with patch.object(javascript, "executable", return_value=executable):
            findings = javascript.lint_findings(root, [app, node])
            ensure(findings == [], f"browser and Node globals must work in their owners: {findings!r}")
            for path, source, expected in (
                (app, undeclared_js, "HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET"),
                (app, template_js, "MISSING_TPL_VAR"),
                (app, block_js, "LOCAL_SCOPE"),
                (app, "export const value = process.version;\n", "process"),
                (node, "export const value = document.title;\n", "document"),
            ):
                (root / path).write_text(source, encoding="utf-8", newline="\n")
                findings = javascript.lint_findings(root, [path])
                ensure(any("no-undef" in item for item in findings) and any(expected in item for item in findings),
                       f"Oxlint must refuse the undeclared {expected} in {path}: {findings!r}")

            (root / app).write_text("export const broken = ;\n", encoding="utf-8", newline="\n")
            syntax = javascript.lint_findings(root, [app])
            ensure(any("Unexpected token" in item for item in syntax),
                   f"Oxlint must refuse invalid JavaScript syntax: {syntax!r}")

            for directive in ("/* oxlint-disable no-undef */", "// eslint-disable-next-line"):
                (root / app).write_text(f"{directive}\nexport const value = HIDDEN;\n",
                                        encoding="utf-8", newline="\n")
                findings = javascript.lint_findings(root, [app])
                ensure(any("disable directive" in item for item in findings),
                       f"Oxlint must refuse {directive!r}: {findings!r}")
            (root / app).write_text('export const text = "/* oxlint-disable */";\n',
                                    encoding="utf-8", newline="\n")
            ensure(javascript.lint_findings(root, [app]) == [],
                   "comment-like strings must pass the inline directive check")

        (root / app).write_text(clean_js, encoding="utf-8", newline="\n")
        clean_corpus = corpus.Corpus(root, [], {}, tracked, set(tracked))
        clean_assets = checks._playground_asset_findings(root, clean_corpus, native_examples=False)
        ensure(
            clean_assets == [],
            f"synchronized playground DOM bindings must pass: {clean_assets!r}",
        )

        duplicate = "tools/toolchain/playground/app.mjs"
        (root / duplicate).parent.mkdir(parents=True)
        (root / duplicate).write_text(clean_js, encoding="utf-8", newline="\n")
        dup_tracked = [*tracked, duplicate]
        dup_corpus = corpus.Corpus(root, [], {}, dup_tracked, set(dup_tracked))
        drift_found = checks._playground_asset_findings(root, dup_corpus, native_examples=False)
        ensure(
            any("duplicate playground asset" in item for item in drift_found),
            f"reintroduced tools/toolchain/playground/app.mjs mirror must be refused: {drift_found!r}",
        )

        bad_html = (
            '<!doctype html>\n'
            '<button data-tab="problems" aria-controls="missing-aria"></button>\n'
            '<a data-expand-target="missing-card"></a>\n'
            '<button data-load-example="unknown_example"></button>\n'
            '<select id="examples"><option value="unknown_option">Bad</option></select>\n'
        )
        (root / "docs/index.html").write_text(bad_html, encoding="utf-8", newline="\n")
        dom_found = checks._playground_asset_findings(root, clean_corpus, native_examples=False)
        for expected in (
            "$('editor')",
            "id='problems-panel'",
            "missing-card",
            "missing-aria",
            "unknown_example",
            "unknown_option",
        ):
            ensure(
                any(expected in item for item in dom_found),
                f"expected DOM/example binding finding {expected!r} in {dom_found!r}",
            )


def _rocq_kernel_profile_controls() -> None:
    repo_root = corpus.find_root()
    repo_corpus = corpus.load(repo_root)
    ensure(
        checks.rocq_kernel_profile_findings(repo_root, repo_corpus) == [],
        "committed Rocq support theories and rocq.lock must pass rocq_kernel_profile_findings",
    )
    lock_text = (repo_root / "tools/opam/rocq.lock").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-rocq-profile-") as td:
        root = Path(td)
        (root / "tools/opam").mkdir(parents=True)
        (root / "tools/rocq").mkdir(parents=True)
        (root / "tools/opam/rocq.lock").write_text(lock_text, encoding="utf-8", newline="\n")
        (root / "tools/rocq/good.v").write_text("Definition ok : nat := 0.\n", encoding="utf-8", newline="\n")
        tracked = ["tools/opam/rocq.lock", "tools/rocq/good.v"]
        clean_corpus = corpus.Corpus(root, [], {}, tracked, set(tracked))
        ensure(checks.rocq_kernel_profile_findings(root, clean_corpus) == [],
               "clean minimal-CIC support fixture must pass")

        (root / "tools/rocq/bad.v").write_text("Definition bad : SProp := True.\n", encoding="utf-8", newline="\n")
        bad_tracked = [*tracked, "tools/rocq/bad.v"]
        bad_corpus = corpus.Corpus(root, [], {}, bad_tracked, set(bad_tracked))
        found = checks.rocq_kernel_profile_findings(root, bad_corpus)
        ensure(len(found) == 1 and "tools/rocq/bad.v" in found[0],
               f"excluded CIC feature in tools/rocq must be refused: {found!r}")


def cases() -> list[Case]:
    return [
        Case("rumdl-settings-schema-and-policy", _rumdl_settings_policy),
        Case("markdown-suppression-and-closed-world-batch", _markdown_suppression_and_batch_controls),
        Case("spdx-marks-across-file-kinds", _spdx_marks_controls),
        Case("markguard-source-selection", _markguard_source),
        Case("markguard-offline-external-pin", _external_markguard),
        Case("license-policy-paths-texts-and-snippet", _license_policy_controls),
        Case("editorconfig-and-glyph-hygiene", _editorconfig_and_glyph_controls),
        Case("source-comment-and-docstring-references", _source_reference_controls),
        Case("prepare-python-and-markdown-selection", _prepare_selection_controls),
        Case("javascript-and-playground-asset-bindings", _javascript_and_playground_controls),
        Case("rocq-kernel-profile-and-bug-register", _rocq_kernel_profile_controls),
    ]
