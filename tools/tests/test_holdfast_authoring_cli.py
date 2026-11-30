# SPDX-License-Identifier: Apache-2.0
"""Independent immutable-source defaults, lint-policy and publication controls."""

import hashlib
import os
import stat
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import toolchain as holdfast
from tests.harness import Case, ensure
from toolchain import MAX_SOURCE_BYTES, HoldFastError, translate
from toolchain.cli import holdfast as cli

INDEPENDENT_CASES = True

_COMPACT = (b"module Example;\n/// Scales a count.\n"
            b"public Nat Scale(Nat value){return value+1_000;}")
_FORMATTED = (b"module Example;\n\n/// Scales a count.\n"
              b"public Nat Scale(Nat value)\n{\n    return value + 1_000;\n}\n")


def _call(arguments: list[str]) -> tuple[int, str, str]:
    with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        try:
            code = cli.main(arguments)
        except SystemExit as error:
            code = int(str(error.code))
    return code, out.getvalue(), err.getvalue()


def _defaults_and_provenance() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-default-style-") as directory:
        source = Path(directory) / "source.hf"
        source.write_bytes(_COMPACT)
        destination = Path(directory) / "output.v"
        before = source.stat()
        for _ in range(2):
            for arguments in (["check", str(source)], ["emit", str(source)],
                              ["emit", str(source), "--output", str(destination)]):
                with (patch.object(cli, "format_checked", side_effect=AssertionError("unexpected formatter")),
                      patch.object(holdfast, "parse_module", wraps=holdfast.parse_module) as parse):
                    code, output, errors = _call(arguments)
                ensure(parse.call_count == 1, "source-preserving compilation repeated the checked parse")
                ensure(code == 0 and not errors, f"default authoring command failed: {errors}")
                after = source.stat()
                ensure(source.read_bytes() == _COMPACT and after.st_ino == before.st_ino
                       and after.st_mtime_ns == before.st_mtime_ns,
                       "default compilation changed noncanonical source")
                if arguments[0] == "check":
                    ensure("unqualified" in output, "check lost prototype status")
                else:
                    emitted = destination.read_text(encoding="utf-8") if "--output" in arguments else output
                    ensure(emitted == translate(_COMPACT).gallina,
                           "default emission did not preserve exact source provenance")
                    ensure(hashlib.sha256(_COMPACT).hexdigest() in emitted
                           and hashlib.sha256(_FORMATTED).hexdigest() not in emitted,
                           "default emitted provenance described formatted source")


def _readonly_source() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-readonly-style-") as directory:
        source, destination = Path(directory) / "source.hf", Path(directory) / "output.v"
        source.write_bytes(_COMPACT)
        mode = source.stat().st_mode
        source.chmod(stat.S_IREAD)
        try:
            for arguments in (["check", str(source)],
                              ["emit", str(source), "--output", str(destination)]):
                code, _, errors = _call(arguments)
                ensure(code == 0 and not errors and source.read_bytes() == _COMPACT,
                       "source-preserving compilation failed on read-only source")
            ensure(destination.read_text(encoding="utf-8") == translate(_COMPACT).gallina,
                   "read-only source did not produce exact-snapshot output")
        finally:
            source.chmod(mode)


def _explicit_modes() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-style-modes-") as directory:
        source = Path(directory) / "source.hf"
        source.write_bytes(_COMPACT)
        for command in (["fmt", str(source), "--check"],
                        ["check", str(source), "--format", "check"],
                        ["emit", str(source), "--format", "check"]):
            code, _, errors = _call(command)
            ensure(code == 1 and "format:" in errors and source.read_bytes() == _COMPACT,
                   "check-only formatting did not refuse without writes")
        code, output, errors = _call(["emit", str(source), "--format", "off"])
        ensure(code == 0 and not errors and source.read_bytes() == _COMPACT,
               "format off changed source")
        ensure(output == translate(_COMPACT).gallina, "format off changed exact source provenance")
        for command in ("check", "emit"):
            source.write_bytes(_COMPACT)
            code, output, errors = _call([command, str(source), "--format", "write"])
            ensure(code == 0 and not errors and source.read_bytes() == _FORMATTED,
                   "explicit write mode did not format source")
            if command == "emit":
                ensure(output == translate(_FORMATTED).gallina,
                       "explicit write emission did not bind post-format source")
            before = source.stat().st_mtime_ns
            code, _, errors = _call([command, str(source), "--format", "write"])
            ensure(code == 0 and not errors and source.stat().st_mtime_ns == before,
                   "explicit write rewrote already canonical source")
        source.write_bytes(_COMPACT)
        code, _, errors = _call(["fmt", str(source)])
        ensure(code == 0 and not errors and source.read_bytes() == _FORMATTED,
               "explicit formatter did not write canonical source")
        code, _, errors = _call(["fmt", str(source), "--check"])
        ensure(code == 0 and not errors, "canonical source failed format checking")


def _lint_policy() -> None:
    raw = b"module Example;public bool bad(bool Flag)=>Flag==true;"
    with tempfile.TemporaryDirectory(prefix="holdfast-lint-policy-") as directory:
        source = Path(directory) / "source.hf"
        source.write_bytes(raw)
        code, output, errors = _call(["lint", str(source)])
        ensure(code == 0 and not output and source.read_bytes() == raw,
               "advisory linting failed or rewrote source")
        for identifier in ("HOLDFAST100", "HOLDFAST101", "HOLDFAST102", "HOLDFAST103"):
            ensure(f"warning {identifier}:" in errors, f"default lint {identifier} was not reported")
        code, output, errors = _call(["emit", str(source), "--deny", "HOLDFAST100"])
        ensure(code == 1 and not output and source.read_bytes() == raw,
               "a denied lint rewrote source or emitted output")
        ensure(f":1:{raw.index(b'bad') + 1}: error HOLDFAST100:" in errors,
               "denied-lint location describes uncommitted formatted source")
        allowed = [part for identifier in ("HOLDFAST100", "HOLDFAST101", "HOLDFAST102", "HOLDFAST103")
                   for part in ("--allow", identifier)]
        code, _, errors = _call(["check", str(source), *allowed])
        ensure(code == 0 and not errors, "explicit lint suppression was not honored")
        source.write_bytes(raw)
        code, output, errors = _call(["emit", str(source), "--format", "off", "--no-lint"])
        ensure(code == 0 and not errors and output == translate(raw).gallina,
               "lint opt-out disabled language checking or changed output")
        for arguments in (["--allow", "HOLDFAST999"],
                          ["--deny", "HOLDFAST100", "--allow", "HOLDFAST100"],
                          ["--no-lint", "--deny", "HOLDFAST100"]):
            code, output, _ = _call(["check", str(source), *arguments])
            ensure(code == 2 and not output and source.read_bytes() == raw,
                   "invalid lint policy was silently accepted or wrote source")


def _refusals_preserve_files() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-style-refusal-") as directory:
        root = Path(directory)
        source, output = root / "source.hf", root / "output.v"
        previous_output = b"previous generated artifact"
        output.write_bytes(previous_output)
        for raw in (b"module M;public Nat Broken()=>true;",
                    b"module M; public Nat Broken()=>1__000;",
                    b"module M; public Nat Broken(ref Nat value)=>value;",
                    b"\xff", b" " * (MAX_SOURCE_BYTES + 1)):
            source.write_bytes(raw)
            for options in ([], ["--format", "write"]):
                code, stdout, _ = _call(["emit", str(source), "--output", str(output), *options])
                ensure(code == 1 and not stdout and source.read_bytes() == raw,
                       "invalid source was formatted or emitted")
                ensure(output.read_bytes() == previous_output, "invalid source replaced generated output")
        source.write_bytes(_COMPACT)
        for destination in (source, root / "absent" / "output.v", root):
            for options in ([], ["--format", "write"]):
                code, stdout, errors = _call(["emit", str(source), "--output", str(destination), *options])
                ensure(code == 1 and not stdout and ": io:" in errors,
                       "invalid output destination was not diagnosed")
                ensure(source.read_bytes() == _COMPACT, "invalid output destination still reformatted source")
        alias = root / "hardlink.v"
        alias.hardlink_to(source)
        code, _, errors = _call(["emit", str(source), "--output", str(alias)])
        ensure(code == 1 and "aliases" in errors and source.read_bytes() == _COMPACT,
               "hardlink output alias escaped pre-format refusal")
        with patch.object(Path, "replace", side_effect=OSError("injected replacement failure")):
            code, _, errors = _call(["emit", str(source), "--output", str(output)])
        ensure(code == 1 and "injected replacement failure" in errors,
               "output publication failure was not diagnosed")
        ensure(source.read_bytes() == _COMPACT and output.read_bytes() == previous_output,
               "failed output publication changed input or output")
        ensure(not list(root.glob(".*.tmp")), "failed publication leaked temporary files")


def _concurrent_edit_and_special_files() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-style-snapshot-") as directory:
        root = Path(directory)
        source, output = root / "source.hf", root / "output.v"
        output.write_bytes(b"previous")
        changed = b"module Example;public Nat Other()=>7;"

        def edit_during_check(data: bytes, *, lint: bool = False) -> holdfast.CheckedSource:
            result = holdfast.check_source(data, lint=lint)
            source.write_bytes(changed)
            return result

        for options in ([], ["--format", "write"]):
            source.write_bytes(_COMPACT)
            with patch.object(cli, "check_source", side_effect=edit_during_check):
                code, stdout, errors = _call(["emit", str(source), "--output", str(output), *options])
            ensure(code == 1 and not stdout and "source changed" in errors,
                   "concurrent edit was not refused")
            ensure(source.read_bytes() == changed and output.read_bytes() == b"previous",
                   "concurrent editor or previous output was overwritten")
        code, _, errors = _call(["check", str(root)])
        ensure(code == 1 and "regular file" in errors, "directory input was not refused")
        alias = root / "source-link.hf"
        try:
            alias.symlink_to(source)
        except OSError:
            ensure(os.name == "nt", "unexpected inability to create symlink")
        else:
            code, _, errors = _call(["check", str(alias)])
            ensure(code == 1 and "symbolic link" in errors and source.read_bytes() == changed,
                   "default compilation followed a source symlink")


def _explicit_write_publication_failures() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-explicit-publication-") as directory:
        root = Path(directory)
        source, output = root / "source.hf", root / "output.v"
        previous_output = b"previous generated artifact"
        denied = b"module M;public Nat bad()=>1_000;"
        source.write_bytes(denied)
        output.write_bytes(previous_output)
        code, stdout, errors = _call(["emit", str(source), "--format", "write",
                                     "--deny", "HOLDFAST100", "--output", str(output)])
        ensure(code == 1 and not stdout and "error HOLDFAST100:" in errors,
               "denied explicit-format emission did not report the original finding")
        ensure(source.read_bytes() == denied and output.read_bytes() == previous_output,
               "denied explicit-format emission published source or output")

        source.write_bytes(_COMPACT)
        replace = Path.replace

        def refuse_output(pending: Path, target: Path) -> Path:
            if target == output:
                raise OSError("injected output publication failure after source formatting")
            return replace(pending, target)

        with patch.object(Path, "replace", refuse_output):
            code, stdout, errors = _call(["emit", str(source), "--format", "write",
                                         "--output", str(output)])
        ensure(code == 1 and not stdout and "after source formatting" in errors,
               "post-format output publication failure was reported as success")
        ensure(source.read_bytes() == _FORMATTED and output.read_bytes() == previous_output,
               "post-format failure lost the published source or predecessor output")
        ensure(not list(root.glob(".*.tmp")), "post-format failure leaked pending files")
        code, stdout, errors = _call(["emit", str(source), "--output", str(output)])
        ensure(code == 0 and not stdout and not errors,
               "emission did not recover after explicit-format publication failure")
        ensure(output.read_text(encoding="utf-8") == translate(_FORMATTED).gallina,
               "recovered emission did not bind the formatted snapshot")


def _unavailable_lints() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-lint-unavailable-") as directory:
        source = Path(directory) / "source.hf"
        source.write_bytes(_COMPACT)
        unavailable = HoldFastError("inspection-limit", 1, 1, "compiler inspection budget exhausted")
        with patch.object(cli, "lint_source", side_effect=unavailable):
            code, output, errors = _call(["check", str(source)])
            ensure(code == 0 and "unqualified" in output and "warning lint-unavailable:" in errors,
                   "optional lint unavailability changed compiler acceptance or claimed clean findings")
            ensure(source.read_bytes() == _COMPACT, "advisory lint limits changed source")
            source.write_bytes(_COMPACT)
            for arguments in (["lint", str(source)],
                              ["emit", str(source), "--deny", "HOLDFAST100"]):
                code, output, errors = _call(arguments)
                ensure(code == 1 and not output and "error lint-unavailable:" in errors,
                       "required lint completeness was not enforced")
                ensure(source.read_bytes() == _COMPACT, "incomplete required lints rewrote source")


def _retired_binding_preview_flags_and_codes() -> None:
    raw = b"module M;\n/// Returns a count.\npublic Nat Count(){let Nat count=1;return count;}"
    with tempfile.TemporaryDirectory(prefix="holdfast-binding-retired-") as directory:
        source = Path(directory) / "source.hf"
        source.write_bytes(raw)
        before = source.stat()
        for arguments in (
            ["lint", "--preview-bindings", str(source)],
            ["lint", str(source), "--allow", "HOLDFAST104"],
            ["lint", str(source), "--deny", "HOLDFAST104"],
        ):
            code, output, _ = _call(arguments)
            after = source.stat()
            ensure(
                code == 2 and not output and source.read_bytes() == raw
                and before.st_ino == after.st_ino and before.st_mtime_ns == after.st_mtime_ns,
                f"retired HOLDFAST104 / --preview-bindings flag was not rejected by CLI: {arguments}",
            )


def cases() -> list[Case]:
    return [Case("holdfast-authoring-cli:defaults-and-provenance", _defaults_and_provenance),
            Case("holdfast-authoring-cli:readonly-source", _readonly_source),
            Case("holdfast-authoring-cli:explicit-modes", _explicit_modes),
            Case("holdfast-authoring-cli:lint-policy", _lint_policy),
            Case("holdfast-authoring-cli:refusal-publication", _refusals_preserve_files),
            Case("holdfast-authoring-cli:source-snapshot", _concurrent_edit_and_special_files),
            Case("holdfast-authoring-cli:explicit-write-publication-failures", _explicit_write_publication_failures),
            Case("holdfast-authoring-cli:lint-unavailable", _unavailable_lints),
            Case("holdfast-authoring-cli:retired-binding-preview-flags-and-codes",
                 _retired_binding_preview_flags_and_codes)]
