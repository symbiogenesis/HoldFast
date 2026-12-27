# SPDX-License-Identifier: Apache-2.0
"""Support-source authentication, bounded compatibility and qualification refusals."""

import hashlib
import io
import json
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from unittest.mock import patch

import toolchain as holdfast
from tests.harness import Case, ensure, raises
from toolchain import menhir_fork
from toolchain import parser as holdfast_parser
from toolchain import parser_checked as checked


def _tar(files: dict[str, bytes]) -> bytes:
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w:") as bundle:
        root = tarfile.TarInfo(menhir_fork.SOURCE_DIRECTORY)
        root.type = tarfile.DIRTYPE
        bundle.addfile(root)
        for name, contents in files.items():
            member = tarfile.TarInfo(f"{menhir_fork.SOURCE_DIRECTORY}/{name}")
            member.size = len(contents)
            bundle.addfile(member, io.BytesIO(contents))
    return stream.getvalue()


def _files() -> dict[str, bytes]:
    files = {f"coq-menhirlib/src/{name}.v": b"fixture source\n" for name in checked.MODULES}
    files.update({"coq-menhirlib/src/_CoqProject": b"fixture project\n",
                  "LICENSE": b"generator terms\n", "coq-menhirlib/LICENSE": b"support terms\n"})
    return files


def _archive_controls() -> None:
    files = _files()
    licenses = {name: checked._sha256(files[name]) for name in checked.LICENSES}
    version = checked._sha256(files["coq-menhirlib/src/Version.v"])
    validator = checked._sha256(files["coq-menhirlib/src/Validator_complete.v"])
    original = _tar(files)
    with (
        patch.object(checked, "LICENSES", licenses),
        patch.object(checked, "VERSION_SHA256", version),
        patch.object(checked, "VALIDATOR_COMPLETE_SHA256", validator),
    ):
        with patch.object(menhir_fork, "ARCHIVE_SHA512", hashlib.sha512(original).hexdigest()):
            ensure(checked._support_sources(original) == files, "authenticated selected sources changed")
            with raises(ValueError, msg="corrupt archive consumed") as raised:
                checked._support_sources(original + b"corruption")
            ensure("digest" in str(raised.exception), "archive corruption lost its cause")
        for change in ("missing", "license", "version", "validator", "escape"):
            changed = dict(files)
            if change == "missing":
                changed.pop("coq-menhirlib/src/Main.v")
            elif change == "license":
                changed["coq-menhirlib/LICENSE"] += b"changed"
            elif change == "version":
                changed["coq-menhirlib/src/Version.v"] = b"Definition require_unreleased := tt.\n"
            elif change == "validator":
                changed["coq-menhirlib/src/Validator_complete.v"] += b"changed"
            else:
                changed["../escape"] = b"unsafe"
            archive = _tar(changed)
            with (
                patch.object(menhir_fork, "ARCHIVE_SHA512", hashlib.sha512(archive).hexdigest()),
                raises(ValueError, msg=f"unsupported {change} archive accepted"),
            ):
                checked._support_sources(archive)


def _support_stage() -> None:
    files = _files()
    expected = {path.removeprefix("coq-menhirlib/src/"): content for path, content in files.items()
                if path.startswith("coq-menhirlib/src/")}
    expected["LICENSE.generator"] = files["LICENSE"]
    expected["LICENSE.support"] = files["coq-menhirlib/LICENSE"]
    with tempfile.TemporaryDirectory(prefix="holdfast-support-stage-") as temporary:
        stage = Path(temporary) / "stage"
        checked._stage(files, stage)
        ensure({path.name: path.read_bytes() for path in stage.iterdir()} == expected,
               "support staging changed authenticated source or omitted license notices")


def _checked_grammar_sources_and_assumptions() -> None:
    root = Path(__file__).resolve().parents[2]
    mly_text = (root / "tools/toolchain/parser/parser.mly").read_text(encoding="utf-8")
    template = checked.CHECKED_GRAMMAR_TEMPLATE
    pure_mly, token_stub = checked._emit_checked_grammar_sources(mly_text, template)
    grammar_digest = "fc963be708d3e3fc27f5bda64b9c20d8a10317bc2d6fb60c62ba6c378244c651"
    stub_digest = "5e1fe93bdad496176a5cc17c45b9b51fdcf597be676465beffb3ace060d35a83"
    ensure(checked._sha256(pure_mly.encode()) == grammar_digest, "emitted checked grammar changed")
    ensure(checked._sha256(token_stub.encode()) == stub_digest, "emitted OCaml lexer token stub changed")
    for mutated in (
        mly_text.replace("MODULE module_name=name SEMICOLON", "MODULE module_name=name"),
        mly_text.replace("MODULE module_name=name SEMICOLON", "MODULE module_name=name DOT"),
        mly_text.replace("%token MODULE ", "%token "),
    ):
        with raises(ValueError, msg="drifted parser.mly pure grammar skeleton accepted"):
            checked._emit_checked_grammar_sources(mutated, template)
    with raises(ValueError, msg="checked action lacking a production binding accepted"):
        checked._emit_checked_grammar_sources(mly_text, template.replace("file:\n  m=@", "file:\n  m=", 1))
    wanted = checked._runtime_inputs(root)
    ensure(wanted["holdfast_pure_grammar_mly_sha256"] == grammar_digest
           and wanted["checked_token_stub_ml_sha256"] == stub_digest, "runtime key omitted generated grammar inputs")
    with patch.object(checked, "CHECKED_GRAMMAR_TEMPLATE", template.replace('loc_text sp "!"', 'loc_text sp "~"', 1)):
        changed = checked._runtime_inputs(root)
    ensure(changed["holdfast_pure_grammar_mly_sha256"] != grammar_digest
           and changed["checked_token_stub_ml_sha256"] == stub_digest, "checked action change could reuse stale runtime")
    closed = "Closed under the global context\n" * len(checked.THEOREMS)
    checked._check_closed_assumptions(closed, len(checked.THEOREMS))
    for unclosed in ("Axioms:\nAut.Gram.token : Type\n", "Closed under the global context\n"):
        with raises(ValueError, msg="unclosed concrete theorem assumptions accepted") as raised:
            checked._check_closed_assumptions(unclosed, len(checked.THEOREMS))
        ensure("unclosed assumptions" in str(raised.exception), "unclosed assumption refusal lost its cause")


def _process_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-support-") as temporary:
        directory = Path(temporary)
        for code, output, expected in ((1, b"require_unreleased was not found", True),
                                       (0, b"require_unreleased", False),
                                       (1, b"unrelated error", False),
                                       (127, b"require_unreleased", False)):
            process = subprocess.CompletedProcess(["rocq"], code, b"", output)
            steps: list[dict[str, object]] = []
            with patch.object(checked.subprocess, "run", return_value=process) as run:
                try:
                    checked._run(["rocq"], directory, directory / "control.stdout", steps,
                                 refusal="require_unreleased")
                except RuntimeError:
                    ensure(not expected, "genuine mismatched-version refusal failed")
                else:
                    ensure(expected, "successful or unrelated failure counted as negative control")
            ensure(run.call_args.kwargs["timeout"] == checked.TIMEOUT, "command lost its duration bound")
            ensure(steps[0]["exit"] == code, "command verdict not journalled")
        with patch.object(checked.subprocess, "run", side_effect=subprocess.TimeoutExpired(
                "rocq", checked.TIMEOUT, output=b"partial", stderr=b"diagnostic")):
            steps = []
            with raises(RuntimeError, msg="timed-out support command passed") as raised:
                checked._run(["rocq"], directory, directory / "timeout.stdout", steps)
            ensure("exceeded" in str(raised.exception), "timeout lacks a diagnostic")
            ensure(steps[0]["status"] == "timeout", "timed-out attempt lost its verdict")
            ensure((directory / "timeout.stdout").read_bytes() == b"partialdiagnostic", "partial failure log lost")


def _refused_qualification() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-support-") as temporary:
        directory = Path(temporary)
        latest = directory / "qualification.json"
        latest.write_text('{"status":"passed","old":true}', encoding="utf-8")
        with patch.object(checked, "_work_root", return_value=directory), \
                patch.object(checked, "_inputs", return_value={}), \
                patch.object(checked, "_toolchain", side_effect=ValueError("different locked prover")):
            with raises(ValueError, msg="unsupported toolchain acquired a passing receipt") as raised:
                checked.qualify(directory)
            ensure("different locked prover" in str(raised.exception), "qualification failure swallowed")
        ensure(not latest.exists(), "failed qualification preserved old success")
        attempts = list(directory.glob("support-*/attempt.json"))
        ensure(len(attempts) == 1 and '"status": "failed"' in attempts[0].read_text(encoding="utf-8"),
               "failed qualification lost its retained attempt")


def _toolchain_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-support-") as temporary:
        directory = Path(temporary)
        locks = directory / "tools/opam"
        locks.mkdir(parents=True)
        menhir_lock = locks / "menhir.lock"
        dune_version = "3.24.2"
        generator_packages = f'"dune.{dune_version}" "ocaml-base-compiler.{checked.proofenv.MENHIR_OCAML_VERSION}"'
        menhir_lock.write_text(
            f"roots: [{generator_packages}]\ninstalled: [{generator_packages}]\n", encoding="utf-8",
        )
        (locks / "rocq.lock").write_text(
            f'"rocq-core.{checked.proofenv.ROCQ_VERSION}"\n'
            f'"rocq-runtime.{checked.proofenv.ROCQ_VERSION}"\n'
            f'"ocaml-base-compiler.{checked.proofenv.ROCQ_OCAML_VERSION}"\n'
            '"zarith.1.14"\n'
            '"conf-gmp.5"\n',
            encoding="utf-8",
        )
        for name in ("rocq", "rocqchk", "ocamlc", "ocamlopt", "ocamllex", "dune"):
            (directory / name).write_bytes(b"tool identity")
        expected = [
            f"The Rocq Prover, version {checked.proofenv.ROCQ_VERSION}",
            checked.proofenv.ROCQ_OCAML_VERSION,
            str(directory),
            dune_version,
            checked.proofenv.MENHIR_OCAML_VERSION,
            str(directory),
        ]
        with patch.object(checked, "_run", side_effect=expected):
            identity = checked._toolchain(directory, directory, [])
        digests = identity["binary_sha256"]
        expected_names = {"rocq", "rocqchk", "ocamlc", "ocamlopt", "ocamllex",
                          "menhir_switch_dune", "menhir_switch_ocamlc", "menhir_switch_ocamlopt"}
        ensure(isinstance(digests, dict) and digests.keys() == expected_names, "support tools lost executable identities")
        runtime_tcb = identity.get("runtime_tcb")
        ensure(isinstance(runtime_tcb, dict) and "zarith" in runtime_tcb,
               "support tools omitted locked runtime TCB metadata")
        with (
            patch.object(checked, "_run", return_value="The Rocq Prover, version 99.0.0") as probe,
            raises(ValueError, msg="newer unlocked Rocq accepted for parser support"),
        ):
            checked._toolchain(directory, directory, [])
        probe.assert_called_once()
        for index in range(len(expected)):
            changed = [*expected]
            changed[index] = "different identity"
            with (
                patch.object(checked, "_run", side_effect=changed),
                raises(ValueError, msg="unsupported tool identity accepted"),
            ):
                checked._toolchain(directory, directory, [])
        menhir_lock.write_text('roots: ["dune.different"]\n', encoding="utf-8")
        with patch.object(checked, "_run") as run:
            with raises(ValueError, msg="support source disagreed with locked generator") as raised:
                checked._toolchain(directory, directory, [])
            ensure("Menhir lock" in str(raised.exception), "different generator source lost its cause")
            run.assert_not_called()


def _changed_observations() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-support-observations-") as temporary:
        root = Path(temporary)
        candidate, repeat = root / "candidate", root / "repeat"
        candidate.mkdir()
        repeat.mkdir()
        guard = f"Definition guard := Version.{checked.VERSION_GUARD}.\n"
        files = {candidate / "Frozen.v": checked.FROZEN_QUERY, repeat / "Frozen.v": checked.FROZEN_QUERY,
                 candidate / "Assumptions.v": checked.ASSUMPTIONS_QUERY,
                 candidate / "VersionAccepted.v": guard,
                 candidate / "VersionRefused.v": guard.replace(checked.VERSION_GUARD, checked.RELEASE_GUARD),
                 root / "run.stdout": "Closed under the global context\n", root / "run.stderr": ""}
        steps: list[dict[str, object]] = [{"stdout": str(root / "run.stdout"), "stderr": str(root / "run.stderr"),
                                         "stdout_sha256": checked._sha256(files[root / "run.stdout"].encode()),
                                         "stderr_sha256": checked._sha256(b"")}]
        for changed in (None, *files):
            for path, text in files.items():
                path.write_text(text, encoding="utf-8", newline="")
            if changed is not None:
                changed.write_bytes(b"substituted observation")
            try:
                checked._observations(candidate, repeat, guard, steps)
            except ValueError as error:
                ensure(changed is not None and "changed" in str(error), "unexpected observation refusal")
            else:
                ensure(changed is None, "changed proof probe or transcript acquired qualification")


def _binary_source_offset_boundary() -> None:
    def pad_to_limit(body: bytes) -> bytes:
        comment = b"// caf\xc3\xa9"
        padding = holdfast.MAX_SOURCE_BYTES - len(comment) - 2 - len(body)
        return comment + b" " * padding + b"\r\n" + body

    body = b"module M; public Nat F() => 1;"
    source = pad_to_limit(body)
    envelope = checked.parse_checked(source)
    ast = envelope["ast"]
    ensure(isinstance(ast, dict) and ast["span"] == [len(source) - len(body), len(source)],
           "checked parser changed byte coordinates at the 64 KiB source boundary")
    ensure(holdfast.translate_ast(source, envelope).module == "M",
           "checked parser changed a child span at the source boundary")

    invalid = b"module M; public Nat F() { Nat value = 1; return value; }"
    with raises(holdfast.HoldFastError, msg="high-offset bare local was accepted") as raised:
        checked.parse_checked(pad_to_limit(invalid))
    error = raised.exception
    ensure((error.kind, error.line, error.column) == ("syntax", 2, invalid.index(b"Nat value") + 1)
           and "Write 'let T x = e;' for an immutable local" in error.message,
           "checked parser changed the located grammar refusal near the source boundary")


def _host_replacement_and_retirement() -> None:
    ensure(not hasattr(holdfast, "_Parser"), "legacy Python recursive-descent parser is still present")
    source = b"module M; public const Nat Base = 4; public Nat F(Nat x) => x + Base;"
    envelope = checked.parse_checked(source)
    ensure(envelope.get("schema") == 1 and envelope.get("source_sha256") == checked._sha256(source),
           "checked host parser returned an invalid envelope")
    if sys.platform == "linux":
        ensure(checked.parse_checked(source, compiled=checked.ensure_checked_build()) == envelope,
               "explicit checked build and batch parser disagreed")
    module = holdfast.parse_module(source)
    ensure(module.name.text == "M" and len(module.declarations) == 2,
           "checked host parser decoded unexpected declarations")
    ensure(holdfast.translate_ast(source, envelope) == holdfast.translate(source),
           "translate and translate_ast diverged under the checked parser")
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="holdfast-checked-runtime-") as temporary:
        runtime_dir = Path(temporary)
        wanted = checked._runtime_inputs(root)
        entry_dir = checked._runtime_entry(runtime_dir, wanted)
        exe = entry_dir / "holdfast-checked-parser"
        exe.write_bytes(b"original binary")
        receipt: dict[str, object] = {
            "schema": 1,
            "inputs": wanted,
            "generated_sha256": {"holdfast-parser": checked._sha256(b"different binary")},
        }
        (entry_dir / "receipt.json").write_text(json.dumps(receipt), encoding="utf-8")
        with patch.object(checked, "_runtime_root", return_value=runtime_dir):
            with raises(ValueError, msg="tampered runtime binary was accepted") as raised:
                checked.ensure_checked_build(root)
            ensure("changed after its build" in str(raised.exception), "tampered runtime binary lost its cause")
        tampered = holdfast_parser.Build(entry_dir, exe, receipt)
        with raises(ValueError, msg="tampered explicit build was accepted") as raised:
            checked.parse_checked(source, compiled=tampered)
        ensure("changed after its build" in str(raised.exception), "tampered explicit build lost its cause")


def _runtime_variants() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-runtime-variants-") as temporary:
        base = Path(temporary)
        cache = base / "runtime"
        cache.mkdir()
        grammar_a, grammar_b = base / "a", base / "b"
        for grammar in (grammar_a, grammar_b):
            grammar.mkdir()
            for name in ("holdfast-checked-parser", "holdfast_checked_parser.ml", "holdfast_checked_parser.mli", "HoldFastPureGrammar.v"):
                (grammar / name).write_bytes(f"{grammar.name}:{name}".encode())
        with (patch.object(checked, "_runtime_root", return_value=cache),
              patch.object(checked, "_runtime_inputs", side_effect=lambda path: {"grammar": path.name})):
            a = checked._install_runtime_build(grammar_a, grammar_a)
            b = checked._install_runtime_build(grammar_b, grammar_b)
            ensure(a.executable != b.executable and a.executable.read_bytes() != b.executable.read_bytes(),
                   "different grammars shared a mutable runtime executable")
            # An existing grammar may be used while another process owns the staging lock.
            with holdfast_parser._file_lock(cache / "runtime.lock", timeout=1):
                for grammar, origin in ((grammar_a, a), (grammar_b, b), (grammar_a, a)):
                    current = checked.ensure_checked_build(grammar)
                    ensure(current.executable == origin.executable and current.receipt == origin.receipt,
                           "alternating checkouts replaced or rebuilt a verified runtime")
            (b.directory / "receipt.json").write_text(json.dumps(a.receipt), encoding="utf-8")
            with raises(ValueError, msg="one grammar accepted another grammar's runtime receipt") as raised:
                checked.ensure_checked_build(grammar_b)
            ensure("different inputs" in str(raised.exception), "receipt substitution lost its source identity diagnostic")
            a.executable.write_bytes(b"changed")
            with raises(ValueError, msg="changed executable passed receipt verification") as raised:
                checked.ensure_checked_build(grammar_a)
            ensure("changed after its build" in str(raised.exception), "damaged cache entry lost its integrity diagnostic")


def _checked_worker_restart() -> None:
    source = b"module M; public Nat F() => 1;"
    with tempfile.TemporaryDirectory(prefix="holdfast-checked-restart-") as temporary:
        cache = Path(temporary)
        wanted = {"grammar": "test"}
        directory = checked._runtime_entry(cache, wanted)
        exe = directory / "holdfast-checked-parser"
        exe.write_bytes(b"original")
        receipt = {"inputs": wanted, "generated_sha256": {"holdfast-parser": checked._sha256(b"original")}}
        (directory / "receipt.json").write_text(json.dumps(receipt), encoding="utf-8")
        with (patch.dict(checked._WORKER_STATE, clear=True),
              patch.object(checked.sys, "platform", "linux"),
              patch.object(checked, "_runtime_root", return_value=cache),
              patch.object(checked, "_runtime_inputs", return_value=wanted),
              patch.object(checked, "ensure_checked_build", wraps=checked.ensure_checked_build) as verify,
              patch.object(checked, "_POPEN") as launch,
              patch.object(holdfast_parser, "decode_response", return_value={})):
            proc = launch.return_value
            proc.stdout.readline.return_value = b"0 {}\n"
            proc.poll.return_value = None
            checked.parse_checked(source)
            checked.parse_checked(source)
            ensure(launch.call_count == verify.call_count == 1, "warm worker repeated setup")
            proc.poll.return_value = 0
            exe.write_bytes(b"replaced")
            with raises(ValueError, msg="replaced worker started after exit") as raised:
                checked.parse_checked(source)
            ensure("changed after its build" in str(raised.exception) and launch.call_count == 1,
                   "restart launched a changed executable")


def _win32_checked_worker_retry() -> None:
    probes = [(0, f"/root/holdfast-checked-parser {'a' * 64}\n".encode(), b""),
              (2, b"", b"checked parser executable changed after its build\n")]
    with (patch.dict(checked._WORKER_STATE, clear=True),
          patch.object(checked.sys, "platform", "win32"),
          patch.object(checked, "_probe_wsl_checked_cache", side_effect=probes),
          patch.object(checked, "_POPEN") as launch):
        launch.return_value.stdin.write.side_effect = BrokenPipeError
        with raises(ValueError, msg="failed write retried an unverified worker") as raised:
            checked.parse_checked(b"module M; public Nat F() => 1;")
        ensure("changed after its build" in str(raised.exception) and launch.call_count == 1,
               "broken pipe retry launched a changed guest executable")


def _win32_fast_probe_and_fallback() -> None:
    root = Path(__file__).resolve().parents[2]
    exe = "/root/build/holdfast-parser-checked-runtime/builds/abc/holdfast-checked-parser"
    digest = "a" * 64

    class _FakeProbe:
        def __init__(self, returncode: int, stdout: bytes, stderr: bytes) -> None:
            self.returncode = returncode
            self._stdout = stdout
            self._stderr = stderr

        def communicate(self, timeout: int = 0) -> tuple[bytes, bytes]:
            _ = timeout
            return self._stdout, self._stderr

    def _run_case(responses: list[_FakeProbe]) -> tuple[list[list[str]], list[str]]:
        calls: list[list[str]] = []

        def fake_popen(cmd: list[str], **_kwargs: object) -> _FakeProbe:
            calls.append(cmd)
            return responses.pop(0)

        with (patch.object(checked.sys, "platform", "win32"),
              patch.object(checked, "_POPEN", side_effect=fake_popen)):
            command = checked._ensure_worker_command(root, {"grammar": "test"}, digest)
        return calls, command

    calls_hit, cmd_hit = _run_case([_FakeProbe(0, f"{exe} {digest}\n".encode(), b"")])
    ensure(len(calls_hit) == 1 and "--cd" in calls_hit[0] and "/root" in calls_hit[0],
           "win32 cache hit did not use single --cd /root probe")
    ensure(calls_hit[0][6:8] == ["python3", "-c"],
           "win32 cache probe bypassed the configured WSL Python")
    ensure(cmd_hit == ["wsl", "-u", "root", "--cd", "/root", "-e", exe, "--batch"],
           f"win32 batch command did not isolate guest cwd: {cmd_hit!r}")

    calls_miss, cmd_miss = _run_case([
        _FakeProbe(3, b"", b""),
        _FakeProbe(0, f"{exe} {digest}\n".encode(), b""),
    ])
    ensure(len(calls_miss) == 2 and "OPAMROOT=/root/.opam" in calls_miss[1],
           "win32 cache miss did not fall back to full guest build probe")
    ensure(calls_miss[1][6:9] == ["python3", "-B", "-c"] and "toolenv.bootstrap" in calls_miss[1][9],
           "win32 build probe bypassed the checkout's locked WSL environment")
    ensure(cmd_miss == cmd_hit, "win32 fallback produced a different batch command")

    with raises(ValueError, msg="tampered cache executable was accepted on fast probe") as raised:
        _run_case([_FakeProbe(2, b"", b"checked parser executable changed after its build\n")])
    ensure("changed after its build" in str(raised.exception), "fast probe tampering error lost its cause")


def cases() -> list[Case]:
    return [Case("independent-checked-runtime-variants", _runtime_variants),
            Case("checked-worker-restart", _checked_worker_restart),
            Case("win32-checked-worker-retry", _win32_checked_worker_retry),
            Case("win32-fast-native-probe-and-fallback", _win32_fast_probe_and_fallback),
            Case("immutable-source-and-version-controls", _archive_controls),
            Case("immutable-support-stage-and-license-notices", _support_stage),
            Case("pure-grammar-view-and-closed-assumptions", _checked_grammar_sources_and_assumptions),
            Case("bounded-command-and-negative-verdict-controls", _process_controls),
            Case("locked-generator-and-prover-controls", _toolchain_controls),
            Case("changed-probes-and-transcripts-refuse", _changed_observations),
            Case("failed-qualification-discards-stale-success", _refused_qualification),
            Case("binary-source-offset-boundary", _binary_source_offset_boundary),
            Case("host-replacement-and-python-retirement", _host_replacement_and_retirement)]
