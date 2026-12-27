# SPDX-License-Identifier: Apache-2.0
"""Check the native audit's exact release and lock selections without network access."""

import subprocess
import tarfile
import tempfile
from io import BytesIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import dependency_native as native


def _stable_opam_version() -> None:
    page = ('<h2>example version <span class="package-version">3.0~preview</span>'
            '<span class="package-version">2.4</span><span class="package-version">2.11</span></h2>'
            '<h2>Required by <span class="package-version">9.10</span></h2>')
    with patch.object(native, "_text", return_value=page):
        ensure(native._latest_opam("https://opam.ocaml.org/packages/example/") == "2.11",
               "the package preview or a reverse dependency overshadowed its newest stable release")


def _virtual_compiler_package_is_reported() -> None:
    source = "https://opam.ocaml.org/packages/compiler-cloning/"
    page = ('<h2>compiler-cloning <span class="package-version">disabled</span>'
            '<span class="package-version">enabled</span></h2>')
    with patch.object(native, "_text", return_value=page):
        ensure(native._latest_opam(source, fixed="enabled") == "enabled",
               "the virtual compiler dependency was treated as an unknown numeric release")
        with raises(ValueError, msg="the audit accepted an unpublished virtual version"):
            native._latest_opam(source, fixed="unknown")


def _perfetto_release_hash() -> None:
    candidate = "v3.1"
    target = "linux-arm64"
    url = native._perfetto_url(candidate, target)
    digest = "a" * 64
    manifest = f"MANIFEST = [{{'arch': '{target}', 'url': '{url}', 'sha256': '{digest}'}}]"
    with (patch.object(native, "_git_revision", return_value="b" * 40),
          patch.object(native, "_text", return_value=manifest)):
        ensure(native._perfetto_hashes(candidate, [target]) == {target: digest}, "the publisher's hash was lost")
        with raises(ValueError, msg="a hash for another release was accepted"):
            native._perfetto_hashes("v3.2", [target])
        with raises(ValueError, msg="the Linux ARM64 hash qualified an x64 archive"):
            native._perfetto_hashes(candidate, ["linux-amd64"])


def _oxlint_observes_stable_standalone_release() -> None:
    root = Path(__file__).resolve().parents[2]
    releases = [
        {"tag_name": "oxfmt_v100.0.0", "draft": False, "prerelease": False},
        {"tag_name": "oxlint_v100.0.0", "draft": False, "prerelease": True},
        {"tag_name": "oxlint_v99.9.0", "draft": True, "prerelease": False},
        {"tag_name": "oxlint_v99.2.0", "draft": False, "prerelease": False},
        {"tag_name": "oxlint_v99.10.0", "draft": False, "prerelease": False},
    ]
    with patch.object(native, "_list_response", return_value=releases):
        finding = native._oxlint_finding(root)
    ensure(finding.current == native._constant(root, native.JAVASCRIPT, "VERSION"),
           "the audit did not observe the gate's exact Oxlint pin")
    ensure(finding.status == "manual" and finding.latest == "99.10.0"
           and finding.source.endswith("/releases/tag/oxlint_v99.10.0"),
           "the audit did not select the newest stable standalone release for manual qualification")


def _ocaml_switch_keeps_exact_proof_roots() -> None:
    source = Path(__file__).resolve().parents[1] / "opam" / "rocq.lock"
    lock = source.read_text(encoding="utf-8")
    installed = native._section(lock, "installed")
    _, version, _, atoms = native._switch_plan("rocq", lock, {"ocaml-base-compiler": "5.5.2"})
    ensure(version == "5.5.2" and "ocaml-base-compiler.5.5.2" in atoms,
           "the compiler candidate was not included in the solver inputs")
    ensure(f"rocq-core.{installed['rocq-core']}" in atoms and f"ocamlfind.{installed['ocamlfind']}" in atoms,
           "compiler planning silently loosened the proof or Findlib pin")


def _ocaml_export_accepts_only_recognized_virtual_metadata() -> None:
    lock = (
        'compiler: ["ocaml.5.4.1" "ocaml-base-compiler.5.4.1"]\n'
        'roots: ["dune.3.24.2" "ocaml-base-compiler.5.4.1"]\n'
        'installed: ["dune.3.24.2" "ocaml.5.4.1" "ocaml-base-compiler.5.4.1"]\n'
    )
    selected = {"ocaml-base-compiler": "5.5.2"}
    switch, _, expected, atoms = native._switch_plan("menhir", lock, selected)
    ensure(switch == "holdfast-menhir-ocaml-5.5.2" and set(atoms) == {"dune.3.24.2", "ocaml-base-compiler.5.5.2"},
           "Menhir toolchain replay lost its compiler or Dune pin")
    upgraded = lock.replace("5.4.1", "5.5.2").replace("installed: [", 'installed: ["compiler-cloning.enabled" ')
    native._check_switch_export("menhir", lock, expected, upgraded)
    for wrong in (
        upgraded.replace("compiler-cloning.enabled", "compiler-cloning.disabled"),
        upgraded.replace("compiler-cloning.enabled", 'compiler-cloning.enabled" "other.1.0'),
        upgraded.replace("dune.3.24.2", "dune.3.25.0"),
    ):
        with raises(ValueError, msg="an unrelated package or changed pin escaped the export closure check"):
            native._check_switch_export("menhir", lock, expected, wrong)

    _, _, _, atoms = native._switch_plan("menhir", upgraded, {"ocaml-base-compiler": "5.5.3"})
    ensure("compiler-cloning.enabled" not in atoms, "the next compiler cannot choose its own build metadata")


def _opam_partial_upgrade_keeps_separate_compilers() -> None:
    root = Path(__file__).resolve().parents[2]
    menhir, rocq = (Path(f"tools/opam/{kind}.lock") for kind in ("menhir", "rocq"))
    locks = {path: (root / path).read_text(encoding="utf-8") for path in (menhir, rocq)}
    compiler = "ocaml-base-compiler"
    candidate = "99.0.0"
    selected = {path: {compiler: candidate, "dune": "99.1.0"} for path in locks}
    combined, menhir_only, rocq_only, dune_only = native._opam_attempts(selected)
    ensure(combined == selected and compiler not in menhir_only[rocq] and compiler not in rocq_only[menhir]
           and all(pins == {"dune": "99.1.0"} for pins in dune_only.values()),
           "compiler fallback changes the wrong switch or loses the Dune candidate")

    changed = native._opam_compiler_changes(root, locks, menhir_only)
    rocq_version = native._constant(root, native.PROOFENV, "ROCQ_OCAML_VERSION")
    ensure(f'MENHIR_OCAML_VERSION = "{candidate}"' in changed[native.PROOFENV]
           and f'ROCQ_OCAML_VERSION = "{rocq_version}"' in changed[native.PROOFENV],
           "Menhir qualification changed the proof compiler selector")
    ensure(f"Menhir OCaml {candidate}" in changed[native.NOTICE]
           and f"Rocq OCaml {rocq_version}" in changed[native.NOTICE],
           "the notice lost the distinct compiler identities")

    menhir_version = native._constant(root, native.PROOFENV, "MENHIR_OCAML_VERSION")
    source = f"{native.OPAM}/packages/{compiler}/"
    versions = sorted({menhir_version, rocq_version})
    rows = [native.Finding("opam", "ocaml", version, candidate, "outdated", source) for version in versions]
    reported = native._applied_opam_findings(locks, rows, menhir_only)
    ensure(len(reported) == (2 if menhir_version == rocq_version else 1)
           and reported[0].status == "applied" and "Upgraded menhir" in reported[0].detail
           and all(row.status == "manual" and "Retained in rocq" in row.detail for row in reported[1:]),
           "the finding did not distinguish the upgraded and retained compiler")


def _ante_audits_locked_registry_versions() -> None:
    root = Path(__file__).resolve().parents[2]
    revision = native._constant(root, native.ANTE_COMPARE, "ANTEREV")
    lock = """
        [[package]]
        name = "ante"
        version = "0.1.0"

        [[package]]
        name = "dep"
        version = "1.0.0"
        source = "registry+https://github.com/rust-lang/crates.io-index"

        [[package]]
        name = "dep"
        version = "2.0.0"
        source = "registry+https://github.com/rust-lang/crates.io-index"
    """
    with (patch.object(native, "_text", return_value=lock) as fetch,
          patch.object(native, "osv", return_value={("dep", "1.0.0"): ("RUSTSEC-TEST",),
                                                     ("dep", "2.0.0"): ()}) as advisory):
        findings = native._ante_cargo_findings(root)
    fetch.assert_called_once_with(f"https://raw.githubusercontent.com/{native.ANTE}/{revision}/Cargo.lock")
    advisory.assert_called_once_with("crates.io", [("dep", "1.0.0"), ("dep", "2.0.0")])
    ensure([(row.name, row.current, row.status) for row in findings] ==
           [("Ante Cargo.lock", revision, "current"), ("Ante crate dep", "1.0.0", "security")],
           "the lock summary or exact affected dependency was lost")

    unrecognized = lock.replace("registry+https://github.com/rust-lang/crates.io-index", "git+https://example.org/dep")
    with patch.object(native, "_text", return_value=unrecognized), patch.object(native, "osv") as advisory:
        [finding] = native._ante_cargo_findings(root)
    ensure(finding.status == "error", "an unsupported Cargo source went unaudited")
    advisory.assert_not_called()


def _copy_trial_reports_frozen_inputs() -> None:
    root = Path(__file__).resolve().parents[2]
    revision = native._constant(root, native.COPY_TRIAL, "BASELINE")
    digest = native._constant(root, native.COPY_TRIAL, "CONFIG_SHA256")
    upstream = "a" * 40
    with patch.object(native, "_git_revision", return_value=upstream):
        row = native._copy_service_finding(root)
    ensure(row.current == revision and row.latest == upstream and row.status == "manual",
           "the upstream revision displaced the frozen copy-service source")
    ensure(digest in row.detail and revision in row.source, "the copy-service input identities are incomplete")


def _node_syntax_packages() -> None:
    notice = "[`vscode-textmate` `9.4.0`] [`vscode-oniguruma` `2.0.1`]"
    with tempfile.TemporaryDirectory() as temp:
        inputs = Path(temp)
        for name in ("vscode-textmate", "vscode-textmate-9.2.0", "vscode-oniguruma"):
            (inputs / name).mkdir()
        fallback = native._syntax_packages(inputs, notice)
        ensure(fallback["vscode-textmate"] == inputs / "vscode-textmate",
               "an unrelated version displaced the ordinary package directory")
        pinned = inputs / "vscode-textmate-9.4.0"
        pinned.mkdir()
        ensure(native._syntax_packages(inputs, notice) == {
            "vscode-textmate": pinned, "vscode-oniguruma": inputs / "vscode-oniguruma",
        }, "the Node replay did not select the exact staged syntax consumer")


def _node_release_layout() -> None:
    version = "v22.99.0"
    prefix = f"node-{version}-linux-arm64"
    headers = {name: name.encode() for name in native.node_runtime.HEADERS}
    entries = {"bin/node": b"binary", "LICENSE": b'Permission is hereby granted THE SOFTWARE IS PROVIDED "AS IS"',
               **{f"include/node/{name}": data for name, data in headers.items()}}
    for missing in (False, True):
        stream = BytesIO()
        with tarfile.open(fileobj=stream, mode="w:xz") as archive:
            for name, data in entries.items():
                if missing and name.endswith("/node_api.h"):
                    continue
                entry = tarfile.TarInfo(f"{prefix}/{name}")
                entry.size = len(data)
                archive.addfile(entry, BytesIO(data))
        data = stream.getvalue()
        digest = native.sha256_bytes(data)
        with (patch.object(native, "get_bytes", return_value=data),
              patch.object(native, "_text", return_value=f"{digest}  {prefix}.tar.xz")):
            if missing:
                with raises(KeyError, msg="accepted a release missing a Node-API header"):
                    native._node_archive(version)
            else:
                ensure(native._node_archive(version) == (digest, b"binary", headers), "release bytes differ")


def _node_replay() -> None:
    source = Path(__file__).resolve().parents[2]
    old = native.node_runtime.VERSION
    finding = native.Finding("qualification", "Node.js", old, "v22.99.0", "outdated", native.NODE)
    headers = {name: name.encode() for name in native.node_runtime.HEADERS}

    def replay(root: Path, commands: list[list[str]], environment: dict[str, str]) -> None:
        ensure("PATH" not in environment, "Node replay modified PATH")
        node = Path(commands[0][commands[0].index("--node") + 1])
        ensure(node.read_bytes() == b"binary", "web runtime not staged")
        ensure([row[1] for row in commands] == ["qualify-web", "check-hosted-rain", "qualify-source-maps", "qualify"],
               "incomplete qualification")
        for command in commands:
            ensure(command[command.index("--node") + 1] == str(node), "mixed Node executables")
        owner = (root / native.NODE_RUNTIME).read_text(encoding="utf-8")
        for name, data in headers.items():
            ensure((node.parent.parent / "include/node" / name).read_bytes() == data
                   and native.sha256_bytes(data) in owner, "header missing from staging or pin table")
        raise ValueError("rain replay failed")

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        inputs = root / "out/highlight-consumers"
        for package in ("vscode-textmate", "vscode-oniguruma"):
            (inputs / package).mkdir(parents=True)
        (inputs / "tree-sitter").touch()
        (root / native.NODE_RUNTIME).parent.mkdir(parents=True)
        files = {path: (source / path).read_bytes() for path in (native.NODE_RUNTIME, native.NOTICE)}
        for path, content in files.items():
            (root / path).write_bytes(content)
        with (patch.object(native.sys, "platform", "linux"), patch.object(native.platform, "machine", return_value="arm64"),
              patch.object(native, "_node_archive", return_value=("a" * 64, b"binary", headers)),
              patch.object(native, "_replay", side_effect=replay)):
            result = native._node_upgrade(root, root, finding, {})
        ensure(result.status == "manual" and result.detail == "rain replay failed", "failed replay accepted")
        ensure(all((root / path).read_bytes() == data for path, data in files.items()), "failed pins persisted")


def _rocq_review() -> None:
    root = Path(__file__).resolve().parents[2]
    with patch.object(native, "get_bytes", return_value=b"unreviewed"):
        ensure(native._rocq_register(root).status == "error", "accepted a different advisory snapshot")
    with patch.object(native, "_constant", side_effect=["9", "9", "a" * 40, native.sha256_bytes(b"reviewed")]), \
            patch.object(native, "get_bytes", side_effect=[b"reviewed", b"new"]):
        ensure(native._rocq_register(root).status == "manual", "upstream register changes went unnoticed")


def _system_packages() -> None:
    records = ("libgmp-dev\tarm64\tinstalled\t2:6.3.0+dfsg-5ubuntu2\n"
               "libc6-dev\tarm64\tconfig-files\t2.43\n"
               "unrelated\tarm64\tinstalled\t1.0\n")
    partial = subprocess.CompletedProcess([], 1, stdout=records)
    for platform in ("win32", "linux"):
        with (patch.object(native.sys, "platform", platform),
              patch.object(native.shutil, "which", side_effect=lambda name: name),
              patch.object(native.subprocess, "run", return_value=partial) as probe):
            rows = native._system_packages(Path.cwd())
        command = probe.call_args.args[0]
        ensure("dpkg-query" in command and ("wsl" in command) == (platform == "win32"),
               "queried the wrong package database")
        ensure([(row.name, row.current) for row in rows if row.status == "ambient"]
               == [("libgmp-dev", "2:6.3.0+dfsg-5ubuntu2")], "lost a package epoch or reported an absent package")
        ensure(rows[-1].status == "manual" and "libc6-dev" in rows[-1].detail and "libgmp-dev" not in rows[-1].detail,
               "partial system inventory hid a missing dependency")
    with patch.object(native.shutil, "which", return_value=None):
        rows = native._system_packages(Path.cwd())
    ensure(len(rows) == 1 and rows[0].status == "manual", "unavailable dpkg reported a current installation")


def _optional_diagnostics() -> None:
    rows = native._optional_proof_tools(Path(__file__).resolve().parents[2])
    expected = {"pyrocq", "rocq-mcp", "cvc5", "ethos", "carcara", "z3", "Cpc.eo", "cvc5 RARE",
                "memprof-limits", "Equations", "Rocq4All worker.js", "Rocq4All checker.wasm"}
    ensure({row.name for row in rows} == expected and all(row.current and row.status == "manual" for row in rows),
           "optional tooling inventory is incomplete or claims an automated verdict")


def cases() -> list[Case]:
    return [Case("node-archive-requires-all-headers", _node_release_layout),
            Case("node-replay-requires-rain-and-rolls-back", _node_replay),
            Case("node-replay-prefers-versioned-syntax-consumers", _node_syntax_packages),
            Case("system package versions retain partial dpkg observations", _system_packages),
            Case("optional bridge and solver inputs stay manual", _optional_diagnostics),
            Case("opam-chooses-stable-versions-from-the-package-heading", _stable_opam_version),
            Case("opam-reports-the-published-virtual-compiler-metadata", _virtual_compiler_package_is_reported),
            Case("rocq-register-detects-upstream-changes", _rocq_review),
            Case("perfetto-hashes-bind-the-exact-release-and-target", _perfetto_release_hash),
            Case("Oxlint-observes-stable-standalone-releases", _oxlint_observes_stable_standalone_release),
            Case("ocaml-candidate-retains-the-pinned-proof-closure", _ocaml_switch_keeps_exact_proof_roots),
            Case("ocaml-export-allows-exact-virtual-metadata", _ocaml_export_accepts_only_recognized_virtual_metadata),
            Case("opam-partial-upgrade-keeps-independent-compiler-selectors", _opam_partial_upgrade_keeps_separate_compilers),
            Case("ante-audits-the-exact-frozen-Cargo-lock", _ante_audits_locked_registry_versions),
            Case("copy-service-reports-the-frozen-source-and-configuration", _copy_trial_reports_frozen_inputs)]
