# SPDX-License-Identifier: Apache-2.0
"""Check the native audit's exact release and lock selections without network access."""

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


def _ocaml_switch_keeps_exact_proof_roots() -> None:
    source = Path(__file__).resolve().parents[1] / "opam" / "rocq.lock"
    lock = source.read_text(encoding="utf-8")
    installed = native._section(lock, "installed")
    _, version, _, atoms = native._switch_plan("rocq", lock, {"ocaml-base-compiler": "5.5.2"})
    ensure(version == "5.5.2" and "ocaml-base-compiler.5.5.2" in atoms,
           "the compiler candidate was not included in the solver inputs")
    ensure(f"rocq-core.{installed['rocq-core']}" in atoms and f"ocamlfind.{installed['ocamlfind']}" in atoms,
           "compiler planning silently loosened the proof or Findlib pin")


def cases() -> list[Case]:
    return [Case("opam-chooses-stable-versions-from-the-package-heading", _stable_opam_version),
            Case("perfetto-hashes-bind-the-exact-release-and-target", _perfetto_release_hash),
            Case("ocaml-candidate-retains-the-pinned-proof-closure", _ocaml_switch_keeps_exact_proof_roots)]
