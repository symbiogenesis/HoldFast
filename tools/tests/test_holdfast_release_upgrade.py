# SPDX-License-Identifier: Apache-2.0
"""Exercise release API publication, independent rechecks and refusal paths."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_elaboration_cli import _invoke
from tests.test_holdfast_packages import _write
from toolchain import packages, release_upgrade
from toolchain.hashing import file_sha256

ROOT = TOOLS.parent


def _review() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        locks = [workspace / name for name in ("before.lock", "after.lock")]
        provider = b"""module Provider;
private bool Internal() => true;
public bool Validate(bool input) ~> none ensures result == true => Internal();
"""
        for revision, lock in zip(("v1", "v2"), locks, strict=True):
            package = _write(workspace, "provider", revision, {}, "Provider")
            (package / "module.hf").write_bytes(provider)
            packages.lock_package(ROOT, workspace, "provider", revision, lock)
        source = workspace / "provider/v2/module.hf"
        caller = workspace / "client.hf"
        caller.write_bytes(b"""module Client;
import Provider as P;
public bool Forward(bool input) ~> none => P.Validate(input);
""")
        base = ["compare-package-evidence", str(workspace), str(locks[0]), str(workspace), str(locks[1])]
        args = [*base, "--client-source", str(caller)]
        output = workspace / "review"
        publish = ["--publish-upgrade", str(output)]
        verify = ["--verify-upgrade", str(output)]
        for invocation in ([*base, *publish], [*args, *publish, "--no-replay"]):
            code, out, err = _invoke(invocation)
            ensure(code == 1 and not out and "frozen caller" in err and not output.exists(), err or out)
        code, out, err = _invoke([*args, *publish, "--client-module", "Other"])
        ensure(code == 1 and not out and "does not match 'Other'" in err and not output.exists(), err or out)
        code, out, err = _invoke([*args, *publish, "--client-module", "Client"])
        ensure(code == 0 and not err and json.loads(out)["accepted"], err or out)
        signatures = output / release_upgrade.SIGNATURES
        guide = output / release_upgrade.GUIDE
        delta = output / release_upgrade.DIFF
        report = json.loads(delta.read_bytes())
        api = json.loads(signatures.read_bytes())
        for side, lock in zip(("baseline", "candidate"), locks, strict=True):
            ensure(api[side]["producer"] == json.loads(lock.read_bytes())["producer"]
                   and api[side]["lock_sha256"] == file_sha256(lock), "missing lock or compiler binding")
            exported = api[side]["modules"]["Provider"]["declarations"]
            ensure(set(exported) == {"Validate"} and "body" not in exported["Validate"]
                   and "span" not in str(exported) and exported["Validate"]["contracts"],
                   "missing public contract or exposed implementation")
        ensure(report["signatures_sha256"] == file_sha256(signatures)
               and file_sha256(delta) in guide.read_text(encoding="utf-8")
               and report["client_replay"]["client_source_sha256"] == file_sha256(caller),
               "migration report lost its inputs")
        for side in ("baseline", "candidate"):
            report["assumption_ledger"][side] = [{
                "dependency_path": ["app", "adapter"], "reason": "callback Tick", "kind": "callback",
                "instance": api[side]["modules"]["Provider"]["instance"],
                "binding": {"symbol": "Tick"},
            }, {
                "dependency_path": ["app", "clock"], "reason": "external assumption 'Rate'", "kind": "external",
                "instance": api[side]["modules"]["Provider"]["instance"],
                "binding": None,
            }]
        reminder = release_upgrade._guide(report, file_sha256(delta), replay_rocq=True)
        ensure(b"app -> adapter" in reminder and b"foreign_grants" in reminder
               and b"app -> clock" in reminder and b"external assumption 'Rate'" in reminder
               and b"coverage.foreign_requirements" in reminder
               and api["candidate"]["modules"]["Provider"]["instance"].encode() in reminder
               and b"No new or removed assumptions" in reminder,
               "unchanged logical premise hid the new grant subject")
        code, out, err = _invoke([*args, *verify, "--human"])
        ensure(code == 0 and not err and "compatible-source-verified" in out, err or out)
        saved = signatures.read_bytes()
        signatures.write_bytes(saved.replace(b"Validate", b"Other"))
        code, out, err = _invoke([*args, *verify])
        ensure(code == 1 and not out and "signatures.json" in err, err or out)
        signatures.write_bytes(saved)
        guide.unlink()
        code, out, err = _invoke([*args, *verify])
        ensure(code == 1 and not out and "inventory" in err, err or out)

        source.write_bytes(provider.replace(b"result == true", b"true"))
        unsafe = workspace / "unsafe"
        changed = [*args, "--publish-upgrade", str(unsafe)]
        code, out, err = _invoke(changed)
        ensure(code == 1 and not out and "stale package lock" in err and not unsafe.exists(), err or out)
        packages.lock_package(ROOT, workspace, "provider", "v2", locks[1])
        code, out, err = _invoke(changed)
        ensure(code == 1 and not err and not json.loads(out)["accepted"], err or out)
        report = json.loads((unsafe / release_upgrade.DIFF).read_bytes())
        semantics = report["contract_diff"]["modules"]["Provider"]["semantic"]
        ensure(report["client_replay"]["candidate_client_replayed"] and report["verdict"] == "breaking-contract-change"
               and semantics["rocqchk"] == "passed" and semantics["clauses"][0]["verdict"] == "breaking-weakening"
               and "Provider.Validate" in (unsafe / release_upgrade.GUIDE).read_text(encoding="utf-8"),
               "a passing caller masked the lost postcondition")


def cases() -> list[Case]:
    return [Case("publish and regenerate locked upgrade reviews", _review, lane="toolchain")]
