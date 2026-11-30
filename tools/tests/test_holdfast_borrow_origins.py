# SPDX-License-Identifier: Apache-2.0
"""Replay return-origin observations through the locked mathematical package build."""

import contextlib
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_package_evidence import _format_and_lock
from tests.test_holdfast_packages import _write
from toolchain import packages
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes


def _observe_locked_exits() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        provider = _write(workspace, "borrow-provider", "v1", {}, "ConditionalViewReturn")
        fixture = TOOLS / "tests" / "fixtures" / "conditional-view-return.hf"
        file = provider / "module.hf"
        file.write_bytes(fixture.read_bytes())
        lock = workspace / "lock.json"
        _format_and_lock(workspace, "borrow-provider", "v1", lock, [file])
        ordinary = packages.build_package(TOOLS.parent, workspace, lock, None)
        with contextlib.redirect_stdout(io.StringIO()) as stream:
            status = holdfast_parser.main(["build-package", str(workspace), str(lock), "--borrow-origins"])
        ensure(status == 0, "the package inspection command refused")
        observed = json.loads(stream.getvalue())
        observations = observed["modules"]["ConditionalViewReturn"].pop("borrow_origins")
        ensure(ordinary == observed, "inspection changed the ordinary package identities")
        _, _, outputs = packages.checked_modules(TOOLS.parent, workspace, lock, observe_borrow_origins=True)
        output = outputs["ConditionalViewReturn"]
        ensure(output.source_sha256 == sha256_bytes(file.read_bytes()), "return origins were detached from the source")
        ensure(len(output.borrow_origins) == 1, f"wrong observed callables: {output.borrow_origins}")
        origins = output.borrow_origins[0]
        ensure(origins.callable == "InspectOrReset", f"wrong observed callable: {origins}")
        ensure(observations[0]["callable"] == origins.callable, "inspection command lost the callable")
        ensure(
            {(path.outcome, path.observed_inputs) for path in origins.paths} == {("Ok", ("values",)), ("Err", ())},
            f"expected the returned view only in the success arm: {origins.paths}",
        )
        for path in origins.paths:
            start, end = path.span
            ensure(file.read_bytes()[start:end].startswith(b"return "), f"unbound exit span: {path.span}")
        file.write_bytes(file.read_bytes().replace(b"8u8", b"7u8"))
        with raises(ValueError, msg="stale source supplied return origins"):
            packages.build_package(TOOLS.parent, workspace, lock, None, observe_borrow_origins=True)


def cases() -> list[Case]:
    return [Case("checked package return-origin paths", _observe_locked_exits, lane="toolchain")]
