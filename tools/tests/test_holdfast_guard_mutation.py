# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for single-guard mutation checking across Python and Rocq guards."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import guard_mutation
from toolchain.cli import holdfast_parser as cli

ROOT = TOOLS.parent


def _python_suite_kills_all() -> None:
    report = guard_mutation.evaluate_catalog(ROOT, suite="python")
    ensure(report["accepted"] is True, f"python guard-mutation suite failed: {report}")
    ensure(report["killed"] == report["total"] and int(str(report["total"])) >= 8,
           f"unexpected python guard counts: {report}")
    ensure(report["survived"] == 0 and report["stillborn"] == 0, f"unexpected mutants: {report}")


def _survived_and_stillborn_controls() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        catalog = Path(tmp) / "custom_catalog.toml"
        catalog.write_text("""# SPDX-License-Identifier: Apache-2.0
[[guard]]
id = "survived_probe"
suite = "python"
file = "tools/toolchain/solver_ledger.py"
description = "Mutating an unused flag must not satisfy a different negative probe"
anchor = '    "-allow-rewrite-rules",'
replacement = '    "-unused-allow-rewrite",'
positive_code = '''
from toolchain import solver_ledger
solver_ledger.check_prover_flags(["rocq", "c", "-q"])
'''
negative_code = '''
from toolchain import solver_ledger
solver_ledger.check_prover_flags(["rocq", "c", "-type-in-type"])
'''
""", encoding="utf-8")
        survived = guard_mutation.evaluate_catalog(ROOT, catalog_path=catalog, suite="python")
        ensure(survived["accepted"] is False and survived["survived"] == 1,
               f"survived mutant was not flagged: {survived}")

        catalog.write_text("""# SPDX-License-Identifier: Apache-2.0
[[guard]]
id = "stillborn_probe"
suite = "python"
file = "tools/toolchain/solver_ledger.py"
description = "Syntax-breaking mutation must register stillborn"
anchor = '    "-allow-rewrite-rules",'
replacement = '    "-allow-rewrite-rules" INVALID SYNTAX'
positive_code = '''
from toolchain import solver_ledger
solver_ledger.check_prover_flags(["rocq", "c", "-q"])
'''
negative_code = '''
from toolchain import solver_ledger
solver_ledger.check_prover_flags(["rocq", "c", "-allow-rewrite-rules"])
'''
""", encoding="utf-8")
        stillborn = guard_mutation.evaluate_catalog(ROOT, catalog_path=catalog, suite="python")
        ensure(stillborn["accepted"] is False and stillborn["stillborn"] == 1,
               f"stillborn mutant was not flagged: {stillborn}")

        catalog.write_text("""# SPDX-License-Identifier: Apache-2.0
[[guard]]
id = "non_unique_anchor"
suite = "python"
file = "tools/toolchain/solver_ledger.py"
description = "Duplicate anchor must fail closed"
anchor = "import"
replacement = "import"
positive_code = "pass"
negative_code = "raise ValueError('bad')"
""", encoding="utf-8")
        with raises(ValueError, msg="non-unique anchor was accepted"):
            guard_mutation.evaluate_catalog(ROOT, catalog_path=catalog, suite="python")


def _cli_dispatch_python_suite() -> None:
    buf = StringIO()
    with redirect_stdout(buf):
        code = cli.main(["check-guard-mutation", "--suite", "python"])
    ensure(code == 0, f"check-guard-mutation --suite python exited {code}")
    payload = json.loads(buf.getvalue())
    ensure(payload["accepted"] is True and payload["killed"] == payload["total"], f"bad CLI payload: {payload}")


def _rocq_suite_kills_all() -> None:
    report = guard_mutation.evaluate_catalog(ROOT, suite="rocq", require_rocq=True)
    ensure(report["accepted"] is True, f"rocq guard-mutation suite failed: {report}")
    ensure(report["killed"] == report["total"] and int(str(report["total"])) >= 4,
           f"unexpected rocq guard counts: {report}")
    ensure(report["survived"] == 0 and report["stillborn"] == 0, f"unexpected rocq mutants: {report}")


def cases() -> list[Case]:
    return [
        Case("guard-mutation python suite kills all", _python_suite_kills_all),
        Case("guard-mutation survived, stillborn, and non-unique anchor controls", _survived_and_stillborn_controls),
        Case("guard-mutation CLI python suite", _cli_dispatch_python_suite),
        Case("guard-mutation rocq suite kills all", _rocq_suite_kills_all, lane="toolchain"),
    ]
