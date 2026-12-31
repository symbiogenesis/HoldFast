# SPDX-License-Identifier: Apache-2.0
"""Check [contract soundness and completeness](../rocq/source_contracts.v) and the replay boundary."""

import json
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, source_theory
from toolchain.cli import holdfast_parser
from toolchain.hashing import file_sha256

ROOT = TOOLS.parent


def _inventory() -> None:
    groups = source_theory._groups(None)
    ensure(set(groups) == {"contracts", "safety", "loans", "typing", "arithmetic", "machines"},
           "incomplete source theory groups")
    hashes = {f"{stem}.v": file_sha256(TOOLS / "rocq" / f"{stem}.v")
              for stem in {unit for units, _ in groups.values() for unit in units}}
    source_theory._review(groups, hashes)
    for key, (units, refs) in groups.items():
        with raises(ValueError, msg=f"missing {key} statement accepted"):
            source_theory._review({key: (units, refs[:-1])}, hashes)


def _review() -> None:
    out = StringIO()
    with redirect_stdout(out):
        code = holdfast_parser.main(["check-source-theory", "--section", "contracts"])
    report = json.loads(out.getvalue())
    subjects = report["subjects"]["contracts"]
    ensure(code == 0 and report["accepted"] and not report["assumptions"], "contract replay failed")
    ensure(set(report["units"]) == {f"{m}.v" for m in subjects["modules"]}
           and {"ContractCore.exact", "ContractReview.vc", "ContractReview.exact", "ContractReview.width", "ContractReview.witness",
                "Contracts.Guarded.missing_cleanup", "Contracts.Nested.saved_outer", "FiniteReview.inventory",
                "FiniteReview.completeness", "FiniteReview.supplied", "FiniteReview.histories",
                "FiniteReview.missing_error"} <= set(subjects["statements"]),
           "incomplete contract audit")
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "earlier.json"
        path.write_text(out.getvalue(), encoding="utf-8")
        with patch.object(rocq_cache, "verify_gallina_units", return_value=(["foreign"], 0, 0)) as replay:
            with raises(ValueError) as unexpected:
                source_theory.qualify(ROOT, section="contracts", check=path)
            ensure("foreign" in str(unexpected.exception) and replay.call_count == 1,
                   "an earlier pass bypassed fresh checking")
            subjects["statements"].remove("Contracts.Guarded.missing_cleanup")
            path.write_text(json.dumps(report), encoding="utf-8")
            with raises(ValueError) as missing:
                source_theory.qualify(ROOT, section="contracts", check=path)
            ensure("changed" in str(missing.exception) and replay.call_count == 1,
                   "an incomplete statement inventory survived")


def _refusals() -> None:
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        folder = root / "tools/rocq"
        folder.mkdir(parents=True)
        for unit in source_theory._groups("contracts")["contracts"][0]:
            name = f"{unit}.v"
            (folder / name).write_bytes((ROOT / "tools/rocq" / name).read_bytes())
        review = folder / "source_contracts_review.v"
        text = review.read_text(encoding="utf-8")
        review.write_text(text + "\nAxiom unapproved : False.\n", encoding="utf-8")
        with raises(ValueError) as assumption:
            source_theory.qualify(root, section="contracts")
        ensure("axiom" in str(assumption.exception).lower(), "wrong assumption refusal")
        review.write_text(text.replace("(@Guarded.guarded unit true)", "(@Guarded.guarded unit false)"),
                          encoding="utf-8")
        with raises(ValueError) as changed:
            source_theory.qualify(root, section="contracts")
        ensure("statement inventory" in str(changed.exception), "a changed review survived")
        review.write_text(text, encoding="utf-8")
        rules = folder / "source_contracts.v"
        rules.write_text(rules.read_text(encoding="utf-8").replace(
            "Example verified : contract [free] guarantee (@guarded unit true).",
            "Example verified : True.\nProof. exact I. Qed.\nExample original : contract [free] guarantee (@guarded unit true).",
        ), encoding="utf-8")
        with raises(RuntimeError) as refusal:
            source_theory.qualify(root, section="contracts")
        ensure("Guarded.verified" in str(refusal.exception) and "True" in str(refusal.exception),
               f"changed cleanup did not fail on its statement: {refusal.exception}")


def cases() -> list[Case]:
    return [
        Case("all source rule inventories match the reviewed statements", _inventory),
        Case("contract rules imply safe execution and bounded relative completeness", _review, lane="toolchain"),
        Case("assumptions and changed cleanup invalidate contract replay", _refusals, lane="toolchain"),
    ]
