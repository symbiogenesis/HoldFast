# SPDX-License-Identifier: Apache-2.0
"""Offline [Rocq4All comparison](../../docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial) for the map replay."""

from __future__ import annotations

import json
import math
import os
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast, override

from toolchain import minicic_checker as mc
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes, unique_object

ASSETS = {
    "checker.wasm": (26_741_864, "8277a5b017a1318107a25eedcb96a6883c8ffe88ec78be8c8d9b459c53c2c01c"),
    "worker.js": (4_373, "97b25d1e1d8ba1e614967e60adcdcd570c36981ac5a4e2eec1d9751d8fd8d024"),
}
_UNITS = ("MapKernel", "Provider", "Roster", "MapReference", "MapClaims")
_DRIVER = Path(__file__).with_name("rocq4all.mjs")


def _stage(runtime: Path, target: Path) -> None:
    for filename, (size, digest) in ASSETS.items():
        with (runtime / filename).open("rb") as stream:
            data = read_bounded(stream, size)
        if len(data) != size or sha256_bytes(data) != digest:
            raise ValueError(f"Rocq4All runtime does not match the pinned {filename}")
        (target / ("worker.mjs" if filename == "worker.js" else filename)).write_bytes(data)
    (target / _DRIVER.name).write_bytes(_DRIVER.read_bytes())


class Export:
    """Rocq4All v2, monomorphic, single non-indexed inductives and transparent bodies."""

    def __init__(self, env: mc.MiniCicEnv, *, standalone: bool = False) -> None:
        self.standalone = standalone
        self.has_set = False
        self.next_expr = 0
        self.env = env
        self.included: set[str] = set()
        self.rows: list[dict[str, object]] = [] if standalone else [
            {"meta": {"format": {"dialect": {"name": "rocq4all", "version": "2"}, "version": "3.1.0"}}},
            {"univs": {"levels": [], "cstrs": []}},
            {"retro": dict.fromkeys(("array", "eq", "float", "int", "quot", "quotMk", "string"))},
        ]
        self.names: dict[tuple[int, str | None], int] = {}
        self.expressions: dict[bytes, int] = {}

    def name(self, value: str | None, prefix: int = 0) -> int:
        if (prefix, value) not in self.names:
            index = len(self.names) + 1
            self.names[prefix, value] = index
            row = {"num": {"pre": prefix, "i": 0}} if value is None else {"str": {"pre": prefix, "str": value}}
            self.rows.append({"in": index, **row})
        return self.names[prefix, value]

    def global_name(self, symbol: str) -> int:
        unit, ident = symbol.split(".")
        return self.name(ident, self.name(None, self.name(unit)))

    def expr(self, tag: str, value: object) -> int:
        row = {tag: value}
        key = canonical_bytes(row)
        if self.standalone or key not in self.expressions:
            index = self.next_expr
            self.next_expr += 1
            self.rows.append({"ie": index, **row})
            self.expressions[key] = index
        return self.expressions[key]

    def term(self, t: mc.Term, ctx: tuple[mc.Term, ...] = ()) -> int:
        match t:
            case mc.TypeSort(0):
                if not self.has_set:
                    self.rows.append({"il": 1, "succ": 0})
                    self.has_set = True
                return self.expr("sort", 1)
            case mc.PropSort():
                return self.expr("prop", None)
            case mc.Rel(index):
                return self.expr("bvar", index)
            case mc.Ind(symbol):
                return self.expr("ind", {"idx": 0, "name": self.global_name(symbol), "us": []})
            case mc.Ctor(symbol, index):
                return self.expr("construct", {"idx": 0, "name": self.global_name(symbol), "cidx": index, "us": []})
            case mc.Const(symbol):
                if not self.standalone:
                    self.include(symbol)
                return self.expr("const", {"name": self.global_name(symbol), "us": []})
            case mc.App(fn, arg):
                return self.expr("app", {"fn": self.term(fn, ctx), "arg": self.term(arg, ctx)})
            case mc.Prod(_, dom, body) | mc.Lam(_, dom, body):
                return self.expr("lam" if isinstance(t, mc.Lam) else "forallE", {
                    "name": 0, "binderInfo": "default", "type": self.term(dom, ctx),
                    "body": self.term(body, (dom, *ctx)),
                })
            case mc.LetIn(_, val, ty, body):
                return self.expr("letE", {"name": 0, "nondep": False, "type": self.term(ty, ctx),
                                          "value": self.term(val, ctx), "body": self.term(body, (ty, *ctx))})
            case mc.Fix(_, rec, ty, body):
                return self.expr("fix", {"idx": 0, "defs": [{
                    "name": 0, "type": self.term(ty, ctx), "rarg": rec, "body": self.term(body, (ty, *ctx)),
                }]})
            case mc.Match(ind, scrut, mc.Lam(_, _, motive), branches):
                ty = mc.whnf(self.env, mc.infer(self.env, ctx, scrut))
                head, args = mc._decompose_app(ty)
                if head != mc.Ind(ind) or len(args) != self.env.inductives[ind].param_count:
                    raise ValueError("unsupported indexed match")
                exported = []
                for ctor, branch in zip(self.env.inductives[ind].ctors, branches, strict=True):
                    bctx = ctx
                    cty = ctor.ty
                    for arg in args:
                        if not isinstance(cty, mc.Prod):
                            raise TypeError("missing parameter binder")
                        cty = mc.subst(0, arg, cty.body)
                    for _ in range(branch.arity):
                        if not isinstance(cty, mc.Prod):
                            raise TypeError("missing branch binder")
                        bctx = (cty.dom, *bctx)
                        cty = cty.body
                    exported.append({"names": [{"name": 0}] * branch.arity, "body": self.term(branch.body, bctx)})
                return self.expr("case", {
                    "ind": {"idx": 0, "name": self.global_name(ind)}, "npar": len(args),
                    "scrut": self.term(scrut, ctx), "relevance": "relevant",
                    "pred": {"invert": [], "names": [{"name": 0}], "params": [self.term(p, ctx) for p in args],
                             "return": self.term(motive, (ty, *ctx)), "us": []},
                    "branches": exported,
                })
            case _:
                raise ValueError(f"unsupported export term {t!r}")

    def inductive(self, decl: mc.InductiveDecl) -> None:
        params, sort = mc._decompose_arity(self.env, decl.arity)
        if len(params) != decl.param_count or sort != mc.TypeSort(0):
            raise ValueError("unsupported inductive")

        def context(domains: list[tuple[str, mc.Term]]) -> list[dict[str, object]]:
            return [{"name": 0, "type": self.term(dom), "body": None} for _, dom in reversed(domains)]

        # In a constructor the inductive is bound outside all the parameters.
        def relative(term: mc.Term, depth: int = 0) -> mc.Term:
            match term:
                case mc.Prod(binder, dom, body):
                    return mc.Prod(binder, relative(dom, depth), relative(body, depth + 1))
                case mc.App(fn, arg):
                    return mc.App(relative(fn, depth), relative(arg, depth))
                case mc.Ind(name) if name == decl.name:
                    return mc.Rel(depth)
                case mc.Rel() | mc.TypeSort():
                    return term
                case _:
                    raise ValueError("unsupported constructor type")

        constructors: list[dict[str, object]] = []
        for c in decl.ctors:
            _, domains, _ = mc._peel_ctor_args(self.env, c.ty, decl.param_count)
            arguments = [(k, relative(v, decl.param_count + j)) for j, (k, v) in enumerate(domains)]
            constructors.append({"args": context(arguments), "arity": c.arg_count, "indices": [],
                                 "name": c.name.split(".")[1], "type": self.term(relative(c.ty))})
        self.rows.append({"rinductive": {
            "name": self.global_name(decl.name), "params": context(params), "finite": "finite",
            "npars": len(params), "npars_rec": len(params), "univs": "mono", "variance": None,
            "bodies": [{"ctors": constructors, "indices": [], "kelim": "any", "name": decl.name.split(".")[1],
                        "projs": [], "sort": self.term(sort), "type": self.term(decl.arity)}],
        }})

    def definition(self, decl: mc.DefDecl) -> None:
        if decl.opaque:
            raise ValueError("opaque definition")
        self.rows.append({"rconst": {"name": self.global_name(decl.name), "type": self.term(decl.ty),
                                     "body": self.term(decl.body), "univs": "mono"}})

    def include(self, name: str) -> None:
        if name not in self.included:
            self.definition(self.env.defs[name])
            self.included.add(name)

    def data(self) -> bytes:
        return b"".join(canonical_bytes(row) + b"\n" for row in self.rows)


@dataclass(frozen=True)
class Trial:
    label: str
    data: bytes
    expected_type: bytes
    declarations: tuple[str, ...]
    expected: str = "checked"


def _export(env: mc.MiniCicEnv, label: str, ty: mc.Term, body: mc.Term, expected: str = "checked") -> Trial:
    export = Export(env)
    for decl in env.inductives.values():
        export.inductive(decl)
    export.definition(mc.DefDecl("Trial.term_to_check", ty, body))
    # The upstream printer returns a standalone term, with no expression sharing.
    standalone = Export(env, standalone=True)
    standalone.term(ty)
    return Trial(label, export.data(), standalone.data(), tuple(sorted(export.included | env.inductives.keys())), expected)


def _wrong_dependency(env: mc.MiniCicEnv) -> Trial:
    # The final reference still has its declared type. Only a check of the
    # referenced body can see that a numeral replaced a Boolean function.
    original = env.defs["MapKernel.holdfast_not"]
    changed = mc.MiniCicEnv()
    changed.inductives.update(env.inductives)
    changed.defs[original.name] = replace(original, body=mc.Ctor("MapKernel.mnat", 0))
    return _export(changed, "WrongBody", original.ty, mc.Const(original.name), "type-error")


def _trials(env: mc.MiniCicEnv, claims: list[str]) -> list[Trial]:
    roots = ["MapClaims." + name for name in claims]
    if len(roots) != len(set(roots)) or set(roots) != {s for s in env.defs if s.startswith("MapClaims.")}:
        raise ValueError("Rocq4All claim inventory differs from dual replay")
    trials: list[Trial] = []
    covered: set[str] = set()
    # Separate roots bound the non-collecting Wasm heap. Include unused support
    # definitions as additional roots so the union covers the entire package.
    for name in dict.fromkeys((*roots, *reversed(env.defs))):
        if name not in roots and name in covered:
            continue
        trial = _export(env, name, env.defs[name].ty, mc.Const(name))
        trials.append(trial)
        covered.update(trial.declarations)
    if covered != env.defs.keys() | env.inductives.keys():
        raise ValueError("incomplete Rocq4All declaration coverage")
    gap = env.defs["MapClaims.match_gap"]
    if not isinstance(gap.ty, mc.App) or gap.ty.arg != mc.Ctor("MapKernel.mnat", 0):
        raise ValueError("expected zero in the original gap claim")
    wrong = mc.App(gap.ty.fn, mc.Const("MapReference.one"))
    trials.append(_export(env, "WrongGap", wrong, gap.body, "type-error"))
    trials.append(_wrong_dependency(env))
    return trials


def _evaluate(trial: Trial, raw: bytes) -> dict[str, object]:
    reply = json.loads(raw, object_pairs_hook=unique_object)
    if (not isinstance(reply, dict) or type(reply.get("id")) is not int or reply.get("id") != 1
            or set(reply) != {"id", "result"}):
        raise ValueError(f"Rocq4All gave no verdict on {trial.label}: {raw[:240]!r}")
    result = reply["result"]
    if not isinstance(result, dict) or not isinstance(result.get("checkedType"), str):
        raise TypeError(f"malformed Rocq4All response for {trial.label}")
    kind = result.get("kind")
    if kind not in ("checked", "type-error", "parse-error") or result.get("accepted") is not (kind == "checked"):
        raise ValueError(f"invalid Rocq4All verdict for {trial.label}")
    if kind != trial.expected and not (trial.expected == "guard" and kind in ("type-error", "checked")):
        raise ValueError(f"Rocq4All {trial.label}: expected {trial.expected}, got {kind}")
    checked = result["checkedType"].encode()
    if checked != (trial.expected_type if kind == "checked" else b""):
        raise ValueError(f"Rocq4All returned another type for {trial.label}")
    elapsed, memory = result.get("elapsedMs"), result.get("memory")
    used = memory.get("usedBytes") if isinstance(memory, dict) else None
    if (type(used) is not int or not 0 < used <= 2**31 or type(elapsed) not in (float, int)
            or not math.isfinite(elapsed) or elapsed < 0):
        raise ValueError(f"invalid Rocq4All measurements for {trial.label}")
    return {
        "input_sha256": sha256_bytes(trial.data), "kind": kind, "declarations": list(trial.declarations),
        "checked_type_sha256": sha256_bytes(checked) if checked else None,
        "heap_bytes": used, "elapsed_ms": elapsed,
    }


def _node_identity(node: Path, digest: str) -> dict[str, str]:
    version = subprocess.check_output(
        [str(node), "--version"], env={"PATH": os.environ["PATH"]}, timeout=10, text=True,
    ).strip()
    if not version or file_sha256(node) != digest:
        raise ValueError("Rocq4All Node.js identity changed during comparison")
    return {"node_version": version, "node_sha256": digest}


def _run(node: Path, directory: Path, trial: Trial) -> dict[str, object]:
    process = subprocess.run(
        [str(node), "--permission", "--allow-fs-read=.", _DRIVER.name],
        input=trial.data, cwd=directory, env={"PATH": os.environ["PATH"]},
        capture_output=True, timeout=180, check=False,
    )
    if process.returncode or process.stderr:
        raise ValueError(f"Rocq4All worker failed on {trial.label}: {process.stderr[:240]!r}")
    return _evaluate(trial, process.stdout)


_GUARD = b"""Inductive mnat : Type := mz : mnat | ms (n : mnat) : mnat.
Fixpoint term_to_check (x y : mnat) {struct x} : mnat := term_to_check x y.
"""


def _guard() -> Trial:
    """Check the same unchanged recursive call at all three boundaries, without evaluating it."""
    from toolchain import proofenv, rocq_cache

    verdict = mc.check_gallina_package("Trial", {"Trial": _GUARD})
    if verdict.accepted or "strict structural subterm" not in verdict.error:
        raise ValueError(f"expected minimal-CIC guard refusal: {verdict.error}")
    with TemporaryDirectory() as temp:
        path = Path(temp) / "Trial.v"
        path.write_bytes(_GUARD)
        result = rocq_cache.compile_minicic_unit([*proofenv.rocq_command(), "-q"], path.parent, path.name)
        if result.returncode == 0 or "Recursive definition of term_to_check is ill-formed" not in result.stderr:
            raise ValueError(f"expected Rocq guard refusal: {result.stderr}")

    class GuardProbe(mc.MiniCicEnv):
        candidate: mc.DefDecl | None = None

        @override
        def add_definition(self, decl: mc.DefDecl) -> None:
            self.candidate = decl
            super().add_definition(decl)

    env = GuardProbe()
    try:
        mc._GallinaKernelModuleParser(_GUARD.decode(), env, unit="Trial").parse_module()
    except mc.MiniCicError as error:
        if env.candidate is not None and "strict structural subterm" in str(error):
            return _export(env, "Guard", env.candidate.ty, env.candidate.body, "guard")
        raise
    raise ValueError("expected rejection of the exported recursive call")


def _environment(directory: Path, report: dict[str, object]) -> mc.MiniCicEnv:
    evidence = (directory / "dual-kernel.json").read_bytes()
    replay = json.loads(evidence, object_pairs_hook=unique_object)
    if (not isinstance(replay, dict) or sha256_bytes(evidence) != report["dual_kernel_sha256"]
            or canonical_bytes(replay) != canonical_bytes(report["dual_kernel"])
            or replay.get("accepted") is not True or replay.get("source_sha256") != report["units"]
            or replay.get("digest_sha256") != report["digest"] or replay.get("checked_units") != list(_UNITS)):
        raise ValueError("map comparison requires the original dual-kernel report")
    units = {name: (directory / f"{name}.v").read_bytes() for name in _UNITS}
    if {name: sha256_bytes(data) for name, data in units.items()} != report["units"] or report["assumptions"] != []:
        raise ValueError("expected the original assumption-free dual replay inputs")
    verdict = mc.check_gallina_package("MapClaims", units)
    if (not verdict.accepted or verdict.assumptions or verdict.digest_sha256 != report["digest"]
            or verdict.checked_units != _UNITS):
        raise ValueError("ordered map closure differs from dual replay")
    env = mc.MiniCicEnv()
    for name, data in units.items():
        parser = mc._GallinaKernelModuleParser(data.decode(), env, unit=name)
        parser.parse_requires()
        parser.parse_module()
    if (tuple(env.order) != verdict.checked_declarations or list(env.order) != replay["checked_declarations"]
            or len(env.order) != report["checked_declarations"]):
        raise ValueError("Rocq4All source inventory changed")
    return env


def qualify(root: Path, runtime: Path, output: Path | None = None) -> dict[str, object]:
    """Reproduce both locked packages and compare every claim in a fresh checker instance."""
    from toolchain import map_replay
    from toolchain.atomic import write_report

    if output is not None and output.exists():
        raise ValueError("Rocq4All comparison requires a new output directory")
    with TemporaryDirectory() as temp:
        worker = Path(temp) / "runtime"
        worker.mkdir()
        _stage(runtime, worker)
        executable = shutil.which("node")
        if executable is None:
            raise ValueError("the optional Rocq4All comparison requires Node.js")
        node = Path(executable).resolve(strict=True)
        digest = file_sha256(node)
        retained = Path(temp) / "maps"
        dual = map_replay.qualify(root, retained)
        if dual.get("accepted") is not True or dual.get("stale_lock_refused") is not True:
            raise ValueError("Rocq4All comparison requires successful locked map replay")
        versions = cast("dict[str, dict[str, object]]", dual["versions"])
        guard = _guard()
        malformed = Trial("Malformed", guard.data[:-3], b"", (), "parse-error")
        controls = {trial.label: _run(node, worker, trial) for trial in (guard, malformed)}
        (retained / "Guard.v").write_bytes(_GUARD)
        for control in (guard, malformed):
            (retained / f"{control.label}.ndjson").write_bytes(control.data)
        (retained / "Guard.type.ndjson").write_bytes(guard.expected_type)
        results: dict[str, object] = {}
        for version in ("v1", "v2"):
            report = versions[version]
            directory = retained / version
            env = _environment(directory, report)
            claims = cast("list[str]", report["claims"])
            trials = _trials(env, claims)
            with ThreadPoolExecutor(max_workers=3) as pool:
                pending = {t.label: pool.submit(_run, node, worker, t) for t in trials}
                outcomes = {label: future.result() for label, future in pending.items()}
            for trial in trials:
                (directory / f"{trial.label}.ndjson").write_bytes(trial.data)
                if trial.expected == "checked":
                    (directory / f"{trial.label}.type.ndjson").write_bytes(trial.expected_type)
            results[version] = {
                "dual_digest": report["digest"], "claims": claims, "lock_sha256": report["lock_sha256"],
                "dual_kernel_sha256": report["dual_kernel_sha256"],
                "covered_declarations": len(env.order), "exports": outcomes,
                "accepted_exports": sum(row["kind"] == "checked" for row in outcomes.values()),
                "peak_heap_bytes": max(cast("int", row["heap_bytes"]) for row in outcomes.values()),
            }
        comparison: dict[str, object] = {
            "schema": "holdfast-rocq4all-comparison/1", "status": "completed", "qualified_for_acceptance": False,
            "controls": controls, "guard_disagreement": controls["Guard"]["kind"] == "checked",
            "guard_source_sha256": sha256_bytes(_GUARD), "guard_reference_refusals": ["minicic", "rocq"],
            "assets": {name: digest for name, (_, digest) in ASSETS.items()},
            **_node_identity(node, digest),
            "driver_sha256": file_sha256(worker / _DRIVER.name), "exporter_sha256": file_sha256(Path(__file__)),
            "dual_report_sha256": file_sha256(retained / "report.json"), "versions": results,
        }
        if output is not None:
            write_report(retained / "comparison.json", comparison)
            shutil.copytree(retained, output)
        return comparison
