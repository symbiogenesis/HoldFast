# SPDX-License-Identifier: Apache-2.0
"""Tests for mathematical compiler inspection snapshots and the offline reader."""

import copy
import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    elaborate,
    gallina_source_map,
    math_inspection,
    mathematical_authoring,
    packages,
    parser,
)
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.schema import validate

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

STANDALONE_SOURCE = (
    "/// Math inspection fixture 😀 café\n"
    "module MathInspect;\n"
    "public record Counter(u32 Value, u32 Limit)\r\n"
    "    invariant Value <= Limit\r\n"
    "{\r\n"
    "    public u32 Remaining() ~> reads(this) => u32.SaturatingSub(this.Limit, this.Value);\r\n"
    "}\r\n"
    "public union Choice<T> {\r\n"
    "    Chosen(T Value);\r\n"
    "    None;\r\n"
    "}\r\n"
    "public definition Nat AddOne(Nat n)\r\n"
    "    requires n >= 1\r\n"
    "    ensures result >= 2\r\n"
    "    => n + 1;\r\n"
    "public u32 BoundedSum(u32 a, u32 b)\r\n"
    "    requires a <= 10u32 && b <= 10u32\r\n"
    "    ensures result <= 20u32\r\n"
    "    => a + b;\r\n"
    "public u32 Step(ref u32 state, u32 delta)\r\n"
    "    ~> writes(state)\r\n"
    "{\r\n"
    "    state = delta;\r\n"
    "    return state;\r\n"
    "}\r\n"
    "public Nat Unpack(Choice<Nat> item) => match (item) {\r\n"
    "    Chosen(v) => AddOne(v + 1),\r\n"
    "    None => 0,\r\n"
    "};\r\n"
    "public lemma AddOneSound(Nat n)\r\n"
    "    requires n >= 1\r\n"
    "    ensures AddOne(n) == n + 1\r\n"
    "    proof {\r\n"
    "        assert AddOne(n) == n + 1;\r\n"
    "    }\r\n"
).encode()

OPEN_HOLES_SOURCE = (
    b"module OpenHoles;\n"
    b"public definition Nat FillMe(Nat x) => ?missing;\n"
    b"public lemma OpenProof(Nat n)\n"
    b"    ensures n + 0 == n\n"
    b"    proof {\n"
    b"        assert n + 0 == n by ?proof_hole;\n"
    b"    }\n"
)


def _req(snapshot: dict[str, object], operation: str, **extra: object) -> dict[str, object]:
    binding = cast("dict[str, object]", snapshot["binding"])
    return {
        "schema": math_inspection.SCHEMA_VERSION,
        "snapshot": binding["snapshot_sha256"],
        "operation": operation,
        **extra,
    }


def _concrete_piece_boundaries() -> None:
    source = "/// café\r\nmodule".encode()
    end = source.index(b"\r\n")
    pieces = math_inspection._concrete_pieces(source, [(0, end), (end + 2, len(source))])
    ensure(math_inspection._verify_concrete_pieces(pieces, source) is None, "valid concrete pieces refused")
    split_crlf = [
        pieces[0],
        {"kind": "whitespace", "text": "\r", "span": [end, end + 1]},
        {"kind": "whitespace", "text": "\n", "span": [end + 1, end + 2]},
        pieces[2],
    ]
    for invalid in (
        split_crlf,
        [{**pieces[0], "span": [0, end - 1]}, *pieces[1:]],
        [{**pieces[0], "text": "\ud800"}, *pieces[1:]],
        [{**pieces[0], "kind": "line-comment"}, *pieces[1:]],
        [pieces[0], {**pieces[1], "kind": "punctuation"}, pieces[2]],
        [*pieces[:2], {**pieces[2], "kind": "identifier"}],
        pieces[:-1],
    ):
        ensure(math_inspection._verify_concrete_pieces(invalid, source) == "tampered-concrete",
               "invalid concrete partition accepted")


def _standalone_module_and_all_queries() -> None:
    snap = math_inspection.inspect_math_source(ROOT, STANDALONE_SOURCE, uri="memory:math_inspect.hf")
    exported = snap.export()
    validate(math_inspection.SCHEMA_PATH, exported)
    ensure(exported["status"] == "checked" and exported["complete"] is True,
           f"expected checked standalone snapshot, got {exported['status']}: {exported['diagnostics']}")

    concrete = cast("list[dict[str, object]]", exported["concrete"])
    reconstructed = "".join(cast("str", piece["text"]) for piece in concrete).encode("utf-8")
    ensure(reconstructed == STANDALONE_SOURCE, "concrete partition lost CRLF, LF, or Unicode bytes")

    tokens_resp = snap.query(STANDALONE_SOURCE, _req(exported, "tokens"))
    validate(math_inspection.SCHEMA_PATH, tokens_resp)
    if len(concrete) <= math_inspection.MAX_QUERY_RESULTS:
        ensure(tokens_resp["status"] == "checked" and tokens_resp["items"] == concrete,
               "tokens query differed from concrete partition")
    else:
        ensure(tokens_resp["status"] == "partial" and tokens_resp["truncated"] is True
               and tokens_resp["items"] == concrete[:math_inspection.MAX_QUERY_RESULTS]
               and tokens_resp["total"] == len(concrete),
               "bounded tokens query differed from concrete prefix")

    doc_offset = STANDALONE_SOURCE.index(b"///")
    tok_resp = snap.query(STANDALONE_SOURCE, _req(exported, "token-at", offset=doc_offset))
    validate(math_inspection.SCHEMA_PATH, tok_resp)
    doc_tok = cast("list[dict[str, object]]", tok_resp["items"])[0]
    ensure(doc_tok["kind"] == "documentation-comment" and "😀" in cast("str", doc_tok["text"]),
           f"token-at missed documentation comment: {doc_tok}")

    symbols_resp = snap.query(STANDALONE_SOURCE, _req(exported, "symbols"))
    validate(math_inspection.SCHEMA_PATH, symbols_resp)
    decls = cast("list[dict[str, object]]", symbols_resp["items"])
    by_name = {cast("str", d["name"]): d for d in decls}
    for expected_name in ("Counter", "Choice", "None", "AddOne", "Step", "Unpack", "AddOneSound"):
        ensure(expected_name in by_name, f"missing declaration {expected_name!r}")
    ensure(by_name["Counter"]["kind"] == "record" and by_name["Choice"]["kind"] == "union",
           "wrong declaration kinds for record/union")

    call_offset = STANDALONE_SOURCE.index(b"AddOne(v + 1)")
    sym_at = snap.query(STANDALONE_SOURCE, _req(exported, "symbol-at", offset=call_offset))
    validate(math_inspection.SCHEMA_PATH, sym_at)
    ensure(cast("list[dict[str, object]]", sym_at["items"]) == [by_name["AddOne"]],
           f"symbol-at call site did not resolve AddOne: {sym_at}")

    type_at = snap.query(STANDALONE_SOURCE, _req(exported, "type-at", offset=call_offset))
    validate(math_inspection.SCHEMA_PATH, type_at)
    type_items = cast("list[dict[str, object]]", type_at["items"])
    ensure(len(type_items) == 1 and type_items[0]["symbol"] == by_name["AddOne"]["id"]
           and type_items[0]["return_type"] == "Nat",
           f"type-at returned unexpected type: {type_at}")

    refs_resp = snap.query(STANDALONE_SOURCE, _req(exported, "references", symbol=by_name["AddOne"]["id"]))
    validate(math_inspection.SCHEMA_PATH, refs_resp)
    ref_items = cast("list[dict[str, object]]", refs_resp["items"])
    ensure(any(r["declaration"] is True for r in ref_items)
           and sum(1 for r in ref_items if not r["declaration"]) >= 2,
           f"expected declaration plus >=2 uses for AddOne: {ref_items}")

    eff_resp = snap.query(STANDALONE_SOURCE, _req(exported, "effects-of", declaration=by_name["Step"]["id"]))
    validate(math_inspection.SCHEMA_PATH, eff_resp)
    eff_items = cast("list[dict[str, object]]", eff_resp["items"])
    ensure(len(eff_items) == 1 and eff_items[0]["explicit"] is True and eff_items[0]["writes"] == ["state"],
           f"effects-of lost writes(state) on Step: {eff_items}")
    receiver = snap.query(STANDALONE_SOURCE, _req(exported, "effects-of", declaration=by_name["Counter.Remaining"]["id"]))
    ensure(cast("list[dict[str, object]]", receiver["items"])[0]["reads"] == ["this"],
           f"effects-of lost the method receiver: {receiver}")

    exp_resp = snap.query(STANDALONE_SOURCE, _req(exported, "inspect-expansion", declaration=by_name["AddOne"]["id"]))
    validate(math_inspection.SCHEMA_PATH, exp_resp)
    exp_items = cast("list[dict[str, object]]", exp_resp["items"])
    ensure(len(exp_items) >= 1 and any(item["stage"] == "declaration" and "Definition" in cast("str", item["gallina"])
                                       for item in exp_items),
           f"inspect-expansion missed generated Gallina origin for AddOne: {exp_items}")

    exp_off = snap.query(STANDALONE_SOURCE, _req(exported, "inspect-expansion", offset=STANDALONE_SOURCE.index(b"AddOneSound")))
    validate(math_inspection.SCHEMA_PATH, exp_off)
    ensure(len(cast("list[object]", exp_off["items"])) >= 1, "inspect-expansion by offset returned empty")

    obl_resp = snap.query(STANDALONE_SOURCE, _req(exported, "explain-obligation", declaration=by_name["AddOneSound"]["id"]))
    validate(math_inspection.SCHEMA_PATH, obl_resp)
    obl_items = cast("list[dict[str, object]]", obl_resp["items"])
    ensure(any(item["kind"] == "lemma" and item["status"] == "discharged" for item in obl_items),
           f"explain-obligation missed discharged lemma: {obl_items}")

    obl_assert = snap.query(
        STANDALONE_SOURCE,
        _req(exported, "explain-obligation", offset=STANDALONE_SOURCE.index(b"assert AddOne(n) == n + 1")),
    )
    validate(math_inspection.SCHEMA_PATH, obl_assert)
    ensure(len(cast("list[object]", obl_assert["items"])) >= 1,
           f"explain-obligation by offset missed inline assertion: {obl_assert}")

    obl_add = snap.query(STANDALONE_SOURCE, _req(exported, "explain-obligation", declaration=by_name["AddOne"]["id"]))
    validate(math_inspection.SCHEMA_PATH, obl_add)
    obl_add_items = cast("list[dict[str, object]]", obl_add["items"])
    ensure(any(item["kind"] == "ensures" and item["status"] == "discharged" for item in obl_add_items),
           f"explain-obligation missed the arithmetic proof on AddOne: {obl_add_items}")

    word_sum = snap.query(STANDALONE_SOURCE, _req(exported, "explain-obligation", declaration=by_name["BoundedSum"]["id"]))
    validate(math_inspection.SCHEMA_PATH, word_sum)
    ensure(any(item["kind"] == "ensures" and item["status"] == "solver-trusted"
               for item in cast("list[dict[str, object]]", word_sum["items"])),
           f"explain-obligation missed solver-trusted ensures on BoundedSum: {word_sum}")

    assump_resp = snap.query(STANDALONE_SOURCE, _req(exported, "assumptions"))
    validate(math_inspection.SCHEMA_PATH, assump_resp)
    assump_items = cast("list[dict[str, object]]", assump_resp["items"])
    ensure(assump_resp["status"] == "checked" and len(assump_items) == 1
           and "BoundedSum_ensures_0" in cast("str", assump_items[0]["export"]),
           f"expected BoundedSum solver-ledger assumption, got {assump_items}")


def _locked_package_cross_module_and_impl() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        provider_dir = workspace / "measure" / "v1"
        client_dir = workspace / "scale" / "v1"
        provider_dir.mkdir(parents=True)
        client_dir.mkdir(parents=True)

        provider_src = (
            "module Measure.Core;\n"
            "public definition Nat ProviderOnlyIdentity(Nat independentlyNamedValue) => independentlyNamedValue;\n"
            "public definition T Keep<T>(T value) => value;\n"
            "public definition bool Kept() => Keep(true);\n"
            "/* Provider coordinates\r\n   include 😀. */\n"
            "public interface IMeasured {\n"
            "    Nat Measure(This value);\n"
            "}\n"
            "public record Weight(Nat Units);\n"
            "public impl Weight : IMeasured {\n"
            "    public definition Nat Measure(Weight value) => value.Units;\n"
            "}\n"
        )
        client_src = (
            "module Scale.App;\n"
            "import Measure.Core as Core;\n"
            "public record LocalBox(Nat Count);\n"
            "public impl LocalBox : Core.IMeasured {\n"
            "    public definition Nat Measure(LocalBox value) => value.Count;\n"
            "}\n"
            "public definition Nat Total(LocalBox b, Core.Weight w)\n"
            "    => LocalBox.Measure(b) + Core.Weight.Measure(w);\n"
            "public definition T LocalIdentity<T>(T value) => value;\n"
            "public definition (Nat, bool) Chosen() => (Core.Keep(LocalIdentity(17)), LocalIdentity<bool>(true));\n"
        )
        provider_path = provider_dir / "Core.hf"
        provider_path.write_bytes(provider_src.encode())
        (client_dir / "App.hf").write_text(client_src, encoding="utf-8")
        (provider_dir / packages.MANIFEST).write_text(
            'name = "measure"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
            'inputs = []\n[modules]\n"Measure.Core" = "Core.hf"\n[dependencies]\n',
            encoding="utf-8",
        )
        (client_dir / packages.MANIFEST).write_text(
            'name = "scale"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
            'inputs = []\n[modules]\n"Scale.App" = "App.hf"\n[dependencies]\nmeasure = "v1"\n',
            encoding="utf-8",
        )
        with parser.cached_build(ROOT) as compiled:
            for hf_path in (provider_dir / "Core.hf", client_dir / "App.hf"):
                hf_path.write_bytes(mathematical_authoring.format_syntax(compiled, hf_path.read_bytes()))
        lock_path = workspace / "lock.json"
        packages.lock_package(ROOT, workspace, "scale", "v1", lock_path)

        with (patch.object(parser, "parse_source", wraps=parser.parse_source) as parse,
              patch.object(elaborate, "_elaborate_module", wraps=elaborate._elaborate_module) as elaborate_module):
            snap = math_inspection.inspect_locked_package(ROOT, workspace, lock_path)
        ensure(parse.call_count == elaborate_module.call_count == 2,
               "locked inspection did not check each module exactly once")
        exported = snap.export()
        validate(math_inspection.SCHEMA_PATH, exported)
        ensure(exported["status"] == "checked" and exported["complete"] is True,
               f"locked package snapshot failed: {exported['diagnostics']}")

        deps = cast("dict[str, str]", cast("dict[str, object]", exported["binding"])["dependencies"])
        ensure("lock_sha256" in deps and "package:measure" in deps and "module:Measure.Core" in deps,
               f"locked dependency digests missing expected closure keys: {deps}")

        resolved = cast("dict[str, object]", exported["resolved"])
        ensure(resolved["module"] == "Scale.App", f"expected Scale.App primary module, got {resolved['module']}")
        imports = cast("list[dict[str, object]]", resolved["imports"])
        ensure(len(imports) == 1 and imports[0]["target_module"] == "Measure.Core" and imports[0]["alias"] == "Core",
               f"unexpected locked imports: {imports}")

        decls = cast("list[dict[str, object]]", resolved["declarations"])
        iface_method = next(d for d in decls if d["module"] == "Measure.Core" and d["kind"] == "method" and d["name"] == "Measure")
        local_impl = next(d for d in decls if d["module"] == "Scale.App" and d["kind"] == "implementation" and d["name"] == "Measure")
        ensure(local_impl["implements"] == iface_method["id"],
               f"cross-module impl method did not link to imported interface method: {local_impl} vs {iface_method}")

        client_bytes = (client_dir / "App.hf").read_bytes()
        refs_resp = snap.query(client_bytes, _req(exported, "references", symbol=iface_method["id"]))
        validate(math_inspection.SCHEMA_PATH, refs_resp)
        ref_items = cast("list[dict[str, object]]", refs_resp["items"])
        ensure(any(r["module"] == "Scale.App" for r in ref_items),
               f"expected cross-module reference to Measure.Core.IMeasured.Measure from Scale.App: {ref_items}")

        bundle_path = workspace / "bundle.json"
        packages.build_package(ROOT, workspace, lock_path, bundle_path)
        modules = json.loads(bundle_path.read_bytes())["modules"]
        gallina = cast("str", modules["Scale.App"]).encode()
        expected = b"public definition Nat Total"
        source_start = client_bytes.index(expected)
        generated_start = gallina.index(b"_Total ")
        req = _req(exported, "generated-origin", generated_offset=generated_start)
        origin = snap.query(client_bytes, req, gallina=gallina)
        validate(math_inspection.SCHEMA_PATH, origin)
        items = cast("list[dict[str, object]]", origin["items"])
        ensure(origin["status"] == "checked" and len(items) == 1
               and items[0]["source_span"] == [source_start, client_bytes.index(b";", source_start) + 1],
               f"generated Total did not map to the client module: {origin}")
        wrong_module = snap.query(client_bytes, req, gallina=cast("str", modules["Measure.Core"]).encode())
        ensure(wrong_module["reason"] == "stale-gallina", f"accepted dependency module output: {wrong_module}")
        foreign = snap.query(client_bytes, _req(exported, "assumptions", declaration=iface_method["id"]), gallina=gallina)
        ensure(foreign["reason"] == "foreign-module", f"claimed a trust verdict for an imported declaration: {foreign}")

        snapshot_path = workspace / "snapshot.json"
        snapshot_path.write_bytes(snap.publication)
        query_path = workspace / "query.json"
        query_path.write_text(json.dumps(_req(exported, "references", symbol=iface_method["id"])), encoding="utf-8")
        client_path = client_dir / "App.hf"

        def invoke(source_path: Path, *, query: bool = True) -> tuple[int, dict[str, object], str]:
            no_compiler = AssertionError("retained package inspection invoked a compiler stage")
            args = [
                "inspect-math", str(source_path), "--snapshot", str(snapshot_path),
                "--workspace", str(workspace), "--lock", str(lock_path),
            ]
            if query:
                args.extend(("--query", str(query_path)))
            with (
                patch.object(parser, "cached_build", side_effect=no_compiler),
                patch.object(elaborate, "_elaborate_module", side_effect=no_compiler),
                redirect_stdout(StringIO()) as stdout,
                redirect_stderr(StringIO()) as stderr,
            ):
                code = holdfast_parser.main(args)
            return code, cast("dict[str, object]", json.loads(stdout.getvalue() or "{}")), stderr.getvalue()

        status, checked, _ = invoke(client_path)
        ensure(status == 0 and checked == refs_resp, f"offline locked query changed references: {checked}")
        status, checked, _ = invoke(client_path, query=False)
        ensure(status == 0 and checked == exported, "offline verification changed the checked publication")

        for records_key, ident_key, module, reason in (
            ("references", "symbol", "Unknown.Module", "invalid-reference-module"),
            ("references", "symbol", "Scale.App", "invalid-declaration-reference"),
            ("declarations", "id", "Unknown.Module", "invalid-declaration-module"),
        ):
            tampered = snap.export()
            tampered_resolved = cast("dict[str, object]", tampered["resolved"])
            records = cast("list[dict[str, object]]", tampered_resolved[records_key])
            provider = next(record for record in records
                            if record[ident_key] == iface_method["id"] and record["module"] == "Measure.Core")
            provider["module"] = module
            snapshot_path.write_text(json.dumps(tampered), encoding="utf-8")
            status, refusal, _ = invoke(client_path)
            ensure(status == 1 and refusal["reason"] == reason,
                   f"offline locked query accepted or misdiagnosed altered provider module: {refusal}")
        snapshot_path.write_bytes(snap.publication)

        keep = next(d for d in decls if d["module"] == "Measure.Core" and d["name"] == "Keep")
        local = next(d for d in decls if d["module"] == "Scale.App" and d["name"] == "LocalIdentity")
        provider_bytes = provider_path.read_bytes()
        keep_start = cast("list[int]", keep["span"])[0]
        inside_character = provider_bytes.index("😀".encode()) + 1
        inside_crlf = provider_bytes.index(b"\r\n") + 1
        for view_key, records_key, ident_key, field, value, reason in (
            ("resolved", "declarations", "id", "span", [keep_start, len(provider_bytes) + 1], "invalid-declaration-span"),
            ("resolved", "references", "symbol", "span", [inside_character, inside_character + 3], "invalid-reference-span"),
            ("elaboration", "specializations", "target", "span", [inside_crlf, inside_crlf + 1], "invalid-specialization-span"),
            ("elaboration", "specializations", "target", "module", "Unknown.Module", "invalid-specialization-module"),
        ):
            changed = snap.export()
            view = cast("dict[str, object]", changed[view_key])
            records = cast("list[dict[str, object]]", view[records_key])
            site = next(record for record in records
                        if record[ident_key] == keep["id"] and record["module"] == "Measure.Core"
                        and not record.get("declaration"))
            site[field] = value
            snapshot_path.write_text(json.dumps(changed), encoding="utf-8")
            for query in (False, True):
                status, refusal, _ = invoke(client_path, query=query)
                ensure(status == 1 and refusal["reason"] == reason,
                       f"offline locked inspection accepted or misdiagnosed {records_key}: {refusal}")

        changed = snap.export()
        cast("dict[str, object]", changed["resolved"])["module"] = "Measure.Core"
        snapshot_path.write_text(json.dumps(changed), encoding="utf-8")
        status, refusal, _ = invoke(client_path)
        ensure(status == 1 and refusal["reason"] == "stale-module",
               f"offline locked query accepted the wrong selected module: {refusal}")
        snapshot_path.write_bytes(snap.publication)

        outer = b"Core.Keep(LocalIdentity(17))"
        inner = b"LocalIdentity(17)"
        explicit = b"LocalIdentity<bool>(true)"
        for call, target, argument, offset in (
            (outer, keep, "Nat", client_bytes.index(outer)),
            (inner, local, "Nat", client_bytes.index(b"17)")),
            (outer, keep, "Nat", client_bytes.index(inner) + len(inner)),
            (explicit, local, "bool", client_bytes.index(b"<bool>")),
        ):
            query_path.write_text(json.dumps(_req(exported, "specialization-at", offset=offset)), encoding="utf-8")
            status, result, _ = invoke(client_path)
            validate(math_inspection.SCHEMA_PATH, result)
            first = client_bytes.index(call)
            ensure(status == 0 and result["items"] == [{
                "module": "Scale.App", "span": [first, first + len(call)], "target": target["id"],
                "target_name": target["name"], "type_arguments": [argument],
            }], f"unexpected specialization at {offset}: {result}")
        dependency_call = provider_bytes.index(b"Keep(true)")
        ensure(dependency_call < client_bytes.index(outer), "fixture needs overlapping module offsets")
        for offset in (dependency_call, client_bytes.index(explicit) + len(explicit), len(client_bytes)):
            query_path.write_text(json.dumps(_req(exported, "specialization-at", offset=offset)), encoding="utf-8")
            status, result, _ = invoke(client_path)
            ensure(status == 0 and result["items"] == [], f"unrelated specialization at {offset}: {result}")

        for defect, reason in (("out-of-bounds", "invalid-specialization-span"),
                               ("duplicate", "duplicate-specialization-site")):
            changed = snap.export()
            elaboration = cast("dict[str, object]", changed["elaboration"])
            specs = cast("list[dict[str, object]]", elaboration["specializations"])
            site = next(spec for spec in specs if spec["module"] == "Scale.App")
            if defect == "out-of-bounds":
                site["span"] = [len(client_bytes), len(client_bytes) + 1]
            else:
                specs.append(site)
            snapshot_path.write_text(json.dumps(changed), encoding="utf-8")
            status, result, _ = invoke(client_path)
            ensure(status == 1 and result.get("reason") == reason, f"accepted {defect} specialization: {result}")
        snapshot_path.write_bytes(snap.publication)

        provider_decl = next(d for d in decls if d["name"] == "ProviderOnlyIdentity")
        client_decl = next(d for d in decls if d["name"] == "LocalBox")
        first, last = cast("list[int]", client_decl["span"])
        provider_first, provider_last = cast("list[int]", provider_decl["span"])
        ensure(provider_first <= first < last <= provider_last, "fixture needs overlapping module coordinates")
        for decl, offset, expected_count in (
            (client_decl, first, 3), (client_decl, last, 0), (client_decl, source_start, 0),
            (provider_decl, first, 0), (provider_decl, None, 0),
        ):
            expansion = _req(exported, "inspect-expansion", declaration=decl["id"])
            if offset is not None:
                expansion["offset"] = offset
            query_path.write_text(json.dumps(expansion), encoding="utf-8")
            status, result, _ = invoke(client_path)
            returned = cast("list[dict[str, object]]", result["items"])
            ensure(status == 0 and result["status"] == "checked" and len(returned) == expected_count
                   and all(item["declaration"] == client_decl["id"] and item["source_span"] == [first, last]
                           for item in returned),
                   f"unexpected expansion for {decl['name']} at {offset}: {returned}")
            if returned:
                symbols = [cast("str", item["gallina"]).split()[1] for item in returned]
                suffixes = ("_LocalBox", "_LocalBox_ctor", "_LocalBox_Count")
                ensure(all(symbol.endswith(suffix) for symbol, suffix in zip(symbols, suffixes, strict=True)),
                       f"missing record, constructor or projection expansion: {symbols}")

        query_path.write_text(json.dumps(_req(exported, "references", symbol=iface_method["id"])), encoding="utf-8")
        unrelated = workspace / "same-bytes.hf"
        unrelated.write_bytes(client_bytes)
        status, _, error = invoke(unrelated)
        ensure(status == 1 and "not a module of the locked package closure" in error,
               f"accepted an unrelated source path: {error}")

        provider_path.write_bytes(provider_path.read_bytes() + b"\n")
        status, _, error = invoke(client_path)
        ensure(status == 1 and "stale package lock: inputs for measure@v1 changed" in error,
               f"old lock did not reject changed dependency bytes: {error}")

        packages.lock_package(ROOT, workspace, "scale", "v1", lock_path)
        status, stale, _ = invoke(client_path)
        ensure(status == 1 and stale.get("reason") == "stale-dependencies",
               f"fresh lock accepted stale snapshot: {stale}")

        revised = math_inspection.inspect_locked_package(ROOT, workspace, lock_path)
        snapshot_path.write_bytes(revised.publication)
        status, stale, _ = invoke(client_path)
        ensure(status == 1 and stale.get("reason") == "stale-snapshot",
               f"revised snapshot accepted the old query handle: {stale}")

        revised_export = revised.export()
        current_request = _req(revised_export, "references", symbol=iface_method["id"])
        query_path.write_text(json.dumps(current_request), encoding="utf-8")
        status, stale, _ = invoke(client_path)
        ensure(status == 1 and stale.get("reason") == "stale-or-unknown-symbol",
               f"old symbol handle crossed snapshots: {stale}")


def _generated_origin_offline() -> None:
    source = (
        "module InspectProof;\r\n"
        "public definition Nat Other() => 0;\r\n"
        "/* 😀 */ public definition u32 Add() => /* 🧭 */ 1u32 + 2u32;\r\n"
    ).encode()
    with TemporaryDirectory() as tmp:
        source_path = Path(tmp) / "origin.hf"
        map_path = Path(tmp) / "map"
        source_path.write_bytes(source)
        gallina_source_map.export(ROOT, source_path, map_path)
        gallina = (map_path / gallina_source_map.GALLINA).read_bytes()
        snap = math_inspection.inspect_math_source(ROOT, source, uri=source_path.as_uri())
    exported = snap.export()
    operation = b"1u32 + 2u32"
    start = source.index(operation)
    end = start + len(operation)
    declaration_start = source.index(b"public definition u32 Add")
    declaration_end = source.index(b";", start) + 1
    theorem = gallina.index(f"Lemma holdfast_word_{start}_{end}_0 ".encode())
    proof = gallina.index(b"\nProof.", theorem) + 1
    req = _req(exported, "generated-origin", generated_offset=proof)

    with (
        patch.object(parser, "parse_source", side_effect=AssertionError("offline reader invoked parser")),
        patch.object(elaborate, "_checked_elaboration", side_effect=AssertionError("offline reader invoked elaborator")),
    ):
        result = math_inspection.verify_and_query_snapshot(snap.publication, source, gallina=gallina, request=req)
        validate(math_inspection.SCHEMA_PATH, result)
        items = cast("list[dict[str, object]]", result["items"])
        ensure(result["status"] == "checked" and result["gallina_sha256"] == sha256_bytes(gallina)
               and len(items) == 1 and items[0]["stage"] == "word-equation"
               and items[0]["source_span"] == [start, end]
               and items[0]["declaration_span"] == [declaration_start, declaration_end],
               f"generated proof did not map to the exact authored operation: {result}")

        for offset in (0, proof - 1, len(gallina)):
            unmapped = snap.query(source, {**req, "generated_offset": offset}, gallina=gallina)
            ensure(unmapped["status"] == "checked" and unmapped["items"] == [],
                   f"unexpected origin on prelude, line end, or EOF: {unmapped}")

        tampered = copy.deepcopy(exported)
        origins = cast("list[dict[str, object]]", cast("dict[str, object]", tampered["elaboration"])["origins"])
        next(item for item in origins if item["stage"] == "word-equation")["gallina"] = "Proof. exact I. Qed."
        refusals = (
            (snap.query(source, req), "missing-gallina"),
            (snap.query(source, req, gallina=gallina + b" "), "stale-gallina"),
            (snap.query(source, {**req, "generated_offset": len(gallina) + 1}, gallina=gallina),
             "invalid-generated-offset"),
            (math_inspection.verify_and_query_snapshot(json.dumps(tampered).encode(), source, gallina=gallina, request=req),
             "invalid-gallina-origins"),
        )
        for refusal, reason in refusals:
            validate(math_inspection.SCHEMA_PATH, refusal)
            ensure(refusal["status"] == "refused" and refusal["reason"] == reason,
                   f"generated-origin lookup failed to refuse {reason}: {refusal}")

        tampered = copy.deepcopy(exported)
        origins = cast("list[dict[str, object]]", cast("dict[str, object]", tampered["elaboration"])["origins"])
        word = next(item for item in origins if item["stage"] == "word-equation")
        owner = word["declaration"]
        decls = cast("list[dict[str, object]]", cast("dict[str, object]", exported["resolved"])["declarations"])
        other = next(decl["id"] for decl in decls if decl["name"] == "Other")
        ensure(owner is not None, "word-equation fixture requires an authored owner")
        for edits, reason in (({"declaration": other}, "invalid-origin-owner"),
                              ({"declaration": None}, "invalid-origin-owner"),
                              ({"declaration": owner, "source_span": [0, 1]}, "invalid-origin-span")):
            word.update(edits)
            publication = json.dumps(tampered).encode()
            for response in (
                math_inspection.verify_and_query_snapshot(publication, source),
                math_inspection.verify_and_query_snapshot(publication, source, gallina=gallina, request=req),
            ):
                ensure(response["status"] == "refused" and response["reason"] == reason and response["items"] == [],
                       f"offline reader accepted an inconsistent authored origin: {response}")


def _solver_assumptions_offline() -> None:
    source = (
        "module Trust;\r\n"
        "public definition Nat Other() => 0;\r\n"
        "public u32 BoundedSum(u32 a, u32 b)\r\n"
        "    requires a <= 10u32 && b <= 10u32\r\n"
        "    /* 🚀 */ ensures result <= 20u32\r\n"
        "    ensures result >= a\r\n"
        "    => a + b;"
    ).encode()
    with TemporaryDirectory() as tmp:
        source_path = Path(tmp) / "trust.hf"
        map_path = Path(tmp) / "map"
        source_path.write_bytes(source)
        gallina_source_map.export(ROOT, source_path, map_path)
        gallina = (map_path / gallina_source_map.GALLINA).read_bytes()
        snap = math_inspection.inspect_math_source(ROOT, source, uri=source_path.as_uri())
    exported = snap.export()
    analysis = cast("dict[str, object]", exported["analysis"])
    obligations = cast("list[dict[str, object]]", analysis["obligations"])
    post, second = (obl for obl in obligations if obl["kind"] == "ensures")
    word = next(obl for obl in obligations if obl["kind"] == "word-equation")
    declarations = cast("list[dict[str, object]]", cast("dict[str, object]", exported["resolved"])["declarations"])
    other = next(decl["id"] for decl in declarations if decl["name"] == "Other")
    req = _req(exported, "assumptions", obligation=post["id"])
    with (
        patch.object(parser, "parse_source", side_effect=AssertionError("offline reader invoked parser")),
        patch.object(elaborate, "_checked_elaboration", side_effect=AssertionError("offline reader invoked elaborator")),
    ):
        by_declaration = _req(exported, "assumptions", declaration=post["declaration"])
        expected = [("holdfast_d1_BoundedSum_ensures_0", 5, 13), ("holdfast_d1_BoundedSum_ensures_1", 6, 5)]
        for query, sites in (
            (req, expected[:1]),
            ({**by_declaration, "obligation": second["id"]}, expected[1:]),
            (by_declaration, expected),
            (_req(exported, "assumptions"), expected),
        ):
            result = snap.query(source, query, gallina=gallina)
            validate(math_inspection.SCHEMA_PATH, result)
            items = cast("list[dict[str, object]]", result["items"])
            ensure(result["status"] == "checked" and result["gallina_sha256"] == sha256_bytes(gallina)
                   and [(e["export"], e["line"], e["column"]) for e in items] == sites, f"wrong trust site: {result}")
        limited = snap.query(source, {**by_declaration, "limit": 1}, gallina=gallina)
        ensure(limited["status"] == "partial" and limited["total"] == 2 and limited["complete"] is False,
               f"truncated trust ledger looked complete: {limited}")
        for query in (
            _req(exported, "assumptions", obligation=word["id"]),
            _req(exported, "assumptions", declaration=other),
            {**req, "declaration": other},
            _req(exported, "explain-obligation", offset=len(source)),
        ):
            result = snap.query(source, query, gallina=gallina)
            ensure(result["status"] == "checked" and result["items"] == [], f"trust crossed a source boundary: {result}")
        ensure(snap.query(source, req)["reason"] == "missing-gallina", "scoped lookup accepted an unattested ledger")
        for key in ("declaration", "obligation"):
            bad = _req(exported, "assumptions", **{key: "unknown"})
            refused = snap.query(source, bad, gallina=gallina)
            ensure(refused["reason"] == f"stale-or-unknown-{key}", f"accepted unknown {key}: {refused}")

    for change, reason in (
        ("omit", "invalid-gallina-assumptions"),
        ("duplicate", "invalid-gallina-assumptions"),
        ("reorder", "invalid-gallina-assumptions"),
        ("swap-sites", "invalid-gallina-assumptions"),
        ("overlap", "invalid-gallina-assumptions"),
        ("reason", "invalid-gallina-assumptions"),
        ("origin", "invalid-gallina-assumptions"),
        ("obligations", "invalid-gallina-assumptions"),
        ("status", "invalid-gallina-assumptions"),
        ("emitted", "invalid-gallina-assumptions"),
        ("declaration", "invalid-obligation-owner"),
        ("span", "invalid-obligation-span"),
        ("owner-span", "invalid-gallina-assumptions"),
        ("invalid-declaration", "invalid-declaration-span"),
    ):
        altered = json.loads(snap.publication)
        ledger = altered["analysis"]["assumptions"]
        contract = next(obl for obl in altered["analysis"]["obligations"] if obl["kind"] == "ensures")
        if change == "omit":
            ledger.clear()
        elif change == "duplicate":
            ledger.extend(ledger[:1])
        elif change == "reorder":
            ledger.reverse()
        elif change == "swap-sites":
            sibling = next(obl for obl in altered["analysis"]["obligations"] if obl["id"] == second["id"])
            for key in ("span", "emitted"):
                contract[key], sibling[key] = sibling[key], contract[key]
        elif change == "overlap":
            contract["span"][1] = cast("list[int]", second["span"])[1]
        elif change == "reason":
            ledger[0]["reason"] = "replacement"
        elif change == "origin":
            altered["elaboration"]["origins"] = []
        elif change == "obligations":
            altered["analysis"]["obligations"] = []
        elif change in {"owner-span", "invalid-declaration"}:
            owner = next(d for d in altered["resolved"]["declarations"] if d["id"] == post["declaration"])
            owner["span"][0] = 0 if change == "owner-span" else owner["name_span"][1]
        else:
            contract[change] = {"status": "discharged", "emitted": "other", "declaration": other, "span": [0, 0]}[change]
        for request in (None, req):
            result = math_inspection.verify_and_query_snapshot(json.dumps(altered).encode(), source, gallina=gallina, request=request)
            ensure(result.get("reason") == reason, f"incorrect trust verdict for {change}: {result.get('reason')}")


def _open_typed_holes_snapshot() -> None:
    snap = math_inspection.inspect_math_source(ROOT, OPEN_HOLES_SOURCE, uri="memory:open_holes.hf")
    exported = snap.export()
    validate(math_inspection.SCHEMA_PATH, exported)
    ensure(exported["status"] == "open-goals" and exported["complete"] is False,
           f"expected open-goals status, got {exported['status']} complete={exported['complete']}")

    reconstructed = "".join(
        cast("str", p["text"]) for p in cast("list[dict[str, object]]", exported["concrete"])
    ).encode("utf-8")
    ensure(reconstructed == OPEN_HOLES_SOURCE, "open-goals snapshot did not preserve exact concrete bytes")

    obligations = cast("list[dict[str, object]]", cast("dict[str, object]", exported["analysis"])["obligations"])
    ensure(len(obligations) == 2, f"expected 2 open hole obligations, got {obligations}")
    by_hole = {cast("str", o["name"]): o for o in obligations}
    ensure(by_hole["?missing"]["proposition"] == "Nat" and by_hole["?missing"]["status"] == "unresolved",
           f"unexpected ?missing obligation: {by_hole['?missing']}")
    ensure(by_hole["?proof_hole"]["proposition"] == "Eq(Nat, +(n, 0), n)"
           and "n: Nat" in cast("str", by_hole["?proof_hole"]["context"]),
           f"unexpected ?proof_hole proposition/context: {by_hole['?proof_hole']}")

    hole_offset = OPEN_HOLES_SOURCE.index(b"?proof_hole")
    resp = snap.query(OPEN_HOLES_SOURCE, _req(exported, "explain-obligation", offset=hole_offset))
    validate(math_inspection.SCHEMA_PATH, resp)
    ensure(resp["status"] == "open-goals" and resp["complete"] is False,
           f"explain-obligation on open-goals snapshot claimed checked: {resp}")
    items = cast("list[dict[str, object]]", resp["items"])
    ensure(len(items) == 1 and items[0]["name"] == "?proof_hole"
           and items[0]["proposition"] == "Eq(Nat, +(n, 0), n)"
           and "n: Nat" in cast("str", items[0]["context"]),
           f"explain-obligation returned wrong hole details: {items}")
    no_gallina = snap.query(OPEN_HOLES_SOURCE, _req(exported, "generated-origin", generated_offset=0), gallina=b"")
    ensure(no_gallina["reason"] == "gallina-unavailable", f"open goals published a Gallina origin: {no_gallina}")


def _offline_reader_and_negative_controls() -> None:
    snap = math_inspection.inspect_math_source(ROOT, STANDALONE_SOURCE, uri="memory:offline.hf")
    other_snap = math_inspection.inspect_math_source(
        ROOT, b"module Other;\npublic definition Nat Zero() => 0;\n", uri="memory:other.hf"
    )
    exported = snap.export()
    other_exported = other_snap.export()
    binding = cast("dict[str, object]", exported["binding"])
    producer = cast("dict[str, object]", binding["producer"])

    with (
        patch.object(parser, "parse_source", side_effect=AssertionError("offline reader invoked parser")),
        patch.object(elaborate, "_checked_elaboration", side_effect=AssertionError("offline reader invoked elaborator")),
    ):
        verified = math_inspection.verify_and_query_snapshot(
            snap.publication,
            STANDALONE_SOURCE,
            expected_uri="memory:offline.hf",
            expected_dependencies={},
            expected_producer=producer,
        )
        ensure(verified == exported, "offline reader bulk verification altered snapshot")

        decls = cast("list[dict[str, object]]", cast("dict[str, object]", exported["resolved"])["declarations"])
        by_name = {cast("str", d["name"]): d for d in decls}
        all_requests = [
            _req(exported, "symbols"),
            _req(exported, "symbol-at", offset=STANDALONE_SOURCE.index(b"AddOne(v + 1)")),
            _req(exported, "type-at", offset=STANDALONE_SOURCE.index(b"AddOne(v + 1)")),
            _req(exported, "references", symbol=by_name["AddOne"]["id"]),
            _req(exported, "tokens"),
            _req(exported, "token-at", offset=STANDALONE_SOURCE.index(b"AddOne(v + 1)")),
            _req(exported, "explain-obligation", declaration=by_name["AddOneSound"]["id"]),
            _req(exported, "inspect-expansion", declaration=by_name["AddOne"]["id"]),
            _req(exported, "effects-of", declaration=by_name["Step"]["id"]),
            _req(exported, "assumptions"),
        ]
        for req in all_requests:
            online = snap.query(STANDALONE_SOURCE, req)
            offline = math_inspection.verify_and_query_snapshot(
                snap.publication,
                STANDALONE_SOURCE,
                expected_uri="memory:offline.hf",
                expected_dependencies={},
                expected_producer=producer,
                request=req,
            )
            validate(math_inspection.SCHEMA_PATH, offline)
            ensure(offline == online, f"offline query {req['operation']} disagreed with online snapshot")

        resolved = cast("dict[str, object]", exported["resolved"])
        references = cast("list[dict[str, object]]", resolved["references"])
        symbol = by_name["AddOne"]["id"]
        call_offset = STANDALONE_SOURCE.index(b"AddOne(v + 1)")
        call_span = [call_offset, call_offset + len(b"AddOne")]
        call_index = next(i for i, ref in enumerate(references) if ref["symbol"] == symbol and ref["span"] == call_span)
        declaration_index = next(i for i, ref in enumerate(references) if ref["symbol"] == symbol and ref["declaration"])
        after_unicode_lead = STANDALONE_SOURCE.index("é".encode()) + 1
        inside_crlf = STANDALONE_SOURCE.index(b"\r\n") + 1
        controls: tuple[tuple[int, dict[str, object] | None, str], ...] = (
            (call_index, {"span": [call_offset, call_offset]}, "invalid-reference-span"),
            (call_index, {"span": [call_offset, len(STANDALONE_SOURCE) + 1]}, "invalid-reference-span"),
            (call_index, {"span": [after_unicode_lead, call_offset]}, "invalid-reference-span"),
            (call_index, {"span": [inside_crlf, call_offset]}, "invalid-reference-span"),
            (call_index, {"module": "Unknown.Module"}, "invalid-reference-module"),
            (call_index, {"declaration": True}, "invalid-declaration-reference"),
            (declaration_index, {"declaration": False}, "missing-declaration-reference"),
            (declaration_index, None, "missing-declaration-reference"),
            (len(references), references[call_index], "duplicate-reference-site"),
        )
        for index, edits, reason in controls:
            tampered = copy.deepcopy(exported)
            tampered_resolved = cast("dict[str, object]", tampered["resolved"])
            tampered_refs = cast("list[dict[str, object]]", tampered_resolved["references"])
            if edits is None:
                del tampered_refs[index]
            elif index == len(tampered_refs):
                tampered_refs.append(edits)
            else:
                tampered_refs[index].update(edits)
            bad_export = json.dumps(tampered).encode("utf-8")
            for request in (None, _req(exported, "references", symbol=symbol)):
                refusal = math_inspection.verify_and_query_snapshot(bad_export, STANDALONE_SOURCE, request=request)
                validate(math_inspection.SCHEMA_PATH, refusal)
                ensure(refusal["status"] == "refused" and refusal["reason"] == reason,
                       f"malformed reference was accepted or misdiagnosed: {refusal}")

        # Limit truncation -> partial, complete: False
        truncated = math_inspection.verify_and_query_snapshot(
            snap.publication, STANDALONE_SOURCE, request=_req(exported, "symbols", limit=1)
        )
        validate(math_inspection.SCHEMA_PATH, truncated)
        ensure(truncated["status"] == "partial" and truncated["complete"] is False
               and truncated["truncated"] is True and truncated["reason"] == "result-limit"
               and len(cast("list[object]", truncated["items"])) == 1
               and cast("int", truncated["total"]) > 1,
               f"truncated query did not report partial: {truncated}")

        # Cross-snapshot handle reuse refused
        foreign_handle = cast("list[dict[str, object]]", cast("dict[str, object]", other_exported["resolved"])["declarations"])[0]["id"]
        for req in (
            _req(exported, "references", symbol=foreign_handle),
            _req(exported, "effects-of", declaration=foreign_handle),
            _req(exported, "explain-obligation", declaration=foreign_handle),
            _req(exported, "inspect-expansion", declaration=foreign_handle),
        ):
            refused = math_inspection.verify_and_query_snapshot(snap.publication, STANDALONE_SOURCE, request=req)
            validate(math_inspection.SCHEMA_PATH, refused)
            ensure(refused["status"] == "refused" and refused["complete"] is False,
                   f"foreign handle was accepted: {req}")

        # Malformed schema version & unsupported view/operation refused
        for bad_req in (
            {**_req(exported, "symbols"), "schema": 99},
            {**_req(exported, "symbols"), "schema": True},
            {**_req(exported, "symbols"), "view": "lowering"},
            _req(exported, "lowering"),
        ):
            refused = math_inspection.verify_and_query_snapshot(snap.publication, STANDALONE_SOURCE, request=bad_req)
            validate(math_inspection.SCHEMA_PATH, refused)
            ensure(refused["status"] == "refused" and refused["complete"] is False,
                   f"malformed/unsupported query accepted: {bad_req}")

        # Malformed export schema version refused
        bad_schema_export = copy.deepcopy(exported)
        bad_schema_export["schema"] = 2
        refused_schema = math_inspection.verify_and_query_snapshot(
            json.dumps(bad_schema_export).encode("utf-8"), STANDALONE_SOURCE
        )
        validate(math_inspection.SCHEMA_PATH, refused_schema)
        ensure(refused_schema["status"] == "refused" and refused_schema["complete"] is False
               and refused_schema["reason"] == "schema-version",
               f"bad export schema version accepted: {refused_schema}")

        # Modified source refused
        refused_src = math_inspection.verify_and_query_snapshot(snap.publication, STANDALONE_SOURCE + b" ")
        validate(math_inspection.SCHEMA_PATH, refused_src)
        ensure(refused_src["status"] == "refused" and refused_src["reason"] == "stale-source",
               f"modified source accepted: {refused_src}")

        # Modified dependency digest refused
        refused_dep = math_inspection.verify_and_query_snapshot(
            snap.publication,
            STANDALONE_SOURCE,
            expected_dependencies={"Measure.Core": "0" * 64},
        )
        validate(math_inspection.SCHEMA_PATH, refused_dep)
        ensure(refused_dep["status"] == "refused" and refused_dep["reason"] == "stale-dependencies",
               f"modified dependency digest accepted: {refused_dep}")

        # Modified compiler configuration, target, URI, and producer refused
        meta_refusals = (
            (
                math_inspection.verify_and_query_snapshot(
                    snap.publication, STANDALONE_SOURCE, expected_configuration="math-other-v2"
                ),
                "stale-configuration",
            ),
            (
                math_inspection.verify_and_query_snapshot(
                    snap.publication, STANDALONE_SOURCE, expected_target="x86_64"
                ),
                "stale-target",
            ),
            (
                math_inspection.verify_and_query_snapshot(
                    snap.publication, STANDALONE_SOURCE, expected_uri="memory:different.hf"
                ),
                "stale-uri",
            ),
            (
                math_inspection.verify_and_query_snapshot(
                    snap.publication,
                    STANDALONE_SOURCE,
                    expected_producer={**producer, "version": "0" * 64},
                ),
                "stale-producer",
            ),
        )
        for refused_meta, expected_reason in meta_refusals:
            validate(math_inspection.SCHEMA_PATH, refused_meta)
            ensure(refused_meta["status"] == "refused" and refused_meta["reason"] == expected_reason,
                   f"stale {expected_reason} accepted: {refused_meta}")

        for field, value in (("text", "// changed"), ("kind", "line-comment")):
            tampered = copy.deepcopy(exported)
            cast("list[dict[str, object]]", tampered["concrete"])[0][field] = value
            for request in (None, _req(exported, "tokens")):
                refusal = math_inspection.verify_and_query_snapshot(
                    json.dumps(tampered).encode("utf-8"), STANDALONE_SOURCE, request=request
                )
                validate(math_inspection.SCHEMA_PATH, refusal)
                ensure(refusal["status"] == "refused" and refusal["reason"] == "tampered-concrete",
                       f"changed concrete {field} accepted or misdiagnosed: {refusal}")


def cases() -> list[Case]:
    return [
        Case("concrete-pieces-preserve-utf8-and-crlf-boundaries", _concrete_piece_boundaries),
        Case("standalone-math-snapshot-concrete-queries-and-origins", _standalone_module_and_all_queries, lane="toolchain"),
        Case("locked-package-cross-module-symbols-imports-and-impl", _locked_package_cross_module_and_impl, lane="toolchain"),
        Case("generated-origin-binds-exact-gallina-and-maps-proof-offline", _generated_origin_offline, lane="toolchain"),
        Case("solver-assumptions-bind-gallina-declarations-and-obligations", _solver_assumptions_offline, lane="toolchain"),
        Case("open-typed-holes-status-and-explain-obligation", _open_typed_holes_snapshot, lane="toolchain"),
        Case("offline-reader-agreement-and-strict-refusal-controls", _offline_reader_and_negative_controls, lane="toolchain"),
    ]
