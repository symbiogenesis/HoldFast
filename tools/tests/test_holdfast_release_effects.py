# SPDX-License-Identifier: Apache-2.0
"""Independent tests for Q25em/Q25ey mandatory release effects and Rocq/C correspondence."""

from __future__ import annotations

import json
from collections.abc import Mapping
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packages, release_effects, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.source import SourceIndex

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _host_rocq_profile_check() -> None:
    rocq_text = release_effects.RELEASE_EFFECTS_V.read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_text), "release_effects.v must declare zero axioms")
    for theorem in release_effects.RELEASE_EFFECTS_THEOREMS:
        ensure(f"Theorem {theorem}" in rocq_text, f"missing theorem {theorem!r} in release_effects.v")


def _rocq_release_effects_proofs() -> None:
    report = release_effects.verify_release_effects_rocq()
    ensure(report["module"] == "ReleaseEffects", f"unexpected module: {report}")
    ensure(report["theorem_count"] == 8, f"expected 8 theorems, got {report['theorem_count']}")
    ensure(report["axioms"] == [], f"rocqchk reported axioms: {report['axioms']}")


def _omitted_export_bound_refused() -> None:
    with TemporaryDirectory(prefix="holdfast-re-omit-") as tmp:
        workspace = Path(tmp)
        source = (
            "module Pkg.MissingFn;\n"
            "private u32 Helper(ref u32 x) => x;\n"
            "public u32 Exported(ref u32 x) ~> reads(x) => Helper(ref x);\n"
        )
        package = release_effects._write_package(
            workspace,
            "pkg",
            "v1",
            {},
            {
                "Pkg.MissingFn": ("module.hf", source),
            },
        )
        lock = workspace / "lock.json"
        bundle = workspace / "release.json"
        packages.lock_package(ROOT, workspace, "pkg", "v1", lock)
        receipt = release_effects.check_locked_release_effects(
            ROOT, workspace, lock, lower_modules=False, bundle_path=bundle,
        )
        retained = bundle.read_bytes()
        published = json.loads(retained)
        ensure(published["lock_sha256"] == sha256_bytes(lock.read_bytes()), "published lock differs")
        ensure(published["release_effects"] == receipt, "published effect receipt differs")
        module = published["release_effects"]["effect_correspondence"]["modules"]["Pkg.MissingFn"]
        gallina = published["modules"]["Pkg.MissingFn"]
        ensure(module["gallina_sha256"] == sha256_bytes(gallina.encode("utf-8")), "published Gallina differs")
        ensure(module["source_sha256"] == sha256_bytes(source.encode("utf-8")), "published source digest differs")
        with raises(ValueError) as skipped:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, replay_rocq=False, bundle_path=bundle,
            )
        ensure("requires Rocq replay" in str(skipped.exception), str(skipped.exception))

        source_path = package / "module.hf"
        replay = release_effects._replay_closure_in_rocq

        def replay_then_edit(outputs: Mapping[str, CheckedElaboration]) -> list[str]:
            axioms = replay(outputs)
            source_path.write_bytes(source.encode("utf-8") + b"\n")
            return axioms

        receipt_path = workspace / "receipt.json"
        receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
        for bundle_output, saved_receipt in ((None, None), (None, receipt_path), (bundle, None)):
            source_path.write_bytes(source.encode("utf-8"))
            with (
                patch.object(release_effects, "_replay_closure_in_rocq", side_effect=replay_then_edit),
                raises(ValueError) as edited,
            ):
                release_effects.check_locked_release_effects(
                    ROOT, workspace, lock, lower_modules=False, receipt_path=saved_receipt, bundle_path=bundle_output,
                )
            ensure("stale package lock: inputs for pkg@v1 changed" in str(edited.exception), str(edited.exception))
            ensure(bundle.read_bytes() == retained, "a stale input replaced the replayed bundle")

        source_path.write_bytes(source.replace(" ~> reads(x)", "").replace("\n", "\r").encode())
        packages.lock_package(ROOT, workspace, "pkg", "v1", lock)
        with raises(HoldFastError) as raised:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, bundle_path=bundle,
            )
        ensure((raised.exception.line, raised.exception.column) == (3, 1),
               "bare CR changed the location of the exported function")
        ensure(
            "release policy requires an explicit effects clause on public callable 'Exported'"
            in raised.exception.message,
            f"unexpected omitted function bound error: {raised.exception}",
        )
        ensure(bundle.read_bytes() == retained, "a refused build replaced the replayed bundle")

        # Also verify public record methods cannot omit effects in release mode
        release_effects._write_package(
            workspace,
            "pkg-method",
            "v1",
            {},
            {
                "Pkg.MissingMethod": (
                    "module.hf",
                    "module Pkg.MissingMethod;\n"
                    "public record Counter(u32 Value) {\n"
                    "    public u32 Peek() => Value;\n"
                    "}\n",
                ),
            },
        )
        lock_m = workspace / "lock_method.json"
        packages.lock_package(ROOT, workspace, "pkg-method", "v1", lock_m)
        with raises(HoldFastError) as raised_m:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock_m, lower_modules=False, replay_rocq=False,
            )
        ensure(
            "release policy requires an explicit effects clause on public callable 'Counter.Peek'"
            in raised_m.exception.message,
            f"unexpected omitted method bound error: {raised_m.exception}",
        )


def _runtime_interface_export_bounds() -> None:
    interface = "module Ops.API;\npublic interface IMeasure { Nat Value(in This self); }\n"
    provider = """module Ops.Provider;
import Ops.API as Contracts;
public record Handle(Nat Id);
private interface ILocal { Nat Read(in This self); }
private impl Handle : ILocal { public Nat Read(in Handle self) => self.Id; }
public Nat Observe(in Handle h) ~> reads(h) => h.Read();
public impl Handle : Contracts.IMeasure {
    public definition Nat Value(in Handle self) => self.Id;
}
"""
    with TemporaryDirectory(prefix="holdfast-release-impl-") as tmp:
        workspace = Path(tmp)
        release_effects._write_package(workspace, "api", "v1", {}, {"Ops.API": ("api.hf", interface)})
        package = release_effects._write_package(
            workspace, "provider", "v1", {"api": "v1"}, {"Ops.Provider": ("provider.hf", provider)},
        )
        lock = workspace / "provider.lock"
        packages.lock_package(ROOT, workspace, "provider", "v1", lock)
        report = release_effects.check_locked_release_effects(ROOT, workspace, lock, lower_modules=False)
        ensure(report["rocq_replayed"] is True, "private-interface runtime implementation and math export failed replay")
        for impl_visibility, member_visibility in (("public", "public"), ("private", "private")):
            runtime = provider.replace("public impl Handle : Contracts", f"{impl_visibility} impl Handle : Contracts")
            runtime = runtime.replace("public definition Nat Value", f"{member_visibility} Nat Value")
            (package / "provider.hf").write_bytes(runtime.encode("utf-8"))
            packages.lock_package(ROOT, workspace, "provider", "v1", lock)
            with raises(HoldFastError) as missing:
                release_effects.check_locked_release_effects(ROOT, workspace, lock, lower_modules=False, replay_rocq=False)
            error = missing.exception
            member_line = next(i for i, line in enumerate(runtime.splitlines(), 1) if " Nat Value(" in line)
            ensure(error.kind == "unsupported" and error.line == member_line
                   and "'Ops.API.IMeasure.Value' has no publishable explicit effect bound" in error.message,
                   f"missing interface export bound was not located at its implementation: {error}")


def _helper_refactor_and_stale_lock() -> None:
    direct = """module Transfer.API;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    destination = input;
    return true;
}
public bool ReadSpan(ref Span<byte> input) ~> reads(input) => input.CanRead;
"""
    helpers = """module Transfer.Helpers;
internal u32 Inspect(ref u32 value) => value;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
internal bool InspectSpan(ref Span<byte> input) => input.CanRead;
"""
    refactored = """module Transfer.API;
import Transfer.Helpers as Local;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Local.Inspect(ref input);
    Local.Store(ref destination, observed);
    return true;
}
public bool ReadSpan(ref Span<byte> input) ~> reads(input) => Local.InspectSpan(ref input);
"""
    client = """module Client;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    ~> reads(input), writes(output)
    => API.Copy(ref input, ref output);
public bool ObserveSpan(ref Span<byte> input) ~> reads(input) => API.ReadSpan(ref input);
"""
    with TemporaryDirectory(prefix="holdfast-re-refactor-") as tmp:
        workspace = Path(tmp)
        provider = release_effects._write_package(
            workspace,
            "transfer",
            "v1",
            {},
            {"Transfer.API": ("module.hf", direct), "Transfer.Helpers": ("Helpers.hf", helpers)},
        )
        release_effects._write_package(
            workspace,
            "client",
            "v1",
            {"transfer": "v1"},
            {"Client": ("module.hf", client)},
        )
        lock = workspace / "lock.json"
        receipt = workspace / "effects.json"
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        direct_build = release_effects.checked_release(ROOT, workspace, lock, lower_modules=True, replay_rocq=True)
        first = direct_build.receipt
        receipt.write_text(json.dumps(first, indent=2, sort_keys=True), encoding="utf-8")
        ensure(
            release_effects.check_locked_release_effects(ROOT, workspace, lock, receipt_path=receipt) == first,
            "fresh release effect receipt did not replay",
        )
        release_effects._replay_opaque_client(
            direct_build.outputs["Client"].gallina,
            provider_def_suffix="Copy",
            client_def_suffix="Observe",
            post_suffix="Copy_ensures_0",
            span_post_suffix="ObserveSpan_post_input",
        )

        # Refactor Transfer.API body into unannotated sibling helpers without relocking
        (provider / "module.hf").write_text(refactored, encoding="utf-8")
        with raises(ValueError) as stale:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )
        ensure("stale package lock" in str(stale.exception), f"expected stale lock refusal: {stale.exception}")

        # Relock and verify correspondence binds fresh digests and inferred helper footprints
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        with raises(ValueError) as stale_receipt:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, replay_rocq=False, receipt_path=receipt,
            )
        ensure("stale release effect receipt" in str(stale_receipt.exception), str(stale_receipt.exception))
        refactored_build = release_effects.checked_release(ROOT, workspace, lock, lower_modules=True, replay_rocq=False)
        second = refactored_build.receipt
        ensure(second["lock_sha256"] != first["lock_sha256"], "relocked digest did not change")
        ensure(
            second["correspondence_sha256"] != first["correspondence_sha256"],
            "correspondence digest did not change",
        )
        corr = cast("dict[str, object]", second["effect_correspondence"])
        mods = cast("dict[str, dict[str, object]]", corr["modules"])
        helpers_decls = {
            cast("str", d["name"]): d for d in cast("list[dict[str, object]]", mods["Transfer.Helpers"]["declarations"])
        }
        ensure(helpers_decls["Inspect"]["effect_mode"] == "inferred", "Inspect should use inferred effects")
        ensure(helpers_decls["Inspect"]["reads"] == ["value"], f"Inspect reads mismatch: {helpers_decls['Inspect']}")
        ensure(helpers_decls["Store"]["writes"] == ["destination"], f"Store writes mismatch: {helpers_decls['Store']}")
        ensure(
            mods["Client"]["lowering_scope"] == "cross-module-refused",
            f"expected cross-module-refused lowering scope for Client: {mods['Client']}",
        )
        helpers_decls["Inspect"]["reads"] = []
        second["correspondence_sha256"] = json_digest(corr)
        receipt.write_text(json.dumps(second), encoding="utf-8")
        with raises(ValueError) as changed_receipt:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, replay_rocq=False, receipt_path=receipt,
            )
        ensure("does not match the checked correspondence" in str(changed_receipt.exception), str(changed_receipt.exception))
        release_effects._replay_opaque_client(
            refactored_build.outputs["Client"].gallina,
            provider_def_suffix="Copy",
            client_def_suffix="Observe",
            post_suffix="Copy_ensures_0",
            span_post_suffix="ObserveSpan_post_input",
        )


def _write_restore_and_widened_bound() -> None:
    helpers = """module Transfer.Helpers;
internal u32 Inspect(ref u32 value) => value;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
"""
    api = """module Transfer.API;
import Transfer.Helpers as Local;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Local.Inspect(ref input);
    Local.Store(ref destination, observed);
    return true;
}
"""
    client = """module Client;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    ~> reads(input), writes(output)
    => API.Copy(ref input, ref output);
"""
    with TemporaryDirectory(prefix="holdfast-re-evolve-") as tmp:
        workspace = Path(tmp)
        provider = release_effects._write_package(
            workspace,
            "transfer",
            "v1",
            {},
            {"Transfer.API": ("module.hf", api), "Transfer.Helpers": ("Helpers.hf", helpers)},
        )
        consumer = release_effects._write_package(
            workspace,
            "client",
            "v1",
            {"transfer": "v1"},
            {"Client": ("module.hf", client)},
        )
        lock = workspace / "lock.json"

        # Write-and-restore on reads-only parameter refuses
        (provider / "Helpers.hf").write_text(
            helpers.replace(
                "=> value;",
                "{\n    let saved = value;\n    value = 0u32;\n    value = saved;\n    return saved;\n}",
            ),
            encoding="utf-8",
        )
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        with raises(HoldFastError) as write_restore:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )
        ensure("module 'Transfer.API': callable mutates parameter 'input'" in write_restore.exception.message,
               f"unexpected: {write_restore.exception}")

        # Widening export bound refuses unchanged client, then updated client passes
        (provider / "module.hf").write_text(
            api.replace("reads(input), writes(destination)", "writes(input, destination)"),
            encoding="utf-8",
        )
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        with raises(HoldFastError) as widened:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )
        ensure("module 'Client': callable mutates parameter 'input'" in widened.exception.message,
               f"unexpected: {widened.exception}")

        (consumer / "module.hf").write_text(
            client.replace("reads(input), writes(output)", "writes(input, output)"),
            encoding="utf-8",
        )
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        ok = release_effects.check_locked_release_effects(
            ROOT, workspace, lock, lower_modules=False, replay_rocq=True,
        )
        ensure(ok["rocq_axioms"] == [], f"unexpected axioms: {ok['rocq_axioms']}")


def _alias_disambiguation_and_closed_boundaries() -> None:
    with TemporaryDirectory(prefix="holdfast-re-alias-") as tmp:
        workspace = Path(tmp)
        helpers_src = (
            "module Transfer.Helpers;\n"
            "import Transfer.Left as Source;\n"
            "internal u32 Leaf() ~> calls(Source.Step) => Source.Step();\n"
            "internal u32 Forward() => Leaf();\n"
        )
        provider = release_effects._write_package(
            workspace,
            "transfer",
            "v1",
            {},
            {
                "Transfer.Left": ("Left.hf", "module Transfer.Left;\npublic u32 Step() ~> none => 1u32;\n"),
                "Transfer.Right": ("Right.hf", "module Transfer.Right;\npublic u32 Step() ~> none => 2u32;\n"),
                "Transfer.Helpers": ("Helpers.hf", helpers_src),
                "Transfer.API": (
                    "API.hf",
                    "module Transfer.API;\n"
                    "import Transfer.Left { Step as Allowed };\n"
                    "import Transfer.Helpers as Helpers;\n"
                    "public u32 Run() ~> calls(Allowed) => Helpers.Forward();\n",
                ),
            },
        )
        client_src = (
            "module Client;\n"
            "import Transfer.Left as Chosen;\n"
            "import Transfer.API as API;\n"
            "public u32 Run() ~> calls(Chosen.Step) => API.Run();\n"
        )
        consumer = release_effects._write_package(
            workspace,
            "client",
            "v1",
            {"transfer": "v1"},
            {"Client": ("module.hf", client_src)},
        )
        lock = workspace / "lock.json"
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        report = release_effects.check_locked_release_effects(
            ROOT, workspace, lock, lower_modules=False, replay_rocq=True,
        )
        corr = cast("dict[str, object]", report["effect_correspondence"])
        edges = cast("list[dict[str, object]]", corr["cross_module_call_targets"])
        ensure(
            any(
                e["caller_module"] == "Client"
                and e["target_module"] == "Transfer.Left"
                and e["target_declaration"] == "Step"
                for e in edges
            ),
            f"canonical Transfer.Left.Step target missing from {edges}",
        )

        # Same-spelled Step from Transfer.Right under alias Chosen must fail
        (consumer / "module.hf").write_text(
            client_src.replace("Transfer.Left", "Transfer.Right"),
            encoding="utf-8",
        )
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        with raises(HoldFastError) as wrong_target:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )
        ensure("transitively invokes 'Step'" in wrong_target.exception.message, f"unexpected: {wrong_target.exception}")

        # Out-of-package access to internal helper must fail
        (consumer / "module.hf").write_text(
            "module Client;\nimport Transfer.Helpers as Local;\n"
            "public u32 Run() ~> none => Local.Forward();\n",
            encoding="utf-8",
        )
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        with raises(HoldFastError) as priv_err:
            release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )
        ensure("cannot access private declaration 'Local.Forward'" in priv_err.exception.message, f"unexpected: {priv_err.exception}")

        # Restore valid client and verify unannotated recursive/indirect helper fails
        (consumer / "module.hf").write_text(client_src, encoding="utf-8")
        for extra in (
            "internal u32 Indirect(Fn() -> (Fn(u32 value) -> u32) factory) => (factory())(3u32);\n",
            "internal Nat Recur(Nat n, in Nat a, in Nat b) decreases n "
            "=> match (n) { 0 => a, Succ(k) => Recur(k, in b, in a), };\n",
        ):
            (provider / "Helpers.hf").write_text(helpers_src + extra, encoding="utf-8")
            packages.lock_package(ROOT, workspace, "client", "v1", lock)
            with raises(HoldFastError) as unclosed:
                release_effects.check_locked_release_effects(
                    ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
                )
            ensure(
                "needs explicit effects" in unclosed.exception.message,
                f"unexpected: {unclosed.exception}",
            )


def _checked_runtime_call_targets() -> None:
    provider_src = """module Transfer.Left;
public u32 Step(u32 value) ~> none => value;
public bool Guard() ~> none => true;
public record Counter(u32 Value) {
    public u32 Read() ~> reads(this) => Value;
    public Fn(u32 value) -> u32 Identity() ~> none => value => value;
}
"""
    client_src = """module Client;
import Transfer.Left { Step as Chosen, Guard, Counter };

private interface IDispose {
    Unit Dispose(in This value);
}
public record Handle(Nat Id);
public impl Handle : IDispose {
    public Unit Dispose(in Handle value) => ();
}
private Unit Clean() {
    using (let h = Handle(0)) { return; }
}

public u32 Indirect(Fn(u32 value) -> u32 Chosen, u32 value) ~> calls(Chosen)
    requires Guard()
    => Chosen(value);

private u32 Invoke(Fn(u32 value) -> u32 action) => action(3u32);
private u32 Forward(Fn(u32 value) -> u32 unused, Fn(u32 value) -> u32 selected) => Invoke(selected);
private u32 Logged(u32 value) ~> calls(Chosen) => Chosen(value);
private u32 UseNamed() => Forward(Chosen, Logged);
private u32 WrapNamed() => Invoke(value => Logged(value));
private u32 WrapParam(Fn(u32 n) -> u32 Chosen) => Invoke(value => Chosen(value));
private u32 WrapAlias() {
    let selected = Logged;
    let wrapped = (u32 value) => { return selected(value); };
    return wrapped(3u32);
}
public u32 IgnoreWrapped() ~> !calls(Logged) => Forward(value => Logged(value), Chosen);
private u32 UseLocal() {
    let identity = (u32 value) => value;
    return Invoke(identity);
}
public u32 ThroughAlias() ~> calls(Logged) => UseNamed();

public u32 Direct(u32 value) ~> none
    requires Guard()
{
    assert Guard();
    return Chosen(value);
}

public u32 Method(Counter counter) ~> none => counter.Read();
public u32 Returned(Counter counter, u32 value) ~> none {
    let identity = counter.Identity();
    return value;
}
private Nat Recur(Nat n) decreases n => match (n) { 0 => 0, Succ(k) => Recur(k), };
"""
    with TemporaryDirectory(prefix="holdfast-re-call-targets-") as tmp:
        workspace = Path(tmp)
        release_effects._write_package(
            workspace, "transfer", "v1", {}, {"Transfer.Left": ("Left.hf", provider_src)},
        )
        release_effects._write_package(
            workspace, "client", "v1", {"transfer": "v1"}, {"Client": ("module.hf", client_src)},
        )
        lock = workspace / "lock.json"
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        report = release_effects.check_locked_release_effects(
            ROOT, workspace, lock, lower_modules=False, replay_rocq=True,
        )
        corr = cast("dict[str, object]", report["effect_correspondence"])
        client = cast("dict[str, dict[str, object]]", corr["modules"])["Client"]
        declarations = {d["name"]: d for d in cast("list[dict[str, object]]", client["declarations"])}
        cleanup_targets = cast("list[dict[str, object]]", declarations["Clean"]["body_call_targets"])
        ensure([(edge["authored_callee"], edge["declaration"]) for edge in cleanup_targets] == [("using", "IDispose.Dispose")],
               f"implicit cleanup lost its checked dispatch target: {cleanup_targets}")
        ensure(declarations["Indirect"]["body_call_targets"] == [], "callback reported as an imported direct call")
        indirect_bound = declarations["Indirect"]["callback_effects"]
        ensure(indirect_bound == ["Chosen"],
               f"callback lost its parameter effect identity: {indirect_bound}")
        ensure(declarations["Invoke"]["callback_effects"] == ["action"]
               and declarations["Forward"]["callback_effects"] == ["selected"],
               "inference did not follow the invoked callback through forwarding")
        named_calls = cast("list[dict[str, object]]", declarations["UseNamed"]["calls"])
        ensure([target["declaration"] for target in named_calls] == ["Logged"], "lost the actual callback identity")
        wrapped_calls = cast("list[dict[str, object]]", declarations["WrapNamed"]["calls"])
        ensure(wrapped_calls == named_calls and declarations["WrapParam"]["callback_effects"] == ["Chosen"],
               "a forwarding lambda lost the declaration or shadowing parameter it calls")
        alias_targets = cast("list[dict[str, object]]", declarations["WrapAlias"]["body_call_targets"])
        ensure([(item["authored_callee"], item["declaration"]) for item in alias_targets] == [("wrapped", "Logged")],
               f"forwarded call must be charged at invocation: {alias_targets}")
        ignored_targets = cast("list[dict[str, object]]", declarations["IgnoreWrapped"]["body_call_targets"])
        ensure([item["declaration"] for item in ignored_targets] == ["Forward"],
               "constructing an unused lambda introduced a runtime call edge")
        ensure(declarations["UseLocal"]["calls"] == declarations["UseLocal"]["callback_effects"] == [],
               "invoking a checked pure local lambda added an effect")
        direct_targets = cast("list[dict[str, object]]", declarations["Direct"]["body_call_targets"])
        ensure(
            [(call["authored_callee"], call["module"], call["declaration"]) for call in direct_targets]
            == [("Chosen", "Transfer.Left", "Step")],
            f"unexpected runtime call targets: {direct_targets}",
        )
        method_targets = cast("list[dict[str, object]]", declarations["Method"]["body_call_targets"])
        ensure(
            [(call["authored_callee"], call["module"], call["declaration"]) for call in method_targets]
            == [("counter.Read", "Transfer.Left", "Counter.Read")],
            f"unexpected resolved method target: {method_targets}",
        )
        returned_targets = cast("list[dict[str, object]]", declarations["Returned"]["body_call_targets"])
        ensure(
            [(call["authored_callee"], call["declaration"]) for call in returned_targets]
            == [("counter.Identity", "Counter.Identity")],
            f"obtaining a function from a method must record its factory: {returned_targets}",
        )
        recursive_targets = cast("list[dict[str, object]]", declarations["Recur"]["body_call_targets"])
        ensure(declarations["Recur"]["effect_mode"] == "inferred" and not declarations["Recur"]["calls"],
               "a pure self-call must retain an empty inferred effect bound")
        ensure(
            [(call["authored_callee"], call["module"], call["declaration"]) for call in recursive_targets]
            == [("Recur", "Client", "Recur")],
            f"unexpected checked recursive target: {recursive_targets}",
        )
        edges = cast("list[dict[str, object]]", corr["cross_module_call_targets"])
        ensure(
            [(e["caller_declaration"], e["target_declaration"], e["via"]) for e in edges]
            == [("Logged", "Step", "effect_bound"), ("Logged", "Step", "body_call"),
                ("WrapAlias", "Step", "effect_bound"),
                ("Direct", "Step", "body_call"), ("Method", "Counter.Read", "body_call"),
                ("Returned", "Counter.Identity", "body_call")],
            f"unexpected cross-module call evidence: {edges}",
        )


def _standalone_sync_lowering_correspondence() -> None:
    standalone = """module StandaloneSync;
private u32 Inspect(ref u32 value) => value;
private Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
public bool CopyValue(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Inspect(ref input);
    Store(ref destination, observed);
    return true;
}
"""
    with TemporaryDirectory(prefix="holdfast-re-sync-") as tmp:
        workspace = Path(tmp)
        release_effects._write_package(
            workspace,
            "standalone",
            "v1",
            {},
            {"StandaloneSync": ("module.hf", standalone)},
        )
        lock = workspace / "lock.json"
        packages.lock_package(ROOT, workspace, "standalone", "v1", lock)
        report = release_effects.check_locked_release_effects(
            ROOT, workspace, lock, lower_modules=True, replay_rocq=True,
        )
        corr = cast("dict[str, object]", report["effect_correspondence"])
        mod = cast("dict[str, dict[str, object]]", corr["modules"])["StandaloneSync"]
        ensure(mod["lowering_scope"] == "standalone-sync-c11", f"unexpected scope: {mod}")
        ensure(isinstance(mod["lowered_c_sha256"], str) and len(mod["lowered_c_sha256"]) == 64, "missing C digest")
        ensure(isinstance(mod["source_map_sha256"], str) and len(mod["source_map_sha256"]) == 64, "missing map digest")
        resolved = cast("list[dict[str, object]]", mod["resolved_calls"])
        ensure(
            {(c["caller"], c["callee"]) for c in resolved} == {("CopyValue", "Store")},
            f"unexpected resolved calls: {resolved}",
        )
        copy_decl = next(
            d for d in cast("list[dict[str, object]]", mod["declarations"]) if d["name"] == "CopyValue"
        )
        body_targets = {
            cast("str", t["declaration"]) for t in cast("list[dict[str, object]]", copy_decl["body_call_targets"])
        }
        ensure(body_targets == {"Inspect", "Store"}, f"unexpected body call targets: {body_targets}")

        # Verify lowered C executes cleanly and agrees with direct sync_lowering output
        _, _, outputs = packages.checked_modules(ROOT, workspace, lock)
        checked = outputs["StandaloneSync"]
        lowered = sync_lowering.lower_module(standalone.encode("utf-8"), json.loads(checked.syntax), checked=checked)
        ensure(
            lowered.receipt["lowered_c_sha256"] == mod["lowered_c_sha256"],
            "lowered C digest mismatch between lower_module and effect_correspondence",
        )
        c_res = sync_lowering.verify_lowered_c(
            lowered,
            """#include <stdio.h>
int main(void) {
    unsigned int a = 77U, b = 0U;
    int r = CopyValue(&a, &b);
    printf("%d,%u,%u\\n", r, a, b);
    return 0;
}
""",
        )
        ensure(c_res["stdout"] == "1,77,77\n", f"unexpected lowered C output: {c_res['stdout']!r}")


def _qualify_release_effects_end_to_end() -> None:
    lowered: list[sync_lowering.LoweredModule] = []
    lower = sync_lowering.lower_module

    def record_lowering(source: bytes | SourceIndex, parsed: object, *,
                        checked: CheckedElaboration | None = None) -> sync_lowering.LoweredModule:
        result = lower(source, parsed, checked=checked)
        if result.module_name == "StandaloneRelease":
            lowered.append(result)
        return result

    with (
        patch.object(sync_lowering, "lower_module", side_effect=record_lowering),
        patch.object(sync_lowering, "verify_lowered_c", wraps=sync_lowering.verify_lowered_c) as execute,
    ):
        report = release_effects.qualify_release_effects(ROOT, replay_rocq=True)
    ensure(len(lowered) == 1 and execute.call_args.args[0] is lowered[0],
           "standalone release must execute the exact lowering used for its receipt")
    ensure(report["schema"] == 1 and report["item"] == "Q25ey", f"unexpected header: {report}")
    ensure(report["accepted"] is True and report["rocq_verified"] is True, f"qualification failed: {report}")
    rocq = cast("dict[str, object]", report["rocq"])
    ensure(rocq["theorem_count"] == 8 and rocq["axioms"] == [], f"unexpected rocq report: {rocq}")
    ensure("pending_external_producers" in report, "missing pending_external_producers")
    refusals = cast("dict[str, object]", report["refusals"])
    ensure("stale release effect receipt" in str(refusals["stale_receipt"]), f"unexpected refusals: {refusals}")
    copy = cast("dict[str, object]", report["copy_service"])
    frontend = cast("dict[str, object]", copy["source_package"])
    ensure(frontend["source_sha256"] == sha256_bytes((ROOT / "examples/copy_service.hf").read_bytes()),
           "effect evidence must bind the independently selected, full service")
    exports = cast("dict[str, dict[str, object]]", copy["export_footprints"])
    ensure(len(exports) == 13 and exports["Take"]["reads"] == ["staging"], "incomplete copy-service export inventory")
    ensure(cast("int", copy["resolved_call_count"]) > 0, "missing checked C-mapped copy-service calls")
    witness = cast("dict[str, object]", copy["call_witness"])
    ensure(witness["rocq_replayed"] is True and witness["theorems"] == [
        "Forward_effect_correspondence", "Receive_effect_correspondence",
    ], "both effect substitutions must replay through Rocq")
    neighbors = cast("dict[str, str]", copy["refusals"])
    ensure("explicit effects clause" in neighbors["omitted"] and "mutates parameter 'buffer'" in neighbors["narrowed"],
           "neighboring package failed outside its intended export or write boundary")
    development = release_effects.qualify_release_effects(ROOT, replay_rocq=False)
    dev_copy = cast("dict[str, object]", development["copy_service"])
    dev_witness = cast("dict[str, object]", dev_copy["call_witness"])
    ensure(development["accepted"] is False and development["rocq_verified"] is False
           and dev_witness["rocq_replayed"] is False, "development-only evidence qualified release effects")
    ensure(dev_copy["source_package"] == frontend and dev_copy["export_footprints"] == exports
           and dev_copy["refusals"] == neighbors and dev_witness["theorems"] == witness["theorems"],
           "skipped replay lost development evidence")


def cases() -> list[Case]:
    return [
        Case("release_effects.v satisfies minimal CIC profile and theorem inventory", _host_rocq_profile_check),
        Case("Rocq ReleaseEffects proofs under minimal CIC and rocqchk", _rocq_release_effects_proofs, lane="toolchain"),
        Case("release bundle binds replayed inputs and survives refused export bounds", _omitted_export_bound_refused, lane="toolchain"),
        Case("release bounds cover runtime implementations of exported interfaces", _runtime_interface_export_bounds,
             lane="toolchain"),
        Case("locked helper refactor preserves opaque client and invalidates stale lock", _helper_refactor_and_stale_lock, lane="toolchain"),
        Case("write-and-restore on reads-only and widened export bound refuse", _write_restore_and_widened_bound, lane="toolchain"),
        Case("alias disambiguation, internal boundary, and unclosed helper refusals", _alias_disambiguation_and_closed_boundaries, lane="toolchain"),
        Case("call edges use checked runtime resolution across shadowed imports and contracts", _checked_runtime_call_targets, lane="toolchain"),
        Case("standalone synchronous release module lowers to C11 and binds digests", _standalone_sync_lowering_correspondence, lane="toolchain"),
        Case("Q25em/Q25ey end-to-end release effects qualification suite", _qualify_release_effects_end_to_end, lane="toolchain"),
    ]
