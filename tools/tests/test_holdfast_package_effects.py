# SPDX-License-Identifier: Apache-2.0
"""Replay an importing client's effect check through a locked package upgrade."""

import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packages import _write
from toolchain import (
    elaborate,
    mathematical_authoring,
    packages,
    parser,
    release_effects,
    rocq_cache,
)
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True

ROOT = TOOLS.parent
DIRECT = """module Transfer.API;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    destination = input;
    return true;
}
public bool ReadSpan(ref Span<byte> input) ~> reads(input) => input.CanRead;
"""
HELPERS = """module Transfer.Helpers;
internal u32 Inspect(ref u32 value) => value;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
internal bool InspectSpan(ref Span<byte> input) => input.CanRead;
"""
REFACTORED = """module Transfer.API;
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
CLIENT = """module Client;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    ~> reads(input), writes(output)
    => API.Copy(ref input, ref output);
public bool ObserveSpan(ref Span<byte> input) ~> reads(input) => API.ReadSpan(ref input);
"""


def _replay_gallina(gallina: str, consumer: str, *, batch: rocq_cache.BatchChecker | None = None) -> None:
    rocq_cache.replay_gallina(
        "Consumer",
        gallina,
        consumer,
        expected_reports=1,
        separator="",
        batch=batch,
    )


def _replay_opaque(gallina: str, *, batch: rocq_cache.BatchChecker | None = None) -> None:
    [provider] = re.findall(r"^Definition (\w+_Copy) :", gallina, re.MULTILINE)
    [client] = re.findall(r"^Definition (\w+_Observe) :", gallina, re.MULTILINE)
    [postcondition] = re.findall(r"^Definition (\w+_Copy_ensures_0)\b", gallina, re.MULTILINE)
    [span_post] = re.findall(r"^Definition (\w+_ObserveSpan_post_input) :", gallina, re.MULTILINE)
    [restored] = re.findall(r"^Definition \w+_ReadSpan_restores_0_Length : (.*) :=", gallina, re.MULTILINE)
    ensure(restored.count("_ReadSpan_post_input ") == 1, "the restored length must refer to the original input")
    [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    ensure(f"Opaque {provider}." in gallina, "the client could unfold its provider")
    _replay_gallina(gallina, f"""
Example copied input output : {module}.{client} input output = true :=
  {module}.{postcondition} input output.
Print Assumptions copied.
Example span_preserved input : {module}.{span_post} input = input := eq_refl.
""", batch=batch)


def _locked_refactor() -> None:
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        provider = _write(workspace, "transfer", "v1", {}, "Transfer.API")
        consumer = _write(workspace, "client", "v1", {"transfer": "v1"}, "Client")
        manifest = provider / packages.MANIFEST
        manifest.write_text(manifest.read_text(encoding="utf-8").replace(
            '"Transfer.API" = "module.hf"', '"Transfer.API" = "module.hf"\n"Transfer.Helpers" = "Helpers.hf"'),
            encoding="utf-8")
        api, helpers, client = provider / "module.hf", provider / "Helpers.hf", consumer / "module.hf"
        for path, source in ((api, DIRECT), (helpers, HELPERS), (client, CLIENT)):
            path.write_text(source, encoding="utf-8")
        lock, output = workspace / "lock.json", workspace / "bundle.json"

        def relock() -> None:
            with parser.cached_build(ROOT) as compiled:
                client.write_bytes(mathematical_authoring.format_syntax(compiled, client.read_bytes()))
            packages.lock_package(ROOT, workspace, "client", "v1", lock)

        def build() -> bytes:
            packages.build_package(ROOT, workspace, lock, output)
            return output.read_bytes()

        batch = rocq_cache.BatchChecker(prefix="holdfast-package-effects-")
        try:
            relock()
            initial = build()
            _replay_opaque(json.loads(initial)["modules"]["Client"], batch=batch)
            api.write_text(REFACTORED, encoding="utf-8")
            with raises(ValueError) as stale:
                build()
            ensure("stale package lock" in str(stale.exception) and output.read_bytes() == initial,
                   "the private helper refactor reused the old lock or replaced its retained bundle")

            relock()
            refactored = build()
            ensure(json.loads(refactored)["lock_sha256"] != json.loads(initial)["lock_sha256"],
                   "the refactored package bundle did not bind fresh inputs")
            _replay_opaque(json.loads(refactored)["modules"]["Client"], batch=batch)

            def refuse(source_module: str, message: str) -> None:
                relock()
                with raises(HoldFastError) as refused:
                    build()
                ensure(f"module '{source_module}'" in refused.exception.message and message in refused.exception.message,
                       f"expected {message!r} from {source_module}: {refused.exception}")
                ensure(output.read_bytes() == refactored, "a refused package replaced the retained bundle")

            api.write_text(REFACTORED.replace("reads(input), writes(destination)", "writes(destination)"), encoding="utf-8")
            refuse("Transfer.API", "reads parameter 'input'")
            api.write_text(REFACTORED, encoding="utf-8")
            helpers.write_text(HELPERS.replace("=> value;", """{
        let saved = value;
        value = 0u32;
        value = saved;
        return saved;
    }"""), encoding="utf-8")
            refuse("Transfer.API", "mutates parameter 'input'")

            api.write_text(REFACTORED.replace("reads(input), writes(destination)", "writes(input, destination)"),
                           encoding="utf-8")
            refuse("Client", "mutates parameter 'input'")
            client.write_text(CLIENT.replace("reads(input), writes(output)", "writes(input, output)"), encoding="utf-8")
            relock()
            _replay_opaque(json.loads(build())["modules"]["Client"], batch=batch)

            refactored = output.read_bytes()
            client.write_text("""module Client;
import Transfer.Helpers as Local;
public u32 Observe(ref u32 input) ~> reads(input) => Local.Inspect(ref input);
""", encoding="utf-8")
            refuse("Client", "cannot access private declaration 'Local.Inspect'")
            batch.verify_all()
        finally:
            batch.close()


def _locked_named_effects() -> None:
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        provider = _write(workspace, "transfer", "v1", {}, "Transfer.API")
        consumer = _write(workspace, "client", "v1", {"transfer": "v1"}, "Client")
        manifest = provider / packages.MANIFEST
        manifest.write_text(manifest.read_text(encoding="utf-8").replace(
            '"Transfer.API" = "module.hf"', '"Transfer.API" = "module.hf"\n'
            '"Transfer.Left" = "Left.hf"\n"Transfer.Right" = "Right.hf"\n"Transfer.Helpers" = "Helpers.hf"'),
            encoding="utf-8")
        for name, value in (("Left", 1), ("Right", 2)):
            (provider / f"{name}.hf").write_text(
                f"module Transfer.{name};\npublic u32 Step() ~> none => {value}u32;\n", encoding="utf-8")
        helpers = provider / "Helpers.hf"
        sources = """module Transfer.Helpers;
import Transfer.Left as Source;
internal u32 Leaf() ~> calls(Source.Step) => Source.Step();
internal u32 Forward() => Leaf();
"""
        helpers.write_text(sources, encoding="utf-8")
        (provider / "module.hf").write_text("""module Transfer.API;
import Transfer.Left { Step as Allowed };
import Transfer.Helpers as Helpers;
public u32 Run() ~> calls(Allowed) => Helpers.Forward();
""", encoding="utf-8")
        client = consumer / "module.hf"
        source = """module Client;
import Transfer.Left as Chosen;
import Transfer.API as API;
public u32 Run() ~> calls(Chosen.Step) => API.Run();
"""
        client.write_text(source, encoding="utf-8")
        lock = workspace / "lock.json"

        def build() -> None:
            with parser.cached_build(ROOT) as compiled:
                client.write_bytes(mathematical_authoring.format_syntax(compiled, client.read_bytes()))
            packages.lock_package(ROOT, workspace, "client", "v1", lock)
            packages.build_package(ROOT, workspace, lock, None)

        build()
        client.write_text(source.replace("Transfer.Left", "Transfer.Right"), encoding="utf-8")
        with raises(HoldFastError) as wrong_target:
            build()
        ensure("module 'Client': callable transitively invokes 'Step'" in wrong_target.exception.message,
               f"a same-spelled callable from another module covered the bound: {wrong_target.exception}")

        client.write_text(source, encoding="utf-8")
        for unresolved in (
            "internal u32 Indirect(Fn() -> (Fn(u32 value) -> u32) factory) => (factory())(3u32);\n",
            "internal Nat Recur(Nat n, in Nat a, in Nat b) decreases n "
            "=> match (n) { 0 => a, Succ(k) => Recur(k, in b, in a), };\n",
        ):
            helpers.write_text(sources + unresolved, encoding="utf-8")
            with raises(HoldFastError) as missing:
                build()
            ensure("needs explicit effects" in missing.exception.message,
                   f"the call missed the closed inference boundary: {missing.exception}")

        initializer = """internal Unit Initialize(out u32 output) ~> writes(output) {
    output = 9u32;
    return;
}
"""
        call = """public Unit Fill(out u32 output) ~> writes(output) {
    Helpers.Initialize(out output);
    return;
}
"""
        api = provider / "module.hf"
        api.write_text(api.read_text(encoding="utf-8") + call, encoding="utf-8")
        helpers.write_text(sources + initializer, encoding="utf-8")
        build()
        helpers.write_text(sources + initializer.replace("~> writes(output)", "~> none"), encoding="utf-8")
        with raises(HoldFastError) as missing_write:
            build()
        ensure("module 'Transfer.Helpers': callable mutates parameter 'output'" in missing_write.exception.message,
               f"an initializer passed with an empty write bound: {missing_write.exception}")


def _record_method_effect_targets() -> None:
    fields = b"""module FieldEffects;
public record Runner(Fn(u32 value) -> u32 Apply) {
    public u32 Run() ~> reads(this), calls(Apply) => Apply(0u32);
    public u32 Forward() ~> reads(this), calls(Apply) => this.Run();
}
"""
    parameters = b"""module ParameterEffects;
public record Runner(u32 Value) {
    public u32 Run(u32 seed, Fn(u32 value) -> u32 callback) ~> calls(callback) => callback(seed);
}
public u32 Forward(Runner runner, Fn(u32 value) -> u32 action) ~> calls(action) => runner.Run(0u32, action);
"""
    with parser.cached_build(ROOT) as compiled:
        def check(source: bytes) -> None:
            elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))

        check(fields)
        with raises(HoldFastError) as field:
            check(fields + b"public u32 Invoke(Runner runner) ~> none => runner.Run();\n")
        ensure("transitively invokes 'runner.Apply'" in field.exception.message,
               f"a projected callable missed its effect diagnostic: {field.exception}")

        check(parameters)
        with raises(HoldFastError) as parameter:
            check(parameters.replace(b"calls(action)", b"none"))
        ensure("transitively invokes 'action'" in parameter.exception.message,
               f"the record method's callback effect missed the actual argument: {parameter.exception}")

        with raises(HoldFastError) as partial:
            check(parameters + b"""
public definition Fn(Fn(u32 value) -> u32 callback) -> u32 Partial(Runner runner)
    ~> none => runner.Run(0u32);
""")
        ensure("partial application" in partial.exception.message,
               f"an unapplied method callback missed the closed signature refusal: {partial.exception}")

        factory = b"""module ReturnedEffects;
public record Runner(Fn(u32 value) -> u32 Callback) {
    public Fn(u32 value) -> u32 Get() ~> reads(this) => Callback;
}
"""
        for effects in (b"", b" ~> none"):
            with raises(HoldFastError) as returned:
                check(factory + b"private u32 Invoke(Runner runner)" + effects + b" => (runner.Get())(0u32);\n")
            ensure("invocation of a returned callable" in returned.exception.message,
                   f"the returned callback escaped its caller's effect check: {returned.exception}")


def _inferred_method_footprints() -> None:
    source = """module MethodInference;
public record Counter(byte Value) {
    public view Data = Value;
    private Unit Update(ref this.Data, in byte delta) {
        this.Value = this.Value.WrappingAdd(delta);
        return ();
    }
    private byte Run(byte seed, Fn(byte input) -> byte callback) => callback(seed);
}
public record Runner(Fn(byte input) -> byte Callback) {
    private byte Fire() => Callback(0u8);
}
private byte ApplyBoth(Runner left, Runner right) {
    left.Fire();
    return right.Fire();
}
private byte Forward(ref Counter counter, in byte delta, Fn(byte input) -> byte action) {
    counter.Update(in delta);
    return counter.Run(0u8, action);
}
public byte Use(ref Counter counter, in byte delta, Fn(byte input) -> byte action)
    ~> writes(counter), reads(delta), calls(action)
    => Forward(ref counter, in delta, action);
"""
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        package = _write(workspace, "app", "v1", {}, "MethodInference")
        module = package / "module.hf"
        lock = workspace / "lock.json"

        def check(program: str) -> dict[str, object]:
            module.write_text(program, encoding="utf-8")
            packages.lock_package(ROOT, workspace, "app", "v1", lock)
            return release_effects.check_locked_release_effects(
                ROOT, workspace, lock, lower_modules=False, replay_rocq=False,
            )

        report = check(source)
        correspondence = cast("dict[str, object]", report["effect_correspondence"])
        methods = cast("dict[str, dict[str, object]]", correspondence["modules"])["MethodInference"]
        declarations = {entry["name"]: entry for entry in cast("list[dict[str, object]]", methods["declarations"])}
        for name, reads, writes, calls in (
            ("Counter.Update", ["delta", "this"], ["this"], []),
            ("Counter.Run", [], [], ["callback"]),
            ("Forward", ["counter", "delta"], ["counter"], ["action"]),
        ):
            entry = declarations[name]
            ensure(entry["effect_mode"] == "inferred" and entry["tracked"] is True, f"missing inferred summary for {name}")
            ensure((entry["reads"], entry["writes"], entry["callback_effects"]) == (reads, writes, calls),
                   f"wrong inferred footprint for {name}: {entry}")
        for name, expected_paths in (("Runner.Fire", ["this.Callback"]), ("ApplyBoth", ["left.Callback", "right.Callback"])):
            paths = [call["name"] for call in cast("list[dict[str, object]]", declarations[name]["calls"])]
            ensure(paths == expected_paths, f"projected callback receiver identity lost in {name}: {paths}")
        for bound, message in (
            ("reads(counter), reads(delta), calls(action)", "mutates parameter 'counter'"),
            ("writes(counter), reads(delta)", "invokes 'action'"),
        ):
            with raises(HoldFastError) as refused:
                check(source.replace("writes(counter), reads(delta), calls(action)", bound))
            ensure(message in refused.exception.message, f"method effect escaped a caller's bound: {refused.exception}")


def _locked_record_receiver_read() -> None:
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        provider = _write(workspace, "provider", "v1", {}, "Provider") / "module.hf"
        client = _write(workspace, "client", "v1", {"provider": "v1"}, "Client") / "module.hf"
        source = """module Provider;
public record Counter(u32 Value) {
    public u32 Peek() ~> reads(this) => Value;
    public u32 DefaultValue() ~> none => 0u32;
    public bool Observe() ~> reads(this)
        ensures result == true
    {
        this.Peek();
        return true;
    }
    public bool Ignore() ~> none {
        this.DefaultValue();
        return true;
    }
}
"""
        provider.write_text(source, encoding="utf-8")
        client_source = """module Client;
import Provider as API;
public bool Inspect(in API.Counter counter) ~> reads(counter) => counter.Observe();
public record Watcher(API.Counter Counter) {
    public bool Check() ~> reads(this) {
        this.Counter.Observe();
        return true;
    }
}
"""
        client.write_text(client_source, encoding="utf-8")
        lock, output = workspace / "lock.json", workspace / "bundle.json"

        def build() -> None:
            with parser.cached_build(ROOT) as compiled:
                client.write_bytes(mathematical_authoring.format_syntax(compiled, client.read_bytes()))
            packages.lock_package(ROOT, workspace, "client", "v1", lock)
            packages.build_package(ROOT, workspace, lock, output)

        build()
        retained = output.read_bytes()
        gallina = json.loads(retained)["modules"]["Client"]
        [method] = re.findall(r"^Definition (\w+_Counter_Observe) :", gallina, re.MULTILINE)
        [client_definition] = re.findall(r"^Definition (\w+_Inspect) :", gallina, re.MULTILINE)
        [postcondition] = re.findall(r"^Definition (\w+_Counter_Observe_ensures_0)\b", gallina, re.MULTILINE)
        [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
        ensure(f"Opaque {method}." in gallina, "the client could unfold its provider method")
        _replay_gallina(gallina, f"""
Example observed counter : {module}.{client_definition} counter = true :=
  {module}.{postcondition} counter tt.
Print Assumptions observed.
""")
        for path, original, method_name, module_name in (
            (provider, source, "Observe", "Provider"),
            (client, client_source, "Check", "Client"),
        ):
            lacking_bound = original.replace(f"{method_name}() ~> reads(this)", f"{method_name}() ~> none")
            path.write_text(lacking_bound, encoding="utf-8")
            with raises(HoldFastError) as missing_read:
                build()
            ensure(f"module '{module_name}': callable reads parameter 'this'" in missing_read.exception.message,
                   f"a discarded method call missed its receiver read: {missing_read.exception}")
            ensure(output.read_bytes() == retained, "a refused receiver effect replaced the retained bundle")
            path.write_text(original, encoding="utf-8")


def _record_default_bounds() -> None:
    provider_source = """module Provider;
import Raw as R;
public record Device(u32 Value) ~> R.IO {
    private u32 Constant() => 0u32;
    public u32 ThroughHelper() ~> none => this.Constant();
    public u32 Get() => 0u32;
    public u32 Peek() ~> reads(this) => Value;
}
public record Empty() ~> none {
    public u32 Zero() => 0u32;
}
public record Gauge(byte Value) ~> reads(this) {
    private byte Constant() => 0u8;
    public byte Get() => Value;
    public byte Peek() => this.Value;
    public byte Zero() ~> none => this.Constant();
}
public record Counter(byte Value) ~> writes(this) {
    public view Data = Value;
    public Unit Set(ref this.Data, byte value) { this.Value = value; return (); }
    public byte Get(in this.Data) ~> reads(this) => this.Value;
    private byte Read(ref this.Data) => this.Value;
}
private u32 Read(in u32 value) => value;
"""
    client_source = """module Client;
import Provider as P;
import Raw as R;
public u32 Run(in P.Device device) ~> R.IO => device.Get();
public byte Inspect(in P.Gauge gauge) ~> reads(gauge) => gauge.Peek();
public Unit Store(ref P.Counter counter, byte value) ~> writes(counter) => counter.Set(value);
"""
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        raw = _write(workspace, "raw", "v1", {}, "Raw") / "module.hf"
        raw.write_text("module Raw; public u32 Tick() ~> none => 1u32; public effect IO = calls(Tick);",
                       encoding="utf-8")
        package = _write(workspace, "provider", "v1", {"raw": "v1"}, "Provider")
        provider = package / "module.hf"
        client = _write(workspace, "client", "v1", {"provider": "v1", "raw": "v1"}, "Client") / "module.hf"
        lock = workspace / "lock.json"

        def check(source: str = provider_source, consumer: str = client_source) -> dict[str, object]:
            provider.write_text(source, encoding="utf-8")
            client.write_text(consumer, encoding="utf-8")
            packages.lock_package(ROOT, workspace, "client", "v1", lock)
            return release_effects.check_locked_release_effects(ROOT, workspace, lock, lower_modules=False, replay_rocq=False)

        report = check()
        modules = cast("dict[str, dict[str, object]]", cast("dict[str, object]", report["effect_correspondence"])["modules"])
        decls = {entry["name"]: entry for entry in cast("list[dict[str, object]]", modules["Provider"]["declarations"])}
        get = decls["Device.Get"]
        start, end = cast("list[int]", get["record_default_span"])
        ensure(get["effect_mode"] == "inherited" and provider.read_bytes()[start:end] == b"~> R.IO",
               "missing inherited contract or source location")
        [target] = cast("list[dict[str, object]]", get["calls"])
        ensure(target["module"] == "Raw" and target["declaration"] == "Tick"
               and target["package_instance"] == modules["Raw"]["package_instance"], "default lost its locked target")
        constant = decls["Device.Constant"]
        ensure(constant["effect_mode"] == "inferred" and constant["calls"] == [] and "record_default_span" in constant,
               "unused default calls widened a private method")
        ensure(decls["Device.Peek"]["effect_mode"] == "explicit" and decls["Device.Peek"]["reads"] == ["this"]
               and "record_default_span" not in decls["Device.Peek"], "method override did not replace the default")
        ensure(decls["Empty.Zero"]["effect_mode"] == "inherited" and decls["Empty.Zero"]["calls"] == []
               and decls["Read"]["effect_mode"] == "inferred" and decls["Read"]["reads"] == ["value"],
               "empty bound or unrelated inference differed")
        for name in ("Gauge.Get", "Gauge.Peek"):
            ensure(decls[name]["effect_mode"] == "inherited" and decls[name]["reads"] == ["this"],
                   f"missing receiver read on {name}")
        ensure(decls["Gauge.Constant"]["effect_mode"] == "inferred" and decls["Gauge.Constant"]["reads"] == [],
               "receiver default widened the private constant method")
        ensure(decls["Counter.Set"]["effect_mode"] == "inherited" and decls["Counter.Set"]["writes"] == ["this"],
               "mutable receiver default lost its write")
        ensure(decls["Counter.Read"]["effect_mode"] == "inferred" and decls["Counter.Read"]["reads"] == ["this"]
               and decls["Counter.Read"]["writes"] == [], "private read inherited an unused write")

        for source, consumer, message in (
            (provider_source, client_source.replace("~> R.IO", "~> none"), "transitively invokes 'Tick'"),
            (provider_source.replace("Constant() => 0u32", "Constant() => Value"), client_source, "reads parameter 'this'"),
            (provider_source.replace("Get() => 0u32", "Get() => Value"), client_source, "reads parameter 'this'"),
            (provider_source + "private record Unused() ~> Missing;", client_source, "unknown effect set"),
            (provider_source + "private record Unused() ~> reads(x);", client_source, "unknown parameter 'x'"),
            (provider_source + "private record Unused() ~> none ~> none;", client_source, "only one default"),
            (provider_source.replace("Gauge(byte Value) ~> reads(this)", "Gauge(byte Value) ~> writes(this)"),
             client_source, "needs a ref receiver view"),
            (provider_source.replace("Get(in this.Data) ~> reads(this)", "Get(in this.Data)"),
             client_source, "needs a ref receiver view"),
            (provider_source.replace("Counter(byte Value) ~> writes(this)", "Counter(byte Value) ~> reads(this)"),
             client_source, "mutates parameter 'this'"),
            (provider_source, client_source.replace("~> reads(gauge)", "~> none"), "reads parameter 'gauge'"),
            (provider_source, client_source.replace("~> writes(counter)", "~> reads(counter)"), "mutates parameter 'counter'"),
            (provider_source, client_source.replace("ref P.Counter", "in P.Counter").replace("writes(counter)", "reads(counter)"),
             "read-only 'in' parameter 'counter'"),
        ):
            with raises(HoldFastError) as refused:
                check(source, consumer)
            ensure(message in refused.exception.message, f"default bound missed {message!r}: {refused.exception}")

        manifest = package / packages.MANIFEST
        with manifest.open("a", encoding="utf-8") as handle:
            handle.write('\n[policy]\nforbid_effects = ["Raw.IO"]\n')
        with raises(HoldFastError) as forbidden:
            check()
        ensure("Device.Get" in forbidden.exception.message and "forbidden by package policy" in forbidden.exception.message,
               f"record default escaped package policy: {forbidden.exception}")


def _forwarded_loan_reads() -> None:
    source = b"""module ForwardLoans;
private Nat Ignore(in Nat a, ref Nat b) => 0;
private Nat ByValue(Nat value) => 1;
private Nat Forward(in Nat a, ref Nat b) => Ignore(in a, ref b);
public Nat Run(in Nat a, ref Nat b) ~> none {
    effect (!reads(a, b)) { return Forward(in a, ref b); }
}
"""
    with parser.cached_build(ROOT) as compiled:
        elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        for before, after, expected in (
            (b"=> 0;", b"=> a;", "reads 'a'"),
            (b"=> 0;", b"=> b;", "reads 'b'"),
            (b"=> Ignore(in a, ref b);", b"{ Ignore(in a, ref b); return b; }", "reads 'b'"),
            (b"return Forward(in a, ref b);", b"Forward(in a, ref b); return a;", "reads 'a'"),
            (b"=> Ignore(in a, ref b);", b"=> ByValue(b);", "reads 'b'"),
        ):
            changed = source.replace(before, after)
            with raises(HoldFastError) as actual:
                elaborate.elaborate(changed, parser.parse_source(compiled, changed, surface=True))
            ensure(expected in actual.exception.message, f"a real read escaped the forwarder: {actual.exception}")


def _unread_record_receiver() -> None:
    source = b"""module UnreadReceiver;
public record Counter(Nat Value) {
    private Nat Default() => 7;
}
private Nat Forward(in Counter counter) => counter.Default();
public Nat Run(ref Counter counter) ~> none {
    effect (!reads(counter)) {
        counter.Default();
        return Forward(in counter);
    }
}
"""
    with parser.cached_build(ROOT) as compiled:
        def check(program: bytes) -> None:
            elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True))

        check(source)
        for program in (source.replace(b"=> 7;", b"=> Value;"),
                        source.replace(b"return Forward(in counter);", b"return counter.Value;")):
            with raises(HoldFastError) as refused:
                check(program)
            ensure("reads 'counter'" in refused.exception.message, f"missed receiver read: {refused.exception}")


def cases() -> list[Case]:
    return [Case("locked internal effect refactor preserves an opaque importing proof", _locked_refactor,
                 lane="toolchain"),
            Case("locked named effects follow resolved callable identities across aliases", _locked_named_effects,
                 lane="toolchain"),
            Case("record methods resolve callable field and argument effects", _record_method_effect_targets,
                 lane="toolchain"),
            Case("inferred record methods preserve receiver, argument and callback footprints", _inferred_method_footprints,
                 lane="toolchain"),
            Case("locked record effects retain receiver reads when discarding results", _locked_record_receiver_read,
                 lane="toolchain"),
            Case("record defaults bound methods and publish their locked effect identities", _record_default_bounds,
                 lane="toolchain"),
            Case("forwarding an unused loan preserves an empty footprint", _forwarded_loan_reads, lane="toolchain"),
            Case("an unread record receiver preserves an empty footprint", _unread_record_receiver, lane="toolchain")]
