# SPDX-License-Identifier: Apache-2.0
"""Compare [Playground](../../docs/tooling/playground.md) behavior with pure and mathematical checking."""

import hashlib
import json
from collections.abc import Iterator
from dataclasses import dataclass, replace
from itertools import product

from tests.harness import TOOLS, Case, ensure
from tests.playground_runtime import run_playground_script
from toolchain import HoldFastError, ValueType, check_source, evaluate, mathematical, parser

_HEADER = "module Cross_Check;\r\n// source coordinates \U0001f680\r\n"
_NATS = ("0, 0", "1, 3", "4, 4", "17, 5", "9_007_199_254_740_993, 2")


@dataclass(frozen=True)
class _Probe:
    source: str
    expression: str = ""
    value_type: ValueType = "Nat"
    refusal: str | None = None
    expected: str | None = None


def _function(result: ValueType, expression: str, inputs: tuple[str, ...] = _NATS,
              parameter: ValueType = "Nat") -> Iterator[_Probe]:
    source = _HEADER + f"public {result} F({parameter} x, {parameter} y) {expression}"
    yield _Probe(source)
    for arguments in inputs:
        yield _Probe(source, f"F({arguments})", result)


def _operators() -> Iterator[_Probe]:
    for op in ("+", "*"):
        yield from _function("Nat", f"=> x {op} y;")
    for op in ("==", "!=", "<", "<=", ">", ">="):
        yield from _function("bool", f"=> x {op} y;")
    pairs = tuple(f"{x}, {y}" for x, y in product(("true", "false"), repeat=2))
    for op in ("==", "!=", "&&", "||"):
        yield from _function("bool", f"=> !x {op} y;", pairs, "bool")
    yield from _function("Nat", "=> Nat.SaturatingSub(x, y);")
    for op, guard, wrong in (("-", "x >= y", "x <= y"), ("/", "y != 0", "x != 0"), ("%", "0 < y", "0 < x")):
        body = f"{{ let safe = {guard}; if (!safe) {{ return 0; }} else {{ return x {op} y; }} }}"
        yield from _function("Nat", body)
        yield _Probe(_HEADER + "public Nat F(Nat x, Nat y) " + body.replace(guard, wrong), refusal="type")
    yield from _function("bool", "=> x >= y && x - y > 0;")
    yield from _function("bool", "=> y == 0 || x % y < y;")
    yield from _function("Nat", "=> (x + 1) / (y + 1);")


def _calls() -> Iterator[_Probe]:
    source = (_HEADER + "public const Nat Twice(Nat x) => x + x;\n"
              "public const Nat Scale = Twice(x: 0_3);\n"
              "public Nat Apply(const Nat factor, Nat x) { const Nat gain = Twice(factor); return gain * x; }\n"
              "public Nat Compute(Nat x) => Apply(factor: Scale, x: x + 1);")
    yield _Probe(source)
    yield _Probe(source, "Compute(x: 7)", expected="96")
    yield _Probe(source, "Apply(factor: 2, x: 3) == Twice(6)", "bool", expected="true")
    yield _Probe(source, "Compute(true)", refusal="type")
    yield _Probe(source, "Missing(0)", refusal="name")
    yield _Probe(source, "Compute(3)", "bool", "type")
    yield _Probe(source.replace("factor: Scale", "factor: x"), refusal="unsupported")
    yield _Probe(source.replace("x: x + 1", "x: false"), refusal="type")
    yield _Probe(source.replace("gain * x", "gain * missing"), refusal="name")
    yield _Probe(source.replace("factor: Scale", "wrong: Scale"), refusal="name")
    yield _Probe(source.replace("x: x + 1", "x + 1"), refusal="name")
    yield _Probe(source.replace("x: x + 1", "x: x + 1, x: x"), refusal="type")
    for condition in ("true", "false"):
        yield _Probe(source, f"{condition} || Twice({'9' * 256}) == 0", "bool",
                     refusal=None if condition == "true" else "limit")
    # A pure declaration can share a spelling with a mathematical constructor.
    shadow = _HEADER + "public Nat Succ(Nat x) => x + 5;"
    yield _Probe(shadow)
    yield _Probe(shadow, "Succ(3)", expected="8")
    yield _Probe(shadow + " public Nat Read() => Succ(3);", "Read()", expected="8")
    for name in ("Succ", "Some", "At"):
        forward = (_HEADER + f"public Nat A() => {name}(1); public const Nat Before = A(); "
                   f"public Nat {name}(Nat x) => x + 5;")
        yield _Probe(forward, refusal="name")


def _specializations() -> Iterator[_Probe]:
    source = (_HEADER + "public Nat Id(Nat x) => x;\n"
              "public Nat Safe(const Nat width, Nat value) { "
              "let empty = Id(width) == 0; "
              "if (empty) { return 0; } else { const Nat unit = 24 / Id(width); return value * unit; } }\n"
              "public Nat Read(Nat x) => Safe(0, x) + Safe(3, x);")
    yield _Probe(source)
    yield _Probe(source, "Read(5)", expected="40")
    yield _Probe(source.replace("Id(width) == 0", "Id(width) == 1"), refusal="type")
    source = (_HEADER + "public Nat Choose(const bool flag, Nat x) { "
              "if (flag) { return x + 1; } else { return x; } }\n"
              "public Nat Run(Nat x) => Choose(true, x) + Choose(false, x);")
    yield _Probe(source)
    yield _Probe(source, "Run(10)", expected="21")

    # Facts escape direct returns, including selected branches. A retained let hides them.
    for body in ("=> k;", "{ return k; }", "{ if (k == 0) { return 0; } else { return k; } }"):
        source = (_HEADER + f"public Nat Id(const Nat k) {body}\n"
                  "public Nat F(Nat x) => 1 / (x + Id(1));")
        yield _Probe(source)
        yield _Probe(source, "F(0)", expected="1")
        yield _Probe(source.replace("Id(1)", "Id(0)"), refusal="type")
    source = (_HEADER + "public Nat Inc(const Nat n) => n + 1; "
              "public Nat F(Nat x) { let d = Inc(0); return x / d; }")
    yield _Probe(source)
    yield _Probe(source, "F(7)", expected="7")
    for helper, call in (("G(const Nat n) { let z = n; return z; }", "G(1)"),
                         ("G(const Nat n, Nat v) => n;", "G(1, x)")):
        yield _Probe(_HEADER + f"public Nat {helper} public Nat F(Nat x) => 1 / (x + {call});", refusal="type")
    source = (_HEADER + "public bool Id(const bool t) => t; "
              "public Nat Pick(const bool t, const Nat n) { if (Id(t)) { return 1; } "
              "else { const Nat z = n * 2; return z; } } "
              f"public Nat Run() => Pick(true, {'9' * 256});")
    yield _Probe(source)
    yield _Probe(source, "Run()", expected="1")
    yield _Probe(source.replace("Pick(true", "Pick(false"), refusal="limit")


def _expanded_depth() -> Iterator[_Probe]:
    # Each component parses well within the limit. Check the tree after inlining,
    # including the let introduced for a retained runtime argument.
    for parameters, call, depth in (("const Nat n", "B(1)", 41), ("const Nat n, Nat x", "B(1, 2)", 42)):
        prefix = (_HEADER + f"public Nat B({parameters}) => n" + " + 1" * 40
                  + f"; public Nat C() => {call}")
        for target in (64, 65, 71):
            extra = target - depth
            source = prefix + " + 1" * extra + ";"
            yield _Probe(source, refusal="limit" if target > 64 else None)
            if target == 64:
                yield _Probe(source, "C()", expected=str(41 + extra))


def _refusals() -> Iterator[_Probe]:
    for op in ("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!=", "&&", "||"):
        yield _Probe(_HEADER + f"public bool F(Nat x, bool y) => x {op} y;", refusal="type")
    for expression, kind in (("!1", "type"), ("false && unknown", "name"),
                             ("true || (1 && false)", "type"), ("true || Later()", "name")):
        source = _HEADER + f"public bool F() => {expression};\npublic bool Later() => false;"
        yield _Probe(source, refusal=kind)
    yield _Probe(_HEADER + "public Nat F(bool flag) { if (flag) { return Later(); } else { return 1; } }"
                 " public Nat Later() => 2;", refusal="name")
    for keyword in ("if", "else", "public", "return", "let", "true", "const", "module", "false", "Nat", "bool"):
        yield _Probe(_HEADER + f"public Nat F(Nat {keyword}) => 0;", refusal="syntax")
    yield _Probe(_HEADER + "public Nat F(Nat x) { let x = 2; return x; }", refusal="name")
    yield _Probe(_HEADER + "public Nat F(Nat x, Nat x) => x;", refusal="name")
    yield _Probe(_HEADER + "public bool F(bool x) { const bool Y = false && x; return Y; }",
                 refusal="unsupported")


def _preview_bindings() -> Iterator[_Probe]:
    source = (_HEADER + "public const Nat Limit = 7; public Nat Read => Limit; "
              "public Nat F(Nat Limit) => Read; public const Nat Check = F(2);")
    yield _Probe(source)
    for expr in ("Read", "F(2)", "F(0)", "Check"):
        yield _Probe(source, expr, expected="7")
    source = (_HEADER + "public const Nat Limit = 7; "
              "public record R(Nat Value) { public Nat Read => Limit + Value; } "
              "public Nat F(Nat Limit) => R(3).Read;")
    yield _Probe(source, "F(2)", expected="10")
    yield _Probe(source, "R(1).Read", expected="8")
    yield _Probe(_HEADER + "public Nat F(Nat x) => Succ(x);", "F(3)", expected="4")
    yield _Probe(_HEADER + "public definition Nat F() => Succ(1); "
                 "public const Nat Before = F(); public Nat Succ(Nat x) => x + 5;", refusal="name")
    yield _Probe(_HEADER + "public definition Nat F() => 1; public definition Nat F() => 2;", refusal="name")

    constant = "public const Nat Limit = 2; "
    width = "public definition Nat Width(Vec<Nat, Limit> xs) => Limit;"
    source = _HEADER + constant + width
    for argument in ("VNil<Nat>()", "VCons(1, VNil<Nat>())", '""', '"A"', '"ABC"'):
        yield _Probe(source, f"Width({argument})", refusal="type")
    for argument in ("VCons(1, VCons(2, VNil<Nat>()))", '"AB"', '"\u00e9"'):
        yield _Probe(source, f"Width({argument})", expected="2")
    yield _Probe(source, "Limit", expected="2")
    yield _Probe(source + ' public definition Nat Bad(Nat n) => Width("A");', refusal="type")
    yield _Probe(_HEADER + width.replace("=> Limit", "=> xs.Count") + " " + constant, refusal="name")
    source = (_HEADER + "public definition Nat Width<ghost Nat n>(Vec<Nat, n> xs) => xs.Count; "
              "public definition Nat Pick<ghost Nat n>(Vec<Nat, n> a, Vec<Nat, n> b) => a.Count;")
    for expr in ('Width("\u00e9")', 'Width<2>("ab")', 'Pick("\u00e9", "ab")'):
        yield _Probe(source, expr, expected="2")
    for expr in ('Width<1>("ab")', "Width<1, 2>(VNil<Nat>())", 'Pick("", "a")'):
        yield _Probe(source, expr, refusal="type")
    yield _Probe(source, "Width<Missing>(VNil<Nat>())", refusal="name")


def _preview_values() -> Iterator[_Probe]:
    for prefix in ("", "definition "):
        source = _HEADER + f"public {prefix}Nat Id(Nat x) => x;"
        for expr in ("Id(-0)", "1 - -1"):
            yield _Probe(source, expr, refusal="type")
        for expr in ("-1 < 0", "false && -1 == 0"):
            yield _Probe(source, expr, "bool", "type")
        yield _Probe(source, 'At("A", FZero<0>())', expected="65")
        yield _Probe(source, "match (true) { _ => 7", refusal="syntax")
    for body in ("Nat Add(Nat n) => n - -1;", "bool Negative(Nat n) => -n < 0;",
                 "bool Never(Nat n) => true || -n == 0;"):
        yield _Probe(_HEADER + "public definition " + body, refusal="type")
    source = (_HEADER + "public definition Nat First(Vec<Nat, 1> bytes) => At(bytes, FZero<0>()); "
              'public definition Vec<Nat, 1> Letter() => "A";')
    for argument in ('"A"', '"""\nA\n"""', "Letter()", "VCons(65, VNil<Nat>())"):
        yield _Probe(source, f"First({argument})", expected="65")
    yield _Probe(source, 'First("\u00e9")', refusal="type")
    yield _Probe(source, 'At("A", FZero<1>())', refusal="type")
    yield _Probe(source, '"A" == VCons(65, VNil<Nat>())', "bool", expected="true")
    yield _Probe(source, 'VCons(2, "\u00e9").ByteLength', expected="3")
    yield _Probe(source, '"".Count', expected="0")
    for text in ("\u00e9", "\U0001f680"):
        data = text.encode()
        for i, byte in enumerate(data):
            index = "FSucc(" * i + f"FZero<{len(data) - i - 1}>()" + ")" * i
            yield _Probe(source, f'At("{text}", {index})', expected=str(byte))
    limit = "\u00e9" * 128
    yield _Probe(source, f'"{limit}".ByteLength', expected="256")
    yield _Probe(source, f'"{limit}a".ByteLength', refusal="limit")


def _preview_probes() -> Iterator[_Probe]:
    yield from _preview_bindings()
    yield from _preview_values()
    for body in ("Nat F() { return 7;", "record R { public Nat N => 1;", "union U { A;",
                 "interface I {", "Nat F() { match (true) { _ => 7", "Nat F() { match (true) { _ => 7, }"):
        yield _Probe(_HEADER + "public " + body, refusal="syntax")


def _check_mathematics() -> str:
    # Run the same independently specified observations through native elaboration
    # in the toolchain lane. The browser controls also run on hosts without it.
    probes = list(_preview_probes())
    with parser.cached_build(TOOLS.parent) as built:
        for probe in probes:
            raw = probe.source.encode()
            try:
                if probe.expression:
                    result = mathematical.evaluate_source(raw, probe.expression, probe.value_type, built.executable)
                    ensure((result.value_type, str(result.value).lower()) == (probe.value_type, probe.expected),
                           f"unexpected mathematical value for {probe}: {result}")
                else:
                    parsed = mathematical.parse_source(raw, built.executable)
                    mathematical.inspect_source(raw, parsed)
                ensure(probe.refusal is None, f"native mathematics accepted negative control {probe}")
            except HoldFastError as error:
                ensure(error.kind == probe.refusal, f"{probe}: unexpected mathematical {error.kind}: {error.message}")
    return f"Checked {len(probes)} preview controls against native mathematical elaboration"


def _native(probe: _Probe) -> dict[str, object]:
    raw = probe.source.encode()
    digest = hashlib.sha256(raw).hexdigest()
    result: dict[str, object]
    try:
        if probe.expression:
            value = evaluate(raw, probe.expression, probe.value_type)
            result = {"valueType": value.value_type, "value": str(value.value).lower()}
        else:
            translation = check_source(raw).translation
            result = {"module": translation.module, "gallina": translation.gallina,
                      "sourceStatus": "pure-translation", "editorServices": True}
    except HoldFastError as error:
        ensure(error.kind == probe.refusal, f"{probe}: unexpected native {error.kind}: {error.message}")
        # The native console reports semantic errors at the invocation, even inside a called function.
        site = {} if probe.expression else {"line": error.line, "column": error.column}
        return {"ok": False, "sourceHash": digest, "kind": error.kind, **site}
    ensure(probe.refusal is None, f"native accepted negative control {probe}")
    if probe.expected is not None:
        ensure(result["value"] == probe.expected, f"unexpected native value for {probe}: {result}")
    return {"ok": True, "sourceHash": digest, **result}


def _requests() -> Iterator[tuple[_Probe, dict[str, object]]]:
    for probe in _operators():
        expected = _native(probe)
        yield probe, expected
        if probe.refusal is None:
            # Force mathematical preview over the same scalar body. Proof status stays separate.
            source = probe.source.replace("public ", "public definition ", 1)
            preview = {**expected, "sourceHash": hashlib.sha256(source.encode()).hexdigest()}
            if not probe.expression:
                preview.update(gallina=None, sourceStatus="evaluation-preview", editorServices=False)
            yield replace(probe, source=source), preview
    for probe in (*_calls(), *_specializations(), *_expanded_depth(), *_refusals()):
        yield probe, _native(probe)
    for probe in _preview_probes():
        outcome: dict[str, object] = {"ok": probe.refusal is None, "sourceHash": hashlib.sha256(probe.source.encode()).hexdigest()}
        if probe.refusal is not None:
            outcome.update(kind=probe.refusal)
        elif probe.expression:
            outcome.update(valueType=probe.value_type, value=probe.expected)
        else:
            outcome.update(module="Cross_Check", gallina=None, sourceStatus="evaluation-preview", editorServices=False)
        yield probe, outcome


_SCRIPT = """
const { browserApi } = await import(appUrl);
const parity = [];
for (const [source, expression, valueType, compareSite] of probes) {
  const response = expression
    ? await browserApi("/api/evaluate", { source, expression, valueType })
    : await browserApi("/api/compile", { source });
  const { ok, sourceHash, error, module, gallina, sourceStatus, editorServices } = response;
  if (ok) {
    parity.push(expression ? { ok, sourceHash, valueType: response.valueType, value: response.value }
      : { ok, sourceHash, module, gallina, sourceStatus, editorServices });
  } else {
    if ("gallina" in response || "value" in response) throw new Error("Refusal retained compiler output");
    const { kind, line, column } = error;
    parity.push(compareSite ? { ok, sourceHash, kind, line, column } : { ok, sourceHash, kind });
  }
}
"""


def _compare() -> str:
    probes = list(_requests())
    requests = [(p.source, p.expression, p.value_type, "line" in expected) for p, expected in probes]
    runtime, results = run_playground_script(f"const probes = {json.dumps(requests)};\n" + _SCRIPT)
    differences: list[str] = []
    for (probe, native), browser in zip(probes, json.loads(results), strict=True):
        if native != browser:
            details = {k: (native.get(k, "<missing>"), browser.get(k, "<missing>")) for k in sorted(native.keys() | browser.keys())
                       if k not in native or k not in browser or native[k] != browser[k]}
            differences.append(f"{probe}: {str(details)[:1200]}")
    ensure(not differences, f"{len(differences)} of {len(probes)} probes differ (native, browser):\n"
           + "\n".join(differences[:20]))
    return f"Compared {len(probes)} pure and preview compilations and evaluations in {runtime}"


def cases() -> list[Case]:
    return [Case("pure-browser-native-conformance", _compare),
            Case("preview-native-mathematical-conformance", _check_mathematics, lane="toolchain")]
