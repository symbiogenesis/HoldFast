# SPDX-License-Identifier: Apache-2.0
"""Exercise [pure HoldFast](../../docs/tooling/pure-prototype.md) through both public frontends."""

import hashlib
import json
from collections.abc import Iterator
from dataclasses import dataclass, replace
from itertools import product

from tests.harness import Case, ensure
from tests.playground_runtime import run_playground_script
from toolchain import HoldFastError, ValueType, check_source, evaluate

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
    for probe in (*_calls(), *_specializations(), *_refusals()):
        yield probe, _native(probe)


_SCRIPT = """
const { browserApi } = await import(appUrl);
const parity = [];
for (const [source, expression, valueType] of probes) {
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
    parity.push(expression ? { ok, sourceHash, kind } : { ok, sourceHash, kind, line, column });
  }
}
"""


def _compare() -> str:
    probes = list(_requests())
    requests = [(p.source, p.expression, p.value_type) for p, _ in probes]
    runtime, results = run_playground_script(f"const probes = {json.dumps(requests)};\n" + _SCRIPT)
    differences: list[str] = []
    for (probe, native), browser in zip(probes, json.loads(results), strict=True):
        if native != browser:
            details = {k: (native.get(k, "<missing>"), browser.get(k, "<missing>")) for k in sorted(native.keys() | browser.keys())
                       if k not in native or k not in browser or native[k] != browser[k]}
            differences.append(f"{probe}: {details}")
    ensure(not differences, f"{len(differences)} of {len(probes)} probes differ (native, browser):\n"
           + "\n".join(differences[:20]))
    return f"Compared {len(probes)} pure and preview compilations and evaluations in {runtime}"


def cases() -> list[Case]:
    return [Case("pure-browser-native-conformance", _compare)]
