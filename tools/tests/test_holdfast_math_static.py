# SPDX-License-Identifier: Apache-2.0
"""Check browser mathematical diagnostics without constructing sample arguments."""

from tests.harness import Case
from tests.playground_runtime import run_playground_script

_PROBES = r"""
const mod = await import(appUrl);
const parity = [];
async function check(source, kind, marker) {
  const reply = await mod.browserApi("/api/compile", {source});
  const offset = source.lastIndexOf(marker);
  const lines = source.slice(0, offset).split("\n");
  if (reply.ok || reply.error?.kind !== kind || offset < 0 ||
      reply.error?.line !== lines.length || reply.error?.column !== lines.at(-1).length + 1) {
    throw new Error(`Expected ${kind} at ${marker} in ${source}: ${JSON.stringify(reply)}`);
  }
  parity.push(reply.error);
}

// Highlighting an edit can retain the declaration, but no partial body may run.
const unfinished = "module Edit; public Nat F() { return 7;";
const hasFunction = () => mod.projectGrammarSemanticTokens(unfinished).tokens.some(
  t => t.type === "function" && t.character === unfinished.indexOf("F()")
);
if (!hasFunction()) throw new Error("Missing function highlighting while editing a block");
await check(unfinished, "syntax", "");
for (const [source, expected] of [[unfinished, "syntax"], [unfinished + " }", "7"], [unfinished, "syntax"]]) {
  const reply = await mod.browserApi("/api/evaluate", {source, expression: "F()", valueType: "Nat"});
  if ((reply.ok ? reply.value : reply.error?.kind) !== expected || (!reply.ok && "value" in reply)) {
    throw new Error(`Stale or incomplete compilation after an edit: ${JSON.stringify(reply)}`);
  }
}
if (!hasFunction()) throw new Error("Failed compilation discarded partial highlighting");
await check("module Edit; public interface I { ( ] }", "syntax", "]");
await check('module Edit; public interface I { "}"', "syntax", "");
await check("module Edit; public Nat F() { open (ref x] lifts I { return 1; } }", "syntax", "]");

// The old preview skipped declarations with requirements and followed a single path otherwise.
for (const [declaration, kind, marker] of [
  ["Nat F(Nat n) requires n > 1 => absent;", "name", "absent"],
  ["Nat F(Nat n) requires n { return n; }", "type", "n {"],
  ["Nat F(Nat n) ensures result == missing => n;", "name", "missing"],
  ["Nat F(bool b) => if (b) unknown else 0;", "name", "unknown"],
  ["Nat F(bool b) => if (b) 0 else false;", "type", "false"],
  ["Nat F(bool b) { if (b) { return true; } return 0; }", "type", "true"],
  ["Nat F(bool b) { if (!b) { return 1; } }", "type", "{ if"],
  ["Nat F(Nat n) => match (n) { 0 => 1, Succ(k) => k + false };", "type", "+"],
  ["Nat F(bool b) { match (b) { false => 1, true => { return absent; } } }", "name", "absent"],
  ["Nat F(bool b) => match (b) { false => 0 };", "type", "match"],
  ["Nat F((Nat, bool) pair) { let (n, b) = pair; return b; }", "type", "b;"],
  ["Nat F(Option<Nat> m) { let Some(x) = m else { return x; } return x; }", "name", "x; } return"],
  ["bool F(Option<Nat> m) => m is Some(n) || n > 0;", "name", "n >"],
  ["bool F(Nat n) => Some(n) is Some(value) ==> value;", "type", "==>"],
  ["bool F(Nat n) => false && n;", "type", "&&"],
  ["bool F(Nat n) => true || Succ(true) == n;", "type", "true)"],
  ["Nat F(Nat n) { while (false) { n = 1; } return n; }", "type", "n ="],
  ["Nat F(Nat n) { var x = n; foreach (let i in 0..0) { x = true; } return x; }", "type", "true"],
  ["Nat F(Nat n) { foreach (let x in VNil<Nat>()) { return x; } return x; }", "name", "x;"],
  ["Nat F(Nat n) requires n > 0 { let bool ok = n; return 0; }", "type", "n;"],
  ["Nat F(Nat n) => if (n == 0) n else F();", "type", "F()"],
  ["Nat F(Nat n) => if (n == 0) n else F(other: n);", "type", "n);"],
  ["Nat F(Fn(Nat) -> Nat f) => f(false);", "type", "false"],
  ["Nat F(Vec<Nat, 2> v) => At(v, FZero<2>());", "type", "FZero"],
  ["Nat F(Nat n) => TextBuilder.Empty().Write($\"{absent}\").Written;", "name", "absent"],
  ["Nat F(Nat n) => if (n == 0) 0 else (n, true).Item3;", "name", "Item3"],
  ["Nat F(Nat n) => " + "n + ".repeat(2000) + "n;", "limit", null],
  ["Nat F(Nat n) { " + "if (false) { ".repeat(90) + "}".repeat(90) + "return n; }", "limit", null],
  ["bool F(Nat n) => n is " + "Succ(".repeat(90) + "x" + ")".repeat(90) + ";", "limit", null],
  ["Nat F(Nat n) { " + "let _=n+n;".repeat(5000) + "return n; }", "limit", null],
]) {
  const source = "module Checks;\npublic definition " + declaration;
  if (marker) await check(source, kind, marker);
  else {
    const reply = await mod.browserApi("/api/compile", {source});
    if (reply.error?.kind !== kind) throw new Error(`Expected bounded refusal: ${JSON.stringify(reply)}`);
  }
}
await check("module Checks; public lemma L(Nat n) ensures n == n proof { assert n == bad; }", "name", "bad");
await check("module Checks; public lemma L() ensures forall (Nat i) when i < 2 => i proof {}", "type", "i proof");
await check("module Checks; public record Box(Nat Value) { public bool Wrong => this.Value; }", "type", "Value;");
await check("module Checks; public record Box(Nat Value); public Box F(Box b) => b with { Value = true };", "type", "Value =");
await check("module Checks; public union State { Ready; Busy(Nat Count); } " +
            "public Nat F(State s) => match (s) { Ready => 0, Busy(n) => !n };", "type", "!n");
await check("module Checks; public definition T Identity<T>(T value) => value; " +
            "public Nat F(Nat n) => if (n == 0) n else Identity(false);", "type", "Identity(false)");
await check("module Checks; public definition bool Use(Fn(Nat) -> bool f) => f(1); " +
            "public bool F(Nat n) => true || Use(x => x);", "type", "x);");

// An expression index is not a different type from its reduced numeral.
const vectors = `module Indices;
public definition Vec<Nat, Succ(0)> One() => VCons(7, VNil<Nat>());
public definition Vec<Nat, (Succ(n))> Push(Nat n, Vec<Nat, n> xs) => VCons(1, xs);`;
for (const [expression, expected] of [
  ["At(One(), FZero<0>())", "7"], ["One().ByteLength", "1"],
  ["Push(1, One()).Count", "2"], ["VCons(true, VNil<bool>()).Count", "1"],
]) {
  const reply = await mod.browserApi("/api/evaluate", {source: vectors, expression, valueType: "Nat"});
  if (!reply.ok || reply.value !== expected) throw new Error(`Invalid vector result: ${JSON.stringify(reply)}`);
  parity.push(reply);
}
await check(vectors.replace("Succ(0)", "Succ(1)"), "type", "One()");
await check("module V; public definition Nat Size(Vec<Nat, Succ(0)> xs) => xs.Count; " +
            "public Nat Succ(Nat n) => n + 2;", "name", "Succ(0)");
await check("module V; public definition Nat Size(Vec<Nat, (-1)> xs) => xs.Count;", "type", "-1");
await check("module V; public definition Nat Len(Vec<Nat, 1> v) => v.Length;", "name", "Length");
await check("module V; public definition Nat Len(Vec<bool, 1> v) => v.ByteLength;", "name", "ByteLength");

// Large symbolic inputs, callbacks and proof obligations require no fake runtime values.
const source = `module Checks;
public definition Nat Large(Vec<Nat, 1000000000000> v) => 1;
public definition bool Shared(Nat n) {
  let a0 = n; let b0 = n;
  ${Array.from({length: 30}, (_, i) =>
    `let a${i + 1} = (a${i}, a${i}); let b${i + 1} = (b${i}, b${i});`).join("\n")}
  return a30 == b30;
}
public definition bool Use(Fn(Nat input) -> bool predicate, Nat value) => predicate(input: value);
public definition bool Positive(Nat n) => n > 0;
public definition Nat Succ(Nat n) => n + 5;
public definition Nat Recover(Option<Nat> item) =>
  if (item is Some(value) && value > 0) value else 0;
public definition bool Skips(Nat n) => false && 1 / n == 2;
public definition Nat Held(Nat n) ensures result == old(n) => n;
public definition bool Named(Result<Nat, bool> resultOrError) =>
  match (resultOrError) { Ok(Value: v) => v > 0, Err(Error: failed) => !failed };
public lemma Claim(Nat n) ensures n == 0 proof { assert n == 0; }`;
const compiled = await mod.browserApi("/api/compile", {source});
if (!compiled.ok || compiled.sourceStatus !== "evaluation-preview" || compiled.gallina !== null ||
    compiled.uncheckedClaims?.map(c => c.name).join() !== "Held,Claim") {
  throw new Error(`Invalid preview: ${JSON.stringify(compiled)}`);
}
for (const [expression, valueType, expected] of [
  ["Use(x => x > 1, 3)", "bool", "true"],
  ["Use(Positive, 0)", "bool", "false"],
  ["Succ(3)", "Nat", "8"],
  ["Named(Ok(Value: 1))", "bool", "true"],
  ["Named(Err(Error: true))", "bool", "false"],
  ["Recover(Some(7))", "Nat", "7"],
  ["Recover(None)", "Nat", "0"],
  ["Skips(0)", "bool", "false"],
  ["if (true) 1 else 3 / 0", "Nat", "1"],
  ["false && Use(x => x == missing, 2)", "bool", "name"],
  ["if (true) 1 else Use(x => true, 2)", "Nat", "type"],
  ["false && 1 > 0", "bool", "false"],
]) {
  const reply = await mod.browserApi("/api/evaluate", {source, expression, valueType});
  if ((reply.ok ? reply.value : reply.error?.kind) !== expected) {
    throw new Error(`Unexpected console result for ${expression}: ${JSON.stringify(reply)}`);
  }
  parity.push(reply);
}
"""


def _all_paths() -> None:
    run_playground_script(_PROBES)


def cases() -> list[Case]:
    return [Case("math-preview-checks-syntax-on-all-paths-before-reduction", _all_paths)]
