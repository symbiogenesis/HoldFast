// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { MAX_BLOCK_DEPTH, MAX_LITERAL_DIGITS, MAX_EXPRESSION_DEPTH } from "./scalar.mjs";
import { TYPED_LOCAL_DIAGNOSTIC, HoldFastError, checkSourceText, syntaxReference } from "./source.mjs";

export const PURE_KEYWORDS = new Set(scalar.KEYWORDS);
export const PURE_UNSUPPORTED = new Set(scalar.UNSUPPORTED);
const PURE_TWO_CHAR_SYMBOLS = new Set(["=>", "==", "!=", "<=", ">=", "&&", "||"]);
const PURE_ONE_CHAR_SYMBOLS = new Set([
  ".",
  "{",
  "}",
  "(",
  ")",
  ",",
  ";",
  ":",
  "=",
  "+",
  "-",
  "*",
  "/",
  "%",
  "<",
  ">",
  "!",
]);
export const PURE_COMPARISON_OPERATORS = new Set(["==", "!=", "<", "<=", ">", ">="]);

function unsupportedMessage(spelling) {
  const modes = {
    in: "a shared read loan",
    ref: "an initialized exclusive loan",
    out: "an exclusive initialization loan",
    owned: "consuming ownership",
    move: "an explicit ownership transfer",
  };
  if (spelling === "var") {
    return (
      "'var' declares a mutable binding and requires the wider HoldFast surface. " +
      "Use 'let' for an immutable local in the pure prototype"
    );
  }
  if (modes[spelling]) {
    return (
      `'${spelling}' requests ${modes[spelling]}; the pure Nat/bool prototype cannot check ` +
      "ownership, borrowing or resource lifetimes"
    );
  }
  return `'${spelling}' is outside the pure prototype`;
}

function makeExpr(kind, value, site, children = [], labels = []) {
  let maxChildDepth = 0;
  let maxChildNesting = 1;
  for (const child of children) {
    if (child.depth > maxChildDepth) maxChildDepth = child.depth;
    if (child.nesting > maxChildNesting) maxChildNesting = child.nesting;
  }
  const depth = maxChildDepth + (kind !== "group" ? 1 : 0);
  if (depth > MAX_EXPRESSION_DEPTH) {
    throw new HoldFastError(
      "limit",
      site.line,
      site.column,
      `expression exceeds depth ${MAX_EXPRESSION_DEPTH}`
    );
  }
  let nesting = maxChildNesting;
  if (kind === "group" || kind === "unary" || (kind === "call" && children.length > 0)) {
    nesting += 1;
  }
  if (nesting > MAX_EXPRESSION_DEPTH) {
    throw new HoldFastError(
      "limit",
      site.line,
      site.column,
      `expression nesting exceeds ${MAX_EXPRESSION_DEPTH}`
    );
  }
  return { kind, value, site, children, depth, nesting, labels };
}

export function tokenizePureSource(sourceText, { allowSemicolon = true, keepComments = false } = {}) {
  checkSourceText(sourceText);
  const tokens = [];
  let index = 0;
  let line = 1;
  let column = 1;

  while (index < sourceText.length) {
    const ch = sourceText[index];
    if (ch === " " || ch === "\t") {
      index += 1;
      column += 1;
      continue;
    }
    if (ch === "\r") {
      if (sourceText[index + 1] === "\n") {
        index += 2;
      } else {
        index += 1;
      }
      line += 1;
      column = 1;
      continue;
    }
    if (ch === "\n") {
      index += 1;
      line += 1;
      column = 1;
      continue;
    }
    if (sourceText.startsWith("//", index)) {
      const start = index;
      const site = { line, column };
      while (index < sourceText.length && sourceText[index] !== "\r" && sourceText[index] !== "\n") {
        const cp = sourceText.codePointAt(index);
        index += cp > 0xffff ? 2 : 1;
        column += 1;
      }
      if (keepComments) tokens.push({ kind: "comment", text: sourceText.slice(start, index), site, offset: start });
      continue;
    }
    if (sourceText.startsWith("/*", index)) {
      throw new HoldFastError(
        "syntax",
        line,
        column,
        "block comments are not part of the pure prototype"
      );
    }
    const twoChar = sourceText.slice(index, index + 2);
    if (PURE_TWO_CHAR_SYMBOLS.has(twoChar)) {
      tokens.push({ kind: "symbol", text: twoChar, site: { line, column }, offset: index });
      index += 2;
      column += 2;
      continue;
    }
    if (PURE_ONE_CHAR_SYMBOLS.has(ch)) {
      if (!allowSemicolon && ch === ";") {
        throw new HoldFastError("syntax", line, column, "unexpected ';'");
      }
      tokens.push({ kind: "symbol", text: ch, site: { line, column }, offset: index });
      index += 1;
      column += 1;
      continue;
    }
    const rest = sourceText.slice(index);
    const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
    if (wordMatch) {
      const word = wordMatch[0];
      tokens.push({ kind: "word", text: word, site: { line, column }, offset: index });
      index += word.length;
      column += word.length;
      continue;
    }
    const decMatch = /^[0-9](?:_?[0-9])*/.exec(rest);
    if (decMatch) {
      const digits = decMatch[0];
      const nextChar = sourceText[index + digits.length] || "";
      if (/[A-Za-z0-9_]/.test(nextChar)) {
        throw new HoldFastError("syntax", line, column, "invalid numeric literal");
      }
      if (digits.replace(/_/g, "").length > MAX_LITERAL_DIGITS) {
        throw new HoldFastError(
          "limit",
          line,
          column,
          `integer literal exceeds ${MAX_LITERAL_DIGITS} digits`
        );
      }
      tokens.push({ kind: "nat", text: digits, site: { line, column }, offset: index });
      index += digits.length;
      column += digits.length;
      continue;
    }
    throw new HoldFastError("syntax", line, column, `unexpected character '${ch}'`);
  }
  tokens.push({ kind: "eof", text: "<eof>", site: { line, column }, offset: index });
  return tokens;
}

export class PureParser {
  constructor(tokens) {
    this.tokens = tokens;
    this.index = 0;
    this.declarationSites = new Map();
  }

  get current() {
    return this.tokens[this.index];
  }

  peek(offset = 1) {
    return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)];
  }

  advance() {
    const tok = this.current;
    this.index = Math.min(this.index + 1, this.tokens.length - 1);
    return tok;
  }

  match(kind, text = null) {
    if (this.current.kind === kind && (text === null || this.current.text === text)) {
      return this.advance();
    }
    return null;
  }

  unsupported() {
    if (this.current.kind === "word" && PURE_UNSUPPORTED.has(this.current.text)) {
      throw new HoldFastError(
        "unsupported",
        this.current.site.line,
        this.current.site.column,
        unsupportedMessage(this.current.text)
      );
    }
  }

  expect(kind, text, description = null) {
    this.unsupported();
    const tok = this.match(kind, text);
    if (!tok) {
      const label = description || `'${text}'`;
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected ${label}, found '${this.current.text}'`
      );
    }
    return tok;
  }

  parseName(role) {
    this.unsupported();
    const tok = this.current;
    if (tok.kind !== "word") {
      throw new HoldFastError(
        "syntax",
        tok.site.line,
        tok.site.column,
        `expected ${role}, found '${tok.text}'`
      );
    }
    if (PURE_KEYWORDS.has(tok.text)) {
      throw new HoldFastError(
        "syntax",
        tok.site.line,
        tok.site.column,
        `expected ${role}, found keyword '${tok.text}'`
      );
    }
    this.advance();
    return { text: tok.text, site: tok.site, offset: tok.offset };
  }

  parseType(role) {
    this.unsupported();
    const tok = this.current;
    if (tok.kind === "word" && (tok.text === "Nat" || tok.text === "bool")) {
      this.advance();
      return tok.text;
    }
    if (tok.kind === "word" && !PURE_KEYWORDS.has(tok.text)) {
      throw new HoldFastError(
        "unsupported",
        tok.site.line,
        tok.site.column,
        `unsupported ${role} '${tok.text}'; the pure prototype supports Nat and bool`
      );
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected ${role}, found '${tok.text}'`
    );
  }

  parseModule() {
    this.expect("word", "module");
    const name = this.parseName("module name");
    this.expect("symbol", ";");
    const declarations = [];
    while (this.current.kind !== "eof") {
      this.unsupported();
      const pub = this.expect("word", "public", "'public' function or constant declaration");
      const constTok = this.match("word", "const");
      const result = this.parseType(constTok ? "constant or return type" : "return type");
      const declName = this.parseName(constTok ? "constant name" : "function name");
      this.declarationSites.set(`${declName.site.line}:${declName.site.column}`, pub.site);
      if (constTok && this.match("symbol", "=")) {
        const value = this.parseExpression();
        this.expect("symbol", ";");
        declarations.push({
          kind: "constant",
          name: declName,
          valueType: result,
          value,
          site: pub.site,
        });
        continue;
      }
      this.expect("symbol", "(");
      const parameters = [];
      const constParameters = new Set();
      if (!this.match("symbol", ")")) {
        while (true) {
          const isConstParam = Boolean(this.match("word", "const"));
          const parameterType = this.parseType("parameter type");
          const parameterName = this.parseName("parameter name");
          parameters.push([parameterName, parameterType]);
          if (isConstParam) {
            constParameters.add(parameterName.text);
          }
          if (this.match("symbol", ")")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ")")) break;
        }
      }
      let body;
      const bodykind = this.current.text === "=>" ? "expression" : "block";
      if (this.match("symbol", "=>")) {
        const value = this.parseExpression();
        this.expect("symbol", ";");
        body = {
          bindings: [],
          terminal: { kind: "return", value, site: value.site },
          site: value.site,
        };
      } else {
        body = this.parseBlock(1);
      }
      declarations.push({
        kind: "function",
        name: declName,
        result,
        parameters,
        body,
        bodyKind: bodykind,
        isConst: Boolean(constTok),
        constParameters,
      });
    }
    if (declarations.length === 0) {
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        "expected at least one public function or constant"
      );
    }
    return { name, declarations };
  }

  parseBlock(depth) {
    if (depth > MAX_BLOCK_DEPTH) {
      throw new HoldFastError(
        "limit",
        this.current.site.line,
        this.current.site.column,
        `block nesting exceeds ${MAX_BLOCK_DEPTH}`
      );
    }
    const openTok = this.expect("symbol", "{");
    const bindings = [];
    while (!["return", "if", "}", "<eof>"].includes(this.current.text)) {
      this.unsupported();
      if (this.current.kind === "word" && this.current.text === "const") {
        const constTok = this.advance();
        const valueType = this.parseType("constant type");
        const name = this.parseName("constant name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "constant",
          name,
          valueType,
          value,
          site: constTok.site,
        });
        continue;
      }
      if (
        this.current.kind === "word" &&
        (this.current.text === "Nat" || this.current.text === "bool")
      ) {
        const startTok = this.current;
        throw new HoldFastError(
          "syntax",
          startTok.site.line,
          startTok.site.column,
          TYPED_LOCAL_DIAGNOSTIC
        );
      }
      if (this.current.kind === "word" && this.current.text === "let") {
        const startTok = this.advance();
        let annotation = null;
        if (
          this.current.kind === "word" &&
          (this.current.text === "Nat" || this.current.text === "bool")
        ) {
          annotation = this.parseType("local type");
        }
        const name = this.parseName("local binding name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "binding",
          name,
          value,
          site: startTok.site,
          annotation,
        });
        continue;
      }
      if (this.current.kind === "word" && this.peek().text === "=") {
        const name = this.parseName("variable name");
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        bindings.push({
          kind: "reassignment",
          name,
          value,
          site: name.site,
        });
        continue;
      }
      break;
    }
    if (bindings.length > MAX_BLOCK_DEPTH) {
      throw new HoldFastError(
        "limit",
        openTok.site.line,
        openTok.site.column,
        `block exceeds ${MAX_BLOCK_DEPTH} bindings`
      );
    }
    let terminal;
    const exitSite = this.current.site;
    if (this.match("word", "return")) {
      const value = this.parseExpression();
      this.expect("symbol", ";");
      terminal = { kind: "return", value, site: value.site };
    } else if (this.match("word", "if")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenBranch = this.parseBlock(depth + 1);
      this.expect("word", "else");
      const elseBranch = this.parseBlock(depth + 1);
      terminal = { kind: "conditional", condition, thenBranch, elseBranch, site: exitSite };
    } else {
      this.unsupported();
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected 'let', 'return' or 'if', found '${this.current.text}'`
      );
    }
    this.expect("symbol", "}");
    return { bindings, terminal, site: bindings[0]?.site ?? exitSite };
  }

  parseExpression() {
    return this.parseDisjunction();
  }

  parseDisjunction() {
    let left = this.parseConjunction();
    while (this.current.kind === "symbol" && this.current.text === "||") {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseConjunction()]);
    }
    return left;
  }

  parseConjunction() {
    let left = this.parseComparison();
    while (this.current.kind === "symbol" && this.current.text === "&&") {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseComparison()]);
    }
    return left;
  }

  parseComparison() {
    let left = this.parseAdditive();
    if (this.current.kind === "symbol" && PURE_COMPARISON_OPERATORS.has(this.current.text)) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseAdditive()]);
      if (this.current.kind === "symbol" && PURE_COMPARISON_OPERATORS.has(this.current.text)) {
        throw new HoldFastError(
          "syntax",
          this.current.site.line,
          this.current.site.column,
          "comparisons do not chain; parenthesize or combine with &&"
        );
      }
    }
    return left;
  }

  parseAdditive() {
    let left = this.parseMultiplicative();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "+" || this.current.text === "-")
    ) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseMultiplicative()]);
    }
    return left;
  }

  parseMultiplicative() {
    let left = this.parseUnary();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "*" || this.current.text === "/" || this.current.text === "%")
    ) {
      const op = this.advance();
      left = makeExpr("binary", op.text, op.site, [left, this.parseUnary()]);
    }
    return left;
  }

  parseUnary() {
    if (this.current.kind === "symbol" && this.current.text === "!") {
      const op = this.advance();
      return makeExpr("unary", op.text, op.site, [this.parseUnary()]);
    }
    return this.parsePrimary();
  }

  parsePrimary() {
    this.unsupported();
    const tok = this.current;
    if (tok.kind === "nat") {
      this.advance();
      return makeExpr("nat", tok.text, tok.site);
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return makeExpr("bool", tok.text === "true", tok.site);
    }
    if (this.match("symbol", "(")) {
      const inner = this.parseExpression();
      this.expect("symbol", ")");
      return makeExpr("group", "", tok.site, [inner]);
    }
    if (tok.kind === "word") {
      const qualified = tok.text === "Nat" && this.peek().text === ".";
      let name;
      if (qualified) {
        this.advance();
        this.expect("symbol", ".");
        const member = this.parseName("Nat operation");
        name = { text: `Nat.${member.text}`, site: tok.site };
      } else {
        name = this.parseName("identifier");
      }
      if (this.match("symbol", "(")) {
        const args = [];
        const labels = [];
        const spans = [];
        if (!this.match("symbol", ")")) {
          while (true) {
            const start = this.current;
            let label = null;
            if (this.current.kind === "word" && this.peek().text === ":") {
              label = this.parseName("argument label");
              this.expect("symbol", ":");
            }
            labels.push(label);
            args.push(this.parseExpression());
            spans.push({ start, end: this.tokens[this.index - 1] });
            if (this.match("symbol", ")")) break;
            this.expect("symbol", ",");
            if (this.match("symbol", ")")) break;
          }
        }
        return { ...makeExpr("call", name.text, name.site, args, labels), spans,
          closing: this.tokens[this.index - 1] };
      }
      if (qualified) this.expect("symbol", "(");
      return makeExpr("name", name.text, name.site);
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected expression, found '${tok.text}'`
    );
  }
}

let cachedPureSyntax = null;

export function parsePureModule(sourceText) {
  const cached = cachedPureSyntax?.deref();
  if (cached?.sourceText === sourceText) return cached;
  const parser = new PureParser(tokenizePureSource(sourceText));
  const syntax = { sourceText, parsed: parser.parseModule(), declarationSites: parser.declarationSites };
  cachedPureSyntax = syntaxReference(syntax);
  return syntax;
}

export function parsePureExpression(text) {
  const parser = new PureParser(tokenizePureSource(text, { allowSemicolon: false }));
  const expr = parser.parseExpression();
  if (parser.current.kind !== "eof") {
    const { site, text: token } = parser.current;
    throw new HoldFastError("syntax", site.line, site.column, `unexpected '${token}' after expression`);
  }
  return expr;
}
