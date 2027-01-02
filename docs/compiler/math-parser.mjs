// SPDX-License-Identifier: Apache-2.0
import { MAX_LITERAL_DIGITS, MAX_EXPRESSION_DEPTH } from "./scalar.mjs";
import { TYPED_LOCAL_DIAGNOSTIC, utf8Bytes, HoldFastError, checkSourceText, syntaxReference } from "./source.mjs";
import { PURE_KEYWORDS, PURE_COMPARISON_OPERATORS } from "./pure-parser.mjs";
import { HOLDFAST_GRAMMAR, HOLDFAST_GRAMMAR_KEYWORD_SET } from "./grammar.mjs";

const MATH_MULTI_SYMBOLS = [...HOLDFAST_GRAMMAR.multiOperators];
// [Supported preview arguments](../language/surface-grammar.md#bindings-match-arms-and-generic-calls)
const MATH_GENERIC_FOLLOW_SYMBOLS = new Set([
  "(", ")", "]", "}", ":", ";", ",", ".", "?", "==", "!=", "|", "|>", "^", "&&", "||", "&", "[",
  "=>", "<", "<=", ">=",
]);
const MAX_MATH_GENERIC_PROBE_TOKENS = 200_000;
const MAX_MATH_GENERIC_PROBE_DEPTH = 256;

const MATH_SINGLE_SYMBOLS = new Set([
  "{",
  "}",
  "(",
  ")",
  "[",
  "]",
  ...HOLDFAST_GRAMMAR.singleOperators,
  ...HOLDFAST_GRAMMAR.delimiters,
]);

function parseRawStringLiteral(sourceText, startIndex, startLine, startColumn) {
  let quoteCount = 0;
  while (sourceText[startIndex + quoteCount] === '"') {
    quoteCount += 1;
  }
  let cursor = startIndex + quoteCount;
  if (sourceText[cursor] === "\r" && sourceText[cursor + 1] === "\n") {
    cursor += 2;
  } else if (sourceText[cursor] === "\n") {
    cursor += 1;
  } else {
    throw new HoldFastError(
      "syntax",
      startLine,
      startColumn,
      "raw string opening quotes must be followed immediately by a newline"
    );
  }
  const closingQuotes = '"'.repeat(quoteCount);
  const contentLines = [];
  let lineStart = cursor;
  let currentLine = startLine + 1;
  while (cursor <= sourceText.length) {
    if (cursor === sourceText.length) {
      throw new HoldFastError("syntax", startLine, startColumn, "unterminated raw string literal");
    }
    if (sourceText[cursor] === "\r" || sourceText[cursor] === "\n") {
      contentLines.push(sourceText.slice(lineStart, cursor));
      if (sourceText[cursor] === "\r" && sourceText[cursor + 1] === "\n") {
        cursor += 2;
      } else {
        cursor += 1;
      }
      lineStart = cursor;
      currentLine += 1;
      continue;
    }
    const rawLine = sourceText.slice(lineStart);
    const newlinePos = rawLine.search(/\r|\n/);
    const lineSlice = newlinePos >= 0 ? rawLine.slice(0, newlinePos) : rawLine;
    const trimmedLeft = lineSlice.replace(/^[ \t]+/, "");
    if (trimmedLeft.startsWith(closingQuotes)) {
      const indentPrefix = lineSlice.slice(0, lineSlice.length - trimmedLeft.length);
      const dedented = contentLines.map((cl, lineOffset) => {
        if (cl.length === 0) return "";
        if (!cl.startsWith(indentPrefix)) {
          throw new HoldFastError(
            "syntax",
            startLine + 1 + lineOffset,
            1,
            "raw string content line has less indentation than closing quotes"
          );
        }
        return cl.slice(indentPrefix.length);
      });
      const textValue = dedented.join("\n");
      if (utf8Bytes(textValue).length > 256) {
        throw new HoldFastError(
          "limit",
          startLine,
          startColumn,
          "string literal exceeds 256 UTF-8 bytes"
        );
      }
      const endIdx = lineStart + indentPrefix.length + quoteCount;
      const endCol = Array.from(indentPrefix).length + quoteCount + 1;
      return {
        value: textValue,
        endIndex: endIdx,
        endLine: currentLine,
        endCol,
      };
    }
    cursor += 1;
  }
  throw new HoldFastError("syntax", startLine, startColumn, "unterminated raw string literal");
}

export function tokenizeMathSource(sourceText, { allowSemicolon = true, hole = null } = {}) {
  if (!hole) checkSourceText(sourceText);
  const tokens = [];
  let index = hole?.index ?? 0;
  let line = hole?.line ?? 1;
  let column = hole?.column ?? 1;
  let nested = 0;

  while (index < sourceText.length) {
    const ch = sourceText[index];
    if (sourceText.startsWith("::<", index)) {
      throw new HoldFastError("syntax", line, column, "write F<T> for generic application, or (F<T>) to disambiguate");
    }
    if (hole) {
      if (ch === "\r" || ch === "\n" || line !== hole.line) throw new HoldFastError("syntax", line, column, "newline in interpolation hole");
      if (!nested && (ch === "}" || ch === ":")) break;
      if ("([{".includes(ch)) nested += 1;
      if (")]}".includes(ch)) nested -= 1;
      if (nested < 0) throw new HoldFastError("syntax", line, column, "mismatched interpolation delimiter");
    }
    if (ch === " " || ch === "\t") {
      index += 1;
      column += 1;
      continue;
    }
    if (ch === "\r") {
      if (sourceText[index + 1] === "\n") index += 2;
      else index += 1;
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
      while (index < sourceText.length && sourceText[index] !== "\r" && sourceText[index] !== "\n") {
        const cp = sourceText.codePointAt(index);
        index += cp > 0xffff ? 2 : 1;
        column += 1;
      }
      continue;
    }
    if (sourceText.startsWith("/*", index)) {
      let depth = 1;
      index += 2;
      column += 2;
      while (depth > 0 && index < sourceText.length) {
        if (sourceText.startsWith("/*", index)) {
          depth += 1;
          index += 2;
          column += 2;
        } else if (sourceText.startsWith("*/", index)) {
          depth -= 1;
          index += 2;
          column += 2;
        } else if (sourceText[index] === "\r") {
          if (sourceText[index + 1] === "\n") index += 2;
          else index += 1;
          line += 1;
          column = 1;
        } else if (sourceText[index] === "\n") {
          index += 1;
          line += 1;
          column = 1;
        } else {
          const cp = sourceText.codePointAt(index);
          index += cp > 0xffff ? 2 : 1;
          column += 1;
        }
      }
      if (depth > 0) {
        throw new HoldFastError("syntax", line, column, "unterminated block comment");
      }
      continue;
    }
    if (sourceText.startsWith('$"', index)) {
      const startSite = { line, column };
      const format = readFormatTemplate(sourceText, index, line, column, (hole?.depth ?? 0) + 1);
      tokens.push({ kind: "format", text: sourceText.slice(index, format.end), segments: format.segments, site: startSite });
      index = format.end;
      column = format.column;
      continue;
    }
    if (sourceText.startsWith('"""', index)) {
      const startSite = { line, column };
      const rawRes = parseRawStringLiteral(sourceText, index, line, column);
      tokens.push({ kind: "string", text: rawRes.value, site: startSite });
      index = rawRes.endIndex;
      line = rawRes.endLine;
      column = rawRes.endCol;
      continue;
    }
    if (ch === '"') {
      const startSite = { line, column };
      index += 1;
      column += 1;
      let stringValue = "";
      while (index < sourceText.length && sourceText[index] !== '"') {
        if (sourceText[index] === "\r" || sourceText[index] === "\n") {
          throw new HoldFastError("syntax", startSite.line, startSite.column, "unterminated string literal");
        }
        if (sourceText[index] === "\\") {
          const escape = mathEscape(sourceText, index, line, column);
          stringValue += escape.value;
          column += escape.end - index;
          index = escape.end;
          continue;
        }
        const cp = sourceText.codePointAt(index);
        const step = cp > 0xffff ? 2 : 1;
        stringValue += sourceText.slice(index, index + step);
        index += step;
        column += 1;
      }
      if (sourceText[index] !== '"') {
        throw new HoldFastError("syntax", startSite.line, startSite.column, "unterminated string literal");
      }
      index += 1;
      column += 1;
      if (utf8Bytes(stringValue).length > 256) {
        throw new HoldFastError(
          "limit",
          startSite.line,
          startSite.column,
          "string literal exceeds 256 UTF-8 bytes"
        );
      }
      tokens.push({ kind: "string", text: stringValue, site: startSite });
      continue;
    }
    let matchedMulti = null;
    for (const sym of MATH_MULTI_SYMBOLS) {
      if (sourceText.startsWith(sym, index)) {
        matchedMulti = sym;
        break;
      }
    }
    if (matchedMulti) {
      tokens.push({ kind: "symbol", text: matchedMulti, site: { line, column } });
      index += matchedMulti.length;
      column += matchedMulti.length;
      continue;
    }
    if (MATH_SINGLE_SYMBOLS.has(ch)) {
      if (!allowSemicolon && ch === ";") {
        throw new HoldFastError("syntax", line, column, "unexpected ';'");
      }
      tokens.push({ kind: "symbol", text: ch, site: { line, column } });
      index += 1;
      column += 1;
      continue;
    }
    const rest = sourceText.slice(index);
    const numMatch =
      /^(?:0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*)/.exec(
        rest
      );
    if (numMatch) {
      const rawNum = numMatch[0];
      const suffixRest = rest.slice(rawNum.length);
      const suffixMatch = /^(?:u8|u16|u32|u64|usize|byte|i8|i16|i32|i64)?/.exec(suffixRest);
      const suffix = suffixMatch ? suffixMatch[0] : "";
      const after = rest[rawNum.length + suffix.length] || "";
      if (/[A-Za-z0-9_]/.test(after)) {
        throw new HoldFastError("syntax", line, column, "invalid numeric literal");
      }
      const digits = rawNum.replace(/^0[xXbB]/, "").replace(/_/g, "");
      if (digits.length > MAX_LITERAL_DIGITS) {
        throw new HoldFastError(
          "limit",
          line,
          column,
          `integer literal exceeds ${MAX_LITERAL_DIGITS} digits`
        );
      }
      tokens.push({ kind: "nat", text: rawNum, suffix, site: { line, column } });
      const totalLen = rawNum.length + suffix.length;
      index += totalLen;
      column += totalLen;
      continue;
    }
    const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
    if (wordMatch) {
      const word = wordMatch[0];
      if (word === "effects") {
        throw new HoldFastError("syntax", line, column,
          "use 'effect' for named sets and confinement blocks, or '~>' for a signature bound");
      }
      tokens.push({ kind: "word", text: word, site: { line, column } });
      index += word.length;
      column += word.length;
      continue;
    }
    throw new HoldFastError("syntax", line, column, `unexpected character '${ch}'`);
  }
  const follower = hole ? sourceText[index] : allowSemicolon ? undefined : ";";
  tokens.push({ kind: "eof", text: "<eof>", site: { line, column }, offset: index, follower });
  return tokens;
}

function parseMathBigInt(text) {
  const cleaned = String(text).replace(/_/g, "");
  return BigInt(cleaned);
}

export class MathParser {
  constructor(tokens) {
    this.tokens = tokens;
    this.index = 0;
    this.genericTypeBinders = [];
    this.declarations = [];
    this.missingDelimiter = null;
    this.genericProbeDepth = 0;
    this.genericProbeTokens = 0;
  }

  get current() {
    return this.tokens[this.index];
  }

  peek(offset = 1) {
    return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)];
  }

  advance() {
    const tok = this.current;
    if (this.genericProbeDepth && ++this.genericProbeTokens > MAX_MATH_GENERIC_PROBE_TOKENS) {
      throw new HoldFastError("limit", tok.site.line, tok.site.column, "generic-application probes exceed 200000 inspected tokens");
    }
    this.index = Math.min(this.index + 1, this.tokens.length - 1);
    return tok;
  }

  match(kind, text = null) {
    if (this.current.kind === kind && (text === null || this.current.text === text)) {
      return this.advance();
    }
    return null;
  }

  expect(kind, text = null, label = null) {
    const tok = this.match(kind, text);
    if (!tok) {
      const desc = label || (text ? `'${text}'` : kind);
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        `expected ${desc}, found '${this.current.text}'`
      );
    }
    return tok;
  }

  expectName(role) {
    const token = this.expect("word", null, role);
    if (PURE_KEYWORDS.has(token.text)) {
      throw new HoldFastError("syntax", token.site.line, token.site.column, `expected ${role}, found keyword '${token.text}'`);
    }
    return token;
  }

  parseDottedName(role = "identifier") {
    const first = this.expectName(role);
    const parts = [first.text];
    while (this.match("symbol", ".")) {
      parts.push(this.expectName(role).text);
    }
    return { text: parts.join("."), site: first.site };
  }

  parseGenericParameters() {
    if (!this.match("symbol", "<")) return [];
    const params = [];
    if (!this.match("symbol", ">")) {
      while (true) {
        let mode = "type";
        let valueType = null;
        if (this.current.kind === "word" && (this.current.text === "ghost" || this.current.text === "const")) {
          mode = this.advance().text;
          valueType = this.parseType();
        } else if (this.current.kind === "word" && this.current.text === "region") {
          mode = "region";
          this.advance();
          this.match("symbol", "'");
        } else if (
          this.current.kind === "word" &&
          this.peek().kind === "word" &&
          this.peek().text !== "where"
        ) {
          mode = "value";
          valueType = this.parseType();
        }
        const nameTok = this.expectName("generic parameter name");
        if (mode === "type") {
          this.genericTypeBinders.push({ text: nameTok.text, site: nameTok.site });
        }
        params.push({ mode, valueType, name: nameTok.text, site: nameTok.site });
        if (this.match("symbol", ">")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ">")) break;
      }
    }
    return params;
  }

  parseGroupOrTuple(kind, site, parseItem) {
    const first = parseItem();
    if (this.match("symbol", ")")) return first;
    this.expect("symbol", ",");
    const items = [first, parseItem()];
    let trailingComma = null;
    while (!this.match("symbol", ")")) {
      const comma = this.expect("symbol", ",");
      if (this.match("symbol", ")")) {
        trailingComma = comma.site;
        break;
      }
      items.push(parseItem());
    }
    if (kind === "tuple_pat") {
      const close = this.tokens[this.index - 1].site;
      if (site.line === close.line && trailingComma) {
        throw new HoldFastError("syntax", trailingComma.line, trailingComma.column,
          "single-line tuple patterns cannot have a trailing comma");
      }
      if (site.line !== close.line && !trailingComma) {
        throw new HoldFastError("syntax", close.line, close.column,
          "multiline tuple patterns require a trailing comma");
      }
    }
    return { kind, items, site };
  }

  parseType(depth = 0) {
    const site = this.current.site;
    if (this.genericProbeDepth && depth + this.genericProbeDepth > MAX_MATH_GENERIC_PROBE_DEPTH) {
      throw new HoldFastError("limit", site.line, site.column, "generic-argument type nesting exceeds 256");
    }
    if (this.current.kind === "word" && ["in", "ref", "out", "owned", "ghost", "tracked"].includes(this.current.text)) {
      const mode = this.advance().text;
      if (this.match("symbol", "<")) {
        this.match("symbol", "'");
        this.parseDottedName("region");
        this.expect("symbol", ">");
      }
      const inner = this.parseType(depth + 1);
      return { kind: "mode_type", mode, inner, site };
    }
    if (this.current.kind === "word" && (this.current.text === "Fn" || this.current.text === "FnMut" || this.current.text === "FnOnce")) {
      const fnKind = this.advance().text;
      this.expect("symbol", "(");
      const params = [];
      if (!this.match("symbol", ")")) {
        while (true) {
          const parameterType = this.parseType(depth + 1);
          let parameterName = null;
          let parameterSite = null;
          if (this.current.kind === "word") {
            const parameterToken = this.advance();
            parameterName = parameterToken.text;
            parameterSite = parameterToken.site;
          }
          params.push({ type: parameterType, name: parameterName, site: parameterSite });
          if (this.match("symbol", ")")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ")")) break;
        }
      }
      if (this.match("symbol", "->") || (this.match("symbol", "-") && this.match("symbol", ">"))) {
        const result = this.parseType(depth + 1);
        if (this.current.text === "~>") {
          const marker = this.current.site;
          throw new HoldFastError("unsupported", marker.line, marker.column,
            "callable effect rows require the native compiler");
        }
        return { kind: "fn_type", fnKind, params, result, site };
      }
      return { kind: "fn_type", fnKind, params, result: { kind: "named_type", name: "Unit", args: [], site }, site };
    }
    if (this.match("symbol", "(")) {
      return this.parseGroupOrTuple("tuple_type", site, () => this.parseType(depth + 1));
    }
    const nameTok = this.expect("word", null, "type name");
    let name = nameTok.text;
    while (this.match("symbol", ".")) {
      name = `${name}.${this.expect("word", null, "type member").text}`;
    }
    const args = [];
    if (this.match("symbol", "<")) {
      if (!this.match("symbol", ">")) {
        while (true) {
          if (this.match("symbol", "'")) {
            const reg = this.parseDottedName("region");
            args.push({ kind: "region_arg", name: reg.text, site: reg.site });
          } else if (this.current.kind === "nat") {
            const natTok = this.advance();
            args.push({ kind: "nat_index", value: parseMathBigInt(natTok.text), site: natTok.site });
          } else if (
            (this.current.kind === "word" && this.peek().text === "(") ||
            (this.current.text === "(" && (
              (name === "Vec" && args.length === 1) ||
              (["Fin", "TextBuilder"].includes(name) && args.length === 0)
            ))
          ) {
            const expr = this.parsePostfix();
            args.push({ kind: "expr_index", expr, site: expr.site });
          } else {
            const tArg = this.parseType(depth + 1);
            args.push(tArg);
          }
          if (this.match("symbol", ">")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", ">")) break;
        }
      }
    }
    return { kind: "named_type", name, args, site };
  }

  parseParameters() {
    this.expect("symbol", "(");
    const params = [];
    if (!this.match("symbol", ")")) {
      while (true) {
        let mode = "value";
        if (
          this.current.kind === "word" &&
          ["const", "ghost", "tracked", "in", "ref", "out", "owned"].includes(this.current.text)
        ) {
          mode = this.advance().text;
        }
        if (this.current.kind === "word" && this.current.text === "this") {
          const thisTok = this.advance();
          params.push({
            mode,
            type: { kind: "named_type", name: "Self", args: [], site: thisTok.site },
            name: "this",
            site: thisTok.site,
          });
        } else {
          const parameterType = this.parseType();
          const parameterName = this.expectName("parameter name");
          params.push({ mode, type: parameterType, name: parameterName.text, site: parameterName.site });
        }
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
    }
    return params;
  }

  parsePattern() {
    const tok = this.current;
    if (tok.kind === "word" && tok.text === "_") {
      this.advance();
      return { kind: "wildcard", site: tok.site };
    }
    if (tok.kind === "nat") {
      this.advance();
      return { kind: "nat_pat", value: parseMathBigInt(tok.text), site: tok.site };
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return { kind: "bool_pat", value: tok.text === "true", site: tok.site };
    }
    if (this.match("symbol", "(")) {
      if (this.match("symbol", ")")) return { kind: "unit_pat", site: tok.site };
      return this.parseGroupOrTuple("tuple_pat", tok.site, () => this.parsePattern());
    }
    const nameTok = this.expect("word", null, "pattern");
    const isCtor = /^[A-Z]/.test(nameTok.text);
    if (this.match("symbol", "(")) {
      if (!isCtor) throw new HoldFastError("syntax", nameTok.site.line, nameTok.site.column, "constructor pattern requires an uppercase initial");
      const args = [];
      if (this.current.text === ")") {
        throw new HoldFastError("syntax", nameTok.site.line, nameTok.site.column, "a nullary constructor pattern is written without parentheses");
      }
      while (true) {
        let label = null;
        let labelSite = null;
        if (this.current.kind === "word" && this.peek().text === ":") {
          const lTok = this.advance();
          label = lTok.text;
          labelSite = lTok.site;
          this.expect("symbol", ":");
        }
        const pat = this.parsePattern();
        args.push({ label, labelSite, pattern: pat });
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
      return { kind: "ctor_pat", name: nameTok.text, args, site: nameTok.site };
    }
    if (isCtor) {
      return { kind: "ctor_pat", name: nameTok.text, args: [], site: nameTok.site };
    }
    return { kind: "var_pat", name: nameTok.text, site: nameTok.site };
  }

  parseArmPattern(arms) {
    const pattern = this.parsePattern();
    const covers = (left, right) => {
      if (left.kind === "var_pat" || left.kind === "wildcard") return true;
      if (left.kind !== right.kind) return false;
      if (left.kind === "ctor_pat") {
        return left.name === right.name && left.args.length === right.args.length &&
          left.args.every((arg, index) => covers(arg.pattern, right.args[index].pattern));
      }
      if (left.kind === "tuple_pat") {
        return left.items.length === right.items.length && left.items.every((item, index) => covers(item, right.items[index]));
      }
      return left.value === right.value;
    };
    const earlier = arms.find(({ pattern: prior }) => covers(prior, pattern))?.pattern;
    if (earlier) {
      const why = earlier.kind === "var_pat" ? `pattern '${earlier.name}' binds every value` : "pattern covers this case";
      throw new HoldFastError("type", pattern.site.line, pattern.site.column, `unreachable match arm: earlier ${why}`);
    }
    return pattern;
  }

  parseProofBlock(postconditions = []) {
    const site = this.expect("word", "proof").site;
    const steps = [];
    this.parseProofSteps(steps);
    if (!steps.length && (postconditions.length !== 1 || postconditions[0].role !== "ensures")) {
      const kind = postconditions.length > 1 ? "type" : "syntax";
      throw new HoldFastError(kind, site.line, site.column, "proof {} requires exactly one ensures clause");
    }
    return { kind: "proof", steps, site };
  }

  parseProofSteps(steps) {
    this.expect("symbol", "{");
    while (!this.match("symbol", "}")) {
      if (this.match("word", "calc")) {
        this.parseCalculation(steps);
      } else {
        const site = this.expect("word", "assert").site;
        const prop = this.parseExpression();
        this.parseAssertionTail(steps);
        steps.push({ kind: "assert", prop, site });
      }
    }
  }

  parseCalculation(steps) {
    this.expect("symbol", "{");
    let left = this.parseRange();
    this.expect("symbol", ";");
    let direction = null;
    do {
      const { kind, text: op, site } = this.current;
      if (kind !== "symbol" || !PURE_COMPARISON_OPERATORS.has(op) || op === "!=") {
        throw new HoldFastError("syntax", site.line, site.column, "expected a calculation step");
      }
      if (op !== "==") {
        if (direction && direction !== op[0]) {
          throw new HoldFastError("syntax", site.line, site.column, "calculation changes direction");
        }
        direction = op[0];
      }
      this.advance();
      const right = this.parseRange();
      this.parseAssertionTail(steps);
      steps.push({ kind: "assert", prop: { kind: "binary", op, left, right, site }, site });
      left = right;
    } while (!this.match("symbol", "}"));
  }

  parseAssertionTail(steps) {
    if (this.match("word", "by")) {
      if (this.current.text === "{") {
        if (this.peek().text === "}") {
          const { line, column } = this.current.site;
          throw new HoldFastError("type", line, column, "empty justification block");
        }
        this.parseProofSteps(steps);
        return;
      }
      this.parseExpression();
    }
    this.expect("symbol", ";");
  }

  declarationBodyEnd() {
    if (this.match("symbol", "}")) return true;
    if (this.current.kind !== "eof") return false;
    // Keep the partial declaration for highlighting. Refuse the module after collecting it.
    this.missingDelimiter ??= "}";
    return true;
  }

  skipBalancedGroup(open) {
    const pairs = { "(": ")", "[": "]", "{": "}" };
    this.expect("symbol", open);
    const expected = [pairs[open]];
    while (expected.length) {
      const { kind, text } = this.current;
      if (kind === "eof" && open === "{") {
        this.missingDelimiter = expected.at(-1);
        return;
      }
      if (kind === "eof" || (kind === "symbol" && [")", "]", "}"].includes(text))) {
        this.expect("symbol", expected.pop());
      } else {
        if (kind === "symbol" && Object.hasOwn(pairs, text)) expected.push(pairs[text]);
        this.advance();
      }
    }
  }

  parseContractClauses() {
    const requires = [];
    const ensures = [];
    let decreases = null;
    while (
      (this.current.kind === "symbol" && this.current.text === "~>") ||
      (this.current.kind === "word" &&
        ["where", "requires", "ensures", "restores", "decreases"].includes(this.current.text))
    ) {
      const kw = this.advance();
      if (kw.text === "where") {
        this.expect("word", null, "constrained type parameter");
        this.expect("symbol", ":");
        throw new HoldFastError("unsupported", kw.site.line, kw.site.column,
          "interface constraints require the native compiler");
      } else if (kw.text === "~>") {
        do {
          this.parseImplication();
          while (this.match("symbol", "|")) this.parseImplication();
        } while (this.match("symbol", ","));
      } else if (kw.text === "decreases") {
        decreases = this.parseExpression();
      } else {
        const start = this.index - 1;
        const expr = this.parseExpression();
        const text = this.tokens.slice(start, this.index)
          .map(token => token.kind === "string" ? JSON.stringify(token.text) : token.text + (token.suffix || ""))
          .join(" ");
        const clauses = kw.text === "requires" ? requires : ensures;
        clauses.push({ role: kw.text, expr, site: kw.site, text });
      }
    }
    return { requires, ensures, decreases };
  }

  parseModule() {
    this.expect("word", "module");
    const modName = this.parseDottedName("module name");
    this.expect("symbol", ";");
    const declarations = this.parseDeclarations();
    return {
      name: modName.text,
      site: modName.site,
      declarations,
      genericTypeBinders: this.genericTypeBinders,
    };
  }

  parseDeclarations() {
    const declarations = this.declarations;
    while (this.current.kind !== "eof") {
      if (this.match("word", "import")) {
        const impName = this.parseDottedName("imported module");
        throw new HoldFastError("unsupported", impName.site.line, impName.site.column,
          `import '${impName.text}' requires native module resolution`);
      }
      let visibility = "public";
      if (
        this.current.kind === "word" &&
        ["public", "private", "internal"].includes(this.current.text)
      ) {
        visibility = this.advance().text;
      } else {
        throw new HoldFastError(
          "syntax",
          this.current.site.line,
          this.current.site.column,
          `expected 'public' or 'private' declaration, found '${this.current.text}'`
        );
      }
      if (this.current.kind === "word" && this.current.text === "effect") {
        throw new HoldFastError("unsupported", this.current.site.line, this.current.site.column,
          "effect declarations require the native compiler");
      }
      if (this.match("word", "alias") || this.match("word", "type")) {
        const nameTok = this.expectName("type alias name");
        const generics = this.parseGenericParameters();
        const targetType = this.match("symbol", "=") ? this.parseType() : null;
        this.expect("symbol", ";");
        declarations.push({
          kind: "alias",
          visibility,
          name: nameTok.text,
          generics,
          targetType,
          site: nameTok.site,
        });
        continue;
      }
      if (this.match("word", "record")) {
        const nameTok = this.expectName("record name");
        const generics = this.parseGenericParameters();
        const fields = this.current.kind === "symbol" && this.current.text === "(" ? this.parseParameters() : [];
        const invariants = [];
        while (this.match("word", "invariant")) {
          const invName = this.expectName("invariant name");
          this.expect("symbol", ":");
          const invExpr = this.parseExpression();
          invariants.push({ name: invName.text, expr: invExpr, site: invName.site });
        }
        const properties = [];
        if (this.match("symbol", "{")) {
          while (!this.declarationBodyEnd()) {
            if (["public", "private", "internal"].includes(this.current.text)) {
              this.advance();
            }
            const propType = this.parseType();
            const propName = this.expectName("property name");
            this.expect("symbol", "=>");
            const propExpr = this.parseExpression();
            this.expect("symbol", ";");
            properties.push({
              name: propName.text,
              type: propType,
              expr: propExpr,
              site: propName.site,
            });
          }
        } else {
          this.expect("symbol", ";");
        }
        declarations.push({
          kind: "record",
          visibility,
          name: nameTok.text,
          generics,
          fields,
          invariants,
          properties,
          site: nameTok.site,
        });
        continue;
      }
      if (
        this.match("word", "union") ||
        this.match("word", "inductive") ||
        this.match("word", "coinductive")
      ) {
        const nameTok = this.expectName("union name");
        const generics = this.parseGenericParameters();
        this.expect("symbol", "{");
        const cases = [];
        while (!this.declarationBodyEnd()) {
          const caseName = this.expectName("union case");
          if (!/^[A-Z]/.test(caseName.text)) {
            throw new HoldFastError("syntax", caseName.site.line, caseName.site.column, "constructor declaration requires an uppercase initial");
          }
          let caseFields = [];
          if (this.current.kind === "symbol" && this.current.text === "(") {
            if (this.tokens[this.index + 1]?.kind === "symbol" && this.tokens[this.index + 1]?.text === ")") {
              throw new HoldFastError(
                "syntax",
                this.current.site.line,
                this.current.site.column,
                "nullary constructor declaration omits '()' (write 'Name;')"
              );
            }
            caseFields = this.parseParameters();
          }
          this.expect("symbol", ";");
          cases.push({ name: caseName.text, fields: caseFields, site: caseName.site });
        }
        declarations.push({
          kind: "union",
          visibility,
          name: nameTok.text,
          generics,
          cases,
          site: nameTok.site,
        });
        continue;
      }
      if (this.match("word", "interface") || this.match("word", "impl")) {
        const kw = this.tokens[this.index - 1];
        const genericsBefore = this.parseGenericParameters();
        let name = kw.text;
        let site = kw.site;
        let genericsAfter = [];
        if (this.current.kind === "word") {
          const nameTok = this.parseDottedName("declaration name");
          name = nameTok.text;
          site = nameTok.site;
          genericsAfter = this.parseGenericParameters();
        }
        this.skipBalancedGroup("{");
        declarations.push({
          kind: kw.text,
          visibility,
          name,
          generics: [...genericsBefore, ...genericsAfter],
          site,
        });
        continue;
      }
      if (this.match("word", "theorem") || this.match("word", "lemma")) {
        const role = this.tokens[this.index - 1].text;
        const nameTok = this.expectName(`${role} name`);
        const generics = this.parseGenericParameters();
        const parameters = this.parseParameters();
        const contracts = this.parseContractClauses();
        const proof = this.current.text === "proof" ? this.parseProofBlock(contracts.ensures) : null;
        declarations.push({
          kind: "lemma",
          role,
          visibility,
          name: nameTok.text,
          generics,
          parameters,
          contracts,
          proof,
          site: nameTok.site,
        });
        continue;
      }
      const isConst = Boolean(this.match("word", "const"));
      const isDefinition = Boolean(this.match("word", "definition"));
      const returnType = this.parseType();
      const nameTok = this.expectName("declaration name");
      if (isConst && this.match("symbol", "=")) {
        const value = this.parseExpression();
        this.expect("symbol", ";");
        declarations.push({
          kind: "constant",
          visibility,
          name: nameTok.text,
          valueType: returnType,
          value,
          site: nameTok.site,
        });
        continue;
      }
      const generics = this.parseGenericParameters();
      const isProperty = generics.length === 0 && this.current.text === "=>";
      const parameters = isProperty ? [] : this.parseParameters();
      const contracts = isProperty
        ? { requires: [], ensures: [], decreases: null }
        : this.parseContractClauses();
      const proof = !isProperty && this.current.text === "proof" ? this.parseProofBlock() : null;
      let body = null;
      if (this.match("symbol", "=>")) {
        const expr = this.parseExpression();
        this.expect("symbol", ";");
        body = { kind: "expr_body", expr, site: expr.site };
      } else if (this.current.text === "{") {
        body = this.parseBlock();
      } else {
        this.expect("symbol", ";");
      }
      declarations.push({
        kind: isDefinition ? "definition" : "function",
        visibility,
        isConst,
        isProperty,
        name: nameTok.text,
        generics,
        parameters,
        returnType,
        contracts,
        proof,
        body,
        site: nameTok.site,
      });
    }
    if (this.missingDelimiter) this.expect("symbol", this.missingDelimiter);
    return declarations;
  }

  parseBlock() {
    const site = this.expect("symbol", "{").site;
    const statements = [];
    while (!this.declarationBodyEnd()) {
      statements.push(this.parseStatement());
    }
    return { kind: "block", statements, site };
  }

  parseStatement() {
    const tok = this.current;
    if (tok.kind === "word" && tok.text === "effect") {
      throw new HoldFastError("unsupported", tok.site.line, tok.site.column,
        "effect confinement requires the native compiler");
    }
    if (this.match("word", "return")) {
      if (this.match("symbol", ";")) {
        return { kind: "return", value: { kind: "unit", site: tok.site }, site: tok.site };
      }
      const value = this.parseExpression();
      this.expect("symbol", ";");
      return { kind: "return", value, site: tok.site };
    }
    if (this.match("word", "if")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenBranch = this.parseBlock();
      let elseBranch = null;
      if (this.match("word", "else")) {
        elseBranch = this.current.text === "if" ? { kind: "block", statements: [this.parseStatement()], site: this.current.site } : this.parseBlock();
      }
      return { kind: "if_stmt", condition, thenBranch, elseBranch, site: tok.site };
    }
    if (this.match("word", "match")) {
      this.expect("symbol", "(");
      const scrutinee = this.parseExpression();
      this.expect("symbol", ")");
      this.expect("symbol", "{");
      const arms = [];
      while (!this.declarationBodyEnd()) {
        const pattern = this.parseArmPattern(arms);
        this.expect("symbol", "=>");
        const armBody = this.current.text === "{" ? this.parseBlock() : { kind: "expr_body", expr: this.parseExpression(), site: this.current.site };
        this.match("symbol", ",");
        arms.push({ pattern, body: armBody });
      }
      this.match("symbol", ";");
      return { kind: "match_stmt", scrutinee, arms, site: tok.site };
    }
    if (this.match("word", "foreach")) {
      this.expect("symbol", "(");
      const mode = this.current;
      if (this.match("word", "ref")) {
        throw new HoldFastError("unsupported", mode.site.line, mode.site.column,
          "exclusive element loans require the native compiler");
      }
      if (!this.match("word", "in")) this.expect("word", "let");
      const binder = this.expectName("loop variable");
      let index = null;
      if (this.match("symbol", ",")) {
        this.expect("word", "let");
        index = this.expectName("collection index");
        if (index.text === binder.text) {
          throw new HoldFastError("name", index.site.line, index.site.column, "duplicate collection index");
        }
      }
      this.expect("word", "in");
      const rangeExpr = this.parseExpression();
      this.expect("symbol", ")");
      if (rangeExpr.kind === "range" && (index || mode.text !== "let")) {
        const site = index?.site ?? mode.site;
        throw new HoldFastError("type", site.line, site.column, "range iteration takes one let binding");
      }
      const invariants = [];
      while (this.match("word", "invariant")) {
        invariants.push(this.parseExpression());
      }
      const body = this.parseBlock();
      return {
        kind: "foreach_stmt",
        binder,
        index,
        range: rangeExpr,
        invariants,
        body,
        site: tok.site,
      };
    }
    if (this.match("word", "while")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const invariants = [];
      const decreases = [];
      for (;;) {
        if (this.match("word", "invariant")) {
          invariants.push(this.parseExpression());
        } else if (this.match("word", "decreases")) {
          decreases.push(this.parseExpression());
        } else {
          break;
        }
      }
      const body = this.parseBlock();
      return { kind: "while_stmt", condition, invariants, decreases, body, site: tok.site };
    }
    if (this.match("word", "open")) {
      this.skipBalancedGroup("(");
      this.expect("word", "lifts");
      do {
        this.expectName("invariant name");
      } while (this.match("symbol", ",") && this.current.text !== "{");
      const body = this.parseBlock();
      return { kind: "open_stmt", body, site: tok.site };
    }
    if (
      this.current.kind === "word" &&
      ["let", "var", "const"].includes(this.current.text)
    ) {
      const kw = this.advance();
      const savedIdx = this.index;
      const constructorPattern = this.current.kind === "word" && /^[A-Z]/.test(this.current.text) &&
        (this.peek().text === "(" || this.peek().text === "=");
      if ((kw.text === "let" && constructorPattern) ||
          (kw.text !== "const" && this.parenthesizedBefore("="))) {
        const pattern = this.parsePattern();
        if (this.match("symbol", "=")) {
          if (kw.text === "var") {
            throw new HoldFastError("unsupported", kw.site.line, kw.site.column,
              "mutable destructuring requires the native compiler");
          }
          const value = this.parseExpression();
          let elseBlock = null;
          if (this.match("word", "else")) {
            elseBlock = this.parseBlock();
          }
          this.match("symbol", ";");
          return {
            kind: "let_pattern",
            pattern,
            value,
            elseBlock,
            site: kw.site,
          };
        }
        this.index = savedIdx;
      }
      let annotation = null;
      if (this.current.kind === "word" && this.current.text === "_") {
        this.advance();
        this.expect("symbol", "=");
        const value = this.parseExpression();
        this.expect("symbol", ";");
        return { kind: "local", role: kw.text, annotation: null, name: "_", value, site: kw.site };
      }
      if (this.current.text === "(" ||
          (this.current.kind === "word" && (this.peek().kind === "word" || this.peek().text === "<"))) {
        annotation = this.parseType();
      }
      const nameTok = this.expectName("local variable name");
      this.expect("symbol", "=");
      const value = this.parseExpression();
      this.expect("symbol", ";");
      return {
        kind: "local",
        role: kw.text,
        annotation,
        name: nameTok.text,
        nameSite: nameTok.site,
        value,
        site: kw.site,
      };
    }
    if (
      this.current.kind === "word" &&
      !HOLDFAST_GRAMMAR_KEYWORD_SET.has(this.current.text) &&
      this.peek().kind === "word" &&
      this.peek(2).text === "="
    ) {
      throw new HoldFastError(
        "syntax",
        this.current.site.line,
        this.current.site.column,
        TYPED_LOCAL_DIAGNOSTIC
      );
    }
    const lhs = this.parseExpression();
    if (this.current.kind === "symbol" && ["&=", "|=", "^="].includes(this.current.text)) {
      const op = this.current;
      throw new HoldFastError("unsupported", op.site.line, op.site.column,
        "bitwise assignments on fixed-width integers require the native compiler");
    }
    if (
      this.current.kind === "symbol" &&
      ["=", "+=", "-="].includes(this.current.text)
    ) {
      const op = this.advance();
      const rhs = this.parseExpression();
      this.expect("symbol", ";");
      return { kind: "assign", op: op.text, target: lhs, value: rhs, site: op.site };
    }
    this.expect("symbol", ";");
    return { kind: "expr_stmt", expr: lhs, site: lhs.site };
  }

  parseExpression() {
    const tok = this.current;
    if (this.match("word", "if")) {
      this.expect("symbol", "(");
      const condition = this.parseExpression();
      this.expect("symbol", ")");
      const thenExpr = this.parseExpression();
      this.expect("word", "else");
      const elseExpr = this.parseExpression();
      return { kind: "if_expr", condition, thenExpr, elseExpr, site: tok.site };
    }
    if (this.match("word", "forall") || this.match("word", "exists")) {
      const qKind = tok.text;
      const params = this.parseParameters();
      const guard = this.match("word", "when") ? this.parseImplication() : null;
      this.expect("symbol", "=>");
      const body = this.parseExpression();
      return { kind: "quantifier", qKind, params, guard, body, site: tok.site };
    }
    if (this.isLambdaStart()) {
      return this.parseLambda();
    }
    return this.parseImplication();
  }

  isLambdaStart() {
    return (this.current.kind === "word" && this.peek().text === "=>") || this.parenthesizedBefore("=>");
  }

  parenthesizedBefore(symbol) {
    if (this.current.text !== "(") return false;
    let depth = 0;
    for (let i = this.index; i < this.tokens.length; i += 1) {
      if (this.tokens[i].kind !== "symbol") continue;
      if (this.tokens[i].text === "(") depth += 1;
      else if (this.tokens[i].text === ")") {
        depth -= 1;
        if (depth === 0) {
          return this.tokens[i + 1]?.text === symbol;
        }
      }
    }
    return false;
  }

  parseLambda() {
    const site = this.current.site;
    if (this.current.kind === "word") {
      const parameterName = this.advance();
      this.expect("symbol", "=>");
      const body = this.parseExpression();
      return {
        kind: "lambda",
        params: [{ mode: "value", type: null, name: parameterName.text, site: parameterName.site }],
        body,
        site,
      };
    }
    const params = this.parseParameters();
    this.expect("symbol", "=>");
    const body = this.parseExpression();
    return { kind: "lambda", params, body, site };
  }

  parseImplication() {
    let left = this.parseDisjunction();
    if (
      this.current.kind === "symbol" &&
      (this.current.text === "==>" || this.current.text === "<==>")
    ) {
      const op = this.advance();
      const right = this.parseImplication();
      return { kind: "binary", op: op.text, left, right, site: op.site };
    }
    return left;
  }

  parseDisjunction() {
    let left = this.parseConjunction();
    while (this.current.kind === "symbol" && this.current.text === "||") {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseConjunction(), site: op.site };
    }
    return left;
  }

  parseConjunction() {
    let left = this.parseComparison();
    while (this.current.kind === "symbol" && this.current.text === "&&") {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseComparison(), site: op.site };
    }
    return left;
  }

  parseComparison() {
    let left = this.parseRange();
    if (this.current.kind === "word" && this.current.text === "is") {
      const isTok = this.advance();
      const pattern = this.parsePattern();
      return { kind: "is_expr", target: left, pattern, site: isTok.site };
    }
    if (
      this.current.kind === "symbol" &&
      PURE_COMPARISON_OPERATORS.has(this.current.text)
    ) {
      const op = this.advance();
      const right = this.parseRange();
      return { kind: "binary", op: op.text, left, right, site: op.site };
    }
    return left;
  }

  parseRange() {
    const left = this.parseAdditive();
    if (this.current.kind === "symbol" && this.current.text === "..") {
      const op = this.advance();
      const right = this.parseAdditive();
      return { kind: "range", low: left, high: right, site: op.site };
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
      left = {
        kind: "binary",
        op: op.text,
        left,
        right: this.parseMultiplicative(),
        site: op.site,
      };
    }
    return left;
  }

  parseMultiplicative() {
    let left = this.parseWithUpdate();
    while (
      this.current.kind === "symbol" &&
      (this.current.text === "*" || this.current.text === "/" || this.current.text === "%")
    ) {
      const op = this.advance();
      left = { kind: "binary", op: op.text, left, right: this.parseWithUpdate(), site: op.site };
    }
    return left;
  }

  parseWithUpdate() {
    let base = this.parseUnary();
    while (this.current.kind === "word" && this.current.text === "with") {
      const withTok = this.advance();
      this.expect("symbol", "{");
      const updates = [];
      if (!this.match("symbol", "}")) {
        while (true) {
          const fieldTok = this.expect("word", null, "field name");
          this.expect("symbol", "=");
          const value = this.parseExpression();
          updates.push({ field: fieldTok.text, value, site: fieldTok.site });
          if (this.match("symbol", "}")) break;
          this.expect("symbol", ",");
          if (this.match("symbol", "}")) break;
        }
      }
      base = { kind: "with_update", base, updates, site: withTok.site };
    }
    return base;
  }

  parseUnary() {
    if (
      this.current.kind === "symbol" &&
      (this.current.text === "!" || this.current.text === "-")
    ) {
      const op = this.advance();
      return { kind: "unary", op: op.text, operand: this.parseUnary(), site: op.site };
    }
    if (
      this.current.kind === "word" &&
      ["in", "ref", "out", "move"].includes(this.current.text)
    ) {
      const modeTok = this.advance();
      return { kind: "loan_arg", mode: modeTok.text, operand: this.parseUnary(), site: modeTok.site };
    }
    return this.parsePostfix();
  }

  genericFollower() {
    const tok = this.current;
    if (tok.kind === "eof") return MATH_GENERIC_FOLLOW_SYMBOLS.has(tok.follower);
    if (tok.kind === "word") return tok.text === "is" || tok.text === "as";
    if (tok.kind !== "symbol" || !MATH_GENERIC_FOLLOW_SYMBOLS.has(tok.text)) return false;
    if (tok.text === "?") {
      const next = this.peek();
      if (next.site.line === tok.site.line && next.site.column === tok.site.column + 1 &&
          (next.kind === "word" || [".", "?"].includes(next.text))) return false;
    }
    return true;
  }

  tryGenericArguments() {
    if (this.current.kind !== "symbol" || this.current.text !== "<") return null;
    const start = this.index;
    const { line, column } = this.current.site;
    if (this.genericProbeDepth >= MAX_MATH_GENERIC_PROBE_DEPTH) {
      throw new HoldFastError("limit", line, column, "generic-application probe nesting exceeds 256");
    }
    this.genericProbeDepth += 1;
    let accepted = false;
    try {
      this.advance();
      const args = [];
      do {
        const tok = this.current;
        if (this.match("symbol", "'")) {
          const region = this.parseDottedName("region");
          args.push({ kind: "region_arg", name: region.text, site: region.site });
        } else if (this.match("nat")) {
          args.push({ kind: "nat_index", value: parseMathBigInt(tok.text), site: tok.site });
        } else {
          args.push(this.parseType());
        }
        if (this.match("symbol", ">")) break;
        this.expect("symbol", ",");
      } while (!this.match("symbol", ">"));
      accepted = this.genericFollower();
      return accepted ? args : null;
    } catch (err) {
      if (!(err instanceof HoldFastError) || err.kind !== "syntax") throw err;
      return null;
    } finally {
      this.genericProbeDepth -= 1;
      if (!accepted) this.index = start;
    }
  }

  parsePostfix() {
    let target = this.parsePrimaryExpression();
    while (true) {
      if (this.match("symbol", ".")) {
        const memberTok = this.expect("word", null, "member name");
        target = {
          kind: "member",
          object: target,
          member: memberTok.text,
          memberSite: memberTok.site,
          site: memberTok.site,
        };
        continue;
      }
      if (this.match("symbol", "[")) {
        const index = this.parseExpression();
        this.expect("symbol", "]");
        target = { kind: "index", target, index, site: target.site };
        continue;
      }
      const typeArgs = this.tryGenericArguments();
      if (typeArgs) {
        target = { kind: "generic_application", target, typeArgs, site: target.site };
        continue;
      }
      if (this.current.text === "(") {
        const specialization = target.kind === "generic_application" ? target : null;
        const callArgs = this.parseCallArguments();
        target = {
          kind: "call",
          callee: specialization?.target ?? target,
          typeArgs: specialization?.typeArgs ?? [],
          args: callArgs,
          site: target.site,
        };
        continue;
      }
      if (this.match("symbol", "?")) {
        target = { kind: "try_expr", operand: target, site: target.site };
        continue;
      }
      break;
    }
    return target;
  }

  parseCallArguments() {
    this.expect("symbol", "(");
    const args = [];
    if (!this.match("symbol", ")")) {
      while (true) {
        let label = null;
        let labelSite = null;
        if (this.current.kind === "word" && this.peek().text === ":") {
          const lTok = this.advance();
          label = lTok.text;
          labelSite = lTok.site;
          this.expect("symbol", ":");
        }
        let mode = null;
        if (
          this.current.kind === "word" &&
          ["in", "ref", "out", "move"].includes(this.current.text)
        ) {
          mode = this.advance().text;
        }
        const value = this.parseExpression();
        args.push({ label, labelSite, mode, value, site: value.site });
        if (this.match("symbol", ")")) break;
        this.expect("symbol", ",");
        if (this.match("symbol", ")")) break;
      }
    }
    return args;
  }

  parsePrimaryExpression() {
    const tok = this.current;
    if (tok.kind === "nat") {
      this.advance();
      return { kind: "nat", value: parseMathBigInt(tok.text), site: tok.site };
    }
    if (tok.kind === "string") {
      this.advance();
      return { kind: "string", value: tok.text, site: tok.site };
    }
    if (tok.kind === "format") {
      this.advance();
      return { kind: "format_string", segments: tok.segments, site: tok.site };
    }
    if (tok.kind === "word" && (tok.text === "true" || tok.text === "false")) {
      this.advance();
      return { kind: "bool", value: tok.text === "true", site: tok.site };
    }
    if (this.match("word", "match")) {
      this.expect("symbol", "(");
      const scrutinee = this.parseExpression();
      this.expect("symbol", ")");
      this.expect("symbol", "{");
      const arms = [];
      while (this.current.kind !== "eof" && this.current.text !== "}") {
        const pattern = this.parseArmPattern(arms);
        this.expect("symbol", "=>");
        const expr = this.parseExpression();
        this.match("symbol", ",");
        arms.push({ pattern, expr });
      }
      this.expect("symbol", "}");
      return { kind: "match_expr", scrutinee, arms, site: tok.site };
    }
    if (this.match("symbol", "(")) {
      if (this.match("symbol", ")")) {
        return { kind: "unit", site: tok.site };
      }
      return this.parseGroupOrTuple("tuple", tok.site, () => this.parseExpression());
    }
    if (tok.kind === "word") {
      this.advance();
      return { kind: "name", name: tok.text, site: tok.site };
    }
    throw new HoldFastError(
      "syntax",
      tok.site.line,
      tok.site.column,
      `expected expression, found '${tok.text}'`
    );
  }
}

export const MATH_BUILTINS = new Set([
  "VNil",
  "VCons",
  "Prepend",
  "At",
  "FZero",
  "FSucc",
  "Zero",
  "Succ",
  "Some",
  "None",
  "Ok",
  "Err",
]);

let cachedMathSyntax = null;

export function parseMathSyntax(sourceText, allowFragment = false) {
  const cached = cachedMathSyntax?.deref();
  if (cached?.sourceText === sourceText) return cached;
  const parser = new MathParser(tokenizeMathSource(sourceText));
  const hasModuleHeader = parser.current.kind === "word" && parser.current.text === "module";
  let module = null;
  let error = null;
  try {
    if (allowFragment && !hasModuleHeader) parser.parseDeclarations();
    else module = parser.parseModule();
  } catch (failure) {
    error = failure;
  }
  const syntax = { sourceText, module, declarations: parser.declarations, error };
  if (hasModuleHeader) cachedMathSyntax = syntaxReference(syntax);
  return syntax;
}

function mathEscape(source, offset, line, column) {
  const code = source[offset + 1];
  const escapes = { n: "\n", r: "\r", t: "\t", '"': '"', "'": "'", "\\": "\\", "0": "\0" };
  if (Object.hasOwn(escapes, code)) return { value: escapes[code], end: offset + 2 };
  const scalar = /^\\u\{([0-9a-fA-F]{1,6})\}/.exec(source.slice(offset, offset + 10));
  if (scalar) {
    const cp = parseInt(scalar[1], 16);
    if (cp <= 0x10ffff && !(cp >= 0xd800 && cp <= 0xdfff)) {
      return { value: String.fromCodePoint(cp), end: offset + scalar[0].length };
    }
  }
  throw new HoldFastError("syntax", line, column, "invalid string escape");
}

function readFormatTemplate(source, start, line, column, depth) {
  if (depth > MAX_EXPRESSION_DEPTH) throw new HoldFastError("limit", line, column, "format nesting exceeds limit");
  const segments = [];
  let literal = "";
  let index = start + 2;
  column += 2;
  while (index < source.length && !/[\r\n]/.test(source[index])) {
    const ch = source[index];
    if (ch === '"') {
      if (literal) segments.push({ kind: "text", value: literal });
      return { segments, end: index + 1, column: column + 1 };
    }
    if (ch === "\\") {
      const escape = mathEscape(source, index, line, column);
      literal += escape.value;
      column += escape.end - index;
      index = escape.end;
    } else if (source.startsWith("{{", index) || source.startsWith("}}", index)) {
      literal += ch;
      index += 2;
      column += 2;
    } else if (ch === "{") {
      if (literal) segments.push({ kind: "text", value: literal });
      literal = "";
      const tokens = tokenizeMathSource(source, { hole: { index: index + 1, line, column: column + 1, depth } });
      const parser = new MathParser(tokens);
      const expr = parser.parseExpression();
      if (parser.current.kind !== "eof") {
        throw new HoldFastError("syntax", line, parser.current.site.column, "unexpected token in interpolation hole");
      }
      index = parser.current.offset;
      column = parser.current.site.column;
      let spec = "";
      if (source[index] === ":") {
        const match = /^:([^\s"'{}()[\]:]+)\}/u.exec(source.slice(index));
        if (!match) throw new HoldFastError("syntax", line, column, "invalid interpolation format specifier");
        spec = match[1];
        index += spec.length + 1;
        column += Array.from(spec).length + 1;
      }
      if (source[index] !== "}") throw new HoldFastError("syntax", line, column, "unclosed interpolation hole");
      segments.push({ kind: "hole", expr, spec });
      index += 1;
      column += 1;
    } else if (ch === "}") {
      throw new HoldFastError("syntax", line, column, "unescaped closing brace in format string");
    } else {
      const codepoint = String.fromCodePoint(source.codePointAt(index));
      literal += codepoint;
      index += codepoint.length;
      column += 1;
    }
  }
  throw new HoldFastError("syntax", line, column, "unterminated format string");
}
