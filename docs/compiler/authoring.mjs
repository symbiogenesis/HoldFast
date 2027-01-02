// SPDX-License-Identifier: Apache-2.0
import { HoldFastError, normalizeNewlines, isPascalCase } from "./source.mjs";
import { PURE_KEYWORDS, PURE_UNSUPPORTED, tokenizePureSource, parsePureModule } from "./pure-parser.mjs";
import { extractPureDocumentation } from "./pure-facts.mjs";
import { translatePureSource } from "./pure.mjs";

function isCamelCase(text) {
  return /^[a-z][A-Za-z0-9]*$/.test(text);
}

function collectPureFormatParts(sourceText) {
  const source = normalizeNewlines(sourceText);
  const tokens = tokenizePureSource(source, { keepComments: true }).filter((t) => t.kind !== "eof");
  return tokens.map((token, index) => {
    const previous = tokens[index - 1];
    const blankBefore = !!previous && token.site.line > previous.site.line + 1;
    const inline = token.kind === "comment" && !!previous && token.site.line === previous.site.line;
    return { ...token, blankBefore, inline };
  });
}

function renderPureParts(parts) {
  const lines = [];
  let current = "";
  let indent = 0;
  let complete = false;
  let previous;

  function flush() {
    if (current) lines.push("    ".repeat(indent) + current);
    current = "";
  }
  function blank() {
    flush();
    if (lines.length && lines.at(-1) !== "") lines.push("");
  }
  for (const part of parts) {
    const spelling = part.text;
    if (previous?.kind === "comment" && part.blankBefore) blank();
    if (part.kind === "comment") {
      if (part.inline && current) {
        current = current.trimEnd() + " " + spelling;
        flush();
      } else if (part.inline && lines.length) {
        while (lines.at(-1) === "") lines.pop();
        lines[lines.length - 1] += " " + spelling;
      } else {
        flush();
        if (!indent && complete) blank();
        complete = false;
        lines.push("    ".repeat(indent) + spelling);
      }
    } else {
      if (!indent && complete) blank();
      complete = false;
      if (spelling === "{" || spelling === "}") {
        flush();
        if (spelling === "}") indent -= 1;
        lines.push("    ".repeat(indent) + spelling);
        if (spelling === "{") indent += 1;
        complete = indent === 0;
      } else if (spelling === ";") {
        current = current.trimEnd() + ";";
        flush();
        complete = indent === 0;
      } else if ([",", ":", ")", "."].includes(spelling)) {
        current = current.trimEnd() + spelling + ([")", "."].includes(spelling) ? "" : " ");
      } else if (spelling === "(") {
        if (["if", "return"].includes(previous?.text)) current += " ";
        current += "(";
      } else if (["=", "=>", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(spelling)) {
        current = current.trimEnd() + " " + spelling + " ";
      } else {
        if (current && !/[ (!.]$/.test(current)) current += " ";
        current += spelling;
      }
    }
    previous = part;
  }
  flush();
  return lines.join("\n") + "\n";
}

export function formatPureSource(sourceText) {
  translatePureSource(sourceText);
  const parts = collectPureFormatParts(sourceText);
  const result = renderPureParts(parts);
  if (result === sourceText) return result;
  translatePureSource(result);
  const rendered = collectPureFormatParts(result);
  const unchanged = parts.length === rendered.length && parts.every((part, i) => {
    const copy = rendered[i];
    return part.kind === copy.kind && part.text === copy.text && part.inline === copy.inline &&
      (!part.text.startsWith("///") || part.inline || parts[i + 1]?.blankBefore === rendered[i + 1]?.blankBefore);
  });
  if (!unchanged || renderPureParts(rendered) !== result) {
    throw new HoldFastError("format", 1, 1, "formatting changed tokens, comments or documentation attachment");
  }
  return result;
}

function unwrapPureGroup(expr) {
  let current = expr;
  while (current.kind === "group") {
    current = current.children[0];
  }
  return current;
}

function lintPureExpression(expr, findings) {
  if (
    expr.kind === "binary" &&
    expr.value === "==" &&
    expr.children.some((child) => unwrapPureGroup(child).kind === "bool")
  ) {
    findings.push({
      code: "HOLDFAST103",
      message: "Boolean literal comparison is redundant; prefer direct Boolean logic",
      line: expr.site.line,
      column: expr.site.column,
    });
  }
  for (const child of expr.children) {
    lintPureExpression(child, findings);
  }
}

function lintPureBinding(name, findings) {
  if (name.text !== "_" && !isCamelCase(name.text)) {
    findings.push({
      code: "HOLDFAST101",
      message: `binding '${name.text}' should use camelCase`,
      line: name.site.line,
      column: name.site.column,
    });
  }
}

function lintPureBlock(block, findings) {
  for (const stmt of block.bindings) {
    lintPureBinding(stmt.name, findings);
    lintPureExpression(stmt.value, findings);
  }
  if (block.terminal.kind === "return") {
    lintPureExpression(block.terminal.value, findings);
  } else {
    lintPureExpression(block.terminal.condition, findings);
    lintPureBlock(block.terminal.thenBranch, findings);
    lintPureBlock(block.terminal.elseBranch, findings);
  }
}

export function lintPureSource(sourceText) {
  const { parsed, declarationSites } = translatePureSource(sourceText);
  const findings = [];
  const lines = sourceText.split(/\r\n?|\n/);
  for (const decl of parsed.declarations) {
    const siteKey = `${decl.name.site.line}:${decl.name.site.column}`;
    const declarationSite = declarationSites.get(siteKey);
    const doc = declarationSite ? extractPureDocumentation(lines, declarationSite) : null;
    if (!isPascalCase(decl.name.text)) {
      findings.push({
        code: "HOLDFAST100",
        message: `public member '${decl.name.text}' should use PascalCase`,
        line: decl.name.site.line,
        column: decl.name.site.column,
      });
    }
    if (doc === null) {
      findings.push({
        code: "HOLDFAST102",
        message: `public member '${decl.name.text}' should have a /// documentation comment`,
        line: decl.name.site.line,
        column: decl.name.site.column,
      });
    }
    if (decl.kind === "constant") {
      lintPureExpression(decl.value, findings);
      continue;
    }
    for (const [parameterName] of decl.parameters) {
      lintPureBinding(parameterName, findings);
    }
    lintPureBlock(decl.body, findings);
  }
  findings.sort((a, b) => a.line - b.line || a.column - b.column || a.code.localeCompare(b.code));
  return findings;
}

export function previewPureBindings(sourceText) {
  const tokens = tokenizePureSource(sourceText);
  const parts = [];
  const insertions = new Map();
  let start = 0;
  for (let index = 0; index < tokens.length; index += 1) {
    const token = tokens[index];
    if (
      (token.text === "Nat" || token.text === "bool") &&
      index > 0 &&
      (tokens[index - 1].text === "{" || tokens[index - 1].text === ";") &&
      index + 2 < tokens.length &&
      tokens[index + 1].kind === "word" &&
      !PURE_KEYWORDS.has(tokens[index + 1].text) &&
      !PURE_UNSUPPORTED.has(tokens[index + 1].text) &&
      tokens[index + 2].text === "="
    ) {
      parts.push(sourceText.slice(start, token.offset));
      const columns = insertions.get(token.site.line) ?? [];
      columns.push(token.site.column + columns.length * "let ".length);
      insertions.set(token.site.line, columns);
      start = token.offset;
    }
  }
  parts.push(sourceText.slice(start));
  return { candidate: parts.join("let "), insertions };
}

export function possibleBindingRepair(sourceText) {
  try {
    const { candidate } = previewPureBindings(sourceText);
    if (candidate === sourceText) return null;
    parsePureModule(candidate);
    return candidate;
  } catch (error) {
    if (error instanceof HoldFastError || error instanceof RangeError) return null;
    throw error;
  }
}
