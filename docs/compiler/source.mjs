// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { MAX_SOURCE_BYTES, MAX_LITERAL_DIGITS } from "./scalar.mjs";

export const DOCUMENT_URI = "untitled:playground.hf";
export const MAX_CONSOLE_EXPRESSION_BYTES = 4096;
export const MAX_STATIC_STEPS = 4096;
export const MAX_EMITTED_GALLINA_BYTES = 262144;
export const MAX_NAT_VALUE = 10n ** BigInt(MAX_LITERAL_DIGITS) - 1n;
export const TYPED_LOCAL_DIAGNOSTIC =
  "local declaration needs a binding keyword before its type. Write 'let T x = e;' for an immutable local. " +
  "The wider HoldFast surface also accepts 'var T x = e;' for a mutable local";

const UTF8_ENCODER = new TextEncoder();

export function utf8Bytes(text) {
  return UTF8_ENCODER.encode(text);
}

export async function sha256Hex(input) {
  const bytes = typeof input === "string" ? utf8Bytes(input) : input;
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("");
}

export class HoldFastError extends Error {
  constructor(kind, line, column, message, unresolvedName = null) {
    super(message);
    this.kind = kind;
    this.unresolvedName = unresolvedName;
    this.line = line;
    this.column = column;
    this.message = message;
  }
}

export function normalizeNewlines(text) {
  return text.replace(/\r\n/g, "\n").replace(/\r/g, "\n");
}

export function checkSourceText(sourceText) {
  const bytes = utf8Bytes(sourceText);
  if (bytes.length > MAX_SOURCE_BYTES) {
    throw new HoldFastError("limit", 1, 1, `source exceeds ${MAX_SOURCE_BYTES} bytes`);
  }
  if (sourceText.startsWith("\uFEFF")) {
    throw new HoldFastError("encoding", 1, 1, "remove the initial UTF-8 byte-order mark");
  }
  const unpaired = /[\uD800-\uDFFF]/u.exec(sourceText);
  if (unpaired) {
    const lines = normalizeNewlines(sourceText.slice(0, unpaired.index)).split("\n");
    throw new HoldFastError("encoding", lines.length, Array.from(lines.at(-1)).length + 1,
                        "unpaired UTF-16 surrogate cannot be encoded as UTF-8");
  }
  return { text: sourceText, bytes };
}

export function lspPositionLookup(sourceText) {
  const lines = sourceText.split(/\r\n?|\n/).map((line) => {
    if (!/[\u{10000}-\u{10ffff}]/u.test(line)) return { length: line.length };
    const offsets = [0];
    for (const point of line) offsets.push(offsets.at(-1) + point.length);
    return { length: offsets.length - 1, offsets };
  });
  return (line, column) => {
    const row = Math.max(0, Math.min(line - 1, lines.length - 1));
    const { length, offsets } = lines[row];
    const col = Math.max(0, Math.min(column - 1, length));
    return { line: row, character: offsets?.[col] ?? col };
  };
}

export function endOfDocumentLspPosition(sourceText) {
  const lines = normalizeNewlines(sourceText).split("\n");
  return { line: lines.length - 1, character: lines[lines.length - 1].length };
}

export function natArithmeticError(op, site) {
  return new HoldFastError("type", site.line, site.column, scalar.PREMISES[op]);
}

export function boundedNatural(value, site) {
  if (value > MAX_NAT_VALUE) {
    throw new HoldFastError("limit", site.line, site.column, `compile-time Nat value exceeds ${MAX_LITERAL_DIGITS} digits`);
  }
  return value;
}

export function syntaxReference(syntax) {
  return typeof globalThis.WeakRef === "function" ? new globalThis.WeakRef(syntax) : null;
}

export function validateConsoleExpression(expressionText, valueType) {
  if (valueType !== "Nat" && valueType !== "bool") {
    throw new HoldFastError("type", 1, 1, "expression: expected Nat or bool result type");
  }
  if (typeof expressionText !== "string") {
    throw new HoldFastError("syntax", 1, 1, "expression: expected UTF-8 text");
  }
  if (utf8Bytes(expressionText).length > MAX_CONSOLE_EXPRESSION_BYTES) {
    throw new HoldFastError(
      "limit",
      1,
      1,
      `expression: exceeds ${MAX_CONSOLE_EXPRESSION_BYTES} UTF-8 bytes`
    );
  }
}

export function isPascalCase(text) {
  return /^[A-Z][A-Za-z0-9]*$/.test(text);
}
