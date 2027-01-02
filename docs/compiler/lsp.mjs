// SPDX-License-Identifier: Apache-2.0
import { DOCUMENT_URI, HoldFastError, lspPositionLookup, endOfDocumentLspPosition } from "./source.mjs";
import { PURE_KEYWORDS, PURE_UNSUPPORTED, tokenizePureSource } from "./pure-parser.mjs";
import { translatePureSource } from "./pure.mjs";
import { formatPureSource } from "./authoring.mjs";

function compareLspPositions(a, b) {
  if (a.line !== b.line) return a.line - b.line;
  return a.character - b.character;
}

function projectPureInspection(sourceText, facts, method, position, includeDeclaration, requestedRange) {
  const empty =
    method === "textDocument/references" ||
    method === "textDocument/documentSymbol" ||
    method === "textDocument/inlayHint"
      ? []
      : method === "textDocument/semanticTokens/full"
        ? { data: [] }
        : null;
  if (!facts || facts.status !== "ok") {
    return empty;
  }
  const positionAt = lspPositionLookup(sourceText);
  const symbols = facts.symbols.map((symbol) => {
    const start = positionAt(symbol.line, symbol.column);
    const end = positionAt(symbol.line, symbol.column + symbol.name.length);
    let typeHint = null;
    if (symbol.kind === "variable" && symbol.inferred !== false) {
      if (symbol.detail === `${symbol.name}: Nat`) typeHint = ": Nat";
      else if (symbol.detail === `${symbol.name}: bool`) typeHint = ": bool";
    }
    return {
      ...symbol,
      start,
      end,
      typeHint,
    };
  });
  const occurrences = facts.occurrences.map((occurrence) => {
    const symbol = symbols[occurrence.symbol];
    const start = positionAt(occurrence.line, occurrence.column);
    const end = positionAt(occurrence.line, occurrence.column + symbol.name.length);
    return {
      symbol: occurrence.symbol,
      start,
      end,
      declaration: occurrence.declaration,
    };
  });

  if (method === "textDocument/semanticTokens/full") {
    const data = [];
    let previousLine = 0;
    let previousCharacter = 0;
    for (const occurrence of occurrences) {
      const symbol = symbols[occurrence.symbol];
      const line = occurrence.start.line;
      const start = occurrence.start.character;
      const tokenType = symbol.kind === "function" ? 0 : symbol.kind === "parameter" ? 1 : 2;
      const modifiers = (occurrence.declaration ? 1 : 0) | (symbol.kind === "function" ? 0 : 2);
      data.push(
        line - previousLine,
        line === previousLine ? start - previousCharacter : start,
        occurrence.end.character - start,
        tokenType,
        modifiers
      );
      previousLine = line;
      previousCharacter = start;
    }
    return { data };
  }

  if (method === "textDocument/inlayHint") {
    const [first, last] = requestedRange;
    const hints = symbols
      .filter(
        (symbol) =>
          symbol.typeHint !== null &&
          compareLspPositions(first, symbol.start) <= 0 &&
          compareLspPositions(symbol.end, last) <= 0
      )
      .map((symbol) => ({
        position: { line: symbol.end.line, character: symbol.end.character },
        label: symbol.typeHint,
        kind: 1,
      }));
    for (const call of facts.calls) {
      for (const { start, end, name, hint } of call.positional) {
        if (!hint) continue;
        const point = positionAt(start.site.line, start.site.column);
        const limit = positionAt(end.site.line, end.site.column + end.text.length);
        if (compareLspPositions(first, point) <= 0 && compareLspPositions(limit, last) <= 0) {
          hints.push({ position: point, label: name + ":", kind: 2, paddingRight: true });
        }
      }
    }
    return hints.sort((a, b) => compareLspPositions(a.position, b.position));
  }

  if (method === "textDocument/documentSymbol") {
    const kinds = { function: 12, constant: 14, parameter: 13, variable: 13 };
    return symbols.map((symbol) => ({
      name: symbol.name,
      kind: kinds[symbol.kind] || 13,
      location: {
        uri: DOCUMENT_URI,
        range: { start: symbol.start, end: symbol.end },
      },
    }));
  }

  const selected = occurrences.find(
    (occurrence) =>
      position &&
      compareLspPositions(occurrence.start, position) <= 0 &&
      compareLspPositions(position, occurrence.end) < 0
  );
  if (!selected) {
    return empty;
  }
  const symbol = symbols[selected.symbol];
  if (method === "textDocument/hover") {
    const documentation = symbol.documentation ? `\n\n${symbol.documentation}` : "";
    return {
      contents: {
        kind: "plaintext",
        value: `${symbol.detail}${documentation}\nHoldFast pure prototype (unqualified)`,
      },
      range: { start: selected.start, end: selected.end },
    };
  }
  if (method === "textDocument/definition") {
    return {
      uri: DOCUMENT_URI,
      range: { start: symbol.start, end: symbol.end },
    };
  }
  return occurrences
    .filter((occurrence) => occurrence.symbol === selected.symbol && (includeDeclaration || !occurrence.declaration))
    .map((occurrence) => ({
      uri: DOCUMENT_URI,
      range: { start: occurrence.start, end: occurrence.end },
    }));
}

function oneNameEdit(left, right) {
  if (left === right || Math.abs(left.length - right.length) > 1) return false;
  if (left.length > right.length) [left, right] = [right, left];
  for (let i = 0; i < left.length; i++) {
    if (left[i] === right[i]) continue;
    if (left.length !== right.length) return left.slice(i) === right.slice(i + 1);
    return left.slice(i + 1) === right.slice(i + 1) ||
      (left[i] === right[i + 1] && left[i + 1] === right[i] && left.slice(i + 2) === right.slice(i + 2));
  }
  return true;
}

function checkedSpelling(text, error, first, last, positionAt) {
  const word = error?.unresolvedName;
  if (!word || word.length < 3) return null;
  const start = positionAt(error.line, error.column);
  const end = positionAt(error.line, error.column + word.length);
  if (compareLspPositions(first, start) < 0 || compareLspPositions(last, end) > 0) return null;
  const tokens = tokenizePureSource(text);
  const selected = tokens.find(token => token.site.line === error.line && token.site.column === error.column);
  if (selected?.text !== word) return null;
  const names = new Set(tokens.filter(token => token.kind === "word" && !PURE_KEYWORDS.has(token.text)
    && !PURE_UNSUPPORTED.has(token.text) && oneNameEdit(word, token.text)).map(token => token.text));
  if (names.size > 8) return null;
  let edit = null;
  for (const name of names) {
    try {
      const candidate = text.slice(0, selected.offset) + name + text.slice(selected.offset + word.length);
      const { facts } = translatePureSource(candidate, true);
      if (edit || !facts.occurrences.some(use => !use.declaration && use.line === error.line &&
          use.column === error.column && facts.symbols[use.symbol].name === name)) return null;
      edit = { range: { start, end }, newText: name };
    } catch (reason) {
      if (!(reason instanceof HoldFastError) || reason.kind === "limit") return null;
    }
  }
  return edit;
}

function browserActions({ text, uri, version }, facts, error, params, supported) {
  if (!params.range || params.textDocument?.uri !== uri || (params.textDocument.version !== undefined &&
      params.textDocument.version !== version)) return [];
  const { start: first, end: last } = params.range;
  if (compareLspPositions(first, last) > 0) return [];
  const positionAt = lspPositionLookup(text);
  const allows = kind => supported.includes(kind) && (!params.context?.only ||
    params.context.only.some(parent => !parent || kind === parent || kind.startsWith(parent + ".")));
  const action = (kind, title, edits) => [{ title, kind, edit: {
    documentChanges: [{ textDocument: { uri, version }, edits }],
  } }];
  if (!facts && allows("quickfix")) {
    const edit = checkedSpelling(text, error, first, last, positionAt);
    return edit ? action("quickfix", "Did you mean '" + edit.newText + "'?", [edit]) : [];
  }
  if (!facts || !allows("refactor.rewrite")) return [];
  const at = site => positionAt(site.line, site.column);
  const after = token => positionAt(token.site.line, token.site.column + token.text.length);
  let selected = null;
  for (const call of facts.calls) {
    if (compareLspPositions(at(call.site), first) <= 0 && compareLspPositions(first, after(call.closing)) < 0 &&
        compareLspPositions(last, after(call.closing)) <= 0 &&
        (!selected || call.closing.offset < selected.closing.offset)) selected = call;
  }
  if (!selected) return [];
  const edits = [];
  const parts = [];
  let cursor = 0;
  for (const { start, end, name } of selected.positional) {
    if (compareLspPositions(first, after(end)) > 0) continue;
    const point = at(start.site);
    const newText = name + ": ";
    edits.push({ range: { start: point, end: point }, newText });
    parts.push(text.slice(cursor, start.offset), newText);
    cursor = start.offset;
  }
  if (!edits.length) return [];
  parts.push(text.slice(cursor));
  try {
    translatePureSource(parts.join(""));
  } catch {
    return [];
  }
  return action("refactor.rewrite", "Add argument names", edits);
}

export class BrowserLspSession {
  constructor(factsFor) {
    this.factsFor = factsFor;
    this.document = null;
    this.cachedFacts = null;
    this.failure = null;
    this.actions = [];
  }

  handle(message) {
    const method = message.method;
    const hasId = Object.prototype.hasOwnProperty.call(message, "id");
    const id = message.id;
    const params = message.params || {};

    if (method === "initialize") {
      const capabilities = params.capabilities;
      const kinds = capabilities?.textDocument?.codeAction?.codeActionLiteralSupport?.codeActionKind?.valueSet;
      this.actions = capabilities?.workspace?.workspaceEdit?.documentChanges && Array.isArray(kinds)
        ? ["refactor.rewrite", "quickfix"].filter(kind =>
            kinds.some(parent => !parent || kind === parent || kind.startsWith(parent + ".")))
        : [];
      return [
        {
          jsonrpc: "2.0",
          id,
          result: {
            capabilities: {
              textDocumentSync: { openClose: true, change: 1 },
              hoverProvider: true,
              definitionProvider: true,
              referencesProvider: true,
              documentSymbolProvider: true,
              inlayHintProvider: true,
              ...(this.actions.length ? { codeActionProvider: { codeActionKinds: this.actions } } : {}),
              documentFormattingProvider: true,
              semanticTokensProvider: {
                legend: {
                  tokenTypes: ["function", "parameter", "variable"],
                  tokenModifiers: ["declaration", "readonly"],
                },
                full: true,
              },
            },
            serverInfo: { name: "holdfast-lsp-browser", version: "0.1.0" },
          },
        },
      ];
    }
    if (method === "initialized" || method === "exit") {
      return [];
    }
    if (method === "shutdown") {
      return hasId ? [{ jsonrpc: "2.0", id, result: null }] : [];
    }
    if (method === "textDocument/didOpen") {
      const item = params.textDocument || {};
      this.document = { uri: item.uri, version: item.version, text: item.text };
      return [this.diagnose()];
    }
    if (method === "textDocument/didChange") {
      const item = params.textDocument || {};
      const changes = params.contentChanges || [];
      if (this.document && changes.length > 0 && item.version > this.document.version) {
        this.document = { uri: item.uri, version: item.version, text: changes[0].text };
        return [this.diagnose()];
      }
      this.cachedFacts = null;
      this.failure = null;
      return [];
    }
    if (method === "textDocument/didClose") {
      const item = params.textDocument || {};
      this.document = null;
      this.cachedFacts = null;
      this.failure = null;
      return [
        {
          jsonrpc: "2.0",
          method: "textDocument/publishDiagnostics",
          params: { uri: item.uri || DOCUMENT_URI, diagnostics: [] },
        },
      ];
    }
    if (method === "textDocument/formatting") {
      if (!this.document) {
        return [{ jsonrpc: "2.0", id, error: { code: -32602, message: "Document is not open" } }];
      }
      try {
        const formatted = formatPureSource(this.document.text);
        if (formatted === this.document.text) {
          return [{ jsonrpc: "2.0", id, result: [] }];
        }
        return [
          {
            jsonrpc: "2.0",
            id,
            result: [
              {
                range: {
                  start: { line: 0, character: 0 },
                  end: endOfDocumentLspPosition(this.document.text),
                },
                newText: formatted,
              },
            ],
          },
        ];
      } catch {
        return [{ jsonrpc: "2.0", id, result: [] }];
      }
    }
    if (!this.document) {
      return [{ jsonrpc: "2.0", id, error: { code: -32602, message: "Document is not open" } }];
    }
    if (method === "textDocument/codeAction") {
      const result = browserActions(this.document, this.cachedFacts, this.failure, params, this.actions);
      return [{ jsonrpc: "2.0", id, result }];
    }
    let position = null;
    let requestedRange = null;
    if (params.position) {
      position = { line: params.position.line, character: params.position.character };
    }
    if (params.range) {
      requestedRange = [params.range.start, params.range.end];
    }
    const includeDeclaration = Boolean(params.context && params.context.includeDeclaration);
    const result = projectPureInspection(
      this.document.text,
      this.cachedFacts,
      method,
      position,
      includeDeclaration,
      requestedRange
    );
    return [{ jsonrpc: "2.0", id, result }];
  }

  diagnose() {
    this.failure = null;
    if (!this.document) {
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: { uri: DOCUMENT_URI, diagnostics: [] },
      };
    }
    try {
      const text = this.document.text;
      const facts = this.factsFor(text);
      this.cachedFacts = facts ?? translatePureSource(text, true).facts;
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: {
          uri: this.document.uri,
          version: this.document.version,
          diagnostics: [],
        },
      };
    } catch (err) {
      this.cachedFacts = null;
      this.failure = err;
      const line = err instanceof HoldFastError ? err.line : 1;
      const column = err instanceof HoldFastError ? err.column : 1;
      const code = err instanceof HoldFastError ? err.kind : "internal";
      const message = err instanceof HoldFastError ? err.message : String(err);
      const position = lspPositionLookup(this.document.text)(line, column);
      return {
        jsonrpc: "2.0",
        method: "textDocument/publishDiagnostics",
        params: {
          uri: this.document.uri,
          version: this.document.version,
          diagnostics: [
            {
              range: { start: position, end: position },
              severity: 1,
              source: "holdfast-lsp (unqualified)",
              code,
              message,
            },
          ],
        },
      };
    }
  }
}
