// SPDX-License-Identifier: Apache-2.0

export function extractPureDocumentation(lines, declarationSite) {
  const targetLineIdx = declarationSite.line - 1;
  if (targetLineIdx <= 0 || targetLineIdx >= lines.length) return null;
  const prefix = Array.from(lines[targetLineIdx]).slice(0, declarationSite.column - 1).join("");
  if (prefix.trim() !== "") return null;
  const pieces = [];
  let lineIdx = targetLineIdx - 1;
  while (lineIdx >= 0) {
    const trimmed = lines[lineIdx].replace(/^[ \t]+/, "");
    if (!trimmed.startsWith("///")) break;
    const after = trimmed.slice(3);
    pieces.push(after.startsWith(" ") ? after.slice(1) : after);
    lineIdx -= 1;
  }
  if (pieces.length === 0) return null;
  pieces.reverse();
  return pieces.join("\n");
}

export class PureFacts {
  constructor(sourceText, declarationSites) {
    this.lines = sourceText.split(/\r\n?|\n/);
    this.declarationSites = declarationSites || new Map();
    this.symbols = [];
    this.occurrences = [];
    this.calls = new Map();
  }

  declare(name, kind, detail, { inferred = null } = {}) {
    const id = this.symbols.length;
    const siteKey = `${name.site.line}:${name.site.column}`;
    const declarationSite = this.declarationSites.get(siteKey);
    const documentation = declarationSite ? extractPureDocumentation(this.lines, declarationSite) : null;
    this.symbols.push({
      name: name.text,
      kind,
      detail,
      line: name.site.line,
      column: name.site.column,
      inferred,
      documentation,
    });
    this.reference(id, name.site, { declaration: true });
    return id;
  }

  reference(symbolId, site, { declaration = false } = {}) {
    this.occurrences.push({
      symbol: symbolId,
      line: site.line,
      column: site.column,
      declaration,
    });
  }

  result() {
    const indexedSymbols = this.symbols.map((symbol, oldId) => ({ oldId, symbol }));
    indexedSymbols.sort((a, b) => a.symbol.line - b.symbol.line || a.symbol.column - b.symbol.column);
    const newSymbolIds = new Map();
    const orderedSymbols = indexedSymbols.map((entry, newId) => {
      newSymbolIds.set(entry.oldId, newId);
      return entry.symbol;
    });
    const orderedOccurrences = this.occurrences
      .map((occurrence) => ({
        symbol: newSymbolIds.get(occurrence.symbol),
        line: occurrence.line,
        column: occurrence.column,
        declaration: occurrence.declaration,
      }))
      .sort((a, b) => a.line - b.line || a.column - b.column);
    const calls = [];
    for (const [call, signature] of this.calls) {
      const repeated = new Set(["Nat", "bool"].filter(
        type => signature.parameterTypes.filter(value => value === type).length > 1
      ));
      const positional = [];
      for (const [i, span] of call.spans.entries()) {
        if (call.labels[i]) break;
        const name = signature.parameterNames[i];
        const value = call.children[i];
        const hint = (repeated.has(signature.parameterTypes[i]) || value.kind === "bool")
          && !(value.kind === "name" && value.value === name);
        positional.push({ ...span, name, hint });
      }
      calls.push({ site: call.site, closing: call.closing, positional });
    }
    return { status: "ok", symbols: orderedSymbols, occurrences: orderedOccurrences, calls };
  }
}
