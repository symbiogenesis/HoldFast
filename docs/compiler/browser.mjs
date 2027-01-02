// SPDX-License-Identifier: Apache-2.0
import { HoldFastError, sha256Hex, validateConsoleExpression } from "./source.mjs";
import { parsePureModule, parsePureExpression } from "./pure-parser.mjs";
import { checkPureModule, evaluatePureExpression } from "./pure.mjs";
import { MATH_BUILTINS } from "./math-parser.mjs";
import { prepareMath, consoleFunctions, evaluateMathExpression } from "./math-eval.mjs";
import { lintPureSource, previewPureBindings } from "./authoring.mjs";
import { BrowserLspSession } from "./lsp.mjs";

let cachedBrowserCompilation = null;

// Only syntax outside the pure fragment or a mathematical builtin can select preview.
// A semantic refusal, including a required-static or resource failure, is final.
function pureSyntax(parse, text) {
  try {
    return parse(text);
  } catch (error) {
    if (error instanceof HoldFastError && ["syntax", "unsupported"].includes(error.kind)) return null;
    throw error;
  }
}

function previewBuiltin(error, parsed) {
  return error instanceof HoldFastError && error.kind === "name" && MATH_BUILTINS.has(error.unresolvedName) &&
    !parsed.declarations.some(decl => decl.name.text === error.unresolvedName);
}

function compileBrowserModule(sourceText, sourceHash) {
  if (cachedBrowserCompilation?.sourceText === sourceText) return cachedBrowserCompilation;
  const compiled = { sourceText, editorServices: false };
  try {
    const syntax = pureSyntax(parsePureModule, sourceText);
    if (syntax) {
      try {
        compiled.pure = checkPureModule(syntax, true, sourceHash);
      } catch (error) {
        if (!previewBuiltin(error, syntax.parsed)) {
          compiled.editorServices = error instanceof HoldFastError && ["name", "type"].includes(error.kind);
          throw error;
        }
      }
    }
    if (compiled.pure) {
      const { module, gallina, facts, consoleFunctions: functions } = compiled.pure;
      compiled.facts = facts;
      compiled.editorServices = true;
      compiled.result = {
        ok: true, sourceHash, module, gallina, sourceStatus: "pure-translation",
        consoleFunctions: functions, uncheckedClaims: [], findings: [],
      };
    } else {
      const { elaborator, analysis } = prepareMath(sourceText);
      compiled.elaborator = elaborator;
      compiled.result = {
        ok: true, sourceHash, ...analysis, sourceStatus: "evaluation-preview",
        consoleFunctions: consoleFunctions(elaborator), gallina: null,
      };
    }
  } catch (error) {
    compiled.result = formatErrorPayload(sourceHash, error);
  }
  cachedBrowserCompilation = compiled;
  return compiled;
}

function evaluateBrowserExpression(compiled, text, valueType) {
  validateConsoleExpression(text, valueType);
  if (compiled.pure) {
    try {
      const expr = pureSyntax(parsePureExpression, text);
      if (expr) return evaluatePureExpression(compiled.pure, expr, valueType);
    } catch (error) {
      if (!(error instanceof HoldFastError)) throw error;
      if (!previewBuiltin(error, compiled.pure.parsed)) throw new HoldFastError(error.kind, 1, 1, `expression: ${error.message}`);
    }
    // A wider console expression can still reference the checked pure module.
    compiled.elaborator ??= prepareMath(compiled.sourceText).elaborator;
  }
  compiled.elaborator.steps = 0;
  return evaluateMathExpression(compiled, text, valueType);
}

const browserSessions = new Map();
let browserSessionCounter = 0;

function formatErrorPayload(sourceHash, error) {
  const kind = error instanceof HoldFastError ? error.kind : "internal";
  const line = error instanceof HoldFastError ? error.line : 1;
  const column = error instanceof HoldFastError ? error.column : 1;
  const message = error instanceof HoldFastError ? error.message : String(error);
  return {
    ok: false,
    sourceHash,
    error: {
      kind, message, line, column,
      ...(error?.counterexample && { counterexample: error.counterexample }),
      ...(error?.clause && { clause: error.clause }),
      ...(error?.correction && { correction: error.correction }),
    },
  };
}

export async function browserApi(path, body) {
  if (path === "/api/session") {
    browserSessionCounter += 1;
    const sessionId = `browser-session-${browserSessionCounter}`;
    browserSessions.set(sessionId, new BrowserLspSession(text => cachedBrowserCompilation?.sourceText === text ? cachedBrowserCompilation.facts : null));
    return { session: sessionId };
  }
  if (path === "/api/close") {
    if (body && body.session) {
      browserSessions.delete(body.session);
    }
    return { closed: true };
  }
  if (path === "/api/lsp") {
    const session = browserSessions.get(body.session);
    if (!session) {
      throw new Error("LSP session expired");
    }
    return { messages: session.handle(body.message) };
  }
  const sourceText = typeof body.source === "string" ? body.source : "";
  const sourceHash = await sha256Hex(sourceText);

  if (path === "/api/compile" || path === "/api/evaluate") {
    const compiled = compileBrowserModule(sourceText, sourceHash);
    if (path === "/api/compile") {
      return { ...compiled.result, editorServices: compiled.editorServices };
    }
    if (!compiled.result.ok) return { ...compiled.result };
    try {
      const evaluation = evaluateBrowserExpression(compiled, body.expression, body.valueType);
      return { ok: true, sourceHash, ...evaluation };
    } catch (err) {
      return formatErrorPayload(sourceHash, err);
    }
  }

  if (path === "/api/authoring") {
    try {
      const { candidate: bindingPreview, insertions } = previewPureBindings(sourceText);
      const findings = lintPureSource(bindingPreview);
      let line = 0;
      let count = 0;
      for (const finding of findings) {
        if (line !== finding.line) {
          line = finding.line;
          count = 0;
        }
        const columns = insertions.get(line);
        while (columns && count < columns.length && columns[count] < finding.column) count += 1;
        finding.column -= count * "let ".length;
      }
      return {
        ok: true,
        sourceHash,
        findings,
        bindingPreview,
      };
    } catch (authoringError) {
      return formatErrorPayload(sourceHash, authoringError);
    }
  }

  throw new Error(`Unknown API endpoint: ${path}`);
}
