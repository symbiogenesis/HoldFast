// SPDX-License-Identifier: Apache-2.0
import {
  HOLDFAST_GRAMMAR,
  HOLDFAST_GRAMMAR_KEYWORD_SET,
  HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET,
  HOLDFAST_GRAMMAR_CONSTANT_SET,
} from "./grammar.mjs";
import { projectGrammarSemanticTokens } from "./tokens.mjs";

const HOLDFAST_GENERIC_ANGLE_SOURCE =
  "<(?=[A-Za-z_0-9'?(](?:[-~]>|[-~](?!>)|[^<>=\\r\\n;{}&|~-]|<[^<>=\\r\\n;{}&|]*>)*>)";
const HOLDFAST_CALL_SUFFIX_SOURCE = `\\s*(?:${HOLDFAST_GENERIC_ANGLE_SOURCE}(?:[-~]>|[-~](?!>)|[^<>=\\r\\n;{}&|~-]|<[^<>=\\r\\n;{}&|]*>)*>\\s*\\(|\\()`;
const HOLDFAST_NUM_SUFFIX_SOURCE = "(?:u8|u16|u32|u64|usize|byte|i8|i16|i32|i64)?\\b";
const HOLDFAST_OPERATOR_SOURCE =
  "<==>|==>|\\.\\.|=>|->|~>|\\|>|==|!=|<=|>=|&&|\\|\\||[+*/%&|^-]=|[+*\\/%!=<>~^&|?$-]";

export const HOLDFAST_LEXICAL_PATTERNS = Object.freeze({
  calculation: /\bcalc(?=\s*(?:\{|$))/,
  regionParam: /'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*/,
  unificationVar: /\?[A-Za-z_][A-Za-z0-9_]*/,
  regionOrVarPrefix:
    /^(?:'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*|\?[A-Za-z_][A-Za-z0-9_]*)/,
  hexNumber: new RegExp(`0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  binNumber: new RegExp(`0[bB][01](?:_?[01])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  decNumber: new RegExp(`[0-9](?:_?[0-9])*${HOLDFAST_NUM_SUFFIX_SOURCE}`),
  bareNumber: /0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*/,
  anyNumberPrefix: new RegExp(
    `^(?:0[xX][0-9A-Fa-f](?:_?[0-9A-Fa-f])*|0[bB][01](?:_?[01])*|[0-9](?:_?[0-9])*)${HOLDFAST_NUM_SUFFIX_SOURCE}`
  ),
  genericOpen: new RegExp(HOLDFAST_GENERIC_ANGLE_SOURCE),
  genericOpenPrefix: new RegExp(`^${HOLDFAST_GENERIC_ANGLE_SOURCE}`),
  callableWord: new RegExp(`[A-Za-z_][A-Za-z0-9_]*(?=${HOLDFAST_CALL_SUFFIX_SOURCE})`),
  callableSuffixPrefix: new RegExp(`^${HOLDFAST_CALL_SUFFIX_SOURCE}`),
  genericTypeWord: new RegExp(`[A-Za-z_][A-Za-z0-9_]*(?=\\s*${HOLDFAST_GENERIC_ANGLE_SOURCE})`),
  typeParamWord: /\b(?:T[A-Z][A-Za-z0-9_]*|[A-Z])\b/,
  typeParamExact: /^(?:T[A-Z][A-Za-z0-9_]*|[A-Z])$/,
  operator: new RegExp(HOLDFAST_OPERATOR_SOURCE),
  operatorPrefix: new RegExp(`^(?:${HOLDFAST_OPERATOR_SOURCE})`),
});

export function buildHoldFastMonarchLanguage() {
  return {
    keywords: [...HOLDFAST_GRAMMAR.keywords],
    typeKeywords: [...HOLDFAST_GRAMMAR.typeKeywords],
    callableTypeKeywords: ["Fn", "FnMut", "FnOnce"],
    constants: [...HOLDFAST_GRAMMAR.constants],
    tokenizer: {
      root: [
        [/[ \t\r\n]+/, "white"],
        [/\/\/.*$/, "comment"],
        [/\/\*/, "comment", "@blockComment"],
        [/"""+/, "string", "@rawString"],
        [/\$"/, "string", "@formatString"],
        [/"(?:\\.|[^"\\])*"/, "string"],
        [/'(?:\\.|[^'\\\r\n])'/, "string"],
        [HOLDFAST_LEXICAL_PATTERNS.regionParam, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.unificationVar, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.hexNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.binNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.decNumber, "number"],
        [HOLDFAST_LEXICAL_PATTERNS.calculation, "keyword"],
        [HOLDFAST_LEXICAL_PATTERNS.genericOpen, { token: "delimiter.angle", next: "@genericArgs" }],
        [
          /\b(?:record|union|inductive|coinductive|interface|type|alias)\b(?=\s+[A-Za-z_][A-Za-z0-9_]*)/,
          { token: "keyword", next: "@typeDeclarationName" },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*:(?!:))/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*=>)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.callableWord,
          {
            cases: {
              "@keywords": "keyword",
              "@callableTypeKeywords": "type",
              "@constants": "constant",
              "@default": "function",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.genericTypeWord,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "type",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.typeParamWord,
          {
            cases: {
              "@typeKeywords": "type",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[A-Z][A-Za-z0-9_]*(?=\s+[A-Za-z_][A-Za-z0-9_]*)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "type",
            },
          },
        ],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "identifier",
            },
          },
        ],
        [HOLDFAST_LEXICAL_PATTERNS.operator, "operator"],
        [/[{}()\[\]]/, "@brackets"],
        [/[;,.:@@]/, "delimiter"],
      ],
      typeDeclarationName: [
        [/[ \t]+/, "white"],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": { token: "keyword", next: "@pop" },
              "@typeKeywords": { token: "type", next: "@pop" },
              "@default": { token: "type", next: "@pop" },
            },
          },
        ],
        [/./, { token: "@rematch", next: "@pop" }],
      ],
      genericArgs: [
        [/[ \t\r\n]+/, "white"],
        [/\/\/.*$/, "comment"],
        [/\/\*/, "comment", "@blockComment"],
        [HOLDFAST_LEXICAL_PATTERNS.genericOpen, { token: "delimiter.angle", next: "@genericArgs" }],
        [/[-~]>/, "operator"],
        [/>/, { token: "delimiter.angle", next: "@pop" }],
        [/[;{}]/, { token: "@rematch", next: "@popall" }],
        [HOLDFAST_LEXICAL_PATTERNS.regionParam, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.unificationVar, "typeParameter"],
        [HOLDFAST_LEXICAL_PATTERNS.bareNumber, "number"],
        [
          /[A-Za-z_][A-Za-z0-9_]*(?=\s*<)/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@default": "type",
            },
          },
        ],
        [
          HOLDFAST_LEXICAL_PATTERNS.typeParamWord,
          {
            cases: {
              "@typeKeywords": "type",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[A-Z][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "typeParameter",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*(?=\s*\()/,
          {
            cases: {
              "@keywords": "keyword",
              "@default": "function",
            },
          },
        ],
        [
          /[a-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "parameter",
            },
          },
        ],
        [/[,:.]/, "delimiter"],
        [/[()\[\]]/, "@brackets"],
        [/[+*\/%-]/, "operator"],
      ],
      blockComment: [
        [/[^/*]+/, "comment"],
        [/\/\*/, "comment", "@push"],
        [/\*\//, "comment", "@pop"],
        [/[/*]/, "comment"],
      ],
      rawString: [
        [/"""+/, "string", "@pop"],
        [/[^"]+/, "string"],
        [/"/, "string"],
      ],
      formatString: [
        [/\{\{/, "string"],
        [/\}\}/, "string"],
        [/\{/, { token: "delimiter", next: "@formatHole" }],
        [/\\./, "string"],
        [/"/, { token: "string", next: "@pop" }],
        [/[^"\\{}]+/, "string"],
      ],
      formatHole: [
        [/[ \t\r\n]+/, "white"],
        [/\}/, { token: "delimiter", next: "@pop" }],
        [/:/, "delimiter"],
        [
          /[A-Za-z_][A-Za-z0-9_]*(?=\s*\()/,
          {
            cases: {
              "@keywords": "keyword",
              "@callableTypeKeywords": "type",
              "@default": "function",
            },
          },
        ],
        [
          /[A-Za-z_][A-Za-z0-9_]*/,
          {
            cases: {
              "@keywords": "keyword",
              "@typeKeywords": "type",
              "@constants": "constant",
              "@default": "identifier",
            },
          },
        ],
        [/[0-9](?:_?[0-9])*/, "number"],
        [/[()\[\].,+*\/%-]/, "delimiter"],
      ],
    },
  };
}

function escapeHoldFastHtml(text) {
  return String(text)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

export function highlightHoldFastCodeHtml(sourceText) {
  if (typeof sourceText !== "string" || !sourceText) return "";
  const semantic = projectGrammarSemanticTokens(sourceText);
  const tokensByPosition = new Map();
  for (const token of semantic.tokens) {
    tokensByPosition.set(`${token.line}:${token.character}`, token);
  }
  const lines = sourceText.split("\n");
  const renderedLines = [];
  for (let lineIndex = 0; lineIndex < lines.length; lineIndex += 1) {
    const line = lines[lineIndex];
    let column = 0;
    let out = "";
    let genericDepth = 0;
    while (column < line.length) {
      const rest = line.slice(column);
      const whitespace = /^[ \t\r]+/.exec(rest);
      if (whitespace) {
        out += whitespace[0];
        column += whitespace[0].length;
        continue;
      }
      if (rest.startsWith("//")) {
        out += `<span class="tok-comment">${escapeHoldFastHtml(rest)}</span>`;
        break;
      }
      const stringMatch = /^(?:\$"(?:\\.|[^"\\])*"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])')/.exec(rest);
      if (stringMatch) {
        out += `<span class="tok-string">${escapeHoldFastHtml(stringMatch[0])}</span>`;
        column += stringMatch[0].length;
        continue;
      }
      const regionOrVar = HOLDFAST_LEXICAL_PATTERNS.regionOrVarPrefix.exec(rest);
      if (regionOrVar) {
        out += `<span class="tok-typeParameter">${escapeHoldFastHtml(regionOrVar[0])}</span>`;
        column += regionOrVar[0].length;
        continue;
      }
      const numberMatch = HOLDFAST_LEXICAL_PATTERNS.anyNumberPrefix.exec(rest);
      if (numberMatch) {
        out += `<span class="tok-number">${escapeHoldFastHtml(numberMatch[0])}</span>`;
        column += numberMatch[0].length;
        continue;
      }
      const wordMatch = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest);
      if (wordMatch) {
        const word = wordMatch[0];
        const semanticToken = tokensByPosition.get(`${lineIndex}:${column}`);
        const afterWord = rest.slice(word.length);
        let tokenClass = null;
        if (HOLDFAST_GRAMMAR_KEYWORD_SET.has(word) ||
            (word === "calc" && HOLDFAST_LEXICAL_PATTERNS.calculation.exec(rest)?.index === 0)) {
          tokenClass = "keyword";
        } else if (semanticToken) {
          tokenClass = semanticToken.type;
        } else if (HOLDFAST_GRAMMAR_TYPE_KEYWORD_SET.has(word)) {
          tokenClass = "type";
        } else if (HOLDFAST_GRAMMAR_CONSTANT_SET.has(word)) {
          tokenClass = "constant";
        } else if (HOLDFAST_LEXICAL_PATTERNS.typeParamExact.test(word)) {
          tokenClass = "typeParameter";
        } else if (HOLDFAST_LEXICAL_PATTERNS.callableSuffixPrefix.test(afterWord)) {
          tokenClass = "function";
        } else if (genericDepth > 0) {
          tokenClass = /^[A-Z]/.test(word) ? "typeParameter" : "parameter";
        } else if (/^[A-Z]/.test(word)) {
          tokenClass = "type";
        }
        out += tokenClass
          ? `<span class="tok-${tokenClass}">${escapeHoldFastHtml(word)}</span>`
          : escapeHoldFastHtml(word);
        column += word.length;
        continue;
      }
      if (HOLDFAST_LEXICAL_PATTERNS.genericOpenPrefix.test(rest)) {
        genericDepth += 1;
        out += `<span class="tok-angle">&lt;</span>`;
        column += 1;
        continue;
      }
      if (genericDepth > 0 && rest[0] === ">" && !rest.startsWith(">=")) {
        genericDepth -= 1;
        out += `<span class="tok-angle">&gt;</span>`;
        column += 1;
        continue;
      }
      const operatorMatch = HOLDFAST_LEXICAL_PATTERNS.operatorPrefix.exec(rest);
      if (operatorMatch) {
        out += `<span class="tok-operator">${escapeHoldFastHtml(operatorMatch[0])}</span>`;
        column += operatorMatch[0].length;
        continue;
      }
      out += escapeHoldFastHtml(rest[0]);
      column += 1;
    }
    renderedLines.push(out);
  }
  return renderedLines.join("\n");
}
