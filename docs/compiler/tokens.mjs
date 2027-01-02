// SPDX-License-Identifier: Apache-2.0
import { lspPositionLookup } from "./source.mjs";
import { HOLDFAST_GRAMMAR, HOLDFAST_GRAMMAR_KEYWORD_SET } from "./grammar.mjs";
import { MATH_BUILTINS, parseMathSyntax } from "./math-parser.mjs";

export function projectGrammarSemanticTokens(sourceText) {
  if (typeof sourceText !== "string" || !sourceText.trim()) {
    return { tokens: [], data: [] };
  }
  let declarations;
  try {
    ({ declarations } = parseMathSyntax(sourceText, true));
  } catch {
    return { tokens: [], data: [] };
  }

  const tokenTypeIndices = new Map(
    HOLDFAST_GRAMMAR.semanticTokenTypes.map((name, idx) => [name, idx])
  );
  const moduleTypes = new Set(HOLDFAST_GRAMMAR.typeKeywords);
  const moduleCallables = new Set(MATH_BUILTINS);
  const moduleConstants = new Set();
  const moduleProperties = new Set();

  for (const decl of declarations) {
    if (decl.kind === "record") {
      moduleTypes.add(decl.name);
      for (const prop of decl.properties || []) {
        moduleProperties.add(prop.name);
      }
    } else if (decl.kind === "union") {
      moduleTypes.add(decl.name);
      for (const c of decl.cases || []) {
        moduleCallables.add(c.name);
      }
    } else if (["interface", "impl", "alias"].includes(decl.kind)) {
      moduleTypes.add(decl.name);
    } else if (decl.kind === "constant") {
      moduleConstants.add(decl.name);
    } else if (["function", "definition", "lemma"].includes(decl.kind)) {
      if (decl.isProperty) {
        moduleProperties.add(decl.name);
      } else {
        moduleCallables.add(decl.name);
      }
    }
  }

  const recordedBySite = new Map();
  const positionAt = lspPositionLookup(sourceText);

  function recordToken(site, rawName, typeName, { declaration = false, readonly = false } = {}) {
    if (!site || !rawName || !tokenTypeIndices.has(typeName)) return;
    const baseName = String(rawName).split(".")[0];
    if (!baseName || baseName === "_") return;
    if (HOLDFAST_GRAMMAR_KEYWORD_SET.has(baseName)) return;
    const start = positionAt(site.line, site.column);
    const end = positionAt(site.line, site.column + Array.from(baseName).length);
    const length = end.character - start.character;
    if (length <= 0) return;
    const key = `${start.line}:${start.character}`;
    if (recordedBySite.has(key)) return;
    const modifiers = (declaration ? 1 : 0) | (readonly ? 2 : 0);
    recordedBySite.set(key, {
      line: start.line,
      character: start.character,
      length,
      type: typeName,
      typeIndex: tokenTypeIndices.get(typeName),
      modifiers,
    });
  }

  function walkType(typeNode, typeParams, valueParams, locals) {
    if (!typeNode) return;
    if (typeNode.kind === "mode_type") {
      walkType(typeNode.inner, typeParams, valueParams, locals);
      return;
    }
    if (typeNode.kind === "fn_type") {
      recordToken(typeNode.site, typeNode.fnKind, "type");
      const fnValueParams = new Set(valueParams);
      for (const p of typeNode.params || []) {
        walkType(p.type, typeParams, fnValueParams, locals);
        if (p.name && p.site) {
          fnValueParams.add(p.name);
          recordToken(p.site, p.name, "parameter", { declaration: true, readonly: true });
        }
      }
      walkType(typeNode.result, typeParams, fnValueParams, locals);
      return;
    }
    if (typeNode.kind === "tuple_type") {
      for (const item of typeNode.items || []) {
        walkType(item, typeParams, valueParams, locals);
      }
      return;
    }
    if (typeNode.kind === "region_arg") {
      recordToken(typeNode.site, typeNode.name, "typeParameter", { readonly: true });
      return;
    }
    if (typeNode.kind === "expr_index") {
      walkExpr(typeNode.expr, typeParams, valueParams, locals);
      return;
    }
    if (typeNode.kind === "named_type") {
      const name = typeNode.name;
      if (typeParams.has(name)) {
        recordToken(typeNode.site, name, "typeParameter", { readonly: true });
      } else if (locals.has(name)) {
        recordToken(typeNode.site, name, "variable", { readonly: locals.get(name) });
      } else if (valueParams.has(name)) {
        recordToken(typeNode.site, name, "parameter", { readonly: true });
      } else if (moduleConstants.has(name)) {
        recordToken(typeNode.site, name, "variable", { readonly: true });
      } else {
        recordToken(typeNode.site, name, "type");
      }
      for (const arg of typeNode.args || []) {
        walkType(arg, typeParams, valueParams, locals);
      }
    }
  }

  function walkPattern(pattern, typeParams, valueParams, locals) {
    if (!pattern) return;
    if (pattern.kind === "tuple_pat") {
      for (const item of pattern.items || []) {
        walkPattern(item, typeParams, valueParams, locals);
      }
      return;
    }
    if (pattern.kind === "ctor_pat") {
      recordToken(pattern.site, pattern.name, moduleTypes.has(pattern.name) ? "type" : "function");
      for (const arg of pattern.args || []) {
        if (arg.label && arg.labelSite) {
          recordToken(arg.labelSite, arg.label, "parameter", { readonly: true });
        }
        walkPattern(arg.pattern, typeParams, valueParams, locals);
      }
      return;
    }
    if (pattern.kind === "var_pat") {
      locals.set(pattern.name, true);
      recordToken(pattern.site, pattern.name, "variable", { declaration: true, readonly: true });
    }
  }

  function walkCondition(expr, typeParams, valueParams, locals) {
    if (expr.kind === "binary" && expr.op === "&&") {
      walkCondition(expr.left, typeParams, valueParams, locals);
      walkCondition(expr.right, typeParams, valueParams, locals);
    } else if (expr.kind === "is_expr") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkPattern(expr.pattern, typeParams, valueParams, locals);
    } else {
      walkExpr(expr, typeParams, valueParams, locals);
    }
  }

  function walkExpr(expr, typeParams, valueParams, locals) {
    if (!expr) return;
    if (expr.kind === "name") {
      if (locals.has(expr.name)) {
        recordToken(expr.site, expr.name, "variable", { readonly: locals.get(expr.name) });
      } else if (valueParams.has(expr.name)) {
        recordToken(expr.site, expr.name, "parameter", { readonly: true });
      } else if (typeParams.has(expr.name)) {
        recordToken(expr.site, expr.name, "typeParameter", { readonly: true });
      } else if (moduleConstants.has(expr.name) || moduleProperties.has(expr.name)) {
        recordToken(expr.site, expr.name, "variable", { readonly: true });
      } else if (moduleCallables.has(expr.name)) {
        recordToken(expr.site, expr.name, "function");
      } else if (moduleTypes.has(expr.name)) {
        recordToken(expr.site, expr.name, "type");
      }
      return;
    }
    if (expr.kind === "call") {
      if (expr.callee.kind === "name") {
        const cName = expr.callee.name;
        if (valueParams.has(cName)) {
          recordToken(expr.callee.site, cName, "parameter", { readonly: true });
        } else if (locals.has(cName)) {
          recordToken(expr.callee.site, cName, "variable", { readonly: locals.get(cName) });
        } else if (moduleTypes.has(cName)) {
          recordToken(expr.callee.site, cName, "type");
        } else {
          recordToken(expr.callee.site, cName, "function");
        }
      } else if (expr.callee.kind === "member") {
        if (expr.callee.object.kind === "name" && /^[A-Z]/.test(expr.callee.object.name)) {
          recordToken(expr.callee.object.site, expr.callee.object.name, "type");
        } else {
          walkExpr(expr.callee.object, typeParams, valueParams, locals);
        }
        if (expr.callee.memberSite) {
          recordToken(expr.callee.memberSite, expr.callee.member, "function");
        }
      } else {
        walkExpr(expr.callee, typeParams, valueParams, locals);
      }
      for (const tArg of expr.typeArgs || []) {
        walkType(tArg, typeParams, valueParams, locals);
      }
      for (const arg of expr.args || []) {
        if (arg.label && arg.labelSite) {
          recordToken(arg.labelSite, arg.label, "parameter", { readonly: true });
        }
        walkExpr(arg.value, typeParams, valueParams, locals);
      }
      return;
    }
    if (expr.kind === "member") {
      walkExpr(expr.object, typeParams, valueParams, locals);
      if (expr.memberSite) {
        recordToken(expr.memberSite, expr.member, "parameter", { readonly: true });
      }
      return;
    }
    if (expr.kind === "index") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkExpr(expr.index, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "generic_application") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      for (const tArg of expr.typeArgs) walkType(tArg, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "unary" || expr.kind === "loan_arg" || expr.kind === "try_expr") {
      walkExpr(expr.operand, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "binary") {
      if (expr.op === "&&" || expr.op === "==>") {
        const rightLocals = new Map(locals);
        walkCondition(expr.left, typeParams, valueParams, rightLocals);
        walkExpr(expr.right, typeParams, valueParams, rightLocals);
        return;
      }
      walkExpr(expr.left, typeParams, valueParams, locals);
      walkExpr(expr.right, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "range") {
      walkExpr(expr.low, typeParams, valueParams, locals);
      walkExpr(expr.high, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "if_expr") {
      const thenLocals = new Map(locals);
      walkCondition(expr.condition, typeParams, valueParams, thenLocals);
      walkExpr(expr.thenExpr, typeParams, valueParams, thenLocals);
      walkExpr(expr.elseExpr, typeParams, valueParams, locals);
      return;
    }
    if (expr.kind === "is_expr") {
      walkExpr(expr.target, typeParams, valueParams, locals);
      walkPattern(expr.pattern, typeParams, valueParams, new Map(locals));
      return;
    }
    if (expr.kind === "with_update") {
      walkExpr(expr.base, typeParams, valueParams, locals);
      for (const update of expr.updates || []) {
        recordToken(update.site, update.field, "parameter", { readonly: true });
        walkExpr(update.value, typeParams, valueParams, locals);
      }
      return;
    }
    if (expr.kind === "quantifier" || expr.kind === "lambda") {
      const innerParams = new Set(valueParams);
      const innerLocals = new Map(locals);
      for (const p of expr.params || []) {
        if (p.type) walkType(p.type, typeParams, innerParams, innerLocals);
        innerParams.add(p.name);
        innerLocals.delete(p.name);
        recordToken(p.site, p.name, "parameter", { declaration: true, readonly: true });
      }
      if (expr.guard) walkCondition(expr.guard, typeParams, innerParams, innerLocals);
      walkExpr(expr.body, typeParams, innerParams, innerLocals);
      return;
    }
    if (expr.kind === "match_expr") {
      walkExpr(expr.scrutinee, typeParams, valueParams, locals);
      for (const arm of expr.arms || []) {
        const armLocals = new Map(locals);
        walkPattern(arm.pattern, typeParams, valueParams, armLocals);
        walkExpr(arm.expr, typeParams, valueParams, armLocals);
      }
      return;
    }
    if (expr.kind === "tuple") {
      for (const item of expr.items || []) {
        walkExpr(item, typeParams, valueParams, locals);
      }
    }
  }

  function walkBlock(block, typeParams, valueParams, locals) {
    if (!block) return;
    if (block.kind === "expr_body") {
      walkExpr(block.expr, typeParams, valueParams, locals);
      return;
    }
    const blockLocals = new Map(locals);
    for (const stmt of block.statements || []) {
      if (stmt.kind === "return") {
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "local") {
        if (stmt.annotation) {
          walkType(stmt.annotation, typeParams, valueParams, blockLocals);
        }
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
        if (stmt.name !== "_" && stmt.nameSite) {
          const isReadonly = stmt.role !== "var";
          blockLocals.set(stmt.name, isReadonly);
          recordToken(stmt.nameSite, stmt.name, "variable", {
            declaration: true,
            readonly: isReadonly,
          });
        }
      } else if (stmt.kind === "let_pattern") {
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
        if (stmt.elseBlock) {
          walkBlock(stmt.elseBlock, typeParams, valueParams, new Map(blockLocals));
        }
        walkPattern(stmt.pattern, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "if_stmt") {
        const thenLocals = new Map(blockLocals);
        walkCondition(stmt.condition, typeParams, valueParams, thenLocals);
        walkBlock(stmt.thenBranch, typeParams, valueParams, thenLocals);
        if (stmt.elseBranch) {
          walkBlock(stmt.elseBranch, typeParams, valueParams, new Map(blockLocals));
        }
      } else if (stmt.kind === "match_stmt") {
        walkExpr(stmt.scrutinee, typeParams, valueParams, blockLocals);
        for (const arm of stmt.arms || []) {
          const armLocals = new Map(blockLocals);
          walkPattern(arm.pattern, typeParams, valueParams, armLocals);
          walkBlock(arm.body, typeParams, valueParams, armLocals);
        }
      } else if (stmt.kind === "foreach_stmt") {
        walkExpr(stmt.range, typeParams, valueParams, blockLocals);
        const loopLocals = new Map(blockLocals);
        for (const binding of [stmt.binder, stmt.index]) {
          if (!binding) continue;
          loopLocals.set(binding.text, true);
          recordToken(binding.site, binding.text, "variable", { declaration: true, readonly: true });
        }
        for (const inv of stmt.invariants || []) {
          walkExpr(inv, typeParams, valueParams, loopLocals);
        }
        walkBlock(stmt.body, typeParams, valueParams, loopLocals);
      } else if (stmt.kind === "while_stmt") {
        walkExpr(stmt.condition, typeParams, valueParams, blockLocals);
        for (const inv of stmt.invariants || []) {
          walkExpr(inv, typeParams, valueParams, blockLocals);
        }
        for (const dec of stmt.decreases || []) {
          walkExpr(dec, typeParams, valueParams, blockLocals);
        }
        walkBlock(stmt.body, typeParams, valueParams, new Map(blockLocals));
      } else if (stmt.kind === "open_stmt") {
        walkBlock(stmt.body, typeParams, valueParams, new Map(blockLocals));
      } else if (stmt.kind === "assign") {
        walkExpr(stmt.target, typeParams, valueParams, blockLocals);
        walkExpr(stmt.value, typeParams, valueParams, blockLocals);
      } else if (stmt.kind === "expr_stmt") {
        walkExpr(stmt.expr, typeParams, valueParams, blockLocals);
      }
    }
  }

  function walkProof(proof, typeParams, valueParams, locals) {
    if (!proof) return;
    for (const step of proof.steps || []) {
      if (step.kind === "assert") {
        walkExpr(step.prop, typeParams, valueParams, locals);
      }
    }
  }

  for (const decl of declarations) {
    const typeParams = new Set();
    const valueParams = new Set();
    for (const gp of decl.generics || []) {
      if (gp.mode === "type" || gp.mode === "region") {
        typeParams.add(gp.name);
        recordToken(gp.site, gp.name, "typeParameter", { declaration: true, readonly: true });
      } else {
        walkType(gp.valueType, typeParams, valueParams, new Map());
        valueParams.add(gp.name);
        recordToken(gp.site, gp.name, "parameter", { declaration: true, readonly: true });
      }
    }
    if (decl.kind === "alias") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      walkType(decl.targetType, typeParams, valueParams, new Map());
    } else if (decl.kind === "record") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      for (const f of decl.fields || []) {
        walkType(f.type, typeParams, valueParams, new Map());
        valueParams.add(f.name);
        recordToken(f.site, f.name, "parameter", { declaration: true, readonly: true });
      }
      for (const inv of decl.invariants || []) {
        recordToken(inv.site, inv.name, "function", { declaration: true, readonly: true });
        walkExpr(inv.expr, typeParams, valueParams, new Map());
      }
      for (const prop of decl.properties || []) {
        walkType(prop.type, typeParams, valueParams, new Map());
        recordToken(prop.site, prop.name, "function", { declaration: true, readonly: true });
        walkExpr(prop.expr, typeParams, valueParams, new Map());
      }
    } else if (decl.kind === "union") {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
      for (const c of decl.cases || []) {
        recordToken(c.site, c.name, "function", { declaration: true, readonly: true });
        const caseParams = new Set(valueParams);
        for (const f of c.fields || []) {
          walkType(f.type, typeParams, caseParams, new Map());
          caseParams.add(f.name);
          recordToken(f.site, f.name, "parameter", { declaration: true, readonly: true });
        }
      }
    } else if (["interface", "impl"].includes(decl.kind)) {
      recordToken(decl.site, decl.name, "type", { declaration: true, readonly: true });
    } else if (decl.kind === "constant") {
      walkType(decl.valueType, typeParams, valueParams, new Map());
      recordToken(decl.site, decl.name, "variable", { declaration: true, readonly: true });
      walkExpr(decl.value, typeParams, valueParams, new Map());
    } else if (["lemma", "function", "definition"].includes(decl.kind)) {
      for (const p of decl.parameters || []) {
        if (p.name && p.name !== "this") {
          valueParams.add(p.name);
        }
      }
      if (decl.returnType) {
        walkType(decl.returnType, typeParams, valueParams, new Map());
      }
      recordToken(decl.site, decl.name, decl.isProperty ? "variable" : "function", {
        declaration: true,
        readonly: Boolean(decl.isProperty),
      });
      for (const p of decl.parameters || []) {
        walkType(p.type, typeParams, valueParams, new Map());
        if (p.name && p.name !== "this") {
          recordToken(p.site, p.name, "parameter", {
            declaration: true,
            readonly: p.mode !== "ref" && p.mode !== "out",
          });
        }
      }
      const proofParams = new Set(valueParams);
      if (decl.contracts) {
        for (const precondition of decl.contracts.requires || []) {
          walkExpr(precondition.expr, typeParams, valueParams, new Map());
        }
        for (const postcondition of decl.contracts.ensures || []) {
          walkExpr(postcondition.expr, typeParams, valueParams, new Map());
          if (postcondition.expr && postcondition.expr.kind === "quantifier") {
            for (const quantifiedParameter of postcondition.expr.params || []) {
              proofParams.add(quantifiedParameter.name);
            }
          }
        }
        if (decl.contracts.decreases) {
          walkExpr(decl.contracts.decreases, typeParams, valueParams, new Map());
        }
      }
      if (decl.proof) {
        walkProof(decl.proof, typeParams, proofParams, new Map());
      }
      if (decl.body) {
        walkBlock(decl.body, typeParams, valueParams, new Map());
      }
    }
  }

  const sorted = [...recordedBySite.values()].sort(
    (a, b) => a.line - b.line || a.character - b.character
  );
  const tokens = [];
  const data = [];
  let previousLine = 0;
  let previousCharacter = 0;
  for (const token of sorted) {
    if (
      tokens.length > 0 &&
      token.line === tokens[tokens.length - 1].line &&
      token.character < tokens[tokens.length - 1].character + tokens[tokens.length - 1].length
    ) {
      continue;
    }
    tokens.push(token);
    data.push(
      token.line - previousLine,
      token.line === previousLine ? token.character - previousCharacter : token.character,
      token.length,
      token.typeIndex,
      token.modifiers
    );
    previousLine = token.line;
    previousCharacter = token.character;
  }
  return { tokens, data };
}
