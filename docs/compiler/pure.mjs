// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { MAX_BLOCK_DEPTH, MAX_EXPRESSION_DEPTH } from "./scalar.mjs";
import { MAX_EMITTED_GALLINA_BYTES, MAX_NAT_VALUE, utf8Bytes, HoldFastError } from "./source.mjs";
import { parsePureModule } from "./pure-parser.mjs";
import { PureFacts } from "./pure-facts.mjs";
import {
  pureArithmeticError,
  exprDependsOnSymbolic,
  requirePureStatic,
  checkPureSaturatingSub,
  checkPureCallArguments,
  PureStaticEvaluator,
  addPureCounterexample,
} from "./pure-eval.mjs";

function pureProofTerm({ term, knownNat }) {
  return knownNat == null ? term : gallinaStaticValue(knownNat);
}

function checkTermSize(bytes, site) {
  if (bytes > MAX_EMITTED_GALLINA_BYTES) {
    throw new HoldFastError("limit", site.line, site.column, "pure translation exceeds its output byte budget");
  }
}

// Specialization can expand a shallow call into a deeper checked expression.
function boundedExpression(type, term, children, site) {
  checkTermSize(term.length, site);
  const depth = 1 + children.reduce((max, child) => Math.max(max, child.depth), 0);
  if (depth > MAX_EXPRESSION_DEPTH) {
    throw new HoldFastError("limit", site.line, site.column, `expression exceeds depth ${MAX_EXPRESSION_DEPTH}`);
  }
  return { type, term, depth };
}

function bindPureLocals(bindings, body) {
  // Each let closes its scope. Only a direct return keeps the body's facts.
  for (let i = bindings.length - 1; i >= 0; i -= 1) {
    const { name, value, site } = bindings[i];
    const term = `(let ${name} := ${value.term} in ${body.term})`;
    body = boundedExpression(body.type, term, [value, body], site);
  }
  return body;
}

function gallinaType(valueType) {
  return scalar.TYPES[valueType];
}

function gallinaStaticValue(value) {
  if (typeof value === "boolean") {
    return value ? scalar.TRUE : scalar.FALSE;
  }
  return `(${value.toString()} : ${scalar.TYPES.Nat})`;
}

function inferPureExpression(item, env, constants, signatures, evaluator, runtimeNames, facts, premises = []) {
  if (item.kind === "nat") {
    const knownNat = BigInt(String(item.value).replace(/_/g, ""));
    return { type: "Nat", term: gallinaStaticValue(knownNat), depth: 1, knownNat, natLowerBound: knownNat };
  }
  if (item.kind === "bool") {
    return { type: "bool", term: gallinaStaticValue(item.value), depth: 1, knownBool: item.value };
  }
  if (item.kind === "name") {
    const name = String(item.value);
    const local = env.get(name);
    if (local !== undefined) {
      const [type, value, symbolId, , renderedName, bindingFacts] = local;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const reference = { ...bindingFacts, type, term: renderedName || `v_${name}`, depth: 1 };
      if (value == null) return reference;
      return type === "Nat" ? { ...reference, knownNat: value, natLowerBound: value }
        : { ...reference, knownBool: value };
    }
    const constant = constants.get(name);
    if (constant !== undefined) {
      const [type, value, symbolId] = constant;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const decided = type === "Nat" ? { knownNat: value, natLowerBound: value }
        : { knownBool: value };
      return { type, term: `c_${name}`, depth: 1, ...decided };
    }
    throw new HoldFastError("name", item.site.line, item.site.column, `unknown variable '${name}'`, name);
  }
  const infer = (child, guards = premises) =>
    inferPureExpression(child, env, constants, signatures, evaluator, runtimeNames, facts, guards);
  if (item.kind === "group") return infer(item.children[0]);
  if (item.kind === "call" && item.value === scalar.SATURATING_SUB) {
    checkPureSaturatingSub(item);
  } else if (item.kind === "call") {
    const callee = String(item.value);
    const signature = signatures.get(callee);
    if (!signature) {
      if (env.get(callee)?.[3] || (!env.has(callee) && constants.has(callee))) {
        throw new HoldFastError("type", item.site.line, item.site.column, `constant '${callee}' is a value and cannot be called`);
      }
      throw new HoldFastError("name", item.site.line, item.site.column,
        `unknown or forward function '${callee}'; only earlier declarations are callable`, callee);
    }
    if (facts && signature.symbol >= 0) facts.reference(signature.symbol, item.site);
    if (item.children.length !== signature.parameterTypes.length) {
      throw new HoldFastError(
        "type",
        item.site.line,
        item.site.column,
        `function '${callee}' expects ${signature.parameterTypes.length} argument(s), got ${item.children.length}`
      );
    }
    checkPureCallArguments(item, signature, facts);
    const checkedArgs = [];
    let argumentBytes = 0;
    const closedStaticArgs = new Map();
    let canSpecialize = signature.constParameterIndices.size > 0;
    for (let i = 0; i < item.children.length; i += 1) {
      const child = item.children[i];
      const expected = signature.parameterTypes[i];
      const argument = infer(child);
      argumentBytes += argument.term.length;
      checkTermSize(argumentBytes, item.site);
      if (argument.type !== expected) {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `argument ${i + 1} of '${callee}' expects ${expected}, got ${argument.type}`
        );
      }
      if (signature.constParameterIndices.has(i)) {
        requirePureStatic(child, runtimeNames);
        if (!exprDependsOnSymbolic(child, env)) {
          const argumentValue = evaluator.evalExpr(child, env);
          closedStaticArgs.set(signature.parameterNames[i], argumentValue);
        } else {
          canSpecialize = false;
        }
      }
      checkedArgs.push(argument);
    }
    if (canSpecialize) {
      evaluator.step(item.site, evaluator.specializationDepth + 1);
      const specializedEnv = new Map();
      const argBindings = [];
      for (let i = 0; i < signature.declaration.parameters.length; i += 1) {
        const [parameterName, parameterType] = signature.declaration.parameters[i];
        if (closedStaticArgs.has(parameterName.text)) {
          const argumentValue = closedStaticArgs.get(parameterName.text);
          specializedEnv.set(parameterName.text, [parameterType, argumentValue, -1, true, gallinaStaticValue(argumentValue)]);
        } else {
          const fresh = `holdfast_arg_${evaluator.freshArgument}`;
          evaluator.freshArgument += 1;
          argBindings.push({ name: fresh, value: checkedArgs[i], site: item.site });
          specializedEnv.set(parameterName.text, [parameterType, null, -1, false, fresh]);
        }
      }
      let specializedBody;
      evaluator.specializationDepth += 1;
      try {
        specializedBody = checkPureBlock(
          signature.declaration.body, specializedEnv, new Set(specializedEnv.keys()),
          constants, signatures, evaluator, null
        );
      } finally {
        evaluator.specializationDepth -= 1;
      }
      return bindPureLocals(argBindings, specializedBody);
    }
    const target = `f_${callee}`;
    const term = checkedArgs.length ? `(${target} ${checkedArgs.map(arg => arg.term).join(" ")})` : target;
    return boundedExpression(signature.result, term, checkedArgs, item.site);
  }
  if (item.kind === "unary") {
    const operand = infer(item.children[0]);
    const error = scalar.operand_error("!", "bool", operand.type, operand.type);
    if (error) throw new HoldFastError("type", item.site.line, item.site.column, error);
    const term = scalar.emit("!", "", operand.type, operand.term, "");
    return {
      ...boundedExpression("bool", term, [operand], item.site),
      knownBool: scalar.logical("!", operand.knownBool ?? null, null),
      whenTrue: operand.whenFalse, whenFalse: operand.whenTrue,
    };
  }
  const op = String(item.value);
  const left = infer(item.children[0]);
  const guard = op === "&&" ? left.whenTrue : op === "||" ? left.whenFalse : null;
  const right = infer(item.children[1], guard ? [...premises, ...guard] : premises);
  const rule = scalar.scalarOperator(op, 2);
  const error = scalar.operand_error(op, rule.operand, left.type, right.type);
  if (error) throw new HoldFastError("type", item.site.line, item.site.column, error);
  const term = scalar.emit(op, rule.gallina, left.type, left.term, right.term);
  const leftTerm = pureProofTerm(left);
  const rightTerm = pureProofTerm(right);
  if (rule.result === "Nat") {
    const closed = (child) => exprDependsOnSymbolic(child, env)
      ? null : evaluator.evalExpr(child, env);
    const leftMin = left.natLowerBound ?? 0n;
    const rightMin = right.natLowerBound ?? 0n;
    if (Object.hasOwn(scalar.PREMISES, op) && !scalar.justified(
      op, leftTerm, rightTerm, leftMin, rightMin, right.knownNat ?? null,
      gallinaStaticValue(0n), gallinaStaticValue(1n),
      (relation, x, y) => premises.includes(JSON.stringify(scalar.premise(relation, x, y))),
      () => closed(item.children[0]), () => closed(item.children[1])
    )) throw pureArithmeticError(item);
    let knownNat = left.knownNat == null || right.knownNat == null ? null
      : scalar.arithmetic(op, left.knownNat, right.knownNat);
    if (knownNat > MAX_NAT_VALUE) knownNat = null;
    const natLowerBound = scalar.lower_bound(op, leftMin, rightMin, knownNat, MAX_NAT_VALUE);
    return { ...boundedExpression(rule.result, term, [left, right], item.site), knownNat, natLowerBound };
  }
  const checked = boundedExpression(rule.result, term, [left, right], item.site);
  if (rule.operand === "bool") {
    const knownBool = scalar.logical(op, left.knownBool ?? null, right.knownBool ?? null);
    const branch = op === "&&" ? "whenTrue" : "whenFalse";
    return { ...checked, knownBool, [branch]: [...(left[branch] ?? []), ...(right[branch] ?? [])] };
  }
  const natural = left.type === "Nat";
  let lhs = natural ? left.knownNat : left.knownBool;
  let rhs = natural ? right.knownNat : right.knownBool;
  if (natural && evaluator.specializationDepth) {
    lhs ??= evaluator.tryEvaluateGuardOperand(item.children[0], env);
    if (lhs != null) rhs ??= evaluator.tryEvaluateGuardOperand(item.children[1], env);
  }
  const knownBool = lhs == null || rhs == null ? null : scalar.comparison(op, lhs, rhs);
  const fact = relation => [JSON.stringify(scalar.premise(relation, leftTerm, rightTerm))];
  return natural
    ? { ...checked, knownBool, whenTrue: fact(op), whenFalse: fact(scalar.inverse(op)) }
    : { ...checked, knownBool };
}

function checkPureBlock(
  block,
  env,
  immutable,
  constants,
  signatures,
  evaluator,
  facts,
  premises = [],
  nesting = 1
) {
  if (nesting + block.bindings.length > MAX_BLOCK_DEPTH) {
    throw new HoldFastError("limit", block.site.line, block.site.column, `block or binding nesting exceeds ${MAX_BLOCK_DEPTH}`);
  }
  const localEnv = new Map(env);
  const localImmutable = new Set(immutable);
  const bindings = [];
  const runtimeNames = new Set();
  const infer = item => inferPureExpression(item, localEnv, constants, signatures, evaluator, runtimeNames, facts, premises);
  for (const [name, [, value, , isConst]] of localEnv.entries()) {
    if ((value === null || value === undefined) && !isConst) runtimeNames.add(name);
  }
  for (const stmt of block.bindings) {
    if (stmt.kind === "reassignment") {
      if (localImmutable.has(stmt.name.text)) {
        throw new HoldFastError(
          "unsupported",
          stmt.site.line,
          stmt.site.column,
          `cannot reassign immutable binding '${stmt.name.text}' in the pure prototype. Declare a mutable local with 'var' in the wider HoldFast surface`
        );
      }
      throw new HoldFastError(
        "name",
        stmt.site.line,
        stmt.site.column,
        `unknown variable '${stmt.name.text}'`
      );
    }
    if (localEnv.has(stmt.name.text)) {
      throw new HoldFastError("name", stmt.name.site.line, stmt.name.site.column,
        `duplicate local binding '${stmt.name.text}'`);
    }
    const initializer = infer(stmt.value);
    if (stmt.kind === "constant") {
      if (initializer.type !== stmt.valueType) {
        throw new HoldFastError(
          "type",
          stmt.name.site.line,
          stmt.name.site.column,
          `constant '${stmt.name.text}' has type ${stmt.valueType}, got ${initializer.type}`
        );
      }
      requirePureStatic(stmt.value, runtimeNames);
      const dependsOnSymbolic = exprDependsOnSymbolic(stmt.value, localEnv);
      const value = dependsOnSymbolic ? null : evaluator.evalExpr(stmt.value, localEnv);
      const detail = dependsOnSymbolic
        ? `const ${stmt.valueType} ${stmt.name.text}`
        : `const ${stmt.valueType} ${stmt.name.text} = ${value}`;
      const symbolId = facts ? facts.declare(stmt.name, "constant", detail) : -1;
      localEnv.set(stmt.name.text, [
        stmt.valueType,
        value,
        symbolId,
        true,
        null,
        initializer,
      ]);
      localImmutable.add(stmt.name.text);
      runtimeNames.delete(stmt.name.text);
      const rhs = dependsOnSymbolic ? initializer : { ...initializer, term: gallinaStaticValue(value) };
      bindings.push({ name: `v_${stmt.name.text}`, value: rhs, site: stmt.site });
      continue;
    }
    if (stmt.annotation != null && initializer.type !== stmt.annotation) {
      throw new HoldFastError(
        "type",
        stmt.site.line,
        stmt.site.column,
        `local '${stmt.name.text}' has type ${stmt.annotation}, got ${initializer.type}`
      );
    }
    const symbolId = facts
      ? facts.declare(stmt.name, "variable", `${stmt.name.text}: ${initializer.type}`, {
          inferred: stmt.annotation === null ? null : false,
        })
      : -1;
    localEnv.set(stmt.name.text, [initializer.type, null, symbolId, false, null, initializer]);
    localImmutable.add(stmt.name.text);
    runtimeNames.add(stmt.name.text);
    bindings.push({ name: `v_${stmt.name.text}`, value: initializer, site: stmt.site });
  }
  let body;
  if (block.terminal.kind === "return") {
    body = infer(block.terminal.value);
  } else {
    const condition = infer(block.terminal.condition);
    if (condition.type !== "bool") {
      throw new HoldFastError(
        "type",
        block.terminal.site.line,
        block.terminal.site.column,
        "if condition must have type bool"
      );
    }
    const checkBranch = (branch, guard) => checkPureBlock(
      branch,
      localEnv,
      localImmutable,
      constants,
      signatures,
      evaluator,
      facts,
      [...premises, ...(guard ?? [])],
      nesting + bindings.length + 1
    );
    if (evaluator.specializationDepth && condition.knownBool != null) {
      // The source definition has already checked both branches.
      body = condition.knownBool ? checkBranch(block.terminal.thenBranch, condition.whenTrue)
        : checkBranch(block.terminal.elseBranch, condition.whenFalse);
    } else {
      const thenBody = checkBranch(block.terminal.thenBranch, condition.whenTrue);
      const elseBody = checkBranch(block.terminal.elseBranch, condition.whenFalse);
      if (thenBody.type !== elseBody.type) {
        throw new HoldFastError("type", block.terminal.site.line, block.terminal.site.column,
          "if branches must have the same type");
      }
      const term = `(if ${condition.term} then ${thenBody.term} else ${elseBody.term})`;
      body = boundedExpression(thenBody.type, term, [condition, thenBody, elseBody], block.terminal.site);
    }
  }
  return bindPureLocals(bindings, body);
}

export function translatePureSource(sourceText, collectFacts = false) {
  return checkPureModule(parsePureModule(sourceText), collectFacts, "");
}

export function checkPureModule({ sourceText, parsed, declarationSites }, collectFacts, sourceHash) {
  const facts = collectFacts ? new PureFacts(sourceText, declarationSites) : null;
  const declarations = new Set();
  const signatures = new Map();
  const evaluator = new PureStaticEvaluator(new Map(), signatures);
  const definitions = [];

  for (const item of parsed.declarations) {
    if (declarations.has(item.name.text)) {
      throw new HoldFastError(
        "name",
        item.name.site.line,
        item.name.site.column,
        `duplicate declaration '${item.name.text}'`
      );
    }
    declarations.add(item.name.text);
    if (item.kind === "constant") {
      const { type } = inferPureExpression(item.value, new Map(), evaluator.constants, signatures, evaluator, new Set(), facts);
      if (type !== item.valueType) {
        throw new HoldFastError("type", item.name.site.line, item.name.site.column,
          `constant '${item.name.text}' must be ${item.valueType}, got ${type}`);
      }
      const value = evaluator.evalExpr(item.value, new Map());
      const symbol = facts ? facts.declare(item.name, "constant",
        `const ${item.valueType} ${item.name.text} = ${value}`) : -1;
      evaluator.constants.set(item.name.text, [item.valueType, value, symbol]);
      definitions.push(
        `Definition c_${item.name.text} : ${gallinaType(item.valueType)} :=\n  ${gallinaStaticValue(value)}.`
      );
      continue;
    }
    const seenParameterNames = new Set();
    const parameterIds = [];
    for (const [parameterName, parameterType] of item.parameters) {
      if (seenParameterNames.has(parameterName.text)) {
        throw new HoldFastError(
          "name",
          parameterName.site.line,
          parameterName.site.column,
          `duplicate parameter '${parameterName.text}' in '${item.name.text}'`
        );
      }
      seenParameterNames.add(parameterName.text);
      const prefix = item.constParameters.has(parameterName.text) ? "const " : "";
      parameterIds.push(
        facts ? facts.declare(parameterName, "parameter", `${prefix}${parameterName.text}: ${parameterType}`) : -1
      );
    }
    const parameterList = item.parameters
      .map(
        ([parameterName, parameterType]) =>
          `${item.constParameters.has(parameterName.text) ? "const " : ""}${parameterType} ${parameterName.text}`
      )
      .join(", ");
    const qualifier = item.isConst ? "const " : "";
    const functionSymbolId = facts
      ? facts.declare(
          item.name,
          "function",
          `public ${qualifier}${item.result} ${item.name.text}(${parameterList})`
        )
      : -1;
    const constParameterIndices = new Set();
    item.parameters.forEach(([parameterName], index) => {
      if (item.constParameters.has(parameterName.text)) constParameterIndices.add(index);
    });
    const signature = {
      parameterTypes: item.parameters.map(([, parameterType]) => parameterType),
      parameterNames: item.parameters.map(([parameterName]) => parameterName.text),
      parameterIds,
      result: item.result,
      symbol: functionSymbolId,
      isConst: item.isConst,
      constParameterIndices,
      declaration: item,
    };
    const parameterEnv = new Map();
    const binders = [];
    for (let i = 0; i < item.parameters.length; i += 1) {
      const [parameterName, parameterType] = item.parameters[i];
      const isConstParam = item.constParameters.has(parameterName.text);
      parameterEnv.set(parameterName.text, [parameterType, null, signature.parameterIds[i], isConstParam]);
      binders.push(` (v_${parameterName.text} : ${gallinaType(parameterType)})`);
    }
    const immutableNames = new Set([
      ...parameterEnv.keys(),
      ...evaluator.constants.keys(),
    ]);
    let renderedBody;
    try {
      const { term, type } = checkPureBlock(item.body, parameterEnv, immutableNames,
        evaluator.constants, signatures, evaluator, facts);
      if (type !== item.result) {
        throw new HoldFastError("type", item.body.site.line, item.body.site.column,
          `function '${item.name.text}' returns ${type}, expected ${item.result}`);
      }
      renderedBody = term;
    } catch (error) {
      if (error instanceof HoldFastError) addPureCounterexample(item, evaluator, error);
      throw error;
    }
    // A body only sees earlier checked declarations, even in an unselected branch.
    signatures.set(item.name.text, signature);
    definitions.push(
      `Definition f_${item.name.text}${binders.join("")} : ${gallinaType(item.result)} :=\n  ${renderedBody}.`
    );
  }
  const moduleName = parsed.name.text.includes("_")
    ? "HoldFastEncoded_" + Array.from(utf8Bytes(parsed.name.text), (byte) => byte.toString(16).padStart(2, "0")).join("")
    : "HoldFast_" + parsed.name.text.replaceAll(".", "_");
  const header =
    "(* SPDX-License-" +
    "Identifier: Apache-2.0 *)\n" +
    `(* HoldFast pure prototype: unqualified. Source SHA256: ${sourceHash} *)\n` +
    "From Corelib Require Import Init.Datatypes Init.Nat.\n\n" +
    `Module ${moduleName}.\n\n`;
  const footer = `\n\nEnd ${moduleName}.\n`;
  const gallina = `${header}${definitions.join("\n\n")}${footer}`;
  if (utf8Bytes(gallina).length > MAX_EMITTED_GALLINA_BYTES) {
    throw new HoldFastError(
      "limit",
      parsed.name.site.line,
      parsed.name.site.column,
      `emitted Gallina exceeds ${MAX_EMITTED_GALLINA_BYTES} bytes`
    );
  }
  return {
    module: parsed.name.text,
    gallina,
    parsed,
    declarationSites,
    facts: facts ? facts.result() : null,
    constants: evaluator.constants,
    signatures,
    consoleFunctions: [...signatures].map(([name, fn]) => ({
      name, result: fn.result, hasPreconditions: false,
      parameterNames: [...fn.parameterNames], parameterTypes: [...fn.parameterTypes],
    })),
  };
}

export function evaluatePureExpression({ constants, signatures }, expr, expected) {
  const evaluator = new PureStaticEvaluator(constants, signatures);
  const { type } = inferPureExpression(expr, new Map(), constants, signatures, evaluator, new Set(), null);
  if (type !== expected) throw new HoldFastError("type", 1, 1, `expected ${expected}, got ${type}`);
  const value = evaluator.evalExpr(expr, new Map());
  return { valueType: type, value: String(value) };
}
