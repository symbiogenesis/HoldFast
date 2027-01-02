// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { MAX_BLOCK_DEPTH } from "./scalar.mjs";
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

function pureProofTerm(rendered, decided) {
  return decided?.knownNat == null ? rendered : gallinaStaticValue(decided.knownNat);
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
    return ["Nat", gallinaStaticValue(knownNat), { knownNat, natLowerBound: knownNat }];
  }
  if (item.kind === "bool") {
    return ["bool", item.value ? scalar.TRUE : scalar.FALSE, { knownBool: item.value }];
  }
  if (item.kind === "group") {
    return inferPureExpression(
      item.children[0],
      env,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
  }
  if (item.kind === "name") {
    const name = String(item.value);
    const local = env.get(name);
    if (local !== undefined) {
      const [type, value, symbolId, , renderedName, bindingFacts] = local;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const knownNat = type === "Nat" && typeof value === "bigint" ? value : null;
      let decided = knownNat === null ? bindingFacts : { knownNat, natLowerBound: knownNat };
      if (type === "bool" && typeof value === "boolean") decided = { ...decided, knownBool: value };
      return [type, renderedName || `v_${name}`, decided];
    }
    const constant = constants.get(name);
    if (constant !== undefined) {
      const [type, value, symbolId] = constant;
      if (facts && symbolId >= 0) facts.reference(symbolId, item.site);
      const decided = type === "Nat" ? { knownNat: value, natLowerBound: value }
        : { knownBool: value };
      return [type, `c_${name}`, decided];
    }
    throw new HoldFastError("name", item.site.line, item.site.column, `unknown variable '${name}'`, name);
  }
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
    const renderedArgs = [];
    const closedStaticArgs = new Map();
    let canSpecialize = signature.constParameterIndices.size > 0;
    for (let i = 0; i < item.children.length; i += 1) {
      const child = item.children[i];
      const expected = signature.parameterTypes[i];
      const [actual, rendered] = inferPureExpression(
        child,
        env,
        constants,
        signatures,
        evaluator,
        runtimeNames,
        facts,
        premises
      );
      if (actual !== expected) {
        throw new HoldFastError(
          "type",
          item.site.line,
          item.site.column,
          `argument ${i + 1} of '${callee}' expects ${expected}, got ${actual}`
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
      renderedArgs.push(rendered);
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
          argBindings.push([fresh, renderedArgs[i]]);
          specializedEnv.set(parameterName.text, [parameterType, null, -1, false, fresh]);
        }
      }
      let specializedBody;
      evaluator.specializationDepth += 1;
      try {
        [specializedBody] = checkPureBlock(
          signature.declaration.body, specializedEnv, new Set(specializedEnv.keys()),
          constants, signatures, evaluator, null
        );
      } finally {
        evaluator.specializationDepth -= 1;
      }
      for (let i = argBindings.length - 1; i >= 0; i -= 1) {
        const [fresh, argGallina] = argBindings[i];
        specializedBody = `(let ${fresh} := ${argGallina} in ${specializedBody})`;
      }
      return [signature.result, specializedBody];
    }
    const target = `f_${callee}`;
    return [signature.result, renderedArgs.length > 0 ? `(${target} ${renderedArgs.join(" ")})` : target];
  }
  if (item.kind === "unary") {
    const [operandType, rendered, operand] = inferPureExpression(
      item.children[0],
      env,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    const error = scalar.operand_error("!", "bool", operandType, operandType);
    if (error) throw new HoldFastError("type", item.site.line, item.site.column, error);
    return ["bool", scalar.emit("!", "", operandType, rendered, ""), {
      knownBool: scalar.logical("!", operand?.knownBool ?? null, null),
      whenTrue: operand?.whenFalse, whenFalse: operand?.whenTrue,
    }];
  }
  const op = String(item.value);
  const infer = (child, guards) =>
    inferPureExpression(child, env, constants, signatures, evaluator, runtimeNames, facts, guards);
  const [leftType, renderedLeft, left] = infer(item.children[0], premises);
  const guard = op === "&&" ? left?.whenTrue : op === "||" ? left?.whenFalse : null;
  const [rightType, renderedRight, right] = infer(item.children[1], guard ? [...premises, ...guard] : premises);
  const rule = scalar.scalarOperator(op);
  const error = scalar.operand_error(op, rule.operand, leftType, rightType);
  if (error) throw new HoldFastError("type", item.site.line, item.site.column, error);
  const term = scalar.emit(op, rule.gallina, leftType, renderedLeft, renderedRight);
  if (term.length > MAX_EMITTED_GALLINA_BYTES) {
    throw new HoldFastError("limit", item.site.line, item.site.column, "pure translation exceeds its output byte budget");
  }
  const leftTerm = pureProofTerm(renderedLeft, left);
  const rightTerm = pureProofTerm(renderedRight, right);
  if (rule.result === "Nat") {
    const closed = (child) => exprDependsOnSymbolic(child, env)
      ? null : evaluator.evalExpr(child, env);
    const leftMin = left?.natLowerBound ?? 0n;
    const rightMin = right?.natLowerBound ?? 0n;
    if (Object.hasOwn(scalar.PREMISES, op) && !scalar.justified(
      op, leftTerm, rightTerm, leftMin, rightMin, right?.knownNat ?? null,
      gallinaStaticValue(0n), gallinaStaticValue(1n),
      (relation, x, y) => premises.includes(JSON.stringify(scalar.premise(relation, x, y))),
      () => closed(item.children[0]), () => closed(item.children[1])
    )) throw pureArithmeticError(item);
    let knownNat = left?.knownNat == null || right?.knownNat == null ? null
      : scalar.arithmetic(op, left.knownNat, right.knownNat);
    if (knownNat > MAX_NAT_VALUE) knownNat = null;
    const natLowerBound = scalar.lower_bound(op, leftMin, rightMin, knownNat, MAX_NAT_VALUE);
    return [rule.result, term, { knownNat, natLowerBound }];
  }
  if (rule.operand === "bool") {
    const knownBool = scalar.logical(op, left?.knownBool ?? null, right?.knownBool ?? null);
    const branch = op === "&&" ? "whenTrue" : "whenFalse";
    return [rule.result, term, { knownBool, [branch]: [...(left?.[branch] ?? []), ...(right?.[branch] ?? [])] }];
  }
  const natural = leftType === "Nat";
  let lhs = natural ? left?.knownNat : left?.knownBool;
  let rhs = natural ? right?.knownNat : right?.knownBool;
  if (natural && evaluator.specializationDepth) {
    lhs ??= evaluator.tryEvaluateGuardOperand(item.children[0], env);
    if (lhs != null) rhs ??= evaluator.tryEvaluateGuardOperand(item.children[1], env);
  }
  const knownBool = lhs == null || rhs == null ? null : scalar.comparison(op, lhs, rhs);
  const fact = relation => [JSON.stringify(scalar.premise(relation, leftTerm, rightTerm))];
  return [rule.result, term, natural
    ? { knownBool, whenTrue: fact(op), whenFalse: fact(scalar.inverse(op)) }
    : { knownBool }];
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
  const bindingPairs = [];
  const runtimeNames = new Set();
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
    if (stmt.kind === "constant") {
      const [inferredType, renderedInit, decided] = inferPureExpression(
        stmt.value,
        localEnv,
        constants,
        signatures,
        evaluator,
        runtimeNames,
        facts,
        premises
      );
      if (inferredType !== stmt.valueType) {
        throw new HoldFastError(
          "type",
          stmt.name.site.line,
          stmt.name.site.column,
          `constant '${stmt.name.text}' has type ${stmt.valueType}, got ${inferredType}`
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
        decided,
      ]);
      localImmutable.add(stmt.name.text);
      runtimeNames.delete(stmt.name.text);
      const rhs = dependsOnSymbolic ? renderedInit : gallinaStaticValue(value);
      bindingPairs.push([stmt.name.text, rhs]);
      continue;
    }
    const [inferredType, rendered, decided] = inferPureExpression(
      stmt.value,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (stmt.annotation !== null && stmt.annotation !== undefined && inferredType !== stmt.annotation) {
      throw new HoldFastError(
        "type",
        stmt.site.line,
        stmt.site.column,
        `local '${stmt.name.text}' has type ${stmt.annotation}, got ${inferredType}`
      );
    }
    const symbolId = facts
      ? facts.declare(stmt.name, "variable", `${stmt.name.text}: ${inferredType}`, {
          inferred: stmt.annotation === null ? null : false,
        })
      : -1;
    localEnv.set(stmt.name.text, [inferredType, null, symbolId, false, null, decided]);
    localImmutable.add(stmt.name.text);
    runtimeNames.add(stmt.name.text);
    bindingPairs.push([stmt.name.text, rendered]);
  }
  let body, resultType;
  if (block.terminal.kind === "return") {
    const [inferredType, rendered] = inferPureExpression(
      block.terminal.value,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    resultType = inferredType;
    body = rendered;
  } else {
    const [conditionType, renderedCondition, condition] = inferPureExpression(
      block.terminal.condition,
      localEnv,
      constants,
      signatures,
      evaluator,
      runtimeNames,
      facts,
      premises
    );
    if (conditionType !== "bool") {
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
      nesting + bindingPairs.length + 1
    );
    if (evaluator.specializationDepth && condition?.knownBool != null) {
      // The source definition has already checked both branches.
      [body, resultType] = condition.knownBool ? checkBranch(block.terminal.thenBranch, condition.whenTrue)
        : checkBranch(block.terminal.elseBranch, condition.whenFalse);
    } else {
      const [thenBody, thenType] = checkBranch(block.terminal.thenBranch, condition?.whenTrue);
      const [elseBody, elseType] = checkBranch(block.terminal.elseBranch, condition?.whenFalse);
      if (thenType !== elseType) {
        throw new HoldFastError("type", block.terminal.site.line, block.terminal.site.column,
          "if branches must have the same type");
      }
      resultType = thenType;
      body = `(if ${renderedCondition} then ${thenBody} else ${elseBody})`;
    }
  }
  for (let i = bindingPairs.length - 1; i >= 0; i -= 1) {
    const [bindingName, rhs] = bindingPairs[i];
    body = `(let v_${bindingName} := ${rhs} in ${body})`;
  }
  return [body, resultType];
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
      const [type] = inferPureExpression(item.value, new Map(), evaluator.constants, signatures, evaluator, new Set(), facts);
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
      const [body, type] = checkPureBlock(item.body, parameterEnv, immutableNames,
        evaluator.constants, signatures, evaluator, facts);
      if (type !== item.result) {
        throw new HoldFastError("type", item.body.site.line, item.body.site.column,
          `function '${item.name.text}' returns ${type}, expected ${item.result}`);
      }
      renderedBody = body;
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
  const [type] = inferPureExpression(expr, new Map(), constants, signatures, evaluator, new Set(), null);
  if (type !== expected) throw new HoldFastError("type", 1, 1, `expected ${expected}, got ${type}`);
  const value = evaluator.evalExpr(expr, new Map());
  return { valueType: type, value: String(value) };
}
