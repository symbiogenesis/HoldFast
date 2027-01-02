// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { MAX_STATIC_STEPS, MAX_NAT_VALUE, HoldFastError, natArithmeticError, boundedNatural } from "./source.mjs";

export function pureArithmeticError(item, left, right) {
  const error = natArithmeticError(item.value, item.site);
  error.operation = item;
  if (left != null && right != null) error.operands = [left, right];
  return error;
}

export function exprDependsOnSymbolic(expr, env) {
  const stack = [expr];
  while (stack.length > 0) {
    const current = stack.pop();
    if (current.kind === "name") {
      const local = env.get(String(current.value));
      if (local !== undefined && (local[1] === null || local[1] === undefined)) {
        return true;
      }
    }
    for (let i = current.children.length - 1; i >= 0; i -= 1) {
      stack.push(current.children[i]);
    }
  }
  return false;
}

export function requirePureStatic(expr, runtimeNames) {
  const stack = [expr];
  while (stack.length) {
    const current = stack.pop();
    if (current.kind === "name" && runtimeNames.has(current.value)) {
      throw new HoldFastError(
        "unsupported", current.site.line, current.site.column,
        `required-static expression cannot depend on runtime binding '${current.value}'`
      );
    }
    for (let i = current.children.length - 1; i >= 0; i -= 1) stack.push(current.children[i]);
  }
}

export function checkPureSaturatingSub(item) {
  if (item.children.length !== 2) {
    throw new HoldFastError("type", item.site.line, item.site.column,
      `'${item.value}' expects 2 arguments, got ${item.children.length}`);
  }
  if (item.labels.some((label) => label != null)) {
    throw new HoldFastError("type", item.site.line, item.site.column, `'${item.value}' takes positional arguments`);
  }
}

export function checkPureCallArguments(call, signature, facts) {
  if (facts) facts.calls.set(call, signature);
  let seenNamed = false;
  for (const [i, child] of call.children.entries()) {
    const label = call.labels[i];
    const message = scalar.label_error(seenNamed, label?.text ?? null, signature.parameterNames[i], i + 1, call.value);
    if (message) {
      const site = label?.site ?? child.site;
      throw new HoldFastError("name", site.line, site.column, message);
    }
    if (label) {
      seenNamed = true;
      if (facts && signature.parameterIds[i] !== undefined) facts.reference(signature.parameterIds[i], label.site);
    }
  }
}

export class PureStaticEvaluator {
  constructor(constants, signatures) {
    this.constants = constants;
    this.signatures = signatures;
    this.steps = 0;
    this.freshArgument = 0;
    this.specializationDepth = 0;
    this.guardEvaluationExhausted = false;
  }

  step(site, depth = 0) {
    if (depth > scalar.MAX_STATIC_DEPTH) {
      throw new HoldFastError("limit", site.line, site.column, "constant evaluation nesting budget exhausted");
    }
    this.steps += 1;
    if (this.steps > MAX_STATIC_STEPS) {
      throw new HoldFastError(
        "limit",
        site.line,
        site.column,
        `compile-time evaluation exceeds ${MAX_STATIC_STEPS} steps`
      );
    }
  }

  tryEvaluateGuardOperand(item, env) {
    if (this.guardEvaluationExhausted || exprDependsOnSymbolic(item, env)) return null;
    const steps = this.steps;
    try {
      return this.evalExpr(item, env);
    } catch (error) {
      if (!(error instanceof HoldFastError)) throw error;
      if (error.kind === "limit") {
        // Required static evaluation can still use its remaining work.
        this.steps = steps;
        this.guardEvaluationExhausted = true;
      } else if (!error.operation) throw error;
      return null;
    }
  }

  // Resolution and typing have already visited both branches. Reduction follows
  // one exit and records guards only for an optional counterexample replay.
  evalBlock(block, env, depth = 0) {
    this.step(block.site, depth);
    const locals = new Map(env);
    for (const binding of block.bindings) {
      const value = this.evalExpr(binding.value, locals, depth + 1);
      locals.set(binding.name.text, [null, value]);
    }
    const exit = block.terminal;
    if (exit.kind === "return") return this.evalExpr(exit.value, locals, depth + 1);
    const condition = this.evalExpr(exit.condition, locals, depth + 1);
    this.guards?.push([exit.condition, condition]);
    const value = this.evalBlock(condition ? exit.thenBranch : exit.elseBranch, locals, depth + 1);
    this.guards?.pop();
    return value;
  }

  evalExpr(item, env, depth = 0) {
    this.step(item.site, depth);
    const op = item.value;
    if (item.kind === "nat") return BigInt(op.replace(/_/g, ""));
    if (item.kind === "bool") return op;
    if (item.kind === "name") {
      const binding = env.get(op) ?? this.constants.get(op);
      if (binding?.[1] == null) {
        throw new HoldFastError("name", item.site.line, item.site.column, `no static value for '${op}'`, op);
      }
      return binding[1];
    }
    const child = index => this.evalExpr(item.children[index], env, depth + 1);
    if (item.kind === "group") return child(0);
    if (item.kind === "unary") return !child(0);
    if (item.kind === "call" && op !== scalar.SATURATING_SUB) {
      const target = this.signatures.get(op);
      if (!target) throw new HoldFastError("name", item.site.line, item.site.column, `unknown function '${op}'`, op);
      const args = new Map();
      for (const [i, name] of target.parameterNames.entries()) args.set(name, [null, child(i)]);
      return this.evalBlock(target.declaration.body, args, depth + 1);
    }
    const left = child(0);
    if (op === "&&" || op === "||") {
      if (left === (op === "||")) return left;
      this.guards?.push([item.children[0], left]);
      const result = child(1);
      this.guards?.pop();
      return result;
    }
    const right = child(1);
    if (scalar.scalarOperator(op, 2).result === "bool") return scalar.comparison(op, left, right);
    const value = scalar.arithmetic(op, left, right);
    if (value === null) throw pureArithmeticError(item, left, right);
    return boundedNatural(value, item.site);
  }
}

function pureExpressionText(item) {
  const args = item.children.map(pureExpressionText);
  if (item.kind === "group") return `(${args[0]})`;
  if (item.kind === "unary") return `!${args[0]}`;
  if (item.kind === "binary") return `${args[0]} ${item.value} ${args[1]}`;
  if (item.kind === "call") {
    const fields = args.map((arg, i) => item.labels[i] ? `${item.labels[i].text}: ${arg}` : arg);
    return `${item.value}(${fields.join(", ")})`;
  }
  return String(item.value);
}

function counterexampleDomains(declaration, constants) {
  const candidates = new Set([0n, 1n]);
  const references = new Set();
  const pending = [declaration.body];
  for (let count = 0; count < 128 && pending.length; count++) {
    const node = pending.pop();
    if (node.kind === "nat" || node.kind === "name") {
      if (node.kind === "name") references.add(node.value);
      const value = node.kind === "nat" ? BigInt(node.value.replace(/_/g, "")) : constants.get(node.value)?.[1];
      if (typeof value === "bigint") {
        candidates.add(value);
        if (value > 0n) candidates.add(value - 1n);
        if (value < MAX_NAT_VALUE) candidates.add(value + 1n);
      }
    } else if (node.terminal) {
      const { value, condition, thenBranch, elseBranch } = node.terminal;
      pending.push(
        ...node.bindings.map(binding => binding.value),
        ...(condition ? [elseBranch, thenBranch, condition] : [value])
      );
    } else {
      pending.push(...node.children);
    }
  }
  const naturals = [...candidates];
  return declaration.parameters.map(([name, type]) => {
    const domain = type === "Nat" ? naturals : [false, true];
    // Only a complete walk can rule out a reference to this parameter.
    return pending.length || references.has(name.text) ? domain : [domain[0]];
  });
}

export function addPureCounterexample(declaration, evaluator, failure) {
  if (!failure.operation || declaration.parameters.length > 8) return;
  // Only previously checked callees participate. One fresh step budget covers every trial.
  const probe = new PureStaticEvaluator(evaluator.constants, evaluator.signatures);
  const parameterDomains = counterexampleDomains(declaration, evaluator.constants);
  const trialCount = Math.min(128, parameterDomains.reduce((product, domain) => product * domain.length, 1));
  for (let trial = 0; trial < trialCount; trial++) {
    const args = new Map();
    let combinationIndex = trial;
    declaration.parameters.forEach(([name, type], index) => {
      const domain = parameterDomains[index];
      args.set(name.text, [type, domain[combinationIndex % domain.length], -1]);
      combinationIndex = Math.floor(combinationIndex / domain.length);
    });
    probe.guards = [];
    try {
      probe.evalBlock(declaration.body, args);
    } catch (error) {
      if (!(error instanceof HoldFastError) || error.kind === "limit") return;
      if (error.operation !== failure.operation || !error.operands) continue;
      const [left, right] = error.operands;
      const [leftText, rightText] = error.operation.children.map(pureExpressionText);
      const [requiredCondition, evaluatedCondition] = error.operation.value === "-"
        ? [`${leftText} >= ${rightText}`, `${left} >= ${right}`]
        : [`${rightText} != 0`, `${right} != 0`];
      const values = [...args.values()].map(([, value]) => value);
      const expression = `${declaration.name.text}(${values.join(", ")})`;
      const guards = probe.guards.slice(-8).map(([guard, result]) => `${pureExpressionText(guard)} is ${result}`);
      const lines = [
        `Counterexample ${expression}`,
        ...guards,
        `${requiredCondition} is false (${evaluatedCondition})`,
        `${leftText} ${error.operation.value} ${rightText} has operands ${left} and ${right}`,
      ];
      const message = lines.join("\n");
      if (message.length <= 4096) {
        failure.counterexample = { expression, valueType: declaration.result };
        failure.message += "\n" + message;
      }
      return;
    }
  }
}
