// SPDX-License-Identifier: Apache-2.0
import { MAX_BLOCK_DEPTH, MAX_EXPRESSION_DEPTH, label_error, scalarOperator } from "./scalar.mjs";
import { HoldFastError } from "./source.mjs";

export function writableLoan({ mode }) {
  return mode === "ref" || mode === "out";
}

function mathType(name, ...args) {
  return { kind: "named_type", name, args };
}

const MATH_NAT = mathType("Nat");
const MATH_BOOL = mathType("bool");
const MATH_UNIT = mathType("Unit");
const MATH_SHAPES = new Set(["Nat", "bool", "Unit", "Vec", "Fin", "Option", "Result", "TextBuilder"]);
const INDEX_POSITION = new Map([["Vec", 1], ["Fin", 0], ["TextBuilder", 0]]);
const MATH_CASES = new Map([
  ["bool", ["true", "false"]], ["Nat", ["Zero", "Succ"]],
  ["Option", ["Some", "None"]], ["Result", ["Ok", "Err"]],
]);
export const INTEGER_FORMATS = new Set(["", "d", "x", "X", "x2", "X2", "x4", "X4", "x8", "X8", "b"]);

export function vectorLengthMember(name, element = null) {
  return name === "Count" || (name === "ByteLength" && (!element || element === "Nat"));
}

export function unaryOperator(expr) {
  const rule = scalarOperator(expr.op, 1);
  if (!rule) mathFailure(expr, `unary '${expr.op}' requires a signed integer type in the native compiler`);
  return rule;
}

function mathIndex(value) {
  return value == null ? null : { kind: "nat_index", value };
}

function mathFailure(node, message, kind = "type") {
  throw new HoldFastError(kind, node.site.line, node.site.column, message);
}

export function indexExpression(index) {
  if (index.kind === "expr_index") return index.expr;
  if (index.kind === "named_type" && !index.args.length && !["true", "false", "Nat", "bool"].includes(index.name)) {
    return { kind: "name", name: index.name, site: index.site };
  }
  mathFailure(index, "expected a Nat index");
}

export function checkGenericArity(expr, generics) {
  if (expr.typeArgs.length && expr.typeArgs.length !== generics.length) {
    mathFailure(expr, `expected ${generics.length} explicit generic arguments`);
  }
}

function bindMathType(env, node, type, writable = false) {
  const name = node.name ?? node.text;
  if (name === "_") return;
  if (env.has(name)) mathFailure(node, `duplicate or invalid local binding '${name}'`, "name");
  env.set(name, { type, writable });
}

// Keep parser type nodes. A null component is unknown, never an invented value.
// Proof search, type-level computation and full unification belong to the native checker.
export class MathChecker {
  constructor(declarations) {
    // A later declaration must never replace a builtin used by an earlier body.
    this.moduleNames = new Set();
    for (const decl of declarations) {
      if (decl.kind === "impl") continue;
      for (const item of [decl, ...(decl.cases ?? [])]) {
        if (this.moduleNames.has(item.name)) mathFailure(item, `duplicate declaration '${item.name}'`, "name");
        this.moduleNames.add(item.name);
      }
    }
    this.records = new Map();
    this.unions = new Map();
    this.unionConstructors = new Map();
    this.callables = new Map();
    this.constantTypes = new Map();
    this.constants = new Map();
    this.indices = new WeakMap();
    this.steps = 0;
    this.depth = 0;
    this.compared = new WeakMap();
  }

  step(node, depth = 0) {
    if (++this.steps > 20000) mathFailure(node, "mathematical checking exceeded step limit", "limit");
    if (depth >= MAX_EXPRESSION_DEPTH) mathFailure(node, "mathematical checking exceeded nesting limit", "limit");
  }

  shape(type) {
    // A computed index has no literal shape. Check its value on closed reduction.
    if (type?.kind === "expr_index") return null;
    if (type?.kind !== "named_type") return type?.kind;
    const name = type.name;
    return MATH_SHAPES.has(name) || this.records.has(name) || this.unions.has(name) ? name : null;
  }

  checkIndex(index, env) {
    if (!index || index.kind === "nat_index") return;
    const expr = indexExpression(index);
    this.value(expr, env, MATH_NAT);
    const value = expr.kind === "name" && !env.has(expr.name) ? this.constants.get(expr.name) : null;
    this.indices.set(index, mathIndex(typeof value === "bigint" ? value : null));
  }

  // Resolve names in the declaration's scope. Leave symbolic indices for closed evaluation.
  checkType(type, env, depth = 0) {
    if (!type) return;
    this.step(type, depth);
    if (type.kind === "fn_type") {
      const scope = new Map(env);
      for (const param of type.params) {
        this.checkType(param.type, scope, depth + 1);
        if (param.name) scope.set(param.name, { type: param.type });
      }
      this.checkType(type.result, scope, depth + 1);
    } else if (type.kind === "named_type") {
      const index = INDEX_POSITION.get(type.name);
      type.args.forEach((arg, i) => {
        if (i === index) this.checkIndex(arg, env);
        else this.checkType(arg, env, depth + 1);
      });
    } else if (type.kind === "tuple_type") {
      for (const item of type.items) this.checkType(item, env, depth + 1);
    } else if (type.kind === "mode_type") this.checkType(type.inner, env, depth + 1);
  }

  resolvedIndex(type) {
    return this.indices.has(type) ? this.indices.get(type) : type;
  }

  expect(expected, actual, node, reason, depth = 0) {
    while (expected?.kind === "mode_type") expected = expected.inner;
    while (actual?.kind === "mode_type") actual = actual.inner;
    expected = this.resolvedIndex(expected);
    actual = this.resolvedIndex(actual);
    if (!expected || !actual || expected === actual) return;
    this.step(node, depth);
    const left = this.shape(expected);
    const right = this.shape(actual);
    if (!left || !right) return;
    if (left !== right) mathFailure(node, reason ?? `expected ${left}, got ${right}`);
    if (left === "nat_index" && expected.value !== actual.value) {
      mathFailure(node, `index mismatch: expected ${expected.value}, got ${actual.value}`);
    }
    if (left === "tuple_type") {
      // Reusing one local in both slots builds a type DAG. Visit each tuple pair once.
      let seen = this.compared.get(expected);
      if (seen?.has(actual)) return;
      if (expected.items.length !== actual.items.length) mathFailure(node, "tuple arity mismatch");
      expected.items.forEach((item, i) => this.expect(item, actual.items[i], node, null, depth + 1));
      if (!seen) {
        seen = new WeakSet();
        this.compared.set(expected, seen);
      }
      seen.add(actual);
    } else if (left === "fn_type") {
      if (expected.params.length !== actual.params.length) mathFailure(node, "callable arity mismatch");
      expected.params.forEach((param, i) => this.expect(param.type, actual.params[i].type, node, null, depth + 1));
      this.expect(expected.result, actual.result, node, null, depth + 1);
    } else if (expected.args && actual.args) {
      expected.args.forEach((arg, i) => this.expect(arg, actual.args[i], node, null, depth + 1));
    }
  }

  bindParameters(params, env, context = null) {
    params.forEach((param, i) => {
      this.checkType(param.type, env);
      bindMathType(env, param, param.type ?? context?.params?.[i]?.type, writableLoan(param));
    });
  }

  declaration(decl) {
    this.step(decl);
    const env = new Map();
    for (const generic of decl.generics ?? []) {
      if (generic.valueType) {
        this.checkType(generic.valueType, env);
        bindMathType(env, generic, generic.valueType);
      }
    }
    if (decl.kind === "constant") {
      this.checkType(decl.valueType, env);
      this.value(decl.value, env, decl.valueType);
      this.constantTypes.set(decl.name, decl.valueType);
    } else if (decl.kind === "union") {
      this.unions.set(decl.name, decl);
      for (const variant of decl.cases) {
        this.bindParameters(variant.fields, new Map(env));
        this.unionConstructors.set(variant.name, { ...variant, generics: decl.generics, result: mathType(decl.name) });
      }
    } else if (decl.kind === "record") {
      this.records.set(decl.name, decl);
      env.set("this", { type: mathType(decl.name) });
      this.bindParameters(decl.fields, env);
      for (const clause of decl.invariants) this.condition(clause.expr, env, "invariant");
      for (const prop of decl.properties) {
        this.checkType(prop.type, env);
        this.value(prop.expr, env, prop.type);
      }
    } else if (decl.contracts) {
      this.bindParameters(decl.parameters, env);
      this.checkType(decl.returnType, env);
      if (decl.kind !== "lemma") this.callables.set(decl.name, decl);
      for (const clause of decl.contracts.requires) this.condition(clause.expr, env, clause.role);
      if (decl.contracts.decreases) this.expression(decl.contracts.decreases, env);
      if (decl.body && !this.block(decl.body, env, decl.returnType)) {
        this.expect(decl.returnType, MATH_UNIT, decl.body, "a value must be returned on every path");
      }
      if (decl.returnType) env.set("result", { type: decl.returnType });
      for (const clause of decl.contracts.ensures) this.condition(clause.expr, env, clause.role);
      for (const step of decl.proof?.steps ?? []) this.condition(step.prop, env, "assertion");
    }
  }

  condition(expr, env, role) {
    const yes = new Map(env);
    this.expect(MATH_BOOL, this.expression(expr, env, yes), expr, `${role} must be bool`);
    return yes;
  }

  value(expr, env, expected) {
    const actual = this.expression(expr, env, null, expected);
    this.expect(expected, actual, expr);
    return actual;
  }

  block(block, outer, result, depth = 0) {
    this.step(block);
    if (depth >= MAX_BLOCK_DEPTH) mathFailure(block, "mathematical block exceeds nesting limit", "limit");
    if (block.kind === "expr_body") {
      this.value(block.expr, outer, result);
      return true;
    }
    const env = new Map(outer);
    let returns = false;
    for (const stmt of block.statements) {
      this.step(stmt);
      if (stmt.kind === "return") {
        this.value(stmt.value, env, result);
        returns = true;
      } else if (stmt.kind === "local") {
        this.checkType(stmt.annotation, env);
        const actual = this.value(stmt.value, env, stmt.annotation);
        bindMathType(env, { name: stmt.name, site: stmt.nameSite }, stmt.annotation ?? actual, stmt.role === "var");
      } else if (stmt.kind === "let_pattern") {
        const type = this.expression(stmt.value, env);
        if (stmt.elseBlock && !this.block(stmt.elseBlock, env, result, depth + 1)) {
          mathFailure(stmt.elseBlock, "pattern binding else branch must return");
        }
        this.pattern(stmt.pattern, type, env, !stmt.elseBlock);
      } else if (stmt.kind === "if_stmt") {
        const yes = this.condition(stmt.condition, env, "if condition");
        const thenReturns = this.block(stmt.thenBranch, yes, result, depth + 1);
        const elseReturns = stmt.elseBranch && this.block(stmt.elseBranch, env, result, depth + 1);
        if (thenReturns && elseReturns) returns = true;
      } else if (stmt.kind === "match_stmt") {
        const arms = this.match(stmt, env, (arm, scope) => this.block(arm.body, scope, result, depth + 1));
        if (arms.every(Boolean)) returns = true;
      } else if (stmt.kind === "open_stmt") {
        if (this.block(stmt.body, env, result, depth + 1)) returns = true;
      } else if (stmt.kind === "foreach_stmt" || stmt.kind === "while_stmt") {
        const scope = new Map(env);
        if (stmt.kind === "foreach_stmt") {
          const range = this.expression(stmt.range, env);
          const numeric = stmt.range.kind === "range";
          if (!numeric) this.expect(mathType("Vec"), range, stmt.range);
          bindMathType(scope, stmt.binder, numeric ? MATH_NAT : range?.args?.[0]);
          if (stmt.index) bindMathType(scope, stmt.index, MATH_NAT);
        } else {
          this.condition(stmt.condition, env, "while condition");
          for (const measure of stmt.decreases) this.expression(measure, env);
        }
        for (const invariant of stmt.invariants) this.condition(invariant, scope, "invariant");
        this.block(stmt.body, scope, result, depth + 1);
      } else if (stmt.kind === "assign") {
        const type = this.writable(stmt.target, env);
        const actual = this.expression(stmt.value, env);
        if (stmt.op !== "=") {
          this.expect(MATH_NAT, type, stmt.target);
          this.expect(MATH_NAT, actual, stmt.value);
        }
        this.expect(type, actual, stmt.value);
      } else if (stmt.kind === "expr_stmt") {
        const value = this.expression(stmt.expr, env);
        const callee = stmt.expr.callee;
        if (value?.name === "TextBuilder" && callee?.member === "Write" && callee.object.kind === "name") {
          this.writable(callee.object, env);
        }
      } else {
        mathFailure(stmt, "statement requires the native compiler", "unsupported");
      }
    }
    return returns;
  }

  writable(target, env) {
    if (target.kind !== "name") mathFailure(target, "field and indexed assignments require the native compiler", "unsupported");
    const binding = env.get(target.name);
    if (!binding) mathFailure(target, `unknown variable '${target.name}'`, "name");
    if (!binding.writable) mathFailure(target, `cannot assign to immutable binding '${target.name}'; declare it with 'var' or 'ref'`);
    return binding.type;
  }

  constructorType(name, type) {
    if (this.records.has(name)) {
      const { fields, generics } = this.records.get(name);
      return { fields, generics, result: mathType(name) };
    }
    if (this.unionConstructors.has(name)) return this.unionConstructors.get(name);
    if (this.moduleNames.has(name)) return null;
    if (name === "Zero" || name === "Succ") {
      return { fields: name === "Zero" ? [] : [{ type: MATH_NAT }], result: MATH_NAT };
    }
    if (name === "None" || name === "Some" || name === "Ok" || name === "Err") {
      const result = name === "None" || name === "Some" ? mathType("Option") : mathType("Result");
      const payloadIndex = name === "Err" ? 1 : 0;
      const field = { name: name === "Err" ? "Error" : "Value", type: type?.args?.[payloadIndex] };
      return { fields: name === "None" ? [] : [field], result, payloadIndex };
    }
    return null;
  }

  pattern(pat, type, env, irrefutable = false, depth = 0) {
    this.step(pat, depth);
    if (pat.kind === "wildcard") return;
    if (pat.kind === "var_pat") return bindMathType(env, pat, type);
    if (pat.kind === "unit_pat") return this.expect(MATH_UNIT, type, pat);
    if (pat.kind === "tuple_pat") {
      this.expect({ kind: "tuple_type", items: Array(pat.items.length).fill(null) }, type, pat);
      pat.items.forEach((item, i) => this.pattern(item, type?.items?.[i], env, irrefutable, depth + 1));
      return;
    }
    if (irrefutable && !this.records.has(pat.name)) mathFailure(pat, "local pattern binding requires an irrefutable pattern");
    if (pat.kind === "nat_pat") return this.expect(MATH_NAT, type, pat);
    if (pat.kind === "bool_pat") return this.expect(MATH_BOOL, type, pat);
    const ctor = this.constructorType(pat.name, type);
    if (!ctor) mathFailure(pat, `unknown constructor '${pat.name}'`, "name");
    this.expect(ctor.result, type, pat);
    if (pat.args.length !== ctor.fields.length) mathFailure(pat, `pattern '${pat.name}' expects ${ctor.fields.length} field(s)`);
    pat.args.forEach((arg, i) => {
      const field = ctor.fields[i];
      if (arg.label !== null && arg.label !== field.name) mathFailure(pat, "field pattern labels must match declaration order");
      this.pattern(arg.pattern, field.type, env, irrefutable, depth + 1);
    });
  }

  match(expr, env, visit) {
    const type = this.expression(expr.scrutinee, env);
    const cases = this.unions.get(type?.name)?.cases.map(c => c.name) ?? MATH_CASES.get(type?.name);
    const missing = new Set(cases);
    const results = expr.arms.map(arm => {
      const scope = new Map(env);
      const pat = arm.pattern;
      this.pattern(pat, type, scope);
      if (pat.kind === "wildcard" || pat.kind === "var_pat") missing.clear();
      if (pat.kind === "ctor_pat") missing.delete(pat.name);
      if (pat.kind === "nat_pat" && pat.value === 0n) missing.delete("Zero");
      if (pat.kind === "bool_pat") missing.delete(String(pat.value));
      return visit(arm, scope);
    });
    if (!results.length || missing.size) mathFailure(expr, "non-exhaustive match");
    return results;
  }

  expression(expr, env, yes = null, context = null) {
    this.step(expr, this.depth);
    this.depth += 1;
    try {
      return this.infer(expr, env, yes, context);
    } finally {
      this.depth -= 1;
    }
  }

  infer(expr, env, yes, context) {
    switch (expr.kind) {
      case "nat": return MATH_NAT;
      case "bool": return MATH_BOOL;
      case "unit": return MATH_UNIT;
      case "bytes": return mathType("Vec", MATH_NAT, mathIndex(BigInt(expr.items.length)));
      case "name": {
        if (env.has(expr.name)) return env.get(expr.name).type;
        if (this.constantTypes.has(expr.name)) return this.constantTypes.get(expr.name);
        const decl = this.callables.get(expr.name);
        if (decl) return decl.isProperty ? decl.returnType
          : { kind: "fn_type", params: decl.parameters, result: decl.returnType, generics: decl.generics };
        const ctor = this.constructorType(expr.name);
        if (ctor?.fields.length === 0) return ctor.result;
        mathFailure(expr, `unknown identifier '${expr.name}'`, "name");
        break;
      }
      case "loan_arg": return this.expression(expr.operand, env);
      case "tuple": return { kind: "tuple_type", items: expr.items.map(it => this.expression(it, env)) };
      case "is_expr":
        this.pattern(expr.pattern, this.expression(expr.target, env), yes ?? new Map(env));
        return MATH_BOOL;
      case "if_expr": {
        const thenEnv = this.condition(expr.condition, env, "if condition");
        const left = this.expression(expr.thenExpr, thenEnv, null, context);
        const right = this.expression(expr.elseExpr, env, null, context);
        this.expect(left, right, expr.elseExpr);
        return this.shape(left) ? left : right;
      }
      case "match_expr": {
        const types = this.match(expr, env, (arm, scope) => this.expression(arm.expr, scope, null, context));
        const result = types.find(type => this.shape(type));
        types.forEach((type, i) => this.expect(result, type, expr.arms[i].expr));
        return result;
      }
      case "quantifier":
      case "lambda": {
        const scope = new Map(env);
        this.bindParameters(expr.params, scope, context);
        if (expr.kind === "lambda") {
          return { kind: "fn_type", params: expr.params, result: this.value(expr.body, scope, context?.result) };
        }
        const bodyEnv = expr.guard ? this.condition(expr.guard, scope, "guard") : scope;
        this.condition(expr.body, bodyEnv, "quantified proposition");
        return MATH_BOOL;
      }
      case "unary": {
        const rule = unaryOperator(expr);
        this.expect(mathType(rule.operand), this.expression(expr.operand, env), expr,
                    `operator '${expr.op}' requires ${rule.operand}`);
        return mathType(rule.result);
      }
      case "binary": {
        const op = expr.op;
        const rule = op === "==>" || op === "<==>" ? { operand: "bool", result: "bool" } : scalarOperator(op, 2);
        if (!rule) mathFailure(expr, `operator '${op}' requires the native compiler`, "unsupported");
        const expected = mathType(rule.operand);
        const message = `operator '${op}' requires ${rule.operand}`;
        // Only conjunction exports its true-path names. Implication keeps them local.
        const scope = op === "&&" ? yes ?? new Map(env) : op === "==>" ? new Map(env) : null;
        const left = this.expression(expr.left, env, scope);
        const right = this.expression(expr.right, scope ?? env, op === "&&" ? scope : null);
        if (rule.operand === "same") {
          this.expect(left, right, expr, `operator '${op}' requires operands of matching types`);
        } else {
          this.expect(expected, left, expr, message);
          this.expect(expected, right, expr, message);
        }
        return mathType(rule.result);
      }
      case "range":
        this.expect(MATH_NAT, this.expression(expr.low, env), expr.low);
        this.expect(MATH_NAT, this.expression(expr.high, env), expr.high);
        return null;
      case "index": {
        const receiver = this.expression(expr.target, env);
        this.expression(expr.index, env);
        return receiver?.name === "Vec" ? receiver.args[0] : null;
      }
      case "try_expr": return this.expression(expr.operand, env)?.args?.[0];
      case "member": {
        const receiver = this.expression(expr.object, env);
        if (!this.shape(receiver)) return null;
        const record = this.records.get(receiver.name);
        if (record) {
          const field = record.fields.find(f => f.name === expr.member) ?? record.properties.find(p => p.name === expr.member);
          if (field) return field.type;
        }
        if (receiver.kind === "tuple_type") {
          const index = /^Item([1-9][0-9]*)$/.exec(expr.member);
          if (index && Number(index[1]) <= receiver.items.length) return receiver.items[Number(index[1]) - 1];
        }
        if (receiver.name === "TextBuilder" && expr.member === "Fits") return MATH_BOOL;
        if (receiver.name === "TextBuilder" && expr.member === "Written") return MATH_NAT;
        if (receiver.name === "Vec" && vectorLengthMember(expr.member, this.shape(receiver.args[0]))) return MATH_NAT;
        mathFailure(expr, `unknown member '${expr.member}'`, "name");
        break;
      }
      case "with_update": {
        const base = this.expression(expr.base, env);
        const record = this.records.get(base?.name);
        if (this.shape(base) && !record) mathFailure(expr, "'with' update requires a record value");
        let previous = -1;
        for (const update of expr.updates) {
          const index = record?.fields.findIndex(field => field.name === update.field);
          if (index === -1) mathFailure(update, `unknown field '${update.field}' on record '${base.name}'`);
          if (index <= previous) mathFailure(update, "record update fields must appear in declaration order");
          previous = index;
          this.expect(record?.fields[index].type, this.expression(update.value, env), update);
        }
        return base;
      }
      case "call": return this.call(expr, env);
      case "format_string":
        mathFailure(expr, "format template literals may only appear as the argument to TextBuilder.Write");
        break;
      case "generic_application":
        mathFailure(expr, "generic values and generic member receivers require the native compiler", "unsupported");
        break;
      default: mathFailure(expr, `unsupported expression kind '${expr.kind}'`, "unsupported");
    }
  }

  call(expr, env) {
    const { callee, args, typeArgs } = expr;
    const loan = args.find(writableLoan);
    if (loan) mathFailure(loan, "calls with ref or out arguments require the native compiler", "unsupported");
    const name = callee.kind === "name" ? callee.name : callee.member;
    const arity = count => {
      if (args.length !== count) mathFailure(expr, `'${name ?? "function"}' expects ${count} argument(s), got ${args.length}`);
    };
    const argument = (i, expected) => this.value(args[i].value, env, expected);
    if (callee.kind === "member") {
      const receiver = callee.object;
      if (receiver.name === "Nat" && name === "SaturatingSub") {
        if (typeArgs.length || args.some(arg => arg.label !== null || arg.mode !== null)) {
          mathFailure(expr, "Nat.SaturatingSub expects two positional Nat arguments");
        }
        arity(2);
        argument(0, MATH_NAT);
        argument(1, MATH_NAT);
        return MATH_NAT;
      }
      if (name === "Empty" && (receiver.name === "TextBuilder" || receiver.target?.name === "TextBuilder")) {
        arity(0);
        const capacities = receiver.typeArgs ?? typeArgs;
        if (capacities.length > 1) mathFailure(expr, "TextBuilder.Empty expects 1 capacity argument");
        this.checkIndex(capacities[0], env);
        return mathType("TextBuilder", capacities[0]);
      }
      if (name === "Write") {
        arity(1);
        const builder = this.expression(receiver, env);
        this.expect(mathType("TextBuilder"), builder, receiver);
        const template = args[0].value;
        if (template.kind !== "format_string") mathFailure(template, "TextBuilder.Write argument must be a format template literal");
        for (const hole of template.segments) {
          if (hole.kind === "text") continue;
          const type = this.expression(hole.expr, env);
          if (!INTEGER_FORMATS.has(hole.spec)) mathFailure(hole.expr, `unsupported format specifier '${hole.spec}'`);
          if (hole.spec) this.expect(MATH_NAT, type, hole.expr);
        }
        return builder;
      }
    }
    let params, result, payloadIndex, generics;
    if (callee.kind === "name" && !env.has(name)) {
      const ctor = this.constructorType(name, { args: typeArgs });
      const decl = this.callables.get(name);
      if (decl) {
        params = decl.parameters;
        result = decl.returnType;
        generics = decl.generics;
      } else if (ctor) {
        params = ctor.fields;
        result = ctor.result;
        generics = ctor.generics;
        payloadIndex = ctor.payloadIndex;
        if (payloadIndex !== undefined) result.args = [...typeArgs];
      } else if (this.moduleNames.has(name)) {
        mathFailure(callee, `unknown or forward function '${name}'`, "name");
      } else if (name === "VNil") {
        arity(0);
        return mathType("Vec", typeArgs[0], mathIndex(0n));
      } else if (name === "VCons" || name === "Prepend") {
        arity(2);
        const head = argument(0);
        const tail = argument(1, mathType("Vec", head));
        const length = this.resolvedIndex(tail?.args?.[1])?.value;
        return mathType("Vec", head, mathIndex(length == null ? null : length + 1n));
      } else if (name === "FZero" || name === "FSucc") {
        arity(name === "FZero" ? 0 : 1);
        if (name === "FZero" && typeArgs.length !== 1) mathFailure(expr, "FZero<n>() expects 1 index argument");
        if (name === "FZero") this.checkIndex(typeArgs[0], env);
        const index = name === "FZero" ? typeArgs[0] : argument(0, mathType("Fin"))?.args?.[0];
        const bound = this.resolvedIndex(index)?.value;
        return mathType("Fin", mathIndex(bound == null ? null : bound + 1n));
      } else if (name === "At") {
        arity(2);
        const vector = argument(0, mathType("Vec"));
        argument(1, mathType("Fin", vector?.args?.[1]));
        return vector?.args?.[0];
      } else if (name === "old" || name === "final") {
        arity(1);
        return argument(0);
      } else if (name === "unchanged") {
        args.forEach((_, i) => argument(i));
        return MATH_BOOL;
      } else {
        mathFailure(callee, `unknown function '${name}'`, "name");
      }
    } else {
      const fn = this.expression(callee, env);
      if (this.shape(fn) && fn.kind !== "fn_type") mathFailure(callee, "expected a callable value");
      params = fn?.params;
      result = fn?.result;
      generics = fn?.generics;
    }
    if (params) arity(params.length);
    const typeParams = new Map();
    const indices = new Map();
    if (generics) {
      checkGenericArity(expr, generics);
      generics.forEach((generic, i) => {
        const arg = typeArgs[i];
        if (generic.mode === "type") {
          this.checkType(arg, env);
          typeParams.set(generic.name, arg ?? null);
        } else if (arg && generic.valueType?.name === "Nat") {
          this.checkIndex(arg, env);
          indices.set(generic.name, arg);
        }
      });
    }
    // Substitute direct parameters only. Computed indices still need closed evaluation.
    const instantiate = type => {
      const pos = INDEX_POSITION.get(type?.name);
      const index = indices.get(type?.args?.[pos]?.name);
      if (!index) return typeParams.get(type?.name) ?? type;
      const components = [...type.args];
      components[pos] = index;
      return mathType(type.name, ...components);
    };
    let named = false;
    args.forEach((arg, i) => {
      const param = params?.[i];
      if (arg.label !== null && param && !param.name) {
        mathFailure(arg, "an unnamed parameter cannot accept an argument label");
      }
      const labelError = label_error(named, arg.label, param?.name ?? arg.label, i + 1, name ?? "function");
      if (labelError) mathFailure(arg, labelError);
      named ||= arg.label !== null;
      if (param && writableLoan(param)) {
        mathFailure(arg, "calls with ref or out arguments require the native compiler", "unsupported");
      }
      const type = param?.type;
      const actual = argument(i, instantiate(type));
      if (typeParams.has(type?.name) && !typeParams.get(type.name)) typeParams.set(type.name, actual);
      if (payloadIndex !== undefined) result.args[payloadIndex] ??= actual;
    });
    return instantiate(result);
  }

  consoleExpression(expr) {
    this.steps = 0;
    this.compared = new WeakMap();
    if (expr.kind === "quantifier") mathFailure(expr, "quantified propositions require proof checking", "unsupported");
    this.expression(expr, new Map());
  }
}
