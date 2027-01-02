// SPDX-License-Identifier: Apache-2.0
import * as scalar from "./scalar.mjs";
import { HoldFastError, MAX_NAT_VALUE, natArithmeticError, boundedNatural, isPascalCase, utf8Bytes } from "./source.mjs";
import { INTEGER_FORMATS, MathChecker, vectorLengthMember, writableLoan } from "./math-check.mjs";
import { PURE_COMPARISON_OPERATORS } from "./pure-parser.mjs";
import { tokenizeMathSource, MathParser, parseMathSyntax } from "./math-parser.mjs";

function valuesEqual(a, b, step) {
  step();
  if (a === b) return true;
  if (typeof a !== typeof b || a === null || b === null) return false;
  if (typeof a === "object") {
    if (a.__kind !== b.__kind) return false;
    if (a.__kind === "unit") return true;
    if (a.__kind === "tuple" || a.__kind === "vec") {
      if (a.__kind === "vec" && a.length !== b.length) return false;
      return a.items.length === b.items.length && a.items.every((item, idx) => valuesEqual(item, b.items[idx], step));
    }
    if (a.__kind === "fin") {
      return a.index === b.index && a.bound === b.bound;
    }
    if (a.__kind === "record") {
      if (a.typeName !== b.typeName) return false;
      const keysA = Object.keys(a.fields);
      const keysB = Object.keys(b.fields);
      if (keysA.length !== keysB.length) return false;
      return keysA.every((k) => valuesEqual(a.fields[k], b.fields[k], step));
    }
    if (a.__kind === "ctor") {
      if (a.name !== b.name || a.args.length !== b.args.length) return false;
      return a.args.every((arg, idx) => valuesEqual(arg, b.args[idx], step));
    }
  }
  return false;
}

function checkScalarValue(type, value, site, binding) {
  if (type?.kind !== "named_type") return;
  if ((type.name === "Nat" && (typeof value !== "bigint" || value < 0n)) ||
      (type.name === "bool" && typeof value !== "boolean")) {
    throw new HoldFastError("type", site.line, site.column, `expected ${type.name} for ${binding}`);
  }
}

function readLocal(env, name) {
  const local = env.get(name);
  return local?.__kind === "binding" ? local.value : local;
}

function writableLocal(env, { name, site }) {
  if (!env.has(name)) throw new HoldFastError("name", site.line, site.column, `unknown variable '${name}'`);
  const binding = env.get(name);
  if (binding?.__kind !== "binding") {
    throw new HoldFastError("type", site.line, site.column, `cannot assign to immutable binding '${name}'; declare it with 'var' or 'ref'`);
  }
  return binding;
}

class MathElaborator {
  constructor(parsedModule) {
    this.module = parsedModule;
    this.checker = new MathChecker();
    this.records = this.checker.records;
    this.unionConstructors = this.checker.unionConstructors;
    this.callables = this.checker.callables;
    this.constants = new Map();
    this.steps = 0;
  }

  step(site) {
    this.steps += 1;
    if (this.steps > 20000) {
      throw new HoldFastError(
        "limit",
        site ? site.line : 1,
        site ? site.column : 1,
        "mathematical reduction exceeded step limit"
      );
    }
  }

  evalTypeIndex(argNode, env) {
    if (!argNode) return null;
    if (argNode.kind === "nat_index") return argNode.value;
    if (argNode.kind === "named_type") {
      if (env.has(argNode.name)) {
        const indexValue = readLocal(env, argNode.name);
        if (typeof indexValue === "bigint") return indexValue;
      }
      if (this.constants.has(argNode.name)) {
        const indexValue = this.constants.get(argNode.name);
        if (typeof indexValue === "bigint") return indexValue;
      }
    }
    if (argNode.kind === "expr_index") {
      const indexValue = this.evalExpr(argNode.expr, env);
      if (typeof indexValue === "bigint") return indexValue;
    }
    return null;
  }

  matchPattern(pattern, value) {
    if (pattern.kind === "unit_pat") {
      return { matched: value?.__kind === "unit", bindings: new Map() };
    }
    if (pattern.kind === "tuple_pat") {
      if (value?.__kind !== "tuple" || value.items.length !== pattern.items.length) {
        return { matched: false, bindings: new Map() };
      }
      const bindings = new Map();
      for (const [i, item] of pattern.items.entries()) {
        const nestedMatch = this.matchPattern(item, value.items[i]);
        if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
        for (const [name, binding] of nestedMatch.bindings) {
          if (bindings.has(name)) {
            throw new HoldFastError("name", item.site.line, item.site.column, `duplicate pattern binding '${name}'`);
          }
          bindings.set(name, binding);
        }
      }
      return { matched: true, bindings };
    }
    if (pattern.kind === "wildcard") {
      return { matched: true, bindings: new Map() };
    }
    if (pattern.kind === "var_pat") {
      return { matched: true, bindings: new Map([[pattern.name, value]]) };
    }
    if (pattern.kind === "nat_pat") {
      return { matched: value === pattern.value, bindings: new Map() };
    }
    if (pattern.kind === "bool_pat") {
      return { matched: value === pattern.value, bindings: new Map() };
    }
    if (pattern.kind === "ctor_pat") {
      if (pattern.name === "Zero") {
        if (typeof value === "bigint") {
          return { matched: value === 0n, bindings: new Map() };
        }
      }
      if (pattern.name === "Succ") {
        if (typeof value === "bigint") {
          if (value <= 0n || pattern.args.length !== 1) {
            return { matched: false, bindings: new Map() };
          }
          return this.matchPattern(pattern.args[0].pattern, value - 1n);
        }
      }
      if (value && typeof value === "object" && value.__kind === "record") {
        if (value.typeName !== pattern.name) {
          return { matched: false, bindings: new Map() };
        }
        const recordType = this.records.get(pattern.name);
        if (!recordType || pattern.args.length !== recordType.fields.length) {
          throw new HoldFastError(
            "type",
            pattern.site.line,
            pattern.site.column,
            `pattern '${pattern.name}' expects ${recordType ? recordType.fields.length : 0} field(s)`
          );
        }
        const bindings = new Map();
        for (let i = 0; i < pattern.args.length; i += 1) {
          const arg = pattern.args[i];
          const expectedField = recordType.fields[i].name;
          if (arg.label !== null && arg.label !== expectedField) {
            throw new HoldFastError(
              "type",
              pattern.site.line,
              pattern.site.column,
              `field pattern label '${arg.label}' must match '${expectedField}' in declaration order`
            );
          }
          const nestedMatch = this.matchPattern(arg.pattern, value.fields[expectedField]);
          if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
          for (const [bindingName, bindingValue] of nestedMatch.bindings.entries()) bindings.set(bindingName, bindingValue);
        }
        return { matched: true, bindings };
      }
      if (value && typeof value === "object" && value.__kind === "ctor") {
        if (value.name !== pattern.name || value.args.length !== pattern.args.length) {
          return { matched: false, bindings: new Map() };
        }
        const bindings = new Map();
        for (let i = 0; i < pattern.args.length; i += 1) {
          const nestedMatch = this.matchPattern(pattern.args[i].pattern, value.args[i]);
          if (!nestedMatch.matched) return { matched: false, bindings: new Map() };
          for (const [bindingName, bindingValue] of nestedMatch.bindings.entries()) bindings.set(bindingName, bindingValue);
        }
        return { matched: true, bindings };
      }
      return { matched: false, bindings: new Map() };
    }
    return { matched: false, bindings: new Map() };
  }

  evalCondition(expr, env, typeError = "if condition must be bool") {
    if (expr.kind === "binary" && expr.op === "&&") {
      this.step(expr.site);
      if (!this.evalCondition(expr.left, env, "operator '&&' requires bool")) {
        return false;
      }
      return this.evalCondition(expr.right, env, "operator '&&' requires bool");
    }
    if (expr.kind === "is_expr") {
      this.step(expr.site);
      const result = this.matchPattern(expr.pattern, this.evalExpr(expr.target, env));
      if (result.matched) {
        for (const [name, value] of result.bindings) {
          if (env.has(name)) {
            throw new HoldFastError("name", expr.site.line, expr.site.column, `duplicate or invalid local binding '${name}'`);
          }
          env.set(name, value);
        }
      }
      return result.matched;
    }
    const value = this.evalExpr(expr, env);
    if (typeof value !== "boolean") {
      throw new HoldFastError("type", expr.site.line, expr.site.column, typeError);
    }
    return value;
  }

  evalBlock(block, env) {
    if (block.kind === "expr_body") {
      return { returned: true, value: this.evalExpr(block.expr, env) };
    }
    const localEnv = new Map(env);
    for (const stmt of block.statements) {
      if (stmt.kind === "return") {
        return { returned: true, value: this.evalExpr(stmt.value, localEnv) };
      }
      if (stmt.kind === "local") {
        const bindingValue = this.evalExpr(stmt.value, localEnv);
        checkScalarValue(stmt.annotation, bindingValue, stmt.site, stmt.name);
        if (
          bindingValue &&
          bindingValue.__kind === "builder" &&
          bindingValue.capacity === null &&
          stmt.annotation &&
          stmt.annotation.kind === "named_type" &&
          stmt.annotation.name === "TextBuilder" &&
          stmt.annotation.args.length === 1
        ) {
          const capacity = this.evalTypeIndex(stmt.annotation.args[0], localEnv);
          if (capacity !== null) {
            bindingValue.capacity = capacity;
          }
        }
        if (stmt.name !== "_") {
          // A nested block copies the scope but shares the storage of an outer var.
          localEnv.set(stmt.name, stmt.role === "var" ? { __kind: "binding", value: bindingValue } : bindingValue);
        }
        continue;
      }
      if (stmt.kind === "let_pattern") {
        const targetValue = this.evalExpr(stmt.value, localEnv);
        const patternMatch = this.matchPattern(stmt.pattern, targetValue);
        if (!patternMatch.matched) {
          if (stmt.elseBlock) {
            const blockResult = this.evalBlock(stmt.elseBlock, localEnv);
            if (blockResult.returned) return blockResult;
          }
          throw new HoldFastError(
            "type",
            stmt.site.line,
            stmt.site.column,
            "pattern binding did not match and else branch did not return"
          );
        }
        for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) {
          localEnv.set(bindingName, bindingValue);
        }
        continue;
      }
      if (stmt.kind === "if_stmt") {
        const thenEnv = new Map(localEnv);
        if (this.evalCondition(stmt.condition, thenEnv)) {
          const blockResult = this.evalBlock(stmt.thenBranch, thenEnv);
          if (blockResult.returned) return blockResult;
        } else if (stmt.elseBranch) {
          const blockResult = this.evalBlock(stmt.elseBranch, localEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "match_stmt") {
        const scrutinee = this.evalExpr(stmt.scrutinee, localEnv);
        let matchedArm = false;
        for (const arm of stmt.arms) {
          const patternMatch = this.matchPattern(arm.pattern, scrutinee);
          if (patternMatch.matched) {
            matchedArm = true;
            const armEnv = new Map(localEnv);
            for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) armEnv.set(bindingName, bindingValue);
            const blockResult = this.evalBlock(arm.body, armEnv);
            if (blockResult.returned) return blockResult;
            break;
          }
        }
        if (!matchedArm) {
          throw new HoldFastError("type", stmt.site.line, stmt.site.column, "non-exhaustive match");
        }
        continue;
      }
      if (stmt.kind === "foreach_stmt") {
        const loopEnv = new Map(localEnv);
        for (const binding of [stmt.binder, stmt.index]) {
          if (binding && loopEnv.has(binding.text)) {
            throw new HoldFastError("name", binding.site.line, binding.site.column, `duplicate loop binding '${binding.text}'`);
          }
        }
        let vector = null;
        let low = 0n;
        let high;
        if (stmt.range.kind === "range") {
          low = this.evalExpr(stmt.range.low, localEnv);
          high = this.evalExpr(stmt.range.high, localEnv);
          if (typeof low !== "bigint" || typeof high !== "bigint") {
            throw new HoldFastError("type", stmt.site.line, stmt.site.column, "range bounds must be integers");
          }
        } else {
          vector = this.evalExpr(stmt.range, localEnv);
          if (vector?.__kind !== "vec") {
            throw new HoldFastError("unsupported", stmt.site.line, stmt.site.column,
              "the browser previews iteration over ranges and Vec values only");
          }
          high = vector.length;
        }
        for (let cur = low; cur < high; cur += 1n) {
          this.step(stmt.site);
          const value = vector ? vector.items[Number(cur)] : cur;
          loopEnv.set(stmt.binder.text, value);
          if (stmt.index) loopEnv.set(stmt.index.text, cur);
          const blockResult = this.evalBlock(stmt.body, loopEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "while_stmt") {
        while (true) {
          this.step(stmt.site);
          if (!this.evalCondition(stmt.condition, new Map(localEnv), "while condition must be bool")) break;
          const blockResult = this.evalBlock(stmt.body, localEnv);
          if (blockResult.returned) return blockResult;
        }
        continue;
      }
      if (stmt.kind === "open_stmt") {
        const blockResult = this.evalBlock(stmt.body, localEnv);
        if (blockResult.returned) return blockResult;
        continue;
      }
      if (stmt.kind === "assign") {
        if (stmt.target.kind !== "name") {
          throw new HoldFastError("unsupported", stmt.site.line, stmt.site.column,
            "field and indexed assignments require the native compiler");
        }
        const binding = writableLocal(localEnv, stmt.target);
        binding.value = this.evalExpr(stmt.op === "=" ? stmt.value : {
          kind: "binary", op: stmt.op[0], left: stmt.target, right: stmt.value, site: stmt.site,
        }, localEnv);
        continue;
      }
      if (stmt.kind === "expr_stmt") {
        const value = this.evalExpr(stmt.expr, localEnv);
        const callee = stmt.expr.callee;
        if (value?.__kind === "builder" && callee?.member === "Write" && callee.object.kind === "name") {
          writableLocal(localEnv, callee.object).value = value;
        }
      }
    }
    return { returned: false, value: { __kind: "unit" } };
  }

  checkContract(clause, env, message, call = null) {
    const observed = {};
    if (this.evalExpr(clause.expr, env, observed) === true) return;
    const { line, column } = clause.site;
    const detail = observed.op ? ` (${observed.left} ${observed.op} ${observed.right} is false)` : "";
    const error = new HoldFastError("type", line, column, `${message}.\n${clause.text}${detail}`);
    error.clause = clause.role;
    if (call && clause.expr.left?.kind === "name" && typeof observed.right === "bigint") {
      error.failedCall = call;
      error.comparison = { parameter: clause.expr.left.name, op: observed.op, bound: observed.right };
    }
    throw error;
  }

  evalExpr(expr, env, observed = null) {
    if (expr.kind === "binary" && expr.op === "&&") {
      return this.evalCondition(expr, new Map(env));
    }
    this.step(expr.site);
    if (expr.kind === "generic_application") {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "generic values and generic member receivers require the native compiler");
    }
    if (expr.kind === "nat") return boundedNatural(expr.value, expr.site);
    if (expr.kind === "bool") return expr.value;
    if (expr.kind === "string") return expr.value;
    if (expr.kind === "unit") return { __kind: "unit" };
    if (expr.kind === "format_string") {
      throw new HoldFastError(
        "type",
        expr.site.line,
        expr.site.column,
        "format template literals may only appear as the argument to TextBuilder.Write"
      );
    }
    if (expr.kind === "tuple") {
      return { __kind: "tuple", items: expr.items.map((it) => this.evalExpr(it, env)) };
    }
    if (expr.kind === "name") {
      if (env.has(expr.name)) return readLocal(env, expr.name);
      if (this.constants.has(expr.name)) return this.constants.get(expr.name);
      if (this.callables.has(expr.name)) {
        const decl = this.callables.get(expr.name);
        if (decl.isProperty && decl.body) {
          return this.evalBlock(decl.body, new Map(env)).value;
        }
        return { __kind: "callable_ref", decl };
      }
      if (expr.name === "Zero") return 0n;
      if (expr.name === "None") return { __kind: "ctor", name: "None", args: [] };
      if (this.unionConstructors.has(expr.name)) {
        const constructorInfo = this.unionConstructors.get(expr.name);
        if (constructorInfo.fields.length === 0) {
          return { __kind: "ctor", name: expr.name, args: [] };
        }
      }
      throw new HoldFastError(
        "name",
        expr.site.line,
        expr.site.column,
        `unknown identifier '${expr.name}'`
      );
    }
    if (expr.kind === "lambda") {
      const captured = new Map(env);
      return {
        __kind: "closure",
        params: expr.params,
        body: expr.body,
        env: captured,
      };
    }
    if (expr.kind === "quantifier") {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "quantified propositions require proof checking");
    }
    if (expr.kind === "if_expr") {
      const thenEnv = new Map(env);
      return this.evalCondition(expr.condition, thenEnv)
        ? this.evalExpr(expr.thenExpr, thenEnv)
        : this.evalExpr(expr.elseExpr, env);
    }
    if (expr.kind === "is_expr") {
      const targetValue = this.evalExpr(expr.target, env);
      return this.matchPattern(expr.pattern, targetValue).matched;
    }
    if (expr.kind === "match_expr") {
      const scrutinee = this.evalExpr(expr.scrutinee, env);
      for (const arm of expr.arms) {
        const patternMatch = this.matchPattern(arm.pattern, scrutinee);
        if (patternMatch.matched) {
          const armEnv = new Map(env);
          for (const [bindingName, bindingValue] of patternMatch.bindings.entries()) armEnv.set(bindingName, bindingValue);
          return this.evalExpr(arm.expr, armEnv);
        }
      }
      throw new HoldFastError("type", expr.site.line, expr.site.column, "non-exhaustive match");
    }
    if (expr.kind === "with_update") {
      const baseRecord = this.evalExpr(expr.base, env);
      if (!baseRecord || baseRecord.__kind !== "record") {
        throw new HoldFastError(
          "type",
          expr.site.line,
          expr.site.column,
          "'with' update requires a record value"
        );
      }
      const recordType = this.records.get(baseRecord.typeName);
      const newFields = { ...baseRecord.fields };
      let lastFieldIndex = -1;
      for (const update of expr.updates) {
        const fieldIndex = recordType.fields.findIndex((field) => field.name === update.field);
        if (fieldIndex < 0) {
          throw new HoldFastError(
            "type",
            update.site.line,
            update.site.column,
            `unknown field '${update.field}' on record '${baseRecord.typeName}'`
          );
        }
        if (fieldIndex <= lastFieldIndex) {
          throw new HoldFastError(
            "type",
            update.site.line,
            update.site.column,
            `record update fields must appear in declaration order`
          );
        }
        lastFieldIndex = fieldIndex;
        newFields[update.field] = this.evalExpr(update.value, env);
      }
      return { __kind: "record", typeName: baseRecord.typeName, fields: newFields };
    }
    if (expr.kind === "member") {
      const receiver = this.evalExpr(expr.object, env);
      if (vectorLengthMember(expr.member) && (typeof receiver === "string" || receiver?.__kind === "vec")) {
        return typeof receiver === "string" ? BigInt(utf8Bytes(receiver).length) : receiver.length;
      }
      if (receiver && receiver.__kind === "builder") {
        if (expr.member === "Written") return receiver.written;
        if (expr.member === "Fits") return Boolean(receiver.ok && receiver.written <= receiver.capacity);
        throw new HoldFastError(
          "name",
          expr.site.line,
          expr.site.column,
          `unknown member '${expr.member}'`
        );
      }
      if (receiver && receiver.__kind === "tuple") {
        const itemMatch = /^Item([1-9][0-9]*)$/.exec(expr.member);
        if (itemMatch) {
          const itemIndex = Number(itemMatch[1]) - 1;
          if (itemIndex < receiver.items.length) {
            return receiver.items[itemIndex];
          }
        }
        throw new HoldFastError(
          "name",
          expr.site.line,
          expr.site.column,
          `tuple has no property '${expr.member}'`
        );
      }
      if (receiver && receiver.__kind === "record") {
        if (Object.prototype.hasOwnProperty.call(receiver.fields, expr.member)) {
          return receiver.fields[expr.member];
        }
        const recordType = this.records.get(receiver.typeName);
        if (recordType) {
          const property = recordType.properties.find((candidate) => candidate.name === expr.member);
          if (property) {
            const propertyEnv = new Map(env);
            propertyEnv.set("this", receiver);
            for (const [fieldName, fieldValue] of Object.entries(receiver.fields)) {
              propertyEnv.set(fieldName, fieldValue);
            }
            return this.evalExpr(property.expr, propertyEnv);
          }
        }
      }
      throw new HoldFastError(
        "name",
        expr.site.line,
        expr.site.column,
        `unknown member '${expr.member}'`
      );
    }
    if (expr.kind === "loan_arg") {
      return this.evalExpr(expr.operand, env);
    }
    if (expr.kind === "unary") {
      const operand = this.evalExpr(expr.operand, env);
      if (expr.op === "!") {
        if (typeof operand !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '!' requires bool");
        }
        return !operand;
      }
      if (expr.op === "-") {
        if (typeof operand !== "bigint") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '-' requires integer");
        }
        return -operand;
      }
    }
    if (expr.kind === "binary") {
      const op = expr.op;
      if (op === "==>") {
        const consequent = new Map(env);
        const typeError = "operator '==>' requires bool";
        if (!this.evalCondition(expr.left, consequent, typeError)) {
          return true;
        }
        return this.evalCondition(expr.right, consequent, typeError);
      }
      if (op === "||") {
        const left = this.evalExpr(expr.left, env);
        if (typeof left !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires bool`);
        }
        if (left) {
          return true;
        }
        const right = this.evalExpr(expr.right, env);
        if (typeof right !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires bool`);
        }
        return right;
      }
      const left = this.evalExpr(expr.left, env);
      const right = this.evalExpr(expr.right, env);
      if (observed && PURE_COMPARISON_OPERATORS.has(op) && ["boolean", "bigint"].includes(typeof left)) {
        Object.assign(observed, { left, op, right });
      }
      if (op === "<==>") {
        if (typeof left !== "boolean" || typeof right !== "boolean") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "operator '<==>' requires bool");
        }
        return left === right;
      }
      if (op === "==" || op === "!=") {
        if (typeof left !== typeof right) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `operator '${op}' requires operands of matching types`
          );
        }
        const eq = valuesEqual(left, right, () => this.step(expr.site));
        return op === "==" ? eq : !eq;
      }
      if (typeof left !== "bigint" || typeof right !== "bigint") {
        throw new HoldFastError("type", expr.site.line, expr.site.column, `operator '${op}' requires Nat`);
      }
      const rule = scalar.scalarOperator(op);
      if (rule?.result === "bool") return scalar.comparison(op, left, right);
      if (rule?.result === "Nat") {
        const result = scalar.arithmetic(op, left, right);
        if (result === null) throw natArithmeticError(op, expr.site);
        return boundedNatural(result, expr.site);
      }
    }
    if (expr.kind === "call") {
      return this.evalCall(expr, env);
    }
    throw new HoldFastError("unsupported", expr.site.line, expr.site.column, `unsupported expression kind '${expr.kind}'`);
  }

  evalCall(expr, env) {
    if (
      expr.callee.kind === "member" &&
      expr.callee.object.kind === "name" &&
      expr.callee.object.name === "Nat" &&
      expr.callee.member === "SaturatingSub"
    ) {
      if (expr.typeArgs.length || expr.args.length !== 2 || expr.args.some(arg => arg.label !== null || arg.mode !== null)) {
        throw new HoldFastError("type", expr.site.line, expr.site.column,
          "Nat.SaturatingSub expects two positional Nat arguments");
      }
      const left = this.evalExpr(expr.args[0].value, env);
      const right = this.evalExpr(expr.args[1].value, env);
      if (typeof left !== "bigint" || typeof right !== "bigint" || left < 0n || right < 0n) {
        throw new HoldFastError("type", expr.site.line, expr.site.column,
          "Nat.SaturatingSub expects two positional Nat arguments");
      }
      return scalar.arithmetic(scalar.SATURATING_SUB, left, right);
    }
    if (
      expr.callee.kind === "member" &&
      expr.callee.member === "Empty" &&
      (
        (expr.callee.object.kind === "name" && expr.callee.object.name === "TextBuilder") ||
        (expr.callee.object.kind === "generic_application" &&
          expr.callee.object.target.kind === "name" &&
          expr.callee.object.target.name === "TextBuilder")
      )
    ) {
      if (expr.args.length !== 0) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Empty expects 0 arguments");
      }
      const capacityArguments = expr.callee.object.kind === "generic_application"
        ? expr.callee.object.typeArgs
        : expr.typeArgs;
      if (capacityArguments.length === 0) {
        return { __kind: "builder", capacity: null, written: 0n, ok: true };
      }
      if (capacityArguments.length !== 1) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Empty expects 1 capacity argument");
      }
      const capacity = this.evalTypeIndex(capacityArguments[0], env);
      if (capacity === null) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder capacity must be a Nat");
      }
      return { __kind: "builder", capacity, written: 0n, ok: true };
    }
    if (expr.callee.kind === "member" && expr.callee.member === "Write") {
      const builder = this.evalExpr(expr.callee.object, env);
      if (builder && builder.__kind === "builder") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "TextBuilder.Write expects 1 argument");
        }
        const fmtArg = expr.args[0];
        if (fmtArg.value.kind !== "format_string") {
          throw new HoldFastError(
            "type",
            fmtArg.site.line,
            fmtArg.site.column,
            "TextBuilder.Write argument must be a format template literal"
          );
        }
        let addedBytes = 0n;
        for (const seg of fmtArg.value.segments) {
          if (seg.kind === "text") {
            addedBytes += BigInt(utf8Bytes(seg.value).length);
          } else {
            const holeVal = this.evalExpr(seg.expr, env);
            let byteCount;
            if (typeof holeVal === "bigint") {
              if (!INTEGER_FORMATS.has(seg.spec)) {
                throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, `unsupported integer format specifier '${seg.spec}'`);
              }
              const radix = /^[xX]/.test(seg.spec) ? 16 : seg.spec === "b" ? 2 : 10;
              if (radix !== 10 && holeVal < 0n) {
                throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, "nondecimal formatting requires a non-negative integer");
              }
              byteCount = BigInt(Math.max(Number(seg.spec[1] || 0), holeVal.toString(radix).length));
            } else if (seg.spec) {
              throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, `unsupported format specifier '${seg.spec}'`);
            } else if (typeof holeVal === "boolean") byteCount = holeVal ? 4n : 5n;
            else if (typeof holeVal === "string") byteCount = BigInt(utf8Bytes(holeVal).length);
            else if (holeVal?.__kind === "vec") byteCount = holeVal.length;
            else throw new HoldFastError("type", seg.expr.site.line, seg.expr.site.column, "unsupported format hole type");
            addedBytes += byteCount;
          }
        }
        const capacity = builder.capacity ?? 36n;
        const totalWritten = builder.written + addedBytes;
        const fits = builder.ok && totalWritten <= capacity;
        return {
          __kind: "builder",
          capacity,
          written: fits ? totalWritten : builder.written,
          ok: fits,
        };
      }
    }

    if (expr.callee.kind === "name") {
      const name = expr.callee.name;
      if (env.has(name)) return this.invoke(readLocal(env, name), expr, env);
      if (this.callables.has(name)) return this.invokeFunction(this.callables.get(name), expr, env);
      if (name === "Zero") {
        if (expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Zero() takes 0 arguments");
        }
        return 0n;
      }
      if (name === "Succ") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Succ expects 1 argument");
        }
        const inner = this.evalExpr(expr.args[0].value, env);
        if (typeof inner !== "bigint") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "Succ requires a Nat argument");
        }
        return boundedNatural(inner + 1n, expr.site);
      }
      if (name === "VNil") {
        if (expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "VNil takes 0 value arguments");
        }
        return { __kind: "vec", items: [], length: 0n };
      }
      if (name === "VCons" || name === "Prepend") {
        if (expr.args.length !== 2) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `${name} expects 2 arguments`);
        }
        const head = this.evalExpr(expr.args[0].value, env);
        const tail = this.evalExpr(expr.args[1].value, env);
        if (!tail || tail.__kind !== "vec") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, `${name} second argument must be a Vec`);
        }
        return { __kind: "vec", items: [head, ...tail.items], length: tail.length + 1n };
      }
      if (name === "FZero") {
        if (expr.typeArgs.length !== 1 || expr.args.length !== 0) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FZero<n>() expects 1 index argument");
        }
        const nVal = this.evalTypeIndex(expr.typeArgs[0], env);
        if (nVal === null || nVal < 0n) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FZero requires a Nat bound");
        }
        return { __kind: "fin", index: 0n, bound: nVal + 1n };
      }
      if (name === "FSucc") {
        if (expr.args.length !== 1) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FSucc expects 1 Fin argument");
        }
        const inner = this.evalExpr(expr.args[0].value, env);
        if (!inner || inner.__kind !== "fin") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "FSucc requires a Fin argument");
        }
        return { __kind: "fin", index: inner.index + 1n, bound: inner.bound + 1n };
      }
      if (name === "At") {
        if (expr.args.length !== 2) {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At expects (Vec, Fin)");
        }
        const vec = this.evalExpr(expr.args[0].value, env);
        const fin = this.evalExpr(expr.args[1].value, env);
        if (!vec || vec.__kind !== "vec") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At first argument must be a Vec");
        }
        if (!fin || fin.__kind !== "fin") {
          throw new HoldFastError("type", expr.site.line, expr.site.column, "At second argument must be a Fin");
        }
        if (vec.length !== fin.bound || fin.index < 0n || fin.index >= vec.length) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `Fin<${fin.bound}> index does not match Vec<..., ${vec.length}>`
          );
        }
        return vec.items[Number(fin.index)];
      }
      if (this.records.has(name)) {
        const recordType = this.records.get(name);
        if (expr.args.length !== recordType.fields.length) {
          throw new HoldFastError(
            "type",
            expr.site.line,
            expr.site.column,
            `record '${name}' expects ${recordType.fields.length} argument(s)`
          );
        }
        const fields = {};
        for (let i = 0; i < recordType.fields.length; i += 1) {
          fields[recordType.fields[i].name] = this.evalExpr(expr.args[i].value, env);
        }
        return { __kind: "record", typeName: name, fields };
      }
      if (this.unionConstructors.has(name) || ["Some", "Ok", "Err"].includes(name)) {
        return {
          __kind: "ctor",
          name,
          args: expr.args.map((a) => this.evalExpr(a.value, env)),
        };
      }
      throw new HoldFastError("name", expr.site.line, expr.site.column, `unknown function '${name}'`);
    }
    return this.invoke(this.evalExpr(expr.callee, env), expr, env);
  }

  invoke(calleeValue, expr, env) {
    if (calleeValue?.__kind === "callable_ref") return this.invokeFunction(calleeValue.decl, expr, env);
    if (calleeValue && calleeValue.__kind === "closure") {
      if (expr.args.length !== calleeValue.params.length) {
        throw new HoldFastError("type", expr.site.line, expr.site.column, "lambda argument count mismatch");
      }
      const callEnv = new Map(calleeValue.env);
      for (let i = 0; i < calleeValue.params.length; i += 1) {
        callEnv.set(calleeValue.params[i].name, this.evalExpr(expr.args[i].value, env));
      }
      return this.evalExpr(calleeValue.body, callEnv);
    }
    throw new HoldFastError("unsupported", expr.site.line, expr.site.column, "unsupported call target");
  }

  invokeFunction(decl, expr, env) {
    if (expr.args.length !== decl.parameters.length) {
      throw new HoldFastError(
        "type",
        expr.site.line,
        expr.site.column,
        `'${decl.name}' expects ${decl.parameters.length} argument(s), got ${expr.args.length}`
      );
    }
    const callEnv = new Map();
    const valueGenParams = decl.generics.filter((g) => g.mode !== "type");
    if (expr.typeArgs.length > 0) {
      if (expr.typeArgs.length === decl.generics.length) {
        for (let i = 0; i < decl.generics.length; i += 1) {
          const g = decl.generics[i];
          if (g.mode !== "type") {
            const idxVal = this.evalTypeIndex(expr.typeArgs[i], env);
            if (idxVal !== null) callEnv.set(g.name, idxVal);
          }
        }
      } else if (expr.typeArgs.length === valueGenParams.length) {
        for (let i = 0; i < valueGenParams.length; i += 1) {
          const idxVal = this.evalTypeIndex(expr.typeArgs[i], env);
          if (idxVal !== null) callEnv.set(valueGenParams[i].name, idxVal);
        }
      }
    }
    for (let i = 0; i < decl.parameters.length; i += 1) {
      const param = decl.parameters[i];
      const arg = expr.args[i];
      if (writableLoan(param) || writableLoan(arg)) {
        throw new HoldFastError("unsupported", arg.site.line, arg.site.column,
          "calls with ref or out arguments require the native compiler");
      }
      const argumentValue = this.evalExpr(arg.value, env);
      checkScalarValue(param.type, argumentValue, arg.site, param.name);
      if (
        param.type &&
        param.type.kind === "named_type" &&
        param.type.name === "Vec" &&
        param.type.args.length === 2
      ) {
        if (!argumentValue || argumentValue.__kind !== "vec") {
          throw new HoldFastError("type", arg.site.line, arg.site.column, `expected Vec argument for '${param.name}'`);
        }
        const lengthArgument = param.type.args[1];
        if (lengthArgument.kind === "named_type" && !callEnv.has(lengthArgument.name)) {
          callEnv.set(lengthArgument.name, argumentValue.length);
        } else {
          const expectedLength = this.evalTypeIndex(lengthArgument, callEnv);
          if (expectedLength !== null && argumentValue.length !== expectedLength) {
            throw new HoldFastError(
              "type",
              arg.site.line,
              arg.site.column,
              `Vec length mismatch: expected ${expectedLength}, got ${argumentValue.length}`
            );
          }
        }
      }
      callEnv.set(param.name, argumentValue);
    }
    for (const precondition of decl.contracts.requires) {
      this.checkContract(precondition, callEnv, `precondition of '${decl.name}' failed`, expr);
    }
    if (!decl.body) {
      throw new HoldFastError("unsupported", expr.site.line, expr.site.column, `'${decl.name}' has no body to evaluate`);
    }
    const blockResult = this.evalBlock(decl.body, callEnv);
    const returnValue = blockResult.value;
    this.checkReturnValueType(decl, returnValue, callEnv);
    for (const postcondition of decl.contracts.ensures) {
      if (containsQuantifier(postcondition.expr)) continue;
      const postconditionEnv = new Map(callEnv);
      postconditionEnv.set("result", returnValue);
      this.checkContract(postcondition, postconditionEnv, `postcondition '${postcondition.role}' of '${decl.name}' failed`);
    }
    return returnValue;
  }

  checkReturnValueType(decl, returnValue, env) {
    const returnType = decl.returnType;
    if (!returnType || returnType.kind !== "named_type") return;
    checkScalarValue(returnType, returnValue, decl.site, `return value of '${decl.name}'`);
    if (returnType.name === "Vec" && returnType.args.length === 2) {
      if (typeof returnValue === "string") {
        const utf8Length = BigInt(utf8Bytes(returnValue).length);
        const expectedLength = this.evalTypeIndex(returnType.args[1], env);
        if (expectedLength !== null && utf8Length !== expectedLength) {
          throw new HoldFastError(
            "type",
            decl.site.line,
            decl.site.column,
            `Vec length mismatch in '${decl.name}': expected ${expectedLength}, got ${utf8Length}`
          );
        }
        return;
      }
      if (!returnValue || returnValue.__kind !== "vec") {
        throw new HoldFastError("type", decl.site.line, decl.site.column, `expected Vec return value in '${decl.name}'`);
      }
      const expectedLength = this.evalTypeIndex(returnType.args[1], env);
      if (expectedLength !== null && returnValue.length !== expectedLength) {
        throw new HoldFastError(
          "type",
          decl.site.line,
          decl.site.column,
          `Vec length mismatch in '${decl.name}': expected ${expectedLength}, got ${returnValue.length}`
        );
      }
    }
  }

  checkProofBlock(proof, env) {
    if (!proof) return;
    for (const step of proof.steps) {
      if (step.kind === "assert") {
        const propositionValue = this.evalExpr(step.prop, env);
        if (propositionValue !== true) {
          throw new HoldFastError("type", step.site.line, step.site.column, "proof assertion failed");
        }
      }
    }
  }

  elaborate() {
    const uncheckedClaims = [];
    for (const decl of this.module.declarations) {
      this.checker.declaration(decl);
      if (decl.kind === "constant") {
        const value = this.evalExpr(decl.value, new Map());
        checkScalarValue(decl.valueType, value, decl.site, decl.name);
        this.constants.set(decl.name, value);
      } else if (decl.contracts) {
        if (decl.kind === "lemma" || decl.proof || decl.contracts.ensures.length) {
          uncheckedClaims.push({ name: decl.name, ...decl.site });
        }
        // Reduce only closed bodies and claims. Never invent arguments or assume a precondition.
        if (decl.parameters.length || decl.generics.length || decl.contracts.requires.length) continue;
        const env = new Map();
        if (decl.body) {
          const { value } = this.evalBlock(decl.body, env);
          this.checkReturnValueType(decl, value, env);
          env.set("result", value);
        }
        if (!containsQuantifier(decl.contracts) && !containsQuantifier(decl.proof)) {
          this.checkProofBlock(decl.proof, env);
          for (const postcondition of decl.contracts.ensures) {
            this.checkContract(postcondition, env, `closed assertion in '${decl.name}' is false`);
          }
        }
      }
    }
    const findings = [];
    for (const binder of this.module.genericTypeBinders) {
      if (!isPascalCase(binder.text)) {
        findings.push({
          code: "HOLDFAST105",
          message: `generic type parameter '${binder.text}' should use PascalCase (for example T or TValue); value indices remain camelCase`,
          line: binder.site.line,
          column: binder.site.column,
        });
      }
    }
    findings.sort((a, b) => a.line - b.line || a.column - b.column);

    return { module: this.module.name, findings, uncheckedClaims };
  }
}

function containsQuantifier(value) {
  return value !== null && typeof value === "object" &&
    (value.kind === "quantifier" || Object.values(value).some(containsQuantifier));
}

export function consoleFunctions(elaborator) {
  const scalar = type => type.kind === "named_type" && !type.args.length && ["Nat", "bool"].includes(type.name);
  const functions = [];
  for (const decl of elaborator.callables.values()) {
    if (decl.visibility !== "public" || !decl.body || decl.isProperty || decl.generics.length ||
        elaborator.unionConstructors.has(decl.name) ||
        elaborator.records.has(decl.name) || !scalar(decl.returnType) ||
        !decl.parameters.every(p => ["value", "const"].includes(p.mode) && scalar(p.type))) continue;
    functions.push({
      name: decl.name,
      result: decl.returnType.name,
      hasPreconditions: decl.contracts.requires.length > 0,
      parameterNames: decl.parameters.map(p => p.name),
      parameterTypes: decl.parameters.map(p => p.type.name),
    });
  }
  return functions;
}

export function prepareMath(sourceText) {
  const syntax = parseMathSyntax(sourceText);
  if (syntax.error) throw syntax.error;
  const elaborator = new MathElaborator(syntax.module);
  const analysis = elaborator.elaborate();
  return { elaborator, analysis };
}

function checkedContractInput(compiled, call, { parameter, op, bound }, valueType) {
  if (call.typeArgs.length || call.args.some(arg => arg.mode || !["nat", "bool"].includes(arg.value.kind))) return null;
  const fn = compiled.result.consoleFunctions.find(item => item.name === call.callee.name);
  const index = fn?.parameterNames.indexOf(parameter) ?? -1;
  if (index < 0 || fn.parameterTypes[index] !== "Nat") return null;
  let replacement = bound;
  if (op === "<") replacement = bound - 1n;
  if (op === ">") replacement = bound + 1n;
  if (op === "!=") replacement = bound === 0n ? 1n : 0n;
  if (replacement < 0n || replacement > MAX_NAT_VALUE) return null;
  const values = call.args.map(arg => arg.value.value);
  values[index] = replacement;
  const expression = `${fn.name}(${values.join(", ")})`;
  try {
    // Replay the entire call on the remaining budget, including every other requirement.
    evaluateMathExpression(compiled, expression, valueType, false);
    return { expression, valueType };
  } catch {
    return null;
  }
}

export function evaluateMathExpression(compiled, expressionText, valueType, suggest = true) {
  const { elaborator } = compiled;
  let expr;
  try {
    const tokens = tokenizeMathSource(expressionText, { allowSemicolon: false });
    if (tokens.length === 1) {
      throw new HoldFastError("syntax", 1, 1, "expected an expression");
    }
    const parser = new MathParser(tokens);
    expr = parser.parseExpression();
    if (parser.current.kind !== "eof") {
      throw new HoldFastError(
        "syntax",
        parser.current.site.line,
        parser.current.site.column,
        `unexpected '${parser.current.text}' after expression`
      );
    }
    elaborator.checker.consoleExpression(expr);
    const value = elaborator.evalExpr(expr, new Map());
    const actualType = typeof value === "boolean" ? "bool" : typeof value === "bigint" && value >= 0n ? "Nat" : "other";
    if (actualType !== valueType) {
      throw new HoldFastError(
        "type",
        1,
        1,
        `expression reduced to ${actualType}, expected ${valueType}`
      );
    }
    return {
      valueType,
      value: typeof value === "boolean" ? (value ? "true" : "false") : value.toString(),
    };
  } catch (err) {
    if (err instanceof HoldFastError && err.clause) {
      if (suggest && err.failedCall && err.failedCall === expr) {
        err.correction = checkedContractInput(compiled, expr, err.comparison, valueType);
      }
      throw err;
    }
    if (err instanceof HoldFastError) {
      throw new HoldFastError(err.kind, err.line, err.column, `expression: ${err.message}`);
    }
    throw err;
  }
}
