// SPDX-License-Identifier: Apache-2.0
// Generated from [scalar rules](../../tools/toolchain/scalar.py) by python tools/run.py prepare scalar.

export const TRUE = "Corelib.Init.Datatypes.true";
export const FALSE = "Corelib.Init.Datatypes.false";
export const SATURATING_SUB = "Nat.SaturatingSub";
export const MAX_STATIC_DEPTH = 128;
export const MAX_SOURCE_BYTES = 65536;
export const MAX_BLOCK_DEPTH = 64;
export const MAX_EXPRESSION_DEPTH = 64;
export const MAX_LITERAL_DIGITS = 256;
export const TYPES = Object.freeze({"Nat": "Corelib.Init.Datatypes.nat", "bool": "Corelib.Init.Datatypes.bool"});
export const PREMISES = Object.freeze({"-": "Nat subtraction requires proof that the left operand is at least the right operand. Use Nat.SaturatingSub to clamp at zero", "/": "Nat division requires proof of a nonzero divisor", "%": "Nat remainder requires proof of a nonzero divisor"});
export const KEYWORDS = Object.freeze(["Nat", "bool", "const", "else", "false", "if", "let", "module", "public", "return", "true"]);
export const UNSUPPORTED = Object.freeze(["Bool", "async", "await", "borrow", "cancel", "captures", "commit", "dispose", "effect", "effects", "ensures", "fn", "foreach", "ghost", "grade", "handle", "handler", "in", "move", "mut", "on", "out", "owned", "proof", "ref", "region", "requires", "restores", "resume", "scope", "spawn", "tracked", "union", "unsafe", "var", "view"]);
const operators = new Map([
  ["+", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "add", "arity": 2})],
  ["-", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "sub", "arity": 2})],
  ["*", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "mul", "arity": 2})],
  ["/", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "div", "arity": 2})],
  ["%", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "modulo", "arity": 2})],
  ["Nat.SaturatingSub", Object.freeze({"operand": "Nat", "result": "Nat", "gallina": "sub", "arity": 2})],
  ["<", Object.freeze({"operand": "Nat", "result": "bool", "gallina": "ltb", "arity": 2})],
  ["<=", Object.freeze({"operand": "Nat", "result": "bool", "gallina": "leb", "arity": 2})],
  [">", Object.freeze({"operand": "Nat", "result": "bool", "gallina": "ltb", "arity": 2})],
  [">=", Object.freeze({"operand": "Nat", "result": "bool", "gallina": "leb", "arity": 2})],
  ["==", Object.freeze({"operand": "same", "result": "bool", "gallina": "eqb", "arity": 2})],
  ["!=", Object.freeze({"operand": "same", "result": "bool", "gallina": "eqb", "arity": 2})],
  ["!", Object.freeze({"operand": "bool", "result": "bool", "gallina": "", "arity": 1})],
  ["&&", Object.freeze({"operand": "bool", "result": "bool", "gallina": "", "arity": 2})],
  ["||", Object.freeze({"operand": "bool", "result": "bool", "gallina": "", "arity": 2})],
]);
export function scalarOperator(op, arity) {
  const rule = operators.get(op);
  return rule?.arity === arity ? rule : undefined;
}

export function operand_error(op, expected, left, right) {
  if ((op === "!")) {
    return ((left === expected) ? null : "'!' operand must be bool");
  }
  if (((left !== right) && ((expected === "same") || ["<", "<=", ">", ">="].includes(op)))) {
    return ("'" + op + "' operands must have the same type");
  }
  if (((expected !== "same") && ((left !== expected) || (right !== expected)))) {
    return ("'" + op + "' operands must be " + expected);
  }
  return null;
}

export function label_error(named, label, parameter, index, callee) {
  if ((label === null)) {
    return (named ? "positional arguments cannot follow a named argument" : null);
  }
  if ((label !== parameter)) {
    return ("argument " + index + " to '" + callee + "' must name parameter '" + parameter + "', got '" + label + "'");
  }
  return null;
}

export function arithmetic(op, left, right) {
  if ((op === "+")) {
    return (left + right);
  }
  if ((op === "*")) {
    return (left * right);
  }
  if ((op === SATURATING_SUB)) {
    return ((left >= right) ? (left - right) : 0n);
  }
  if ((op === "-")) {
    return ((left >= right) ? (left - right) : null);
  }
  if ((right === 0n)) {
    return null;
  }
  if ((op === "/")) {
    return (left / right);
  }
  if ((op === "%")) {
    return (left % right);
  }
  throw new Error("unknown arithmetic operation");
}

export function comparison(op, left, right) {
  if ((op === "==")) {
    return (left === right);
  }
  if ((op === "!=")) {
    return (left !== right);
  }
  if ((op === "<")) {
    return (left < right);
  }
  if ((op === "<=")) {
    return (left <= right);
  }
  if ((op === ">")) {
    return (left > right);
  }
  if ((op === ">=")) {
    return (left >= right);
  }
  throw new Error("unknown comparison");
}

export function logical(op, left, right) {
  if ((op === "!")) {
    return ((left === null) ? null : !left);
  }
  const decisive = (op === "||");
  if (((left === decisive) || (right === decisive))) {
    return decisive;
  }
  return (((left === null) || (right === null)) ? null : !decisive);
}

export function premise(op, left, right) {
  if ((op === ">")) {
    return ["<", right, left];
  }
  if ((op === ">=")) {
    return ["<=", right, left];
  }
  if ((["==", "!="].includes(op) && (left > right))) {
    return [op, right, left];
  }
  return [op, left, right];
}

export function inverse(op) {
  if ((op === "==")) {
    return "!=";
  }
  if ((op === "!=")) {
    return "==";
  }
  if ((op === "<")) {
    return ">=";
  }
  if ((op === "<=")) {
    return ">";
  }
  if ((op === ">")) {
    return "<=";
  }
  return "<";
}

export function justified(op, left, right, left_min, right_min, right_known, zero, one, has, closed_left, closed_right) {
  if ((op === "-")) {
    if (((left === right) || ((right_known !== null) && (left_min >= right_known)) || has("<=", right, left) || has("<", right, left) || has("==", left, right))) {
      return true;
    }
    const bound = closed_right();
    if ((bound === null)) {
      return false;
    }
    if ((left_min >= bound)) {
      return true;
    }
    const actual = closed_left();
    return ((actual !== null) && (actual >= bound));
  }
  if (["/", "%"].includes(op)) {
    if (((right_min > 0n) || has("<", zero, right) || has("<=", one, right) || has("==", one, right) || has("!=", zero, right))) {
      return true;
    }
    const divisor = closed_right();
    return ((divisor !== null) && (divisor !== 0n));
  }
  return true;
}

export function lower_bound(op, left, right, known, limit) {
  if (["+", "*"].includes(op)) {
    const bound = ((op === "+") ? (left + right) : (left * right));
    return (bound < limit ? bound : limit);
  }
  return ((known === null) ? 0n : known);
}

export function emit(op, primitive, operand, left, right) {
  if ((op === "!")) {
    return ("(if " + left + " then " + FALSE + " else " + TRUE + ")");
  }
  if ((op === "&&")) {
    return ("(if " + left + " then " + right + " else " + FALSE + ")");
  }
  if ((op === "||")) {
    return ("(if " + left + " then " + TRUE + " else " + right + ")");
  }
  if ([">", ">="].includes(op)) {
    return ("(let holdfast_cmp_left := " + left + " in let holdfast_cmp_right := " + right + " in Corelib.Init.Nat." + primitive + " holdfast_cmp_right holdfast_cmp_left)");
  }
  if ((operand === "bool")) {
    const equality = ("(let holdfast_eq_left := " + left + " in let holdfast_eq_right := " + right + " in if holdfast_eq_left then holdfast_eq_right else (if holdfast_eq_right then " + FALSE + " else " + TRUE + "))");
    return ((op === "==") ? equality : ("(if " + equality + " then " + FALSE + " else " + TRUE + ")"));
  }
  const term = ("(Corelib.Init.Nat." + primitive + " " + left + " " + right + ")");
  return ((op === "!=") ? ("(if " + term + " then " + FALSE + " else " + TRUE + ")") : term);
}
