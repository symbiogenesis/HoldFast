# SPDX-License-Identifier: Apache-2.0
"""Execute [unit examples and properties](../../docs/tooling/property-testing.md) at both native optimizations."""

from __future__ import annotations

import json
import math
import subprocess
import tempfile
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from random import Random
from time import monotonic

from toolchain import loans, package_cases, solver_ledger, sync_lowering
from toolchain.ast import IDENTIFIER
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.runtime_primitives import WIDTH_BY_NAME

type Vector = tuple[int | bool, ...]
MAX_ARGUMENTS = 16
MAX_SEED = 2**64 - 1
MAX_EXAMPLES = 65536
SHRINK_ROUNDS = 64
SHRINK_BUDGET = 16384


@dataclass(frozen=True)
class Property:
    kind: str
    function: str
    args: Vector
    domains: tuple[tuple[str, int, int], ...]
    examples: int
    seed: int
    expected: int | bool = True


def _seed(value: object) -> int:
    if type(value) is not int or not 0 <= value <= MAX_SEED:
        raise ValueError("seed must be an unsigned 64-bit integer")
    return value


def parse(kind: str, row: Mapping[str, object]) -> Property:
    """Validate the predicate fields even when listing without the native parser."""
    allowed = {"args", "expected"} if kind == "unit" else {"domains", "examples", "seed"}
    function = row.get("function")
    if kind not in {"unit", "property"} or not isinstance(function, str) or not IDENTIFIER.fullmatch(function):
        raise ValueError("a unit or property case requires a function identifier")
    if unknown := row.keys() - allowed - {"function"}:
        raise ValueError(f"unknown {kind} fields: {', '.join(sorted(unknown))}")
    args = row.get("args", [])
    if (not isinstance(args, list) or len(args) > MAX_ARGUMENTS
            or any(type(item) not in (int, bool) for item in args)):
        raise ValueError(f"args must be an array of up to {MAX_ARGUMENTS} Boolean or integer values")
    domains = row.get("domains", {})
    if not isinstance(domains, dict) or len(domains) > MAX_ARGUMENTS:
        raise ValueError("domains must be a table of inclusive integer bounds")
    ranges = []
    for name, pair in domains.items():
        if (not isinstance(name, str) or not IDENTIFIER.fullmatch(name)
                or not isinstance(pair, list) or len(pair) != 2
                or type(pair[0]) is not int or type(pair[1]) is not int or pair[0] > pair[1]):
            raise ValueError(f"domain {name!r} must be [lower, upper] in increasing order")
        ranges.append((name, pair[0], pair[1]))
    examples = row.get("examples", 1 if kind == "unit" else 256)
    if type(examples) is not int or not 1 <= examples <= MAX_EXAMPLES:
        raise ValueError(f"examples must be an integer from 1 to {MAX_EXAMPLES}")
    expected = row.get("expected", True)
    if type(expected) is not bool and type(expected) is not int:
        raise ValueError("expected must be a Boolean or integer result")
    return Property(kind, function, tuple(args), tuple(ranges), examples, _seed(row.get("seed", 0)), expected)


@dataclass(frozen=True)
class _Domain:
    name: str
    representation: str
    low: int
    high: int

    @property
    def size(self) -> int:
        return self.high - self.low + 1

    def clip(self, value: int) -> int | bool:
        value = min(self.high, max(self.low, value))
        return bool(value) if self.representation == "bool" else value

    def require(self, value: int | bool) -> None:
        expected_type = bool if self.representation == "bool" else int
        if type(value) is not expected_type or not self.low <= value <= self.high:
            raise ValueError(f"{self.name} requires {self.representation} in [{self.low}, {self.high}]")

    @classmethod
    def scalar(cls, name: str, representation: str | None) -> _Domain:
        if representation == "bool":
            return cls(name, "bool", 0, 1)
        if representation is None or representation not in WIDTH_BY_NAME:
            raise ValueError(f"{name} requires a bool or fixed-width integer representation")
        width = WIDTH_BY_NAME[representation]
        return cls(name, representation, width.min_val, width.max_val)


def _signature(spec: Property, build: package_cases.CheckedCase) -> tuple[_Domain, tuple[_Domain, ...]]:
    checked, = build.outputs.values()
    declarations = json.loads(checked.syntax)["ast"]["declarations"]
    entry = next((decl for decl in declarations if decl["kind"] == "function"
                  and decl["name"]["text"] == spec.function), None)
    if entry is None or "public" not in entry["modifiers"]:
        raise ValueError(f"expected a public executable function named {spec.function}")
    if entry["generics"] or any(clause.get("role") == "requires" or clause["kind"] == "type_constraint"
                                for clause in entry["contracts"]):
        raise ValueError(f"{spec.function} must have no generics or preconditions; use a total test wrapper")
    signature = checked.runtime.signatures[entry["span"][0]]
    if not loans._is_scalar_value_type(entry["result"]):
        raise ValueError(f"{spec.function} must return a scalar by value")
    result = _Domain.scalar("expected result", signature.result)
    if result.representation != "bool" and type(spec.expected) is bool:
        raise ValueError(f"{spec.function} must return bool unless a unit case specifies an integer expected result")
    result.require(spec.expected)
    if (len(signature.parameters) != len(entry["parameters"]) or len(signature.parameters) > MAX_ARGUMENTS
            or any(not loans._is_scalar_value_type(p["type"]) for p in entry["parameters"])):
        raise ValueError(f"{spec.function} requires up to {MAX_ARGUMENTS} by-value scalar parameters")
    if not signature.parameters and spec.kind == "property":
        raise ValueError("use a unit case for a nullary predicate")
    bounds = {name: (low, high) for name, low, high in spec.domains}
    domains = []
    for name, representation in signature.parameters:
        domain = _Domain.scalar(name, representation)
        if name in bounds:
            low, high = bounds.pop(name)
            domain.require(low)
            domain.require(high)
            domain = _Domain(name, domain.representation, low, high)
        domains.append(domain)
    if bounds:
        raise ValueError(f"unknown integer parameters: {', '.join(sorted(bounds))}")
    if solver_ledger.ledger(checked.gallina):
        raise ValueError(f"{checked.module} has unresolved solver obligations")
    return result, tuple(domains)


def _vector(args: Vector, domains: tuple[_Domain, ...]) -> Vector:
    if len(args) != len(domains):
        raise ValueError(f"expected {len(domains)} arguments, got {len(args)}")
    for value, domain in zip(args, domains, strict=True):
        domain.require(value)
    return args


def _unrank(index: int, domains: tuple[_Domain, ...]) -> Vector:
    values = []
    for domain in reversed(domains):
        index, offset = divmod(index, domain.size)
        values.append(domain.clip(domain.low + offset))
    return tuple(reversed(values))


def _sample(domains: tuple[_Domain, ...], total: int, budget: int, seed: int) -> list[Vector]:
    """Include corners and per-coordinate boundaries, then sample without replacement."""
    seen: dict[Vector, None] = {}
    center = tuple(d.clip(0) for d in domains)
    for value in (0, -(2**63), MAX_SEED, 1, -1):
        seen[tuple(d.clip(value) for d in domains)] = None
    for i, domain in enumerate(domains):
        for value in (domain.low, domain.high, domain.low + 1, domain.high - 1, 1, -1):
            seen[(*center[:i], domain.clip(value), *center[i + 1:])] = None
    # Sparse Fisher-Yates works even when the Cartesian product exceeds the host index width.
    rng = Random(seed)  # noqa: S311 - test data needs reproducible draws.
    swaps: dict[int, int] = {}
    remaining = total
    while len(seen) < budget:
        draw = rng.randrange(remaining)
        remaining -= 1
        index = swaps.get(draw, draw)
        swaps[draw] = swaps.get(remaining, remaining)
        seen[_unrank(index, domains)] = None
    return list(seen)[:budget]


def _reductions(vector: Vector, domains: tuple[_Domain, ...]) -> Iterator[Vector]:
    """Try coordinated reductions and smaller legal values of each argument."""
    center = tuple(d.clip(0) for d in domains)
    yield center
    yield tuple(d.clip(abs(x) // 2 * (-1 if x < 0 else 1)) for x, d in zip(vector, domains, strict=True))
    for i, (x, target) in enumerate(zip(vector, center, strict=True)):
        distance = abs(x - target)
        if distance:
            for delta in (distance, *(1 << k for k in reversed(range(distance.bit_length())))):
                value = domains[i].clip(x - delta if x > target else x + delta)
                yield (*vector[:i], value, *vector[i + 1:])


def _shrink(vector: Vector, domains: tuple[_Domain, ...], execute: Callable[[list[Vector]], Vector]) -> tuple[Vector, int, bool]:
    attempts = 0
    for _ in range(SHRINK_ROUNDS):
        probes = list(dict.fromkeys(v for v in _reductions(vector, domains) if v != vector))
        if not probes:
            return vector, attempts, False
        if attempts + len(probes) > SHRINK_BUDGET:
            break
        attempts += len(probes)
        outcomes = execute(probes)
        if False not in outcomes:
            return vector, attempts, False
        vector = probes[outcomes.index(False)]
    return vector, attempts, True


def _driver(function: str, domains: tuple[_Domain, ...], result: _Domain) -> str:
    """Verify the exact C call signature and read only prevalidated decimal inputs."""
    types, reads, args = [], [], []
    for i, domain in enumerate(domains):
        width = WIDTH_BY_NAME.get(domain.representation)
        types.append(width.c_type if width else "int")
        unsigned = width is not None and not width.signed
        argument = f"hf_arg_{i}"
        reads.append(f"        {'unsigned ' if unsigned else ''}long long {argument};")
        reads.append(f'        if (scanf("%{"llu" if unsigned else "lld"}", &{argument}) != 1) return 2;')
        args.append(argument)
    output = WIDTH_BY_NAME.get(result.representation)
    result_type = output.c_type if output else "int"
    unsigned = output is not None and not output.signed
    return f"""
#include <stdio.h>
#include <limits.h>
_Static_assert(CHAR_BIT == 8 && sizeof(long) == 8, "expected a 64-bit long");
_Static_assert(_Generic(&{function}, {result_type} (*)({', '.join(types) or 'void'}): 1, default: 0),
               "predicate signature mismatch");
int main(void) {{
    unsigned int hf_count;
    if (scanf("%u", &hf_count) != 1) return 1;
    while (hf_count-- != 0) {{
{chr(10).join(reads)}
        {result_type} hf_value = {function}({', '.join(args)});
        printf("%{"llu" if unsigned else "lld"}\\n", ({'unsigned ' if unsigned else ''}long long)hf_value);
    }}
    return 0;
}}
"""


def _observe(binaries: dict[str, Path], vectors: list[Vector], deadline: float, output: _Domain) -> Vector:
    data = str(len(vectors)) + "\n" + "".join(" ".join(str(int(x)) for x in row) + "\n" for row in vectors)
    results = []
    for opt, path in binaries.items():
        run = subprocess.run([str(path)], cwd=path.parent, text=True, input=data, capture_output=True,
                             timeout=max(0, deadline - monotonic()), check=False)
        lines = run.stdout.splitlines()
        if run.returncode or len(lines) != len(vectors):
            raise RuntimeError(f"invalid test execution at {opt}, exit {run.returncode}: {run.stderr}")
        try:
            values = tuple(int(line) for line in lines)
        except ValueError as error:
            raise RuntimeError(f"invalid test result at {opt}") from error
        if any(str(value) != line or not output.low <= value <= output.high
               for value, line in zip(values, lines, strict=True)):
            raise RuntimeError(f"invalid {output.representation} result at {opt}")
        results.append(tuple(map(bool, values)) if output.representation == "bool" else values)
    first, second = results
    if first != second:
        mismatch = next(i for i, (a, b) in enumerate(zip(first, second, strict=True)) if a != b)
        raise RuntimeError(f"-O0 and -O2 disagree for {json.dumps(vectors[mismatch])}")
    return first


def run(spec: Property, build: package_cases.CheckedCase, *, seed: int | None = None,
        replay: Sequence[int | bool] | None = None) -> dict[str, object]:
    """Record a failure only after both optimizations reproduce the actual result in isolation."""
    result, domains = _signature(spec, build)
    total = math.prod(d.size for d in domains)
    effective = spec.seed if seed is None else _seed(seed)
    if spec.kind == "unit":
        if seed is not None or replay is not None:
            raise ValueError("seed and replay apply only to properties")
        strategy, vectors = "example", [_vector(spec.args, domains)]
    elif replay is not None:
        strategy, vectors = "replay", [_vector(tuple(replay), domains)]
    elif total <= spec.examples:
        strategy, vectors = "exhaustive", [_unrank(i, domains) for i in range(total)]
    else:
        strategy, vectors = "sampled", _sample(domains, total, spec.examples, effective)

    lowered = build.lower()
    driver = _driver(spec.function, domains, result)
    report: dict[str, object] = {
        "endpoint": f"native-c11-{spec.kind}", "function": spec.function, "strategy": strategy,
        "examples": len(vectors), "inputs_sha256": json_digest(vectors),
        "driver_sha256": sha256_bytes(driver.encode()), "c_sha256": sha256_bytes(lowered.c_source.encode()),
        "optimizations": ["-O0", "-O2"],
    }
    if spec.kind == "property":
        report.update(seed=effective, domain_size=total,
                      domains={d.name: {"type": d.representation, "low": d.low, "high": d.high} for d in domains})
    if strategy in {"example", "replay"}:
        report["args"] = list(vectors[0])
    with tempfile.TemporaryDirectory(prefix="holdfast-predicate-") as tmp:
        source = Path(tmp) / "predicate.c"
        source.write_text(lowered.c_source + "\n" + driver, encoding="utf-8", newline="")
        binaries = {opt: sync_lowering.compile_c11(source, opt) for opt in ("-O0", "-O2")}
        deadline = monotonic() + 60

        def execute(rows: list[Vector]) -> Vector:
            return _observe(binaries, rows, deadline, result)

        outcomes = execute(vectors)
        failures = len(vectors) - outcomes.count(spec.expected)
        report.update(passed=failures == 0, failures=failures, outcomes_sha256=json_digest(outcomes))
        if spec.kind == "unit":
            report.update(expected=spec.expected, actual=outcomes[0])
        if failures == 0:
            return report
        failed = next(i for i, value in enumerate(outcomes) if value != spec.expected)
        original = vectors[failed]
        counterexample = original
        if strategy == "sampled":
            counterexample, attempts, limited = _shrink(original, domains, execute)
            report.update(shrink_attempts=attempts, shrink_limit_reached=limited)
        elif strategy == "exhaustive":
            counterexample = min((v for v, ok in zip(vectors, outcomes, strict=True) if not ok),
                                 key=lambda v: sum(map(abs, v)))
        actual = outcomes[failed]
        if execute([counterexample]) != (actual,):
            raise RuntimeError("failure did not reproduce in isolation")
        detail = (f"{spec.function}({json.dumps(counterexample)[1:-1]}) returned {json.dumps(actual)} "
                  f"at -O0 and -O2, expected {json.dumps(spec.expected)}")
        report.update(first_failure_index=failed, first_failure=list(original), counterexample=list(counterexample),
                      detail=detail)
    return report
