# SPDX-License-Identifier: Apache-2.0
"""Audit solver-trusted obligations in elaborated Gallina.
Each holdfast_solver_* axiom states an obligation without a kernel proof. Its marker gives
export, location and reason. Print Assumptions must report exactly the ledger axioms.
Acceptance requires an empty ledger.
"""

import hashlib
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass

from toolchain import proofenv

_MARKER = re.compile(
    r"^\(\* holdfast-solver-trust: (?P<export>\S+) at (?P<line>\d+):(?P<column>\d+); (?P<reason>.*?) \*\)\n"
    r"Axiom (?P<axiom>holdfast_solver_[A-Za-z0-9_]+) :",
    flags=re.MULTILINE,
)
_AXIOM = re.compile(r"^Axiom (\S+)", flags=re.MULTILINE)
_UNLEDGERED_ASSUMPTION = re.compile(
    r"^\s*(?:Parameter|Parameters|Variable|Variables|Hypothesis|Hypotheses|Conjecture|Axioms)\b",
    flags=re.MULTILINE,
)
_REWRITE_SYMBOL = re.compile(r"^\s*Symbol(?:s)?\b", flags=re.MULTILINE)
_PROOF_BYPASS = re.compile(r"\b(?:Admitted|admit)\s*\.")
_KERNEL_BYPASS = re.compile(
    r"\b(?:Unset\s+(?:Guard|Positivity|Universe)\s+Checking"
    r"|Unset\s+Strict\s+Universe\s+Declaration"
    r"|Set\s+Type\s+in\s+Type"
    r"|Set\s+Universe\s+Checking\s+Off"
    r"|Set\s+Allow\s+Rewrite\s+Rules"
    r"|Rewrite\s+Rule"
    r"|enable_rewrite_rules"
    r"|Admit\s+Obligations"
    r"|Bypass_check"
    r"|bypass_check"
    r"|Declare\s+ML\s+Module"
    r"|Unsafe)\b"
)
_ASSUMPTION_NAME = re.compile(r"^(?P<name>[A-Za-z_][A-Za-z0-9_'.]*) :")
_MINIMUM_PROVER_VERSION = (9, 3, 1)
_PROHIBITED_PROVER_FLAGS: frozenset[str] = frozenset({
    "-allow-rewrite-rules",
    "--allow-rewrite-rules",
    "-type-in-type",
    "--type-in-type",
    "-impredicative-set",
    "--impredicative-set",
    "-bypass-qed",
    "--bypass-qed",
    "-admit",
    "--admit",
    "-norec",
    "--norec",
})
_COMPILER_MODE_FLAGS: frozenset[str] = frozenset({
    "-bytecode-compiler",
    "--bytecode-compiler",
    "-native-compiler",
    "--native-compiler",
})

STATEMENT_AUDIT_MARKER = "holdfast_audit_statements_begin"
STATEMENT_AUDIT_TYPE = "holdfast_audit_statements_marker"

_KERNEL_PROFILE_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "bytecode/native kernel cast or native_compute",
        re.compile(r"\b(?:vm_cast_no_check|native_cast_no_check|native_compute)\b"),
    ),
    (
        "universe or sort polymorphism",
        re.compile(
            r"(?m)^(?:[ \t]*(?:\#\[[^\]]*\]|(?:Local|Global|Export)\b))*"
            r"[ \t]*(?:Polymorphic|Cumulative|NonCumulative)\b"
            r"|\#\[[^\]]*\buniverses\s*\(\s*polymorphic\b"
        ),
    ),
    (
        "SProp or Universe Polymorphism",
        re.compile(r"\bSProp\b|\bUniverse\s+Polymorphism\b"),
    ),
    (
        "primitive type or Register directive",
        re.compile(
            r"(?m)^(?:[ \t]*(?:\#\[[^\]]*\]|(?:Local|Global|Export|Polymorphic)\b))*"
            r"[ \t]*(?:Primitive|Register)\b"
        ),
    ),
    (
        "module type functor/subtyping",
        re.compile(
            r"(?m)^(?:[ \t]*(?:\#\[[^\]]*\]|(?:Local|Global|Export)\b))*"
            r"[ \t]*Module\s+Type\b"
        ),
    ),
)
_COFIX_RULE = (
    "coinductive/cofixpoint guard-checker surface",
    re.compile(r"\b(?:CoFixpoint|CoInductive|cofix)\b"),
)
_STATEMENT_MARKER_RE = re.compile(
    rf"(?m)^(?:[A-Za-z0-9_.']+\.)?{STATEMENT_AUDIT_MARKER}\s*\r?\n"
    rf"\s+:\s+(?:[A-Za-z0-9_.']+\.)?{STATEMENT_AUDIT_TYPE}\s*$"
)
_CHECK_BLOCK_RE = re.compile(r"(?m)^@?[A-Za-z_][A-Za-z0-9_.']*\r?\n\s+:\s")

_REQUIRED_TCB_PACKAGES: tuple[str, ...] = (
    "rocq-core",
    "rocq-runtime",
    "ocaml-base-compiler",
    "zarith",
    "conf-gmp",
)


def check_prover_flags(argv: Sequence[str]) -> None:
    """Refuse soundness-weakening CLI flags passed to ``rocq`` or ``rocqchk``."""
    args = list(argv)
    for idx, arg in enumerate(args):
        normalized, sep, value = arg.partition("=")
        if normalized in _PROHIBITED_PROVER_FLAGS:
            raise ValueError(f"prohibited Rocq kernel-weakening flag: {arg}")
        if normalized in _COMPILER_MODE_FLAGS:
            mode = value if sep else (args[idx + 1] if idx + 1 < len(args) else "")
            if mode != "no":
                raise ValueError(f"prohibited Rocq compiler-mode flag: {arg} {mode}".strip())


_ROCQ_OUTER_RE = re.compile(r'\(\*|"')
_ROCQ_COMMENT_RE = re.compile(r"\(\*|\*\)")
_ROCQ_STRING_RE = re.compile(r'""|"')
_REQUIRE_RE = re.compile(
    r"\b(?:From\s+\S+\s+)?Require\s+(?:(?:Import|Export)\s+)?([^.;]+)\."
)


def _strip_rocq_scan(text: str, *, strip_strings: bool, both: bool = False) -> tuple[str, str]:
    """Strip nested Rocq comments and optional string literals using compiled regexes."""
    out_comments: list[str] = []
    out_both: list[str] = [] if both else out_comments
    pos = 0
    n = len(text)
    while pos < n:
        match = _ROCQ_OUTER_RE.search(text, pos)
        if match is None:
            tail = text[pos:]
            out_comments.append(tail)
            if both:
                out_both.append(tail)
            break
        start = match.start()
        if start > pos:
            chunk = text[pos:start]
            out_comments.append(chunk)
            if both:
                out_both.append(chunk)
        marker = match.group(0)
        pos = match.end()
        if marker == "(*":
            depth = 1
            c_start = pos
            while depth > 0:
                cm = _ROCQ_COMMENT_RE.search(text, pos)
                if cm is None:
                    pos = n
                    break
                pos = cm.end()
                depth += 1 if cm.group(0) == "(*" else -1
            newlines = text[c_start:pos].count("\n")
            nl = "\n" * newlines if newlines else ""
            if both:
                out_comments.append(nl)
                out_both.append(f" {nl}" if depth == 0 else nl)
            else:
                out_comments.append(f" {nl}" if strip_strings and depth == 0 else nl)
        else:
            s_start = start
            while True:
                sm = _ROCQ_STRING_RE.search(text, pos)
                if sm is None:
                    pos = n
                    break
                pos = sm.end()
                if sm.group(0) == '"':
                    break
            seg = text[s_start:pos]
            if both:
                out_comments.append(seg)
                nl_s = "\n" * seg.count("\n")
                out_both.append(f" {nl_s}" if nl_s else " ")
            elif strip_strings:
                nl_s = "\n" * seg.count("\n")
                out_comments.append(f" {nl_s}" if nl_s else " ")
            else:
                out_comments.append(seg)
    comments_str = "".join(out_comments)
    return (comments_str, "".join(out_both)) if both else (comments_str, comments_str)


def strip_rocq_comments(text: str, *, strip_strings: bool = False) -> str:
    """Remove nested Rocq ``(* ... *)`` comments (and optionally string contents) preserving newlines."""
    return _strip_rocq_scan(text, strip_strings=strip_strings)[0]


def unit_imports(gallina: str) -> tuple[str, ...]:
    """Return distinct Require targets in source order, ignoring comments and strings."""
    stripped = strip_rocq_comments(gallina, strip_strings=True)
    return tuple(dict.fromkeys(token for match in _REQUIRE_RE.finditer(stripped) for token in match[1].split()))


def _check_profile_stripped(stripped: str, *, allow_cofixpoint: bool = False) -> None:
    rules = _KERNEL_PROFILE_RULES if allow_cofixpoint else (*_KERNEL_PROFILE_RULES, _COFIX_RULE)
    for label, pattern in rules:
        if (found := pattern.search(stripped)) is not None:
            raise ValueError(
                f"Gallina uses {label} ({found.group(0).strip()!r}), which is excluded from the minimal CIC profile"
            )


def check_kernel_profile(gallina: str, *, allow_cofixpoint: bool = False) -> None:
    """Enforce HoldFast's minimal CIC kernel-feature profile on Gallina sources."""
    _check_profile_stripped(
        strip_rocq_comments(gallina, strip_strings=True), allow_cofixpoint=allow_cofixpoint,
    )


def check_prover_version(version_output: str, *, locked: bool = False) -> tuple[int, int, int]:
    """Require the guard-checker fixes and, for locked replay, the exact proof switch release."""
    match = re.search(r"\bversion\s+(\S+)", version_output)
    if match is None or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", match[1]):
        raise ValueError(f"could not parse Rocq prover version from {version_output!r}")
    version = match[1]
    major, minor, patch = map(int, version.split("."))
    if (major, minor, patch) < _MINIMUM_PROVER_VERSION:
        minimum = ".".join(map(str, _MINIMUM_PROVER_VERSION))
        raise ValueError(f"Rocq prover {version} is below minimum sound version {minimum}")
    if locked and version != proofenv.ROCQ_VERSION:
        raise ValueError(f"Rocq prover {version} differs from the locked version {proofenv.ROCQ_VERSION}")
    return major, minor, patch


def math_exports(gallina: str) -> list[str]:
    """List mathematical declarations and erased assertion witnesses for the kernel audit."""
    pattern = (r"^Definition (holdfast(?:_m[0-9a-f]+(?:_[0-9a-f]+)?)?_"
               r"(?:d[0-9]+_[A-Za-z_][A-Za-z0-9_]*|assert_\d+_\d+_\d+))\s*(?:\(|:)")
    return [match[1] for match in re.finditer(pattern, gallina, flags=re.MULTILINE)]


def word_exports(gallina: str) -> list[str]:
    """List the source-positioned word-equation witnesses in a standalone unit."""
    return [match[1] for match in re.finditer(r"^Lemma (holdfast_word_[0-9]+_[0-9]+_[0-9]+) :", gallina, re.MULTILINE)]


@dataclass(frozen=True)
class TrustedObligation:
    """One obligation the kernel sees only as an assumption."""

    export: str
    axiom: str
    line: int
    column: int
    reason: str

    def as_json(self) -> dict[str, object]:
        return {"export": self.export, "axiom": self.axiom, "line": self.line,
                "column": self.column, "reason": self.reason}


def ledger(gallina: str) -> tuple[TrustedObligation, ...]:
    """Read marked solver-trust axioms from Gallina. Refuse unmarked axioms, other assumptions
    (Parameter, Conjecture), admissions, guard bypasses and unsupported CIC features.
    """
    stripped, stripped_no_strings = _strip_rocq_scan(gallina, strip_strings=False, both=True)
    _check_profile_stripped(stripped_no_strings)
    if (assumption := _UNLEDGERED_ASSUMPTION.search(stripped)) is not None:
        raise ValueError(f"emitted Gallina declares prohibited assumption keyword: {assumption.group(0).strip()}")
    if (bypass := _PROOF_BYPASS.search(stripped)) is not None:
        raise ValueError(f"emitted Gallina contains prohibited proof bypass: {bypass.group(0).strip()}")
    if (directive := _KERNEL_BYPASS.search(stripped)) is not None:
        raise ValueError(f"emitted Gallina contains prohibited kernel-bypass directive: {directive.group(0).strip()}")
    if (sym := _REWRITE_SYMBOL.search(stripped)) is not None:
        raise ValueError(f"emitted Gallina contains prohibited rewrite-rule symbol declaration: {sym.group(0).strip()}")
    entries = tuple(
        TrustedObligation(match["export"], match["axiom"], int(match["line"]),
                          int(match["column"]), match["reason"])
        for match in _MARKER.finditer(gallina)
    )
    declared = _AXIOM.findall(stripped)
    marked = [entry.axiom for entry in entries]
    if sorted(declared) != sorted(marked) or len(set(marked)) != len(marked):
        unmarked = sorted(set(declared) - set(marked))
        raise ValueError(f"emitted Gallina declares unledgered or duplicate axioms: {unmarked or marked}")
    for entry in entries:
        if entry.axiom != f"holdfast_solver_{entry.export}":
            raise ValueError(f"solver-trust axiom {entry.axiom} does not name its export {entry.export}")
    return entries


def audit(output: str, audited: int, module: str,
          entries: tuple[TrustedObligation, ...]) -> list[str]:
    """Return sorted ledger axioms reported by Print Assumptions for audited exports.
    Refuse extra assumptions, missing reports and axioms used by no export.
    """
    allowed = {f"{module}.{entry.axiom}": f"{module}.{entry.axiom}" for entry in entries}
    return _finish_audit(_audit_names(output, audited, allowed), set(allowed))


def audit_linked(reports: Sequence[tuple[str, int]], axioms: Sequence[str]) -> list[str]:
    """Resolve the Rocq audit's qualified axiom names inside the exact linked closure."""
    allowed: dict[str, str] = {}
    for qualified in axioms:
        _, module, axiom = qualified.rsplit(".", 2)
        for name in (qualified, f"{module}.{axiom}"):
            if name in allowed and allowed[name] != qualified:
                raise ValueError(f"ambiguous linked assumption name: {name}")
            allowed[name] = qualified
    reported: set[str] = set()
    for output, audited in reports:
        reported.update(_audit_names(output, audited, allowed))
    return _finish_audit(reported, set(axioms))


def _audit_names(output: str, audited: int, allowed: Mapping[str, str]) -> set[str]:
    lines = [line.rstrip() for line in output.splitlines() if line.strip()]
    reports = sum(1 for line in lines if line in {"Closed under the global context", "Axioms:"})
    if reports != audited:
        raise ValueError(f"expected {audited} assumption reports, found {reports}")
    reported: set[str] = set()
    in_axioms = False
    has_axiom = False
    for line in lines:
        if line in {"Closed under the global context", "Axioms:"}:
            if in_axioms and not has_axiom:
                raise ValueError("empty or malformed kernel assumption report")
            in_axioms = line == "Axioms:"
            has_axiom = False
            continue
        if line[0].isspace():
            if not in_axioms or not has_axiom:
                raise ValueError("unexpected kernel assumption continuation")
            continue
        match = _ASSUMPTION_NAME.match(line)
        if match is None or not in_axioms:
            raise ValueError("unsupported kernel assumption report")
        name = match["name"]
        if name not in allowed:
            raise ValueError(f"exports depend on an unledgered assumption: {name}")
        reported.add(allowed[name])
        has_axiom = True
    if in_axioms and not has_axiom:
        raise ValueError("empty or malformed kernel assumption report")
    return reported


def _finish_audit(reported: set[str], expected: set[str]) -> list[str]:
    missing = expected - reported
    if missing:
        raise ValueError(f"ledger axioms not reported by any export: {sorted(missing)}")
    return sorted(reported)


def audit_rocqchk_context(output: str, allowed_axioms: Sequence[str] = ()) -> list[str]:
    """Verify ``rocqchk -silent -o`` CONTEXT SUMMARY reports sound theory and exact axioms."""
    lines = [line.rstrip() for line in output.splitlines()]
    try:
        start = next(i for i, line in enumerate(lines) if line.strip() == "CONTEXT SUMMARY")
    except StopIteration as err:
        raise ValueError("rocqchk output omitted CONTEXT SUMMARY") from err
    idx = start + 1
    while idx < len(lines) and not lines[idx].strip():
        idx += 1
    if idx >= len(lines) or lines[idx].strip() != "===============":
        raise ValueError("malformed rocqchk CONTEXT SUMMARY header")
    idx += 1
    if any(line.strip() == "CONTEXT SUMMARY" for line in lines[idx:]):
        raise ValueError("rocqchk output contains multiple CONTEXT SUMMARY blocks")

    bullets: list[tuple[str, str, list[str]]] = []
    current: tuple[str, str, list[str]] | None = None
    for line in lines[idx:]:
        if not line.strip():
            continue
        if line.startswith("* "):
            header, sep, inline_val = line[2:].partition(":")
            if not sep:
                raise ValueError(f"malformed rocqchk context bullet: {line!r}")
            current = (header.strip(), inline_val.strip(), [])
            bullets.append(current)
            continue
        if line[0].isspace() and current is not None:
            current[2].append(line.strip())
            continue
        raise ValueError(f"unexpected line in rocqchk CONTEXT SUMMARY: {line!r}")

    theories = [inline for head, inline, items in bullets if head == "Theory" and not items]
    if set(theories) != {"Set is predicative", "Rewrite rules are not allowed"} or len(theories) != 2:
        raise ValueError(f"unexpected rocqchk theory summary: {theories!r}")

    by_header: dict[str, tuple[str, list[str]]] = {}
    for head, inline, items in bullets:
        if head == "Theory":
            continue
        if head in by_header:
            raise ValueError(f"duplicate rocqchk context bullet: {head}")
        by_header[head] = (inline, items)

    for required_none in (
        "Constants/Inductives relying on type-in-type",
        "Constants/Inductives relying on unsafe (co)fixpoints",
        "Inductives whose positivity is assumed",
    ):
        entry = by_header.get(required_none)
        if entry is None or entry != ("<none>", []):
            raise ValueError(f"rocqchk reported unsafe kernel dependency in {required_none!r}: {entry!r}")

    axioms_entry = by_header.get("Axioms")
    if axioms_entry is None:
        raise ValueError("rocqchk CONTEXT SUMMARY omitted Axioms bullet")
    inline_ax, item_ax = axioms_entry
    if inline_ax == "<none>" and not item_ax:
        reported: list[str] = []
    elif not inline_ax and item_ax:
        reported = item_ax
    else:
        raise ValueError(f"malformed rocqchk Axioms bullet: {axioms_entry!r}")

    expected_set = set(allowed_axioms)
    if set(reported) != expected_set:
        raise ValueError(
            f"rocqchk axioms {sorted(reported)!r} differ from allowed {sorted(expected_set)!r}"
        )
    return sorted(reported)


def build_audit_script(import_line: str, targets: Sequence[str]) -> str:
    """Emit a ``Set Printing All.`` assumption + canonical statement check script."""
    lines = [import_line.strip(), "Set Printing All."]
    lines.extend(f"Print Assumptions {target}." for target in targets)
    lines.append(f"Inductive {STATEMENT_AUDIT_TYPE} := {STATEMENT_AUDIT_MARKER}.")
    lines.append(f"Check {STATEMENT_AUDIT_MARKER}.")
    lines.extend(f"Check @{target}." for target in targets)
    return "\n".join(lines) + "\n"


def parse_full_audit(
    output: str,
    audited: int,
    module: str,
    entries: tuple[TrustedObligation, ...],
) -> tuple[list[str], str]:
    """Audit ``Print Assumptions`` and canonical ``Set Printing All`` ``Check`` output."""
    matches = list(_STATEMENT_MARKER_RE.finditer(output))
    if len(matches) != 1:
        raise ValueError(f"expected one {STATEMENT_AUDIT_MARKER} separator, found {len(matches)}")
    marker = matches[0]
    assumptions_part = output[:marker.start()]
    statements_part = output[marker.end():].lstrip("\r\n")
    reported_axioms = audit(assumptions_part, audited, module, entries)
    check_blocks = _CHECK_BLOCK_RE.findall(statements_part)
    if len(check_blocks) != audited:
        raise ValueError(
            f"expected {audited} canonical Set Printing All statement checks, found {len(check_blocks)}"
        )
    canonical_digest = hashlib.sha256(statements_part.encode("utf-8")).hexdigest()
    return reported_axioms, canonical_digest


def locked_runtime_tcb(lock_text: str) -> dict[str, str]:
    """Extract and validate pinned Rocq, OCaml, Zarith, and GMP versions from ``rocq.lock``."""
    tcb: dict[str, str] = {}
    for package in _REQUIRED_TCB_PACKAGES:
        versions = set(re.findall(r'"' + re.escape(package) + r'\.([^"\s]+)"', lock_text))
        if len(versions) != 1:
            raise ValueError(f"rocq.lock must pin one {package} version, found {sorted(versions)!r}")
        tcb[package] = versions.pop()
    for package in ("rocq-core", "rocq-runtime"):
        if tcb[package] != proofenv.ROCQ_VERSION:
            raise ValueError(f"rocq.lock pins {package} {tcb[package]}, expected {proofenv.ROCQ_VERSION}")
    if tcb["ocaml-base-compiler"] != proofenv.ROCQ_OCAML_VERSION:
        raise ValueError(
            f"rocq.lock pins ocaml-base-compiler {tcb['ocaml-base-compiler']}, expected {proofenv.ROCQ_OCAML_VERSION}"
        )
    return tcb


@dataclass(frozen=True)
class ProverAdvisory:
    """One tracked upstream prover soundness advisory and its enforced HoldFast control."""

    advisory_id: str
    source: str
    summary: str
    affected_feature: str
    mitigation: str
    lock_rocq_version: str


# Keep the review independent of the runtime selector in [proofenv](proofenv.py).
REVIEWED_ROCQ_VERSION = "9.3.1"
ROCQ_REGISTER_REVISION = "647c4bd3a9bd8d93b84813c6535b14fbd0f9af09"
ROCQ_REGISTER_SHA256 = "01b02c0c180563127d485103989ed861ba0881866400ff83666c30d2603bb935"
ROCQ_CRITICAL_BUG_REGISTER: tuple[ProverAdvisory, ...] = (
    ProverAdvisory(
        advisory_id="rocq-22382",
        source="https://github.com/rocq-prover/rocq/issues/22382",
        summary="CVE-2026-72705 guard-checker bug accepting False in Rocq 9.2.0",
        affected_feature="Fixpoint guard checker",
        mitigation="check_prover_version",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-9.3.1-guard",
        source=f"https://github.com/rocq-prover/rocq/blob/{ROCQ_REGISTER_REVISION}/dev/doc/critical-bugs.md#guard-condition",
        summary="Rocq 9.3.0 guard checks used incorrect environments (#22645, #22762, #22763)",
        affected_feature="Fixpoint guard checker",
        mitigation="check_prover_version",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-vm-native",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="VM conversion and OCaml identifier injection bugs (20260819, 20261027)",
        affected_feature="vm_cast_no_check / native_compute / bytecode-native compiler",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-sort-sprop-relevance",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="SProp, sort polymorphism, and irrelevant-to-relevant match bugs (20260302-4/7/8, 20260820-4)",
        affected_feature="SProp / sort polymorphism",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-univ-variance-subtyping",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="Universe polymorphism, variance inference, and let-in subtyping bugs (20260302-2, 20260820-2/5/6, 20261030)",
        affected_feature="Polymorphic / Cumulative / Universe Polymorphism",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-functor-strengthening",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="Aliased functor strengthening and delta-resolver bugs (20260228, 20260827)",
        affected_feature="Module Type functors",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-primitive-register",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="Primitive ints/arrays and Register Inline universe bugs (20260310, 20260910, 20261104)",
        affected_feature="Primitive / Register",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-cofix-guard",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="Nested mutual cofixpoint guard-checker bugs (20260820-7/8)",
        affected_feature="CoFixpoint / CoInductive / cofix",
        mitigation="check_kernel_profile",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
    ProverAdvisory(
        advisory_id="rocq-2026-checker-bypass",
        source="https://cr.yp.to/proofs/falseccp.html",
        summary="Checker flags or unsafe kernel theory bypassing independent verification",
        affected_feature="rocqchk -admit / -norec / type-in-type / rewrite rules",
        mitigation="audit_rocqchk_context",
        lock_rocq_version=REVIEWED_ROCQ_VERSION,
    ),
)


def verify_critical_bug_register(lock_text: str) -> list[str]:
    """Verify the locked runtime TCB and critical-bug register against ``rocq.lock``."""
    findings: list[str] = []
    try:
        tcb = locked_runtime_tcb(lock_text)
    except ValueError as err:
        return [f"tools/opam/rocq.lock: {err}"]
    if tcb["rocq-core"] != REVIEWED_ROCQ_VERSION:
        findings.append(f"Rocq {tcb['rocq-core']} needs a new critical-bug review (reviewed {REVIEWED_ROCQ_VERSION})")
    if not ROCQ_CRITICAL_BUG_REGISTER:
        findings.append("ROCQ_CRITICAL_BUG_REGISTER is empty")
    for advisory in ROCQ_CRITICAL_BUG_REGISTER:
        if advisory.lock_rocq_version != tcb["rocq-core"]:
            findings.append(
                f"{advisory.advisory_id}: targets Rocq {advisory.lock_rocq_version}, "
                f"but rocq.lock pins {tcb['rocq-core']}"
            )
        fn = globals().get(advisory.mitigation)
        if not callable(fn):
            findings.append(f"{advisory.advisory_id}: unknown mitigation {advisory.mitigation!r}")
    return findings
