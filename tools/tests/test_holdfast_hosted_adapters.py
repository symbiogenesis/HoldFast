# SPDX-License-Identifier: Apache-2.0
"""Exercise generated hosted adapters with checked sources and independent rejection cases."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import check_source, hosted, hosted_scan, rocq_cache, solver_ledger, sync_lowering


def _refusals() -> None:
    for render in (
        lambda: hosted.decimal_driver("Read;bad", 1),
        lambda: hosted.decimal_driver("Read", 0),
        lambda: hosted.decimal_driver("Read", 1, bits=8, reject=256),
        lambda: hosted.span_export("Write", spans=0, writable=True),
        lambda: hosted.span_export("Write", spans=1, output_index=1),
        lambda: hosted.span_export("Read", ("Nat",)),
        lambda: hosted.truth_table_driver((("Read", 17),)),
        lambda: hosted.protocol_driver("Store", (("set", (33,)),), fields=1, steps=1),
    ):
        with raises(ValueError):
            render()


def _proofs() -> None:
    source = b"""module Flag_Test;
public bool Agree(bool a, bool b) => (a && b) == (b && a);
public bool Empty() => true;
public bool Identity(Nat x) => x == x;
"""
    checked = check_source(source)
    properties = ("Agree", "Empty")
    for names in ((), ("Agree", "Agree"), ("Absent",), ("Identity",)):
        with raises(ValueError):
            hosted.boolean_proofs(checked, names, source_unit="Flags", proof_module="Verified")
    proof = hosted.boolean_proofs(checked, properties, source_unit="Flags", proof_module="Verified")
    solver_ledger.check_kernel_profile(proof)

    def replay(content: bytes) -> None:
        translated = check_source(content).translation.gallina
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("Flags.v", translated.encode()), ("Tests.v", proof.encode())],
            audit_imports=("Tests",), theorem_refs=[f"Verified.{name}" for name in properties],
            module_name="Verified", use_cache=False,
        )
        ensure(not axioms, "property replay imported an assumption")

    replay(source)
    with raises(RuntimeError) as failed:
        replay(source.replace(b"b && a", b"b || a"))
    ensure("Tests.v" in str(failed.exception), "counterexample did not fail in the generated proof")


def _predicates() -> None:
    source = b"""module Policy;
public const Nat Radix = 18_446_744_073_709_551_616;
public bool RoundTrip(Nat x, Nat y) =>
    x >= Radix || ((x + y * Radix) % Radix == x && (x + y * Radix) / Radix == y);
public bool Compare(bool skip, Nat x, Nat y) =>
    skip || (x <= y) == !(y < x);
public bool Remainder(Nat x, Nat y) => y == 0 || x % y < y;
public bool Multiple(Nat x, Nat y) => y == 0 || x == (x / y) * y + x % y;
public bool Threshold(Nat x) => x < 3 || x >= 3;
public Nat Echo(Nat x) => x;
"""
    names = ("RoundTrip", "Compare", "Remainder", "Multiple", "Threshold")
    checked = check_source(source)
    for props, cases in (
        ((), {}), (("Echo",), {}), (("Compare",), {"Compare": (1, 0, 0)}),
        (names, {"Threshold": (65,)}), (names, {"Threshold": ()}), (names, {"Missing": ()}),
        (names, {"Remainder": (64, 64)}), (names, {"Threshold": (False,)}),
    ):
        with raises(ValueError):
            hosted.predicate_proofs(checked, props, source_unit="PolicySource", proof_module="All", cases=cases)
    proof = hosted.predicate_proofs(checked, names, source_unit="PolicySource", proof_module="All",
                                    cases={"Threshold": (3,)})
    solver_ledger.check_kernel_profile(proof)

    def replay(content: bytes) -> None:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("PolicySource.v", check_source(content).translation.gallina.encode()), ("Laws.v", proof.encode())],
            audit_imports=("Laws",), theorem_refs=[f"All.{name}" for name in names],
            module_name="All", use_cache=False,
        )
        ensure(not axioms, "predicate imported an assumption")

    replay(source)
    with raises(RuntimeError) as failed:
        replay(source.replace(b"x >= 3", b"x <= 1000000"))
    ensure("Laws.v" in str(failed.exception), "a false unbounded tail escaped the case split")


def _ordered_scan() -> None:
    source = b"""module Trial;

public bool Valid(Nat p, Nat maximum) => true;
public bool Ordered(Nat x, Nat y) => x <= y;
public bool Accept(Nat p, Nat maximum, Nat limit) => p <= limit;
public bool Clear(Nat p, Nat maximum, Nat x) => x <= p;
public Nat Next(Nat p, Nat maximum, Nat x)
{
    if (p < x) { return x; } else { return p; }
}
public bool Progress(Nat p, Nat maximum, Nat x) =>
    !Valid(p, maximum) || (p <= Next(p, maximum, x) && Valid(Next(p, maximum, x), maximum)
        && Clear(Next(p, maximum, x), maximum, x));
public bool Minimal(Nat p, Nat maximum, Nat x, Nat q) =>
    !Valid(p, maximum) || !(p <= q) || !Valid(q, maximum) || !Clear(q, maximum, x) || Next(p, maximum, x) <= q;
public bool Stable(Nat p, Nat maximum, Nat x, Nat y) =>
    !Valid(p, maximum) || !Ordered(x, y) || !Clear(p, maximum, x) || Clear(Next(p, maximum, y), maximum, x);
public bool Down(Nat p, Nat maximum, Nat limit, Nat q) =>
    !Valid(p, maximum) || !(p <= q) || !Accept(q, maximum, limit) || Accept(p, maximum, limit);
"""
    names = ("Progress", "Minimal", "Stable", "Down")

    def replay(content: bytes, step: str) -> None:
        checked = check_source(content)
        general = hosted_scan.ordered_scan(
            checked, source_unit="ScanSource", property_unit="Laws", property_module="Facts",
            proof_module="ScanProof", step=step,
        )
        solver_ledger.check_kernel_profile(general)
        laws = hosted.predicate_proofs(checked, names, source_unit="ScanSource", proof_module="Facts")
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("ScanSource.v", checked.translation.gallina.encode()), ("Laws.v", laws.encode()),
             ("Scan.v", general.encode())], audit_imports=("Laws", "Scan"),
            theorem_refs=[*(f"Facts.{name}" for name in names), "ScanProof.scan_spec", "ScanProof.fit_exists"],
            module_name="ScanProof", use_cache=False,
        )
        ensure(not axioms, "ordered scan imported an assumption")

    with raises(ValueError):
        replay(source, "Valid")
    replay(source, "Next")
    with raises(RuntimeError) as failed:
        replay(source + b"public Nat Other(Nat p, Nat m, Nat x) => p;", "Other")
    ensure("Scan.v" in str(failed.exception), "the induction must reference the actual transition")


def _native() -> None:
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        source = directory / "Entry.hf"
        source.write_bytes(b"""module Entry;
public u32 Pick(u32 a, u32 b) => a;
public u8 Both(bool a, bool b)
{
    if (a && !b) { return 1u8; } else { return 0u8; }
}
public usize Size(in Span<byte> x, ref Span<byte> y)
    ~> reads(x, y)
{
    if (x.CanRead && x.Length > 0usize && x[0usize] == 0u8)
    {
        return y.Length;
    }
    return 0usize;
}
public u64 Operation(u64 step) => 0u64;
public u64 Argument(u64 step, u64 column, u64 saved, u64 input) => input;
public bool Accept(u64 step, u64 observation, u64 input) => observation == input;
""")
        unit = directory / "entry.c"
        sync_lowering.lower_file(TOOLS.parent, source, output_c=unit)
        body = unit.read_bytes()
        binary = directory / "entry"

        def compile_adapter(adapter: str, *, fail: bool = False) -> None:
            unit.write_bytes(body + adapter.encode())
            built = subprocess.run(["cc", "-std=c11", "-O2", unit, "-o", binary],
                                   check=False, capture_output=True, timeout=30)
            ensure((built.returncode != 0) == fail, f"unexpected compiler result: {built.stderr!r}")

        def run(data: bytes, output: bytes = b"", *, fail: bool = False) -> None:
            result = subprocess.run([binary], input=data, check=False, capture_output=True, timeout=10)
            ensure((result.returncode != 0) == fail and result.stdout == output,
                   f"unexpected hosted response: {result!r}")

        compile_adapter(hosted.decimal_driver("Pick", 2, reject=99))
        run(b"0 1\r\n\t4294967295 2", b"0\n4294967295\n")
        for bad in (b"1\n", b"1 2 3", b"1 x", b"4294967296 0", b"-1 0", b"99 0", b"2 3\x00"):
            run(bad, fail=True)
        compile_adapter(hosted.decimal_driver("Pick", 2, bits=64), fail=True)
        compile_adapter(hosted.truth_table_driver((("Both", 2),)))
        run(b"", b"\0\0\1\0")
        compile_adapter(hosted.span_export("Size", spans=2, writable=True) + """
int main(void) {
    unsigned char data[3] = {0};
    return hf_Size(data, 1, 2) != 2 || hf_Size(data, ULONG_MAX, 2) != ULONG_MAX ||
           hf_Size(0, 0, 0) != ULONG_MAX;
}
""")
        run(b"")
        compile_adapter("""
typedef struct { unsigned char value; } Cell;
static unsigned char Put(Cell *cell, unsigned char value) { return cell->value = value; }
""" + hosted.protocol_driver("Cell", (("Put", (8,)),), fields=1, steps=2))
        run(b"255\n0\n", b"0\n0\n")
        run(b"256\n", fail=True)


def cases() -> list[Case]:
    return [
        Case("hosted entry shape and identifier refusals", _refusals),
        Case("hosted Boolean properties and false conjecture", _proofs, lane="toolchain"),
        Case("hosted natural predicates and unbounded tails", _predicates, lane="toolchain"),
        Case("ordered scans and mismatched transition", _ordered_scan, lane="toolchain"),
        Case("hosted decimal rows, Boolean tables and byte spans", _native, lane="toolchain"),
    ]
