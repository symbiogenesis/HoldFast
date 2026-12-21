# SPDX-License-Identifier: Apache-2.0
"""Qualify the [rain gauge binding](../../docs/language/application-profile.md#rain-gauge-application)."""

import json
import os
import shutil
import subprocess
import time
from pathlib import Path
from tempfile import TemporaryDirectory

from toolchain import (
    elaborate,
    node_runtime,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import canonical_bytes, unique_object
from toolchain.source_file import check_destination, ensure_unchanged, read_source

TOOLS = Path(__file__).resolve().parents[1]
FIXTURES = TOOLS / "tests" / "fixtures"
HEADERS = {
    "node_api.h": "2d4560831e525b47b060ec8a0864ab73993df9e20215ce9f0fe7b24cd31af32a",
    "node_api_types.h": "088766b3cf1f0cd9b292c361ad30f7a04e7cc6db35a20ca52c572c1adf9635e7",
    "js_native_api.h": "624b39a85f0fe332f7cc1eb537e98f0e119be8503c742265fef6bdd53893adc8",
    "js_native_api_types.h": "c63d227f42878411e2a291ce81e0adf83ce57b81c0ea806740108b979b741156",
}
SOURCES = (
    FIXTURES / "rain.hf", FIXTURES / "rain_abi.c", FIXTURES / "rain_reference.mts",
    FIXTURES / "rain_trial.mts", TOOLS / "toolchain" / "rain_host.mts",
    TOOLS / "toolchain" / "rain_binding.c", TOOLS / "rocq" / "rain_binding.v",
    TOOLS / "rocq" / "rain_classification.v", Path(__file__), Path(sync_lowering.__file__),
)
FLAGS = ("-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared", "-DNAPI_VERSION=10", "-DRAIN_NODE")
TRUST = {
    "Node.js": "Node-API 10, single JavaScript executor, V8 references, exceptions, HTTP transport",
    "SQLite": "3.54.1 statement atomicity, constraints and local file persistence",
    "hosted-runtime": "C11 adapter, TypeScript host, exclusive database writer and explicit close",
    "native-tools": "LP64 C compiler, loader, libc allocation and linked system libraries",
}
THEOREMS = (
    "HoldFast_Rain.holdfast_d3_ValidRain_ensures_0",
    "HoldFast_Rain.holdfast_d5_RainBand_ensures_0",
    "rain_classification.valid_rain_iff",
    "rain_classification.rain_band_classification",
    "RainQueue.close_during_call",
    "RainQueue.expired_after_reuse",
    "RainQueue.allocation_failure",
    "RainQueue.rejected_result",
    "RainQueue.full_queue",
    "RainQueue.publish_preserves",
    "RainQueue.fifo_append",
)
PHASES = ("faults", "fresh", "restart")
MEASUREMENT = (FIXTURES / "rain_measure.mts", TOOLS / "toolchain/rain_measurement.py")
MAINTENANCE = (
    TOOLS / "toolchain/rain_maintenance.py", TOOLS / "toolchain/rain_measurement.py", FIXTURES / "rain_maintenance.mts",
    FIXTURES / "rain_watch.mts", FIXTURES / "rain_store_v1.mts", FIXTURES / "rain_store_v2.mts",
)


def checked_source(inputs: dict[str, bytes]) -> sync_lowering.LoweredModule:
    source = inputs["rain.hf"]
    with parser.cached_build(TOOLS.parent) as compiler:
        tree = parser.parse_source(compiler, source, surface=True)
    checked = elaborate.elaborate(source, tree)
    model = inputs["rain_binding.v"].decode()
    classification = inputs["rain_classification.v"].decode()
    for unit in (checked.gallina, model, classification):
        solver_ledger.check_kernel_profile(unit)
        if solver_ledger.ledger(unit):
            raise ValueError("rain gauge source contains a trusted solver obligation")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("Rain.v", checked.gallina.encode()), ("RainBinding.v", model.encode()),
         ("rain_classification.v", classification.encode())],
        audit_imports=("Rain", "RainBinding", "rain_classification"), theorem_refs=THEOREMS,
        module_name="HoldFast_Rain", prefix="holdfast-rain-",
    )
    if axioms:
        raise ValueError(f"unapproved assumptions in rain gauge proof: {axioms}")
    lowered = sync_lowering.lower_module(source, tree, checked=checked)
    if any(name in lowered.c_source for name in ("Nat", "BigInt", "bigint")):
        raise ValueError("mathematical representation leaked into the native ABI")
    return lowered


def run_bounded(lowered: sync_lowering.LoweredModule, driver: bytes) -> str:
    report = sync_lowering.verify_lowered_c(lowered, driver.decode())
    if report["stdout"] != "65536 inputs, 9 widths\n":
        raise ValueError("unexpected outcome from the bounded rain gauge driver")
    return str(report["stdout"]).strip()


def check_receipt(retained: bytes, current: dict[str, object]) -> None:
    previous = json.loads(retained, object_pairs_hook=unique_object)
    if not isinstance(previous, dict) or previous.get("trust") != TRUST:
        raise ValueError("unapproved rain binding assumptions")
    if canonical_bytes(previous) != canonical_bytes(current):
        raise ValueError("stale rain binding receipt")


def _run(command: list[str], directory: Path) -> str:
    result = subprocess.run(command, cwd=directory, timeout=60, text=True, capture_output=True,
                            check=False, env={"PATH": os.environ["PATH"], "LC_ALL": "C.UTF-8"})
    if result.returncode:
        raise ValueError(f"{command[0]} failed ({result.returncode}): {result.stderr.strip()}")
    return result.stdout.strip()


def _build(directory: Path, compiler: Path, lowered: sync_lowering.LoweredModule) -> dict[str, str]:
    unit = "\n".join((
        lowered.c_source, (directory / "tests/fixtures/rain_abi.c").read_text(encoding="utf-8"),
        (directory / "toolchain/rain_binding.c").read_text(encoding="utf-8"),
    ))
    (directory / "rain.c").write_text(unit, encoding="utf-8")
    products: dict[str, str] = {}
    for target, extra in (("application.node", []), ("faults.node", ["-DRAIN_TEST"])):
        _run([str(compiler), *FLAGS, *extra, "-Iheaders", "rain.c", "-o", target], directory)
        imports = _run(["nm", "-D", "--undefined-only", target], directory)
        if any(symbol in imports.lower() for symbol in ("bigint", "gmp", "mpfr")):
            raise ValueError("native rain binding imports arbitrary-precision arithmetic")
        products[target] = file_sha256(directory / target)
    return products


def qualify(
    node: Path, *, check: Path | None = None, output: Path | None = None, measure: Path | None = None,
    maintenance: Path | None = None,
) -> tuple[dict[str, object], dict[str, object] | None]:
    node = node_runtime.require(node)
    found = shutil.which("cc")
    if found is None:
        raise ValueError("rain gauge qualification requires a C11 compiler")
    compiler = Path(found).resolve()
    headers = node.parent.parent / "include" / "node"
    if measure and maintenance:
        raise ValueError("run the rain maintenance and paired HTTP workloads separately")
    measurement_files = MAINTENANCE if maintenance else MEASUREMENT
    samples = measure or maintenance
    for destination in (output, samples):
        if destination is not None:
            for path in (node, compiler, *SOURCES, *MAINTENANCE, *MEASUREMENT, *(headers / name for name in HEADERS)):
                check_destination(path, destination)
    if samples is not None:
        for receipt in (check, output):
            if receipt is not None and (receipt.exists() or receipt.resolve() == samples.resolve()):
                check_destination(receipt, samples)
    previous = read_source(check, max_bytes=65536) if check is not None else None
    if previous is not None and len(previous.data) > 65536:
        raise ValueError("rain gauge receipt exceeds 64 KiB")
    sources = [read_source(path, max_bytes=1 << 20) for path in SOURCES]
    extra = [read_source(path, max_bytes=1 << 20) for path in measurement_files] if samples else []
    if any(len(source.data) > 1 << 20 for source in (*sources, *extra)):
        raise ValueError("rain gauge qualification input exceeds 1 MiB")
    work = proofenv.lane_root(proofenv.lane_of(TOOLS.parent))
    storage = proofenv.filesystem(work)
    if not storage or storage in proofenv.VOLATILE_FILESYSTEMS:
        raise ValueError("rain gauge recovery requires persistent SQLite storage")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="holdfast-hosted-rain-", dir=work) as tmp:
        directory = Path(tmp)
        for source in (*sources, *extra):
            target = directory / source.path.relative_to(TOOLS)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.data)
        (directory / "headers").mkdir()
        for name, digest in HEADERS.items():
            header = (headers / name).read_bytes()
            if sha256_bytes(header) != digest:
                raise ValueError(f"unexpected Node-API header {name}")
            (directory / "headers" / name).write_bytes(header)
        inputs = {source.path.name: source.data for source in sources}
        started = time.monotonic_ns()
        lowered = checked_source(inputs)
        proved = time.monotonic_ns()
        products = _build(directory, compiler, lowered)
        built = time.monotonic_ns()
        report: dict[str, object] = {
            "schema": 1, "accepted": True, "policy": "Safe", "endpoint": "source and host execution",
            "node": node_runtime.VERSION, "node_sha256": node_runtime.LINUX_ARM64_SHA256,
            "headers": HEADERS, "trust": TRUST, "kernel_assumptions": [], "theorems": THEOREMS,
            "sqlite_filesystem": storage,
            "sources": {s.path.name: sha256_bytes(s.data) for s in sources},
            "compiler": _run([str(compiler), "--version"], directory).splitlines()[0],
            "compiler_sha256": file_sha256(compiler), "flags": FLAGS,
            "products": products, "lowering": lowered.receipt,
            "bounded": run_bounded(lowered, inputs["rain_abi.c"]), "phases": PHASES,
            "observations": {
                "hosted_inputs": 65536, "queue_limit": 4, "peak_queue_payload_bytes": 80,
                "peak_queue_backing_bytes": 120, "rows_per_store_after_restart": 10,
            },
        }
        if previous:
            check_receipt(previous.data, report)
        for phase in PHASES:
            addon = "faults.node" if phase == "faults" else "application.node"
            if file_sha256(directory / addon) != products[addon]:
                raise ValueError("changed native rain binding")
            observation = _run([
                str(node), "--experimental-strip-types", "--expose-gc", "--no-warnings",
                "tests/fixtures/rain_trial.mts", str(directory / addon), phase,
            ], directory)
            if observation != f"rain {phase} passed":
                raise ValueError(f"missing {phase} rain gauge observations")
        results = None
        if measure is not None:
            from toolchain import rain_measurement

            results = rain_measurement.measure(node, directory, report)
        if maintenance is not None:
            from toolchain import rain_maintenance

            results = rain_maintenance.compare(node, directory, report, products["application.node"], extra)
            results["preparation_ns"] = {"checked_source": proved - started, "build_both_addons": built - proved}
        for source in (*sources, *extra):
            ensure_unchanged(source)
        if previous:
            ensure_unchanged(previous)
        node_runtime.require(node)
        return report, results
