# SPDX-License-Identifier: Apache-2.0
"""Reuse the frozen copy-service caller object in two local C11 links.

[Compiled caller trial](../../docs/assurance/workflow-contract.md#reusing-a-compiled-caller)
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from toolchain import (
    copy_service_trial,
    elaborate,
    gallina_module_name,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import file_sha256, sha256_bytes

_ABI = """#ifndef HOLDFAST_COPY_TRIAL_PUBLIC_ABI_H
#define HOLDFAST_COPY_TRIAL_PUBLIC_ABI_H
#include <stddef.h>
#include <stdint.h>

""" + copy_service_trial.COPY_SERVICE_ABI_CONSTANTS + """
typedef struct vos_copy_ring vos_copy_ring;
size_t vos_copy_payload_limit(uint32_t op);
int vos_copy_init_generation(vos_copy_ring *ring, uint32_t generation);
int vos_copy_submit(vos_copy_ring *ring, uint32_t generation, uint32_t request_id,
                    uint32_t op, const uint8_t *source, size_t extent,
                    size_t length, uint32_t *signal);
int vos_copy_take(vos_copy_ring *ring, uint8_t *destination, size_t capacity,
                  size_t *length, uint32_t *request_id);
vos_copy_ring *holdfast_copy_trial_storage(void);
#endif
"""
_ENTRY = """#include "q25bb-copy-client.c"

int main(void)
{
    static uint8_t arena[HOLDFAST_COPY_TRIAL_ARENA_BYTES];
    return holdfast_copy_trial(holdfast_copy_trial_storage(), arena);
}
"""
_STORAGE = """
vos_copy_ring *holdfast_copy_trial_storage(void)
{
    static vos_copy_ring ring;
    return &ring;
}
"""
_ABI_SYMBOLS = frozenset({
    "vos_copy_payload_limit", "vos_copy_init_generation", "vos_copy_submit", "vos_copy_take",
    "holdfast_copy_trial_storage",
})
_LABEL = re.compile(r"^\s*([0-9a-f]+) <([^>]+)>:$")
_RELOCATION = re.compile(r"\bR_\w+\s+(\w+)(?:[+-]0x[0-9a-f]+)?$")
_CALL = re.compile(r"\b(?:bl|callq?)\s+([0-9a-f]+) <([^>]+)>$")
_COMPILE = ("-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "-fno-lto")
_PACKAGE = "copy-service"
_MODULE = "Examples.CopyService"


def _execute(directory: Path, *command: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=directory, capture_output=True, text=True, check=False, timeout=60)


def _output(directory: Path, *command: str) -> str:
    result = _execute(directory, *command)
    if result.returncode:
        raise RuntimeError(f"{command[0]} failed ({result.returncode}): {result.stderr.strip()}")
    return result.stdout


def _checked_calls(directory: Path, objdump: str, caller: Path, image: Path) -> dict[str, list[int]]:
    relocations: dict[str, list[str]] = {}
    function = ""
    for line in _output(directory, objdump, "-dr", str(caller)).splitlines():
        if label := _LABEL.fullmatch(line):
            function = label[2]
        if function and (relocation := _RELOCATION.search(line)) and relocation[1] in _ABI_SYMBOLS:
            relocations.setdefault(function, []).append(relocation[1])
    if {name for calls in relocations.values() for name in calls} != _ABI_SYMBOLS:
        raise ValueError("the retained caller object does not reference the full trial ABI")

    addresses: dict[str, int] = {}
    observed: dict[str, list[str]] = {}
    targets: dict[str, list[int]] = {name: [] for name in sorted(_ABI_SYMBOLS)}
    function = ""
    for line in _output(directory, objdump, "-d", str(image)).splitlines():
        if label := _LABEL.fullmatch(line):
            function = label[2]
            if function in _ABI_SYMBOLS:
                addresses[function] = int(label[1], 16)
        if function in relocations and (call := _CALL.search(line)) and call[2] in targets:
            observed.setdefault(function, []).append(call[2])
            targets[call[2]].append(int(call[1], 16))
    if observed != relocations:
        raise ValueError("linked caller destinations differ from the retained object relocations")
    for name, sites in targets.items():
        if any(address != addresses.get(name) for address in sites):
            raise ValueError(f"linked caller destinations differ from the trial ABI for {name}")
    return targets


def _check_image_pin(image: Path, expected: str) -> None:
    if file_sha256(image) != expected:
        raise ValueError("linked image differs from the receipt subject")


def qualify(root: Path) -> dict[str, object]:
    """Cold-replay each variant and exercise the unchanged caller against both native links."""
    cc = shutil.which("cc")
    objdump = shutil.which("objdump")
    if cc is None or objdump is None:
        raise RuntimeError("the retained native caller trial requires cc and objdump")
    source = parser.read_source(root / copy_service_trial.COPY_SERVICE_EXAMPLE)
    original = b"u32 Generation,\n    u32 Produced,\n    u32 Consumed);"
    reordered = b"u32 Consumed,\n    u32 Produced,\n    u32 Generation);"
    if source.count(original) != 1:
        raise ValueError("the copy-service layout trial requires the original RingHeader fields")
    sources = {"original": source, "reordered": source.replace(original, reordered)}

    with tempfile.TemporaryDirectory(prefix="holdfast-retained-native-caller-") as tmp:
        directory = Path(tmp)
        caller_inputs = {"vos_copy_service.h": _ABI.encode("utf-8"), "caller.c": _ENTRY.encode("utf-8")}
        for fixture in (copy_service_trial.COPY_CLIENT_H, copy_service_trial.COPY_CLIENT_C):
            caller_inputs[fixture.name] = (root / fixture).read_bytes()
        for name, data in caller_inputs.items():
            (directory / name).write_bytes(data)
        caller_input_pins = {name: sha256_bytes(data) for name, data in caller_inputs.items()}
        caller = directory / "caller.o"
        _output(directory, cc, *_COMPILE, "-c", "caller.c", "-o", str(caller))
        caller_pin = file_sha256(caller)

        workspace = directory / "packages"
        selections: dict[str, tuple[Path, Path, bytes]] = {}
        for revision, source_bytes in sources.items():
            package = copy_service_trial._write_pkg(workspace, _PACKAGE, revision, {}, {_MODULE: "CopyService.hf"})
            source_path = package / "CopyService.hf"
            source_path.write_bytes(source_bytes)
            lock = directory / f"{revision}.lock"
            lock_receipt = packages.lock_package(root, workspace, _PACKAGE, revision, lock)
            lock_bytes = lock.read_bytes()
            if sha256_bytes(lock_bytes) != lock_receipt["lock_sha256"]:
                raise ValueError(f"provider {revision} lock changed after publication")
            selections[revision] = source_path, lock, lock_bytes

        providers: dict[str, dict[str, object]] = {}
        images: dict[str, tuple[Path, str]] = {}
        with parser.cached_build(root) as compiled:
            for name, (source_path, lock, lock_bytes) in selections.items():
                source_bytes = parser.read_source(source_path)
                if source_bytes != sources[name]:
                    raise ValueError(f"provider {name} HoldFast source differs from the frozen variant")
                packages.recheck_locked_inputs(root, workspace, lock, lock_bytes, compiled=compiled)
                parsed = parser.parse_source(compiled, source_bytes, surface=True)
                checked = elaborate.elaborate(source_bytes, parsed)
                proof = checked.gallina.encode("utf-8")
                module = gallina_module_name(checked.module)
                try:
                    assumptions, _, _ = rocq_cache.verify_gallina_units(
                        [("CopyService.v", proof)], audit_imports=("CopyService",),
                        theorem_refs=[f"{module}.{export}" for export in solver_ledger.math_exports(checked.gallina)],
                        module_name=module, audit_filename="AuditCopyService.v", use_cache=False,
                    )
                except subprocess.CalledProcessError as error:
                    raise ValueError(f"provider {name} failed cold Rocq replay: {error.stderr or error.stdout}") from error
                if assumptions:
                    raise ValueError(f"provider {name} introduced kernel assumptions: {assumptions}")
                lowered = sync_lowering.lower_module(source_bytes, parsed, checked=checked)
                adapter = copy_service_trial._render_vos_copy_service_header(lowered.c_source, external=True)
                implementation = '#include "vos_copy_service.h"\n' + adapter + _STORAGE
                provider_c = directory / f"{name}.c"
                provider_c.write_bytes(implementation.encode("utf-8"))
                provider_c_pin = file_sha256(provider_c)
                provider = directory / f"{name}.o"
                image = directory / f"{name}.elf"
                _output(directory, cc, *_COMPILE, "-c", f"{name}.c", "-o", str(provider))
                provider_pin = file_sha256(provider)
                _output(directory, cc, "-fno-lto", str(caller), str(provider), "-o", str(image))
                linked_calls = _checked_calls(directory, objdump, caller, image)
                image_pin = file_sha256(image)
                run = _execute(directory, str(image))
                if run.returncode:
                    raise ValueError(f"the frozen caller failed against {name} with exit {run.returncode}")
                _check_image_pin(image, image_pin)
                if file_sha256(caller) != caller_pin:
                    raise ValueError("the retained caller object changed during the trial")
                if file_sha256(provider_c) != provider_c_pin or file_sha256(provider) != provider_pin:
                    raise ValueError(f"provider {name} C source or object changed during the trial")
                if parser.read_source(source_path) != source_bytes:
                    raise ValueError(f"provider {name} HoldFast source changed during the trial")
                packages.recheck_locked_inputs(root, workspace, lock, lock_bytes, compiled=compiled)
                images[name] = image, image_pin
                providers[name] = {
                    "lock_sha256": sha256_bytes(lock_bytes),
                    "source_sha256": sha256_bytes(source_bytes),
                    "gallina_sha256": sha256_bytes(proof),
                    "kernel_assumptions": assumptions,
                    "caller_object_sha256": caller_pin,
                    "lowered_c_sha256": lowered.receipt["lowered_c_sha256"],
                    "provider_c_sha256": provider_c_pin,
                    "provider_object_sha256": provider_pin,
                    "image_sha256": image_pin,
                    "linked_call_destinations": linked_calls,
                    "exit_code": run.returncode,
                }

            source_path, lock, lock_bytes = selections["original"]
            source_path.write_bytes(sources["reordered"])
            try:
                packages.recheck_locked_inputs(root, workspace, lock, lock_bytes, compiled=compiled)
            except ValueError as error:
                if str(error) != "stale package lock: inputs for copy-service@original changed":
                    raise
                stale_lock_refusal = str(error)
            else:
                raise ValueError("the original provider lock accepted the reordered source")
            finally:
                source_path.write_bytes(sources["original"])

        wrong_abi = (directory / "reordered.c").read_text(encoding="utf-8").replace(
            "vos_copy_payload_limit(uint32_t op)", "vos_copy_payload_limit(uint64_t op)",
        )
        (directory / "wrong-abi.c").write_text(wrong_abi, encoding="utf-8")
        mismatch = _execute(directory, cc, *_COMPILE, "-c", "wrong-abi.c", "-o", "wrong-abi.o")
        if not mismatch.returncode or "conflicting types" not in mismatch.stderr or "vos_copy_payload_limit" not in mismatch.stderr:
            raise ValueError("the incompatible provider did not fail at its ABI declaration")

        redirected = _ENTRY.replace("holdfast_copy_trial_storage()", "redirected_storage()")
        redirected = redirected.replace(
            "int main(void)",
            "static vos_copy_ring *redirected_storage(void) { return holdfast_copy_trial_storage(); }\n\nint main(void)",
        )
        (directory / "redirected.c").write_text(redirected, encoding="utf-8")
        _output(directory, cc, *_COMPILE, "redirected.c", "original.o", "-o", "redirected.elf")
        try:
            _checked_calls(directory, objdump, caller, directory / "redirected.elf")
        except ValueError as error:
            if str(error) != "linked caller destinations differ from the retained object relocations":
                raise
            redirected_refusal = str(error)
        else:
            raise ValueError("the linked caller check accepted a redirected call")

        try:
            _check_image_pin(images["reordered"][0], images["original"][1])
        except ValueError as error:
            stale_refusal = str(error)
        else:
            raise ValueError("the original image receipt accepted the reordered provider image")

        if any(file_sha256(directory / name) != pin for name, pin in caller_input_pins.items()):
            raise ValueError("the retained caller inputs changed during the trial")
        return {
            "schema": 1,
            "endpoint": "host-native-development",
            "caller_source_sha256": caller_input_pins[copy_service_trial.COPY_CLIENT_C.name],
            "caller_input_sha256": caller_input_pins,
            "caller_object_sha256": caller_pin,
            "abi_sha256": caller_input_pins["vos_copy_service.h"],
            "compiler_sha256": file_sha256(Path(cc)),
            "compiler_target": _output(directory, cc, "-dumpmachine").strip(),
            "objdump_sha256": file_sha256(Path(objdump)),
            "providers": providers,
            "refusals": {
                "wrong_abi": "conflicting types for vos_copy_payload_limit",
                "redirected_call": redirected_refusal,
                "stale_image": stale_refusal,
                "stale_lock": stale_lock_refusal,
            },
        }
