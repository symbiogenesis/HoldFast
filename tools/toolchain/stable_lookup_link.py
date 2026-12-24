# SPDX-License-Identifier: Apache-2.0
"""Check [compiled caller reuse](../../docs/assurance/workflow-contract.md#reusing-a-compiled-caller) across settings locks."""

import re
import shutil
from pathlib import Path
from typing import cast

from toolchain import host_link
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.stable_lookup_native import _END_HELPERS
from toolchain.sync_lowering import LoweredModule

_CLIENT = "Client.Resolve"
_LOOKUP = "Settings.Lookup"
_SORT = "Settings.PairedSort"
_EXPORTS = {_CLIENT: (), _LOOKUP: ("Prepare", "Locate"), _SORT: ("Sort",), "Sequences.Search": ("LowerBound",)}
_CALLS = {_CLIENT: {"LookupCut": ["Prepare", "Locate"]}, _LOOKUP: {"Prepare": ["Sort"], "Locate": ["LowerBound"]}}


def _translation(unit: LoweredModule, driver: str) -> str:
    """Change only the linkage of the selected provider declarations and include the common ABI."""
    preamble, body = unit.c_source.split(_END_HELPERS)
    for symbol in _EXPORTS[unit.module_name]:
        body, count = re.subn(rf"^static inline (?=(?:int|unsigned long) {symbol}\()", "", body, flags=re.MULTILINE)
        if count != 2:
            raise ValueError(f"missing unique prototype and definition for {symbol}")
    if unit.module_name == _CLIENT:
        body += "\n" + driver
    return preamble + _END_HELPERS + '\n#include "settings_abi.h"\n' + body


class Trial:
    """Compile the client, lookup wrapper and binary search once. Replace only the private network."""

    def __init__(self, directory: Path, fixtures: Path) -> None:
        cc, objdump = shutil.which("cc"), shutil.which("objdump")
        if cc is None or objdump is None:
            raise RuntimeError("the settings object trial requires cc and GNU objdump")
        self.cc, self.objdump = cc, objdump
        self.directory = directory
        self.abi = directory / "settings_abi.h"
        self.abi.write_bytes((fixtures / self.abi.name).read_bytes())
        self.driver = (fixtures / "settings_backing.c").read_text(encoding="utf-8")
        self.pins = {self.abi: file_sha256(self.abi)}
        self.objects: dict[str, Path] = {}
        self.images: dict[str, Path] = {}

    def _recheck(self) -> None:
        for path, digest in self.pins.items():
            if file_sha256(path) != digest:
                raise ValueError(f"settings link input or image changed: {path.name}")

    def _compile(self, unit: LoweredModule, variant: str) -> dict[str, str]:
        name = unit.module_name
        code = _translation(unit, self.driver).encode()
        folder = self.directory / variant if name == _SORT else self.directory
        folder.mkdir(exist_ok=True)
        source = folder / f"{name}.c"
        obj = source.with_suffix(".o")
        if obj not in self.pins:
            source.write_bytes(code)
            self.pins[source] = sha256_bytes(code)
            host_link.output(folder, self.cc, *host_link.COMPILE, "-I", str(self.directory), "-c", source.name, "-o", obj.name)
            self.pins[obj] = file_sha256(obj)
        elif self.pins[source] != sha256_bytes(code):
            raise ValueError(f"changed settings runtime for {name}")
        self.objects[name] = obj
        return {"compiled_c_sha256": self.pins[source], "object_sha256": self.pins[obj]}

    def _run(self, image: Path, caller: Path) -> str:
        objects = [str(caller if name == _CLIENT else self.objects[name]) for name in _EXPORTS]
        host_link.output(self.directory, self.cc, "-fno-lto", *objects, "-o", str(image))
        self.pins[image] = file_sha256(image)
        result = host_link.output(self.directory, str(image))
        if result != "87040 accepted, 32768 refused\n":
            raise ValueError("incomplete linked settings replay")
        return result

    def _calls(self, name: str, image: Path) -> dict[str, list[int]]:
        expected = _CALLS[name]
        symbols = frozenset(symbol for calls in expected.values() for symbol in calls)
        return host_link.checked_calls(self.directory, self.objdump, self.objects[name], image, symbols, expected=expected)

    def link(self, units: list[LoweredModule], variant: str) -> dict[str, object]:
        self._recheck()
        objects = {unit.module_name: self._compile(unit, variant) for unit in units}
        image = self.directory / f"{variant}.elf"
        self.images[variant] = image
        result = self._run(image, self.objects[_CLIENT])
        calls = {name: self._calls(name, image) for name in _CALLS}
        sites: list[dict[str, object]] = []
        for unit in units:
            name = unit.module_name
            for site in cast("list[dict[str, object]]", unit.receipt["span_imports"]):
                caller, callee = cast("str", site["caller"]), cast("str", site["callee"])
                if callee not in _CALLS[name][caller]:
                    raise ValueError(f"wrong provider binding for {caller}")
                address, = calls[name][callee]
                # The ABI include adds one physical line before all emitted functions.
                compiled_line = cast("int", site["c_line"]) + 1
                sites.append({**site, "module": name, "compiled_c_line": compiled_line, "destination": address})
        if len(sites) != 4:
            raise ValueError("incomplete settings object call sites")
        self._recheck()
        return {
            "objects": objects, "abi_sha256": self.pins[self.abi], "image_sha256": self.pins[image],
            "linked_call_destinations": calls, "call_sites": sites, "stdout": result,
        }

    def finish(self) -> dict[str, object]:
        """Require distinct provider objects and refuse mismatched ABI, destination and image."""
        sort_name = self.objects[_SORT].name
        if self.pins[self.directory / "Left" / sort_name] == self.pins[self.directory / "Right" / sort_name]:
            raise ValueError("both locks supplied the same private settings object")
        wrong = self.objects[_LOOKUP].with_suffix(".c").read_text(encoding="utf-8").replace(
            "unsigned char query)", "unsigned short query)",
        )
        (self.directory / "wrong.c").write_text(wrong, encoding="utf-8")
        mismatch = host_link.execute(self.directory, self.cc, *host_link.COMPILE, "-c", "wrong.c", "-o", "wrong.o")
        if not mismatch.returncode or "conflicting types" not in mismatch.stderr or "Locate" not in mismatch.stderr:
            raise ValueError("incompatible settings trial failed to expose a Locate signature conflict")

        # Calling the search directly gives exactly the same answers while bypassing the declared API.
        redirected = self.objects[_CLIENT].with_suffix(".c").read_text(encoding="utf-8").replace(
            "return Locate(backing, keys, query);", "return LowerBound(backing, keys, query);",
        )
        (self.directory / "redirected.c").write_text(redirected, encoding="utf-8")
        host_link.output(self.directory, self.cc, *host_link.COMPILE, "-c", "redirected.c", "-o", "redirected.o")
        alternate = self.directory / "redirected.elf"
        self._run(alternate, self.directory / "redirected.o")
        try:
            self._calls(_CLIENT, alternate)
        except ValueError as error:
            if str(error) != "linked caller destinations differ from the retained object relocations":
                raise
            destination = str(error)
        else:
            raise ValueError("retained caller check accepted a direct call bypassing Locate")
        try:
            host_link.check_image_pin(self.images["Right"], self.pins[self.images["Left"]])
        except ValueError as error:
            stale = str(error)
        else:
            raise ValueError("left settings receipt accepted the right image")
        self._recheck()
        return {
            "endpoint": "host-native-development", "compiler_target": host_link.output(self.directory, self.cc, "-dumpmachine").strip(),
            "compiler_sha256": file_sha256(Path(self.cc)), "objdump_sha256": file_sha256(Path(self.objdump)),
            "refusals": {"wrong_abi": "conflicting types for Locate", "redirected_call": destination, "stale_image": stale},
        }
