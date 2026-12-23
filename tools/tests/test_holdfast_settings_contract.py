# SPDX-License-Identifier: Apache-2.0
"""Check both [settings networks](../../docs/language/first-release.md#composing-sort-and-lookup) with a fixed client."""

import re
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_settings_lookup import _SORT, _workspace
from toolchain import packages, rocq_cache
from toolchain.lookup_feedback import other_network


def _binding(gallina: str) -> bytes:
    module, = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    lines = ["Require Export Settings_Lookup.", f"Module Package := {module}.", "Export Package."]
    for name in (
        "CompareAdjacent_post_keys", "CompareAdjacent_post_payloads",
        "Sort", "Sort_post_keys", "Sort_post_payloads", "Prepare", "Prepare_post_keys", "Prepare_post_values",
        "Locate", "Locate_ensures_0", "Locate_ensures_1", "Locate_ensures_2",
    ):
        export, = re.findall(rf"^Definition (holdfast_m[a-f0-9]+_[a-f0-9]+_d[0-9]+_{name}) :", gallina, re.MULTILINE)
        lines.append(f"Abbreviation {name} := Package.{export}.")
    return ("\n".join(lines) + "\n").encode()


def _composition() -> None:
    fixtures = TOOLS / "tests/fixtures"
    client = (fixtures / "settings_client.v").read_bytes()
    provider = (fixtures / "settings_provider.v").read_bytes()
    left = b"apply (three k v (left_network (k,v))). now left."
    right = b"apply (three k v (right_network (k,v))). now right."
    ensure(provider.count(left) == 1, "missing network proof")
    with tempfile.TemporaryDirectory() as directory:
        workspace = _workspace(directory)
        lock = Path(directory) / "settings.lock"
        sort = workspace / _SORT
        for alternate in (False, True):
            if alternate:
                sort.write_bytes(other_network(sort.read_bytes()))
            packages.lock_package(TOOLS.parent, workspace, "settings", "v1", lock)
            _, _, modules = packages.checked_modules(TOOLS.parent, workspace, lock)
            generated = modules["Settings.Lookup"].gallina
            rocq_cache.verify_gallina_units(
                [
                    ("paired_sort.v", (TOOLS / "rocq/paired_sort.v").read_bytes()),
                    ("Settings_Lookup.v", generated.encode()),
                    ("LookupAPI.v", _binding(generated)),
                    ("settings_provider.v", provider.replace(left, right) if alternate else provider),
                    ("settings_client.v", client),
                ],
                audit_imports=("settings_client",),
                theorem_refs=(
                    "SettingsContract.sort_contract", "SettingsContract.prepare_contract",
                    "SettingsClient.lookup", "SettingsClient.unstable", "SettingsClient.weak_prefix",
                    "SettingsClient.key_write", "SettingsClient.payload_write",
                ),
                module_name="SettingsClient",
                prefix="holdfast-settings-contract-",
            )


def cases() -> list[Case]:
    return [Case("first payload through both opaque settings providers", _composition, lane="toolchain")]
