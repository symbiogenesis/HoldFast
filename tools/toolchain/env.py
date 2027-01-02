# SPDX-License-Identifier: Apache-2.0
"""Configure guest builds, opam and lane paths. Re-export shared settings from [proofenv.py](proofenv.py)."""

import hashlib
import json
import os
import sys
from dataclasses import dataclass, field
from pathlib import Path

from toolchain import proofenv

# Re-export proof and worktree environment helpers from [proofenv.py](proofenv.py).
CROSS_OS_FILESYSTEMS = proofenv.CROSS_OS_FILESYSTEMS
VOLATILE_FILESYSTEMS = proofenv.VOLATILE_FILESYSTEMS
lane_of = proofenv.lane_of
build_root = proofenv.build_root
lane_dir = proofenv.lane_dir
lane_root = proofenv.lane_root
filesystem = proofenv.filesystem
_env_path = proofenv._env_path

# [Q39 compiler mode and simulator layout](https://github.com/symbiogenesis/FreeHold/blob/main/tools/holdfast-target.json)
_TARGET_SHA256 = "d4ae8f91d7645ee1bb0747bb9dbdce94b71717084bdb9dca02ae8f1366fe6ead"
DEFAULT_CCOMP_CANDIDATES = (
    Path("/root/build/lane-q39-replan-20261203/qual-v2-1/qualified/compiler/ccomp"),
    Path("/root/build/lane-hf-q25ba-85b9462-20261127/ccomp-readonly/compiler/ccomp"),
    Path("/root/build/lane-scalar-effects-20260926/kernel-protected-final/plain/ccomp"),
    Path("/root/build/compiler-unblock-integration-20260921/compiler/ccomp"),
)


@dataclass(frozen=True)
class FreeHoldTarget:
    model_tree: str = "freehold-model"
    profile_config: str = "config/freehold.json"
    typed_ccomp_flag: str | None = None


def freehold_target_path() -> Path | None:
    """Locate the selected target settings, including the default sibling of the main checkout."""
    explicit = os.environ.get("HOLDFAST_TARGET", "")
    if explicit:
        return Path(explicit)
    root = Path(__file__).resolve().parents[2]
    if root.parent.name == ".worktrees":
        root = root.parent.parent
    model = _env_path("VOS_MODEL", root.parent / "FreeHold" / "model")
    path = model.parent / "tools" / "holdfast-target.json"
    return path if path.is_file() else None


def freehold_target() -> FreeHoldTarget:
    """Use the pinned FreeHold settings for the compiler and matching Sail installation."""
    path = freehold_target_path()
    if path is None:
        return FreeHoldTarget()
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != _TARGET_SHA256:
        raise ValueError(f"FreeHold target settings differ from the pinned configuration at {path}")
    return FreeHoldTarget(**json.loads(data))


def resolve_ccomp(ccomp_path: Path | None = None) -> Path | None:
    """Require an explicit FreeHold compiler or discover the first installed candidate at replay time."""
    if ccomp_path is None and (selected := os.environ.get("HOLDFAST_CCOMP", "")):
        ccomp_path = Path(selected)
    if ccomp_path is not None:
        if not ccomp_path.is_file():
            raise ValueError(f"--ccomp requires the FreeHold typed compiler executable at {ccomp_path}")
        return ccomp_path.resolve()
    return next((path.resolve() for path in DEFAULT_CCOMP_CANDIDATES if path.is_file()), None)


def typed_ccomp_flag() -> str:
    """Require the same Q39 typed mode for compilation and receipt verification."""
    flag = freehold_target().typed_ccomp_flag
    if flag is None:
        raise ValueError("set HOLDFAST_TARGET to FreeHold's tools/holdfast-target.json for typed CompCert")
    return flag


@dataclass
class Environment:
    """Checkout, lane, and simulator build-path metadata."""

    root: Path
    model: Path
    build_root: Path
    lane: str
    target: FreeHoldTarget = field(default_factory=freehold_target)

    @property
    def lane_root(self) -> Path:
        """Build directory root for this checkout's lane (`build_root` on the primary worktree)."""
        return lane_dir(self.build_root, self.lane)

    @property
    def build_dir(self) -> Path:
        """Canonical model build directory for this lane (or `VOS_BUILD_DIR` when set)."""
        return _env_path("VOS_BUILD_DIR", self.lane_root / self.target.model_tree)

    @property
    def simulator(self) -> Path:
        return self.build_dir / "c_emulator" / "sail_riscv_sim"

    @property
    def profile(self) -> Path:
        """Frozen profile configuration passed to the simulator."""
        candidate = self.model / self.target.profile_config
        if not candidate.is_file():
            built = self.build_dir / self.target.profile_config
            if built.is_file():
                return built
        return candidate


def load(*, toolchain: bool = True) -> Environment:
    """Return checkout and simulator build-path metadata."""
    if sys.platform == "win32" and toolchain:
        raise SystemExit("the model loops run inside WSL: "
                         "python tools/run.py model <command>")
    tools = Path(__file__).resolve().parent.parent
    root = _env_path("VOS_ROOT", tools.parent)
    return Environment(
        root=root,
        model=_env_path("VOS_MODEL", root / "model"),
        build_root=build_root(),
        lane=lane_of(root),
    )


def target_findings() -> list[str]:
    """List missing files for tests that execute the FreeHold Sail simulator."""
    loaded = load(toolchain=False)
    missing = []
    if not loaded.simulator.is_file() or not os.access(loaded.simulator, os.X_OK):
        missing.append(f"executable FreeHold Sail simulator at {loaded.simulator}")
    if not loaded.profile.is_file() or not os.access(loaded.profile, os.R_OK):
        missing.append(f"readable FreeHold simulator profile at {loaded.profile}")
    return missing
