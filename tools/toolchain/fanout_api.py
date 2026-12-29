# SPDX-License-Identifier: Apache-2.0
"""Load the pinned GitFanout modules for host, guest, and direct subprocess imports."""

import gitfanout_bootstrap

gitfanout_bootstrap.activate()

lazy from gitfanout import manager, native, retire, worktree  # noqa: E402

__all__ = ["manager", "native", "retire", "worktree"]
