# SPDX-License-Identifier: Apache-2.0
"""A [versioned append](../../../docs/language/application-profile.md#testing-recovery-across-providers) with one request and reply path."""

from toolchain.session_types import GlobalComm, GlobalEnd

APPEND = GlobalComm("Client", "Coordinator", "Submit", 1,
         GlobalComm("Coordinator", "Worker", "Dispatch", 2,
         GlobalComm("Worker", "Coordinator", "Receipt", 3,
         GlobalComm("Coordinator", "Client", "Reply", 4, GlobalEnd()))))
