// SPDX-License-Identifier: Apache-2.0
// Positional [SQLite library](../../../docs/language/application-profile.md#application-maintenance-comparison).
import type { StatementSync } from "node:sqlite";

export function store(statement: StatementSync, key: Uint8Array, rain: number, band: number) {
    return statement.run(key, rain, band);
}
