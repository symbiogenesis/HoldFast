// SPDX-License-Identifier: Apache-2.0
// Checked [SQLite library](../../../docs/language/application-profile.md#application-maintenance-comparison).
import { isUtf8 } from "node:buffer";
import type { StatementSync } from "node:sqlite";

type Reading = { key: Uint8Array, rain: number, band: number };
type Cause = { kind: "Storage" | "Group" | "Failure", causes: number[] };

// Traverse only trusted adapter errors. No error message, stack, key or reading leaves the store.
export function describe(primary: Error, budget = 4) {
    const ids = new Map<Error, number>();
    const nodes: Cause[] = [];
    let truncated = false;
    let edges = 6;
    function visit(error: Error): number | undefined {
        const known = ids.get(error);
        if (known !== undefined) return known;
        if (nodes.length >= Math.min(4, budget)) {
            truncated = true;
            return;
        }
        const id = nodes.length;
        ids.set(error, id);
        const group = error instanceof AggregateError;
        const storage = "code" in error && error.code === "ERR_SQLITE_ERROR";
        const node: Cause = { kind: group ? "Group" : storage ? "Storage" : "Failure", causes: [] };
        nodes.push(node);
        const children: unknown[] = group ? error.errors : error.cause ? [error.cause] : [];
        for (const child of children) {
            if (!edges || !(child instanceof Error)) {
                truncated = true;
                break;
            }
            --edges;
            const target = visit(child);
            if (target !== undefined) node.causes.push(target);
        }
        return id;
    }
    visit(primary);
    return { nodes, truncated };
}

export class WriteFailure extends Error {
    readonly context: ReturnType<typeof describe>;
    constructor(primary: Error, budget = 4) {
        super("Indeterminate", { cause: primary });
        this.context = describe(primary, budget);
    }
}

export function append(statement: StatementSync, { key, rain, band }: Reading) {
    if (!(key instanceof Uint8Array) || !key.length || key.length > 16 || !isUtf8(key) ||
        !Number.isInteger(rain) || rain < 0 || rain > 999 ||
        band !== (rain === 0 ? 0 : rain < 100 ? 1 : 2)) {
        throw new RangeError("Invalid reading");
    }
    try {
        return statement.run(key, rain, band);
    } catch (error) {
        if (!(error instanceof Error)) throw error;
        throw new WriteFailure(error);
    }
}
