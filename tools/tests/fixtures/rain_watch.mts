// SPDX-License-Identifier: Apache-2.0
// Barriers for [HTTP disconnects](../../../docs/language/application-profile.md#application-maintenance-comparison).
import assert from "node:assert/strict";
import type { DatabaseSync, StatementSync } from "node:sqlite";
import { parentPort, workerData } from "node:worker_threads";

export const events: string[] = [];
export const failures: Error[] = [];
let pending: string | undefined;

export function failed(error: unknown) {
    assert.ok(error instanceof Error);
    failures.push(error);
}

function checkpoint(key: Uint8Array, position: string) {
    const name = Buffer.from(key).toString();
    events.push(name + "/" + position);
    if (!parentPort || !name.endsWith("-" + position)) return;
    const lock = new Int32Array(workerData.barrier);
    const prior = Atomics.load(lock, 0);
    parentPort.postMessage(position);
    assert.notEqual(Atomics.wait(lock, 0, prior, 10000), "timed-out");
}

// In the hosted server stop with the native record still live, before take.
export function published(frame: Uint8Array) {
    assert.equal(pending, undefined);
    const key = frame.subarray(1, 1 + frame[0]);
    pending = Buffer.from(key).toString();
    checkpoint(key, "queued");
}

export function watch(db: DatabaseSync, insert: StatementSync) {
    db.function("enter_write", (key) => {
        assert.ok(key instanceof Uint8Array);
        checkpoint(key, "writing");
        return 0;
    });
    db.exec(`CREATE TEMP TRIGGER entering BEFORE INSERT ON readings
             BEGIN SELECT enter_write(NEW.key); END;
             CREATE TEMP TRIGGER aborting AFTER INSERT ON readings
             WHEN CAST(NEW.key AS TEXT) LIKE '%-abort'
             BEGIN SELECT RAISE(ABORT, 'injected after insertion'); END`);
    const run = insert.run.bind(insert);
    const close = db.close.bind(db);
    db.close = () => {
        close();
        if (parentPort) assert.equal(pending, undefined);
        events.push("database closed");
    };
    insert.run = (key: Uint8Array, rain: number, band: number) => {
        if (pending === undefined) checkpoint(key, "queued");
        else {
            assert.equal(pending, Buffer.from(key).toString());
            pending = undefined;
        }
        const outcome = run(key, rain, band);
        checkpoint(key, "committed");
        return outcome;
    };
    return insert;
}
