// SPDX-License-Identifier: Apache-2.0
// Execute the [maintenance comparison](../../../docs/language/application-profile.md#application-maintenance-comparison).
import assert from "node:assert/strict";
import { once } from "node:events";
import { readFileSync } from "node:fs";
import { request, type Server } from "node:http";
import { createRequire } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { events, failures, published } from "./watch.mts";

const [side, stage, mode] = process.argv.slice(2);
const hosted = side === "hosted";
const database = "readings.sqlite";
const cuts = ["queued", "writing", "committed"];
const transfers = { callbacks: 0, submittedBytes: 0, returnedBytes: 0, records: 0 };

function body(key: string, rain = 100) {
    const data = Buffer.from(key);
    return Buffer.from([data.length, ...data, rain >> 8, rain]);
}

async function post(url: string, key: string, status: number, result: string, rain = 100) {
    const response = await fetch(url, {
        method: "POST", body: body(key, rain), signal: AbortSignal.timeout(5000),
    });
    assert.deepEqual([response.status, await response.text()], [status, result]);
}

async function serve() {
    const module = await import("./server.mts");
    const binding = hosted ? createRequire(import.meta.url)("./application.node") : null;
    let releases = 0;
    let invalid = false;
    const server: Server = hosted ? module.hosted({
        subscribe(fn: (key: string, rain: number) => number) {
            return binding.subscribe((key: string, rain: number) => {
                ++transfers.callbacks;
                if (mode !== "interrupt" || !key.endsWith("-live") || invalid) return fn(key, rain);
                const frame = /server\.mts:(\d+):/.exec(String(new Error().stack));
                assert.ok(frame);
                const source = readFileSync("server.mts", "utf8");
                assert.match(source.split("\n")[Number(frame[1]) - 1], /binding\.submit\(/);
                invalid = true;
                return 1000;
            });
        },
        close(handle: number) {
            ++releases;
            return binding.close(handle);
        },
        submit(handle: number, input: Uint8Array) {
            transfers.submittedBytes += input.length;
            const result = binding.submit(handle, input);
            if (result === "Calibration") assert.equal(binding.take(handle), "Empty");
            if (parentPort && typeof result === "number") published(input);
            return result;
        },
        take(handle: number) {
            const result = binding.take(handle);
            assert.ok(Buffer.isBuffer(result));
            ++transfers.records;
            transfers.returnedBytes += result.length;
            return result;
        },
    }, database) : module.reference(database);
    server.listen(0, "127.0.0.1");
    await once(server, "listening");
    const address = server.address();
    assert.ok(address && typeof address !== "string");
    const url = "http://127.0.0.1:" + address.port + "/rain";
    async function close() {
        await new Promise<void>(resolve => server.close(() => resolve()));
        assert.equal(events.filter(value => value === "database closed").length, 1);
        assert.equal(releases, hosted ? 1 : 0);
        if (hosted) {
            const next = binding.subscribe(() => 0);
            assert.equal(typeof next, "number");
            assert.equal(binding.close(next), "Closed");
            if (mode === "interrupt") assert.ok(invalid);
        }
    }
    return { server, url, close };
}

async function contextControls() {
    const { WriteFailure, append } = await import("./store.mts");
    const cause = new Error("private observation");
    const primary = new AggregateError([cause, cause], "private key");
    cause.cause = primary;
    const failure = new WriteFailure(primary);
    assert.deepEqual(failure.context, {
        nodes: [{kind: "Group", causes: [1, 1]}, {kind: "Failure", causes: [0]}],
        truncated: false,
    });
    const exhausted = new WriteFailure(primary, 0);
    assert.equal(exhausted.cause, primary);
    assert.equal(exhausted.message, "Indeterminate");
    assert.deepEqual(exhausted.context, {nodes: [], truncated: true});
    const many = new WriteFailure(new AggregateError(Array(20).fill(cause)));
    assert.ok(many.context.truncated);
    assert.ok(many.context.nodes.flatMap((node: {causes: number[]}) => node.causes).length <= 6);
    const chain = new WriteFailure(Array.from({length: 8}).reduce<Error>(
        parent => new Error("secret", {cause: parent}), new Error("original")));
    assert.equal(chain.context.nodes.length, 4);
    assert.ok(chain.context.truncated);
    const noWrite = { run: () => assert.fail("invalid reading reached SQLite") };
    for (const reading of [
        {key: Buffer.alloc(0), rain: 100, band: 2}, {key: Buffer.of(255), rain: 100, band: 2},
        {key: Buffer.of(97), rain: 1000, band: 2}, {key: Buffer.of(97), rain: 100, band: 1},
    ]) assert.throws(() => append(noWrite, reading), RangeError);
}

function now() {
    return Number(process.hrtime.bigint());
}

async function smoke() {
    if (stage === "stale") {
        await assert.rejects(import("./server.mts"), (error: Error) => {
            assert.ok(error instanceof SyntaxError);
            assert.match(error.message, /does not provide an export named 'store'/);
            assert.match(String(error.stack), /server\.mts:1\b/);
            return true;
        });
        return { stamp: now(), diagnostic: "obsolete store import", line: 1 };
    }
    const { url, close } = await serve();
    try {
        if (stage === "broken") {
            await post(url, "missing-input", 503, "Indeterminate");
            assert.equal(failures.length, 1);
            const error = failures[0];
            assert.ok(error instanceof ReferenceError);
            assert.equal(error.message, "key is not defined");
            const frame = /at persist \(.*server\.mts:(\d+):/.exec(String(error.stack));
            assert.ok(frame);
            const line = Number(frame[1]);
            const source = readFileSync("server.mts", "utf8");
            assert.match(source.split("\n")[line - 1], /return store\(statement, key,/);
            return { stamp: now(), diagnostic: error.message, line };
        }
        await post(url, stage + "-ok", 201, "2");
        assert.equal(failures.length, 0);
        return { stamp: now(), status: 201 };
    } finally {
        await close();
    }
}

// All three lost replies are reconciled once in a fresh process.
async function recover() {
    const { url, close } = await serve();
    try {
        for (const cut of cuts) {
            await post(url, stage[0] + "-" + cut, 200, "2");
            await post(url, stage[0] + "-" + cut, 409, "Conflict", 99);
        }
        await post(url, "base-ok", 200, "2");
        await post(url, "base-ok", 409, "Conflict", 0);
        await post(url, stage + "-after", 201, "1", 1);
        assert.equal(failures.length, 0);
    } finally {
        await close();
    }
    return { reconciled: cuts.length, conflict: true, reuse: true };
}

async function worker() {
    assert.ok(parentPort);
    const channel = parentPort;
    const { server, url, close } = await serve();
    server.prependOnceListener("request", incoming => {
        incoming.once("data", () => channel.postMessage("incomplete"));
        incoming.once("aborted", () => channel.postMessage("discarded"));
    });
    channel.postMessage(url);
    await once(channel, "message");
    await close();
    assert.equal(failures.length, 1);
    const failure = failures[0];
    if (stage === "upgrade") {
        const { WriteFailure } = await import("./store.mts");
        assert.ok(failure instanceof WriteFailure);
        assert.deepEqual(failure.context, { nodes: [{kind: "Storage", causes: []}], truncated: false });
        assert.ok(failure.cause instanceof Error);
        assert.match(failure.cause.message, /injected after insertion/);
    } else assert.match(failure.message, /injected after insertion/);
    channel.postMessage({ events, transfers });
}

// A second writer proves SQLite still owns the outstanding transaction.
function inspect(cut: string) {
    const db = new DatabaseSync(database);
    try {
        const count = db.prepare("SELECT count(*) n FROM readings WHERE key=?");
        const key = Buffer.from(stage[0] + "-" + cut);
        assert.equal(count.get(key)?.n, cut === "committed" ? 1 : 0);
        if (cut === "writing") {
            assert.throws(() => db.exec("BEGIN IMMEDIATE"), /database is locked/);
        } else {
            db.exec("BEGIN IMMEDIATE; ROLLBACK");
        }
    } finally {
        db.close();
    }
}

async function interrupt() {
    const barrier = new Int32Array(new SharedArrayBuffer(4));
    const server = new Worker(new URL(import.meta.url), {
        workerData: { barrier: barrier.buffer }, argv: [side, stage, mode],
    });
    const receive = async () => (await once(server, "message", {signal: AbortSignal.timeout(10000)}))[0];
    try {
        const url = await receive();
        for (const cut of ["incomplete", ...cuts]) {
            const pending = receive();
            const client = request(url, { method: "POST", agent: false });
            client.on("response", () => assert.fail("unexpected acknowledgement"));
            client.on("error", error => assert.equal(error.message, "socket hang up"));
            const data = body(stage[0] + "-" + cut);
            if (cut === "incomplete") client.write(data.subarray(0, -1));
            else client.end(data);
            assert.equal(await pending, cut);
            const discarded = cut === "incomplete" ? receive() : null;
            if (cut === "writing") {
                const timedOut = new Promise<void>(resolve => client.setTimeout(25, resolve));
                await timedOut;
            }
            const closed = new Promise<void>(resolve => client.once("close", resolve));
            client.destroy();
            await closed;
            if (discarded) assert.equal(await discarded, "discarded");
            else {
                inspect(cut);
                Atomics.add(barrier, 0, 1);
                Atomics.notify(barrier, 0);
            }
        }
        await post(url, stage[0] + "-abort", 503, "Indeterminate");
        if (hosted) await post(url, stage[0] + "-live", 503, "Calibration", 0);
        await post(url, stage[0] + "-live", 201, "0", 0);
        const trace = receive();
        const exit = once(server, "exit");
        server.postMessage("stop");
        const observed = await trace;
        assert.equal((await exit)[0], 0);
        const expected = [...cuts, "abort", "live"].flatMap(key =>
            cuts.slice(0, key === "abort" ? 2 : 3).map(point => stage[0] + "-" + key + "/" + point));
        assert.deepEqual(observed.events, [...expected, "database closed"]);
        if (stage === "upgrade") await contextControls();
        return { ...observed, timeout: "writing", rollback: true, calibration: hosted };
    } finally {
        await server.terminate();
    }
}

if (isMainThread) {
    assert.ok(["hosted", "reference"].includes(side));
    assert.ok(["smoke", "recover", "interrupt"].includes(mode));
    const result = await (mode === "smoke" ? smoke() : mode === "recover" ? recover() : interrupt());
    console.log(JSON.stringify(result));
} else {
    assert.ok(workerData.barrier instanceof SharedArrayBuffer);
    await worker();
}
