// SPDX-License-Identifier: Apache-2.0
// [Rain gauge observations](../../../docs/language/application-profile.md#rain-gauge-application).
import assert from "node:assert/strict";
import { once } from "node:events";
import { request, type Server } from "node:http";
import { createRequire } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { setImmediate } from "node:timers/promises";
import { hosted } from "../../toolchain/rain_host.mts";
import { reference } from "./rain_reference.mts";

const [addon, phase] = process.argv.slice(2);
const api = createRequire(import.meta.url)(addon);
assert.equal(process.versions.sqlite, "3.54.1");
assert.equal(process.versions.napi, "10");
assert.equal(process.arch, "arm64");
assert.equal(process.platform, "linux");

function frame(key: string, rain: number) {
    const bytes = Buffer.from(key);
    return Uint8Array.of(bytes.length, ...bytes, rain >> 8, rain);
}

function profiles() {
    const id = api.subscribe((key: string, raw: number) => raw);
    assert.equal(typeof id, "number");
    const packet = frame("x", 0);
    for (let raw = 0; raw < 65536; ++raw) {
        packet[2] = raw >> 8;
        packet[3] = raw;
        const actual = api.submit(id, packet);
        if (raw > 999) {
            assert.equal(actual, "Rain");
        } else {
            const expected = raw === 0 ? 0 : raw <= 99 ? 1 : 2;
            assert.equal(actual, expected);
            assert.deepEqual(api.take(id), Buffer.from([...packet, expected]));
        }
    }
    assert.equal(api.take(id), "Empty");
    assert.equal(api.close(id), "Closed");
}

function refusals() {
    const input = frame("X", 11);
    let calls = 0;
    let calibrated: unknown;
    const id = api.subscribe(() => {
        ++calls;
        if (calibrated instanceof Error) throw calibrated;
        return calibrated;
    });
    assert.equal(api.subscribe(() => 0), "Busy");
    for (const handle of [id + 2 ** 32, id + 0.1, "1", {}, NaN, -1, Infinity]) {
        assert.equal(api.submit(handle, input), "Expired");
        assert.equal(api.close(handle), "Expired");
    }
    for (const bad of [new Uint16Array(4), new Uint8Array(new SharedArrayBuffer(4)),
                       null, {}, frame("", 0), frame("01234567890123456", 0), input.slice(1)]) {
        assert.equal(api.submit(id, bad), "Shape");
    }
    assert.equal(api.submit(id, Uint8Array.of(1, 0xff, 4, 0)), "Key");
    assert.equal(api.submit(id, frame("X", 65535)), "Rain");
    assert.equal(calls, 0);
    for (calibrated of [undefined, null, false, {}, -1, 0.1, Infinity, NaN, "7", 1000, 65536, 2 ** 32]) {
        assert.equal(api.submit(id, input), "Calibration");
    }
    calibrated = new Error("foreign calibration failure");
    assert.equal(api.submit(id, input), "Exception");
    assert.equal(api.take(id), "Empty");
    calibrated = 100;
    assert.equal(api.submit(id, input), 2);
    assert.deepEqual(api.take(id), Buffer.from([...frame("X", 100), 2]));
    assert.equal(api.close(id), "Closed");
    assert.equal(api.close(id), "Expired");
    const next = api.subscribe(() => 0);
    assert.notEqual(next, id);
    assert.equal(api.submit(id, input), "Expired");
    assert.equal(api.close(id), "Expired");
    assert.equal(api.take(next), "Empty");
    assert.equal(api.close(next), "Closed");
}

function retainedInput() {
    const key = "\ufeff☔\u0000é";
    const bytes = frame(key, 13);
    const original = Buffer.from(bytes);
    const id = api.subscribe((text: string, raw: number) => {
        structuredClone(bytes.buffer, {transfer: [bytes.buffer]});
        global.gc();
        assert.equal(text, key);
        assert.equal(api.submit(id, original), "Busy");
        assert.equal(api.take(id), "Busy");
        return raw;
    });
    assert.equal(api.submit(id, bytes), 1);
    assert.equal(bytes.byteLength, 0);
    assert.deepEqual(api.take(id), Buffer.from([...original, 1]));
    assert.equal(api.close(id), "Closed");
    let deliveries = 0;
    const closing = api.subscribe(() => {
        if (++deliveries === 1) return 3;
        assert.equal(api.close(closing), "Closed");
        assert.equal(api.subscribe(() => 1), "Busy");
        return 23;
    });
    assert.equal(api.submit(closing, original), 1);
    assert.equal(api.submit(closing, original), "Expired");
    assert.equal(api.take(closing), "Expired");
    return setImmediate().then(() => {
        assert.equal(api.submit(closing, original), "Expired");
        assert.equal(deliveries, 2);
    });
}

function cycle() {
    const parent = { children: [] as Array<{ callback: () => number }> };
    const child = { callback: () => parent.children.length };
    parent.children.push(child);
    return { id: api.subscribe(child.callback), reference: new WeakRef(parent) };
}

async function lifetime() {
    const { id, reference } = cycle();
    await setImmediate();
    global.gc();
    assert.ok(reference.deref());
    assert.equal(api.submit(id, frame("retained", 0)), 1);
    assert.equal(api.close(id), "Closed");
    for (let i = 0; i < 8; ++i) {
        await setImmediate();
        global.gc();
        if (!reference.deref()) return;
    }
    assert.fail("callback cycle remained pinned after close");
}

function allocation() {
    const stats = () => {
        const data = api.stats();
        return Array.from({length: 6}, (_, i) => data.readUInt32LE(4 * i));
    };
    let calls = 0;
    const id = api.subscribe((key: string, raw: number) => {
        ++calls;
        return raw;
    });
    const packets = [0, 1, 99, 999].map(n => frame("123456789abcdef" + n % 10, n));
    api.failGrowth();
    assert.equal(api.submit(id, packets[0]), "Allocation");
    assert.deepEqual(stats(), [1, 0, 0, 0, 0, 0]);
    assert.equal(api.submit(id, packets[0]), 0);
    api.failGrowth();
    assert.equal(api.submit(id, packets[1]), "Allocation");
    assert.deepEqual(stats(), [1, 1, 20, 20, 20, 20]);
    const bands = [0, 1, 1, 2];
    for (let i = 1; i < 4; ++i) assert.equal(api.submit(id, packets[i]), bands[i]);
    assert.deepEqual(stats(), [1, 4, 80, 80, 80, 120]);
    assert.equal(api.submit(id, packets[0]), "Full");
    assert.equal(calls, 6);
    for (let i = 0; i < 4; ++i) {
        assert.deepEqual(api.take(id), Buffer.from([...packets[i], bands[i]]));
    }
    assert.deepEqual(stats(), [1, 0, 0, 80, 80, 120]);
    assert.equal(api.close(id), "Closed");
    assert.deepEqual(stats(), [0, 0, 0, 0, 80, 120]);
    api.lastGeneration();
    const last = api.subscribe(() => 0);
    assert.equal(last, 0xffffffff);
    assert.equal(api.close(last), "Closed");
    assert.equal(api.subscribe(() => 0), "Exhausted");
    assert.equal(api.submit(id, packets[0]), "Expired");
}

const readings = [
    ["a", 0, 0], ["☔", 1, 1], ["b", 99, 1], ["c", 100, 2], ["d", 999, 2],
    ["\ufeffa", 1, 1], ["a\u0000", 1, 1], ["e\u0301", 1, 1], ["é", 1, 1],
    ["no-ack", 41, 1],
] as const;

// Cut the request after a partial body has actually reached the handler.
async function cancelPending(server: Server, url: string) {
    const client = request(url, {method: "POST", agent: false});
    client.on("error", () => {});
    const aborted = new Promise<void>(resolve => {
        server.prependOnceListener("request", incoming => {
            incoming.once("aborted", () => resolve());
            incoming.once("data", () => client.destroy());
        });
    });
    client.write(frame("cancelled", 11).slice(0, -1));
    await aborted;
}

// Drop the response at the transport. The caller keeps only its request.
async function dropReply(url: string) {
    await new Promise<void>((resolve, reject) => {
        const client = request(url, {method: "POST", agent: false}, response => {
            response.destroy();
            resolve();
        });
        client.on("error", reject);
        client.end(frame("no-ack", 41));
    });
}

async function requests(implementation: string, restart: boolean) {
    const file = implementation + ".sqlite";
    const server = implementation === "reference" ? reference(file) : hosted(api, file);
    server.listen(0, "127.0.0.1");
    await once(server, "listening");
    const address = server.address();
    assert.ok(address && typeof address !== "string");
    const url = "http://127.0.0.1:" + address.port + "/rain";
    async function post(body: Uint8Array, status: number, result: string) {
        const response = await fetch(url, {method: "POST", body, signal: AbortSignal.timeout(3000)});
        assert.deepEqual([response.status, await response.text()], [status, result]);
    }
    try {
        if (!restart) {
            await cancelPending(server, url);
            await post(frame("", 0), 400, "Shape");
            await post(Uint8Array.of(1, 4), 400, "Shape");
            await post(Uint8Array.of(1, 98, 0, 0, 3), 400, "Shape");
            await post(frame("12345678901234567", 0), 400, "Shape");
            await post(Uint8Array.of(2, 0xc0, 0x80, 0, 0), 400, "Key");
            await post(Uint8Array.of(3, 0xed, 0xa0, 0x80, 0, 0), 400, "Key");
            await post(Uint8Array.of(4, 0xf4, 0x90, 0x80, 0x80, 0, 0), 400, "Key");
            await post(frame("a", 1000), 400, "Rain");
            if (implementation === "hosted") {
                const fault = new DatabaseSync(file);
                try {
                    fault.exec("CREATE TRIGGER stop BEFORE INSERT ON readings " +
                               "BEGIN SELECT RAISE(ABORT, 'storage failure'); END");
                    await post(frame("failed", 41), 503, "Indeterminate");
                    fault.exec("DROP TRIGGER stop");
                } finally {
                    fault.close();
                }
            }
            for (const [key, raw, band] of readings.slice(0, -1)) await post(frame(key, raw), 201, String(band));
            await dropReply(url);
        } else {
            await post(frame("no-ack", 41), 200, "1");
            await post(frame("no-ack", 42), 409, "Conflict");
        }
        await post(frame("☔", 1), 200, "1");
        await post(frame("☔", 2), 409, "Conflict");
    } finally {
        await new Promise<void>(resolve => server.close(() => resolve()));
    }
    if (implementation === "hosted") {
        const next = api.subscribe(() => 1);
        assert.equal(typeof next, "number");
        assert.equal(api.close(next), "Closed");
    }
    const db = new DatabaseSync(file, {readOnly: true});
    try {
        const rows = db.prepare("SELECT key, rain, band FROM readings ORDER BY rowid").all();
        assert.deepEqual(rows.map(({key, rain, band}) => [Buffer.from(key), rain, band]),
                         readings.map(([key, rain, band]) => [Buffer.from(key), rain, band]));
    } finally {
        db.close();
    }
}

if (phase === "faults") {
    allocation();
} else {
    assert.deepEqual(Object.getOwnPropertyNames(api).sort(), ["close", "submit", "subscribe", "take"]);
    assert.ok(phase === "fresh" || phase === "restart");
    if (phase === "fresh") {
        profiles();
        refusals();
        await retainedInput();
        await lifetime();
    }
    await requests("reference", phase === "restart");
    await requests("hosted", phase === "restart");
}
console.log("rain " + phase + " passed");
