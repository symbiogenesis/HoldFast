// SPDX-License-Identifier: Apache-2.0
// [Hosted rain gauge](../../docs/language/application-profile.md#rain-gauge-application).
import { createServer } from "node:http";
import { DatabaseSync } from "node:sqlite";

type Subscription = {
    subscribe(fn: (key: string, rain: number) => number): number | string;
    close(handle: number): string;
    submit(handle: number, frame: Uint8Array): number | string;
    take(handle: number): Buffer | string;
};

export function hosted(binding: Subscription, path: string) {
    const db = new DatabaseSync(path);
    const handle = binding.subscribe((key, rain) => rain);
    if (typeof handle !== "number") {
        db.close();
        throw new Error(handle);
    }
    try {
        db.exec("CREATE TABLE IF NOT EXISTS readings (key BLOB PRIMARY KEY, rain INTEGER, band INTEGER) STRICT");
        const write = db.prepare("INSERT INTO readings VALUES (?, ?, ?) ON CONFLICT(key) DO NOTHING");
        const read = db.prepare("SELECT rain, band FROM readings WHERE key=?");
        const server = createServer((request, reply) => {
            function send(status: number, message: string) {
                reply.writeHead(status).end(message);
            }
            if (request.url !== "/rain" || request.method !== "POST") {
                request.resume();
                return send(404, "Route");
            }
            const bytes = Buffer.alloc(19);
            let used = 0;
            request.on("error", () => reply.destroy());
            request.on("data", (chunk: Buffer) => {
                if (used + chunk.length <= bytes.length) chunk.copy(bytes, used);
                used = Math.min(20, used + chunk.length);
            });
            request.on("end", () => {
                if (used > bytes.length) return send(400, "Shape");
                const result = binding.submit(handle, bytes.subarray(0, used));
                if (typeof result === "string") {
                    return send(["Shape", "Key", "Rain"].includes(result) ? 400 : 503, result);
                }
                const record = binding.take(handle);
                if (typeof record === "string") return send(503, record);
                const key = record.subarray(1, 1 + record[0]);
                const rain = record.readUInt16BE(record.length - 3);
                try {
                    const { changes } = write.run(key, rain, result);
                    if (changes === 1) return send(201, String(result));
                    const previous = read.get(key);
                    if (previous?.rain === rain) return send(200, String(previous.band));
                    return send(409, "Conflict");
                } catch {
                    return send(503, "Indeterminate");
                }
            });
        });
        server.once("close", () => {
            binding.close(handle);
            db.close();
        });
        return server;
    } catch (error) {
        binding.close(handle);
        db.close();
        throw error;
    }
}
