// SPDX-License-Identifier: Apache-2.0
// Independent [rain gauge reference](../../../docs/language/application-profile.md#rain-gauge-application).
import { isUtf8 } from "node:buffer";
import { createServer } from "node:http";
import { DatabaseSync } from "node:sqlite";

export function reference(path: string) {
    const db = new DatabaseSync(path);
    db.exec("CREATE TABLE IF NOT EXISTS readings (key BLOB PRIMARY KEY, rain INTEGER, band INTEGER) STRICT");
    const find = db.prepare("SELECT rain, band FROM readings WHERE key=?");
    const insert = db.prepare("INSERT INTO readings VALUES (?,?,?)");
    const server = createServer(async (request, reply) => {
        function send(status: number, message: string) {
            reply.writeHead(status).end(message);
        }
        if (request.method !== "POST" || request.url !== "/rain") {
            request.resume();
            return send(404, "Route");
        }
        let frame = Buffer.alloc(0);
        try {
            for await (const part of request) {
                if (frame.length + part.length > 19) return send(400, "Shape");
                frame = Buffer.concat([frame, part]);
            }
        } catch {
            return;
        }
        if (!frame[0] || frame[0] !== frame.length - 3) return send(400, "Shape");
        const key = frame.subarray(1, frame.length - 2);
        if (!isUtf8(key)) return send(400, "Key");
        const rain = frame.readUInt16BE(frame.length - 2);
        if (rain > 999) return send(400, "Rain");
        const old = find.get(key);
        if (old) return old.rain === rain ? send(200, String(old.band)) : send(409, "Conflict");
        const band = Number(rain > 0) + Number(rain >= 100);
        insert.run(key, rain, band);
        send(201, String(band));
    });
    server.once("close", () => db.close());
    return server;
}
