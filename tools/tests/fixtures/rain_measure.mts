// SPDX-License-Identifier: Apache-2.0
// Server process for one [paired application run](../../../docs/language/application-profile.md#rain-gauge-application).
import assert from "node:assert/strict";
import { once } from "node:events";
import { readFileSync, writeFileSync, renameSync } from "node:fs";
import { createRequire } from "node:module";

const [side, addon] = process.argv.slice(2);
assert.ok(side === "reference" || side === "hosted");
const server = side === "reference"
    ? (await import("./rain_reference.mts")).reference("trial.sqlite")
    : (await import("../../toolchain/rain_host.mts")).hosted(
        createRequire(import.meta.url)(addon), "trial.sqlite");
server.listen(0, "127.0.0.1");
await once(server, "listening");
const address = server.address();
assert.ok(address && typeof address !== "string");
writeFileSync("listening", String(address.port));
renameSync("listening", "ready");
process.stdin.resume();
await once(process.stdin, "end");
await new Promise<void>(resolve => server.close(() => resolve()));
// The current address space excludes the Python driver's pre-exec peak.
const highWater = /^VmHWM:\s+(\d+)\s+kB$/m.exec(readFileSync("/proc/self/status", "utf8"));
assert.ok(highWater);
console.log(highWater[1]);
