// SPDX-License-Identifier: Apache-2.0
// Local transport for the pinned [comparison worker](../../docs/extensions/proof-automation-kernel-diversity.md#rocq4all-trial).
import {readFileSync} from "node:fs";
import {stdout} from "node:process";
import {URL} from "node:url";

const wasm = readFileSync(new URL("checker.wasm", import.meta.url));
globalThis.fetch = async url => {
    if (url.href !== new URL("checker.wasm", import.meta.url).href) {
        throw new Error("Unexpected checker asset");
    }
    return new globalThis.Response(wasm);
};
globalThis.self = {postMessage: message => stdout.write(JSON.stringify(message))};
await import("./worker.mjs");
const input = readFileSync(0, "utf8");
await globalThis.self.onmessage({data: {id: 1, method: "check", input}});
