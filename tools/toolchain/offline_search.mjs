// SPDX-License-Identifier: Apache-2.0
// One reader for the [offline library](../../docs/tooling/authoring-tools.md#search-by-signature-and-contract).

function tokens(text) {
    return text.match(/\??[A-Za-z_][A-Za-z_0-9]*|[0-9][A-Za-z_0-9]*|->|=>|<=|>=|==|!=|&&|\|\||\S/g) || [];
}

function signatureMatches(row, pattern) {
    if (!row.result) return false;
    const args = row.parameters.map(p => p.spelling).join(", ");
    const actual = tokens("(" + args + ") -> " + row.result);
    const bindings = new Map();
    return actual.length === pattern.length && pattern.every((token, i) => {
        if (!token.startsWith("?") || token.length === 1) return token === actual[i];
        if (!row.generics.includes(actual[i])) return false;
        if (bindings.has(token)) return bindings.get(token) === actual[i];
        if ([...bindings.values()].includes(actual[i])) return false;
        bindings.set(token, actual[i]);
        return true;
    });
}

function predicate(field, value) {
    const pattern = tokens(value);
    const normalized = pattern.join(" ");
    const exact = text => tokens(text).join(" ") === normalized;
    switch (field) {
        case "sig": return row => signatureMatches(row, pattern);
        case "module": case "kind": return row => row[field] === value;
        case "package": return row => row.package === value || row.package + "@" + row.revision === value;
        case "mode": return row => row.parameters.some(p => p.modes.includes(value));
        case "type": return row => row.parameters.some(p => exact(p.type)) || (row.result && exact(row.result));
        case "returns": return row => row.result && exact(row.result);
        case "effect": return row => row.effects.some(item =>
            exact(item) || (tokens(item).slice(0, 2).join(" ") === normalized + " ("));
        case "requires": case "ensures": case "restores":
            return row => row.contracts[field]?.some(clause =>
                (" " + tokens(clause).join(" ") + " ").includes(" " + normalized + " "));
        case "": {
            const word = value.toLowerCase();
            return row => [row.id, row.summary, row.header].some(text => text.toLowerCase().includes(word));
        }
        default: throw new Error("Unknown search field “" + field + "”.");
    }
}

export function searchLibrary(index, query) {
    if (index.schema !== 1) throw new Error("Unsupported library search index.");
    if (query.length > 2048) throw new Error("Use a shorter query.");
    const terms = [];
    const term = /(?:([a-z]+):)?(?:"([^"]+)"|([^\s"]+))(?=\s|$)/iy;
    let remaining = query.trim();
    while (remaining) {
        term.lastIndex = 0;
        const match = term.exec(remaining);
        if (!match) throw new Error("Quote a phrase with matching double quotes.");
        const [, field = "", phrase, word] = match;
        if (!field && /^[a-z]+:/i.test(word)) throw new Error("Enter a value after the field name.");
        const value = (phrase ?? word).trim();
        if (!value) throw new Error("Enter a search value.");
        terms.push(predicate(field.toLowerCase(), value));
        remaining = remaining.slice(term.lastIndex).trimStart();
    }
    const matches = index.declarations.filter(row => terms.every(test => test(row)));
    return {schema: index.schema, lock_sha256: index.lock_sha256, kernel_replayed: index.kernel_replayed, matches};
}

// CLI inputs belong to the same verified bundle as this reader.
async function run(argv) {
    const {readFileSync} = await import("node:fs");
    const {createHash} = await import("node:crypto");
    const digest = bytes => createHash("sha256").update(bytes).digest("hex");
    const read = name => readFileSync(new globalThis.URL(name, import.meta.url));
    const data = read("search.json");
    if (digest(data) !== "INDEX_SHA256") throw new Error("Library index differs from the published reference.");
    const index = JSON.parse(data.toString("utf8"));
    if (index.lock_sha256 !== digest(read("guide.lock.json"))) throw new Error("Library lock has changed.");
    if (argv[0] === "--guide" && argv.length <= 2) {
        const topics = Object.keys(index.guides).sort();
        if (argv.length === 1) {
            for (const topic of topics) {
                globalThis.process.stdout.write(topic + "   " + index.guides[topic].title + "\n");
            }
            return;
        }
        if (!topics.includes(argv[1])) throw new Error("Choose a guide from " + topics.join(", ") + ".");
        const {title, lesson, example, source} = index.guides[argv[1]];
        const status = index.kernel_replayed ? "Rocq and rocqchk passed" : "Diagnostic build · kernel replay skipped";
        globalThis.process.stdout.write([title, lesson, example, source].join("\n\n") + "\n" + status + "\n");
        return;
    }
    if (argv.length !== 1) throw new Error("Usage: node search.mjs 'QUERY' | --guide [TOPIC]");
    globalThis.process.stdout.write(JSON.stringify(searchLibrary(index, argv[0])) + "\n");
}

if (globalThis.process?.argv?.[1]) {
    const {pathToFileURL} = await import("node:url");
    if (import.meta.url === pathToFileURL(globalThis.process.argv[1]).href) {
        try {
            await run(globalThis.process.argv.slice(2));
        } catch (error) {
            globalThis.process.stderr.write(error.message + "\n");
            globalThis.process.exitCode = 1;
        }
    }
}
