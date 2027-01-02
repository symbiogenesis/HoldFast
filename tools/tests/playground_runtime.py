# SPDX-License-Identifier: Apache-2.0
"""Run the same [Playground](../../docs/tooling/playground.md) probes in Node and Chromium."""

import json
import os
import re
import shutil
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import override

from tests.harness import ensure, temporary_directory
from toolchain import playground_browser, trace_browser

_NODE_SETUP = r"""
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const playgroundDir = process.argv[2];
const appPath = path.join(playgroundDir, "app.mjs");
const htmlPath = path.join(playgroundDir, "index.html");
const html = fs.readFileSync(htmlPath, "utf8");

const appUrl = pathToFileURL(appPath).href;
"""

_WORKER_SETUP = r"""
const html = await (await fetch("/index.html")).text();
const appUrl = new URL("/app.mjs", import.meta.url).href;
Object.defineProperty(globalThis, "location", {configurable: true, writable: true, value: null});
"""

_PROBE_PAGE = b"""<!doctype html><meta charset="utf-8"><pre id="holdfast-browser-observation"></pre>
<script>
const worker = new Worker("/worker.mjs", {type: "module"});
function finish(data) {
  document.querySelector("pre").textContent = JSON.stringify(data);
  fetch("/done");
}
worker.onmessage = event => finish({version: navigator.userAgent, parity: event.data});
worker.onerror = event => finish({error: event.message, line: event.lineno});
</script><img src="/wait">"""


def _worker_results(browser: Path, docs: Path, script: str) -> tuple[str, str]:
    """Hold the load event until the module worker finishes its real-time checks."""
    finished = threading.Event()
    worker = _WORKER_SETUP + script + "\npostMessage(parity);"
    assets = {
        "/": ("text/html", _PROBE_PAGE),
        "/worker.mjs": ("text/javascript", worker.encode()),
        "/app.mjs": ("text/javascript", (docs / "app.mjs").read_bytes()),
        "/index.html": ("text/html", (docs / "index.html").read_bytes()),
        **{f"/compiler/{asset.name}": ("text/javascript", asset.read_bytes())
           for asset in (docs / "compiler").glob("*.mjs")},
    }

    class Handler(BaseHTTPRequestHandler):
        @override
        def log_message(self, format: str, *args: object) -> None:
            """Keep the test fixture quiet."""

        def do_GET(self) -> None:
            if self.path == "/wait":
                finished.wait(15)
            elif self.path == "/done":
                finished.set()
            mime, body = assets.get(self.path.partition("?")[0], ("text/plain", b""))
            self.send_response(200 if body else 204)
            self.send_header("Content-Type", mime + "; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server, temporary_directory() as temp:
        thread = threading.Thread(target=server.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        try:
            result = trace_browser.dump_dom(
                browser, temp / "profile", f"http://127.0.0.1:{server.server_port}/",
                extra_args=("--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1",),
            )
        finally:
            finished.set()
            server.shutdown()
            thread.join()
    data = trace_browser.read_observation(result.stdout)
    if not isinstance(data, dict) or "parity" not in data:
        raise AssertionError(f"Playground worker in {browser} failed: {data}")
    engine = re.search(r"HeadlessChrome/[\d.]+", data["version"])
    version = engine[0] if engine else data["version"]
    return f"{browser.name} ({version})", json.dumps(data["parity"], sort_keys=True)


def _node_results(node: str | None, docs: Path, script: str) -> tuple[str, str]:
    if node is not None:
        host = "host"
        cmd = [node, "--input-type=module", "-", str(docs)]
    elif sys.platform == "win32" and shutil.which("wsl.exe") is not None:
        host = "WSL"
        drive = docs.drive.rstrip(":").lower()
        rel = docs.as_posix().split(":/", 1)[1]
        cmd = ["wsl.exe", "-u", "root", "-e", "node", "--input-type=module", "-", f"/mnt/{drive}/{rel}"]
    else:
        raise AssertionError("Playground tests require Node.js or an installed Chromium browser")
    done = subprocess.run(
        cmd,
        cwd=docs,
        input=_NODE_SETUP + script + "\nconsole.log(JSON.stringify({version: process.version, parity}));",
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=30,
    )
    ensure(
        done.returncode == 0,
        f"playground app.mjs runtime or UI startup check failed (exit {done.returncode}):\n{done.stderr or done.stdout}",
    )
    data = json.loads(done.stdout)
    return f"{host} Node.js {data['version']}", json.dumps(data["parity"], sort_keys=True)


def run_playground_script(script: str, *, mode: str | None = None) -> tuple[str, str]:
    """Return runtime identity and serialized parity from a module script that imports appUrl."""
    if mode is None:
        mode = os.environ.get("HOLDFAST_PLAYGROUND_RUNTIME", "auto")
    docs = Path(__file__).resolve().parents[2] / "docs"
    if mode not in {"auto", "node", "browser", "both"}:
        raise ValueError("HOLDFAST_PLAYGROUND_RUNTIME must be auto, node, browser or both")
    node = shutil.which("node")
    if mode == "node" or (mode == "auto" and node is not None):
        return _node_results(node, docs, script)
    browser = playground_browser.installed_browser()
    if browser is None:
        if mode == "auto":
            return _node_results(node, docs, script)
        raise AssertionError("No installed Chromium browser found for Playground tests")
    worker, parity = _worker_results(browser, docs, script)
    if mode == "both":
        runtime, expected = _node_results(node, docs, script)
        ensure(parity == expected, f"Playground results differ between {worker} and {runtime}")
        worker += " and " + runtime
    return worker, parity
