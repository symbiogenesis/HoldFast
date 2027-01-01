# SPDX-License-Identifier: Apache-2.0
"""Exercise the generated site's Monaco worker and plain-text mode in Chromium."""

import os
import shutil
import sys
import tempfile
import threading
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from os import PathLike
from pathlib import Path
from typing import override

from toolchain import trace_browser

_EDITOR_PROBE_SCRIPT = b"""\
const workers = [];
window.Worker = class extends window.Worker {
  constructor(url, options) {
    super(url, options);
    const worker = {url: String(url), type: options.type, messages: 0, errors: 0};
    this.addEventListener('message', () => worker.messages++);
    this.addEventListener('error', () => worker.errors++);
    workers.push(worker);
  }
};
const $ = id => document.getElementById(id);
async function waitFor(predicate) {
  while (!predicate()) await new Promise(resolve => setTimeout(resolve, 25));
}
function highlightedModule() {
  const tokens = [...document.querySelectorAll('#editor .view-line span')];
  const keyword = tokens.find(token => token.textContent.trim() === 'module');
  const name = tokens.find(token => token.textContent.trim() === 'Playground');
  return keyword && name && getComputedStyle(keyword).color !== getComputedStyle(name).color;
}
async function runConsole() {
  $('evaluate-button').click();
  await waitFor(() => $('console-result').querySelector('.result-value'));
  return $('console-result').querySelector('.result-value').textContent;
}
async function checkRichHover(languages, active) {
  const provider = languages.registerHoverProvider('holdfast', {
    provideHover: () => ({contents: [{
      value: '<strong>HoldFast probe</strong> <hf-sample>text</hf-sample>',
      supportHtml: true,
    }]}),
  });
  try {
    active.setPosition({lineNumber: 1, column: 1});
    await active.getAction('editor.action.showHover').run();
    const label = () => [...document.querySelectorAll('strong')].find(node => node.textContent === 'HoldFast probe');
    await waitFor(label);
    const paragraph = label().parentElement;
    return paragraph.textContent.trim() === 'HoldFast probe text' && !paragraph.querySelector('hf-sample');
  } finally {
    provider.dispose();
  }
}
async function checkGrouping(edit) {
  $('examples').value = 'division';
  $('examples').dispatchEvent(new Event('change'));
  const slider = () => $('console-arguments').querySelector('input[type="range"][aria-label="Adjust count"]');
  await waitFor(slider);
  const count = slider();
  count.value = '20';
  count.dispatchEvent(new Event('input', {bubbles: true}));
  const groups = await runConsole();
  $('console-function').value = 'HasFullGroup';
  $('console-function').dispatchEvent(new Event('change'));
  const full = await runConsole();

  const source = $('source-fallback').value;
  edit(source.replace('if (size != 0)', 'if (count != 0)'));
  $('compile-button').click();
  const retry = () => $('diagnostics').querySelector('.try-counterexample');
  await waitFor(() => !$('problems-panel').hidden && retry());
  retry().click();
  const staged = !$('console-panel').hidden && $('expression').value === 'Groups(1, 0)' &&
    $('value-type').value === 'Nat' && !$('console-result').querySelector('.result-value');
  edit(source);
  $('compile-button').click();
  await waitFor(() => !$('download-output').disabled);
  $('console-tab').click();
  const repaired = await runConsole();
  return {groups, full, staged, repaired};
}
// The app module finishes before its dynamic editor import, so an early edit can exercise the handoff.
$('holdfast-app').addEventListener('load', async () => {
  const result = {};
  const withEditor = location.pathname === '/HoldFast/';
  const example = new URLSearchParams(location.search).get('example');
  const earlyEdit = !!example || !withEditor;
  try {
    result.visibleBeforeScroll = ['pillars', 'tour', 'verification', 'specifications']
      .every(id => $(id).checkVisibility({opacityProperty: true, visibilityProperty: true}));
    const source = $('source-fallback');
    const initial = source.value;
    const edited = initial + '\\n// first edit';
    if ($('editor-notice').hidden) throw new Error('Editor load did not start with the page');
    if (earlyEdit) {
      source.focus();
      source.value = edited;
      source.dispatchEvent(new Event('input', {bubbles: true}));
      source.setSelectionRange(2, 5, 'backward');
    }
    await waitFor(() => $('connection-label').textContent === 'In-browser engine ready');
    let edit;
    if (withEditor) {
      await waitFor(() => document.querySelector('#editor .monaco-editor') && $('source-fallback').hidden);
      result.styled = Array.from(document.styleSheets).some(sheet => sheet.href?.endsWith('/monaco/editor.css'));
      result.singleTransfer = ['editor.css', 'editor.js'].every(name => {
        const url = new URL('./monaco/' + name, document.baseURI).href;
        const transfers = performance.getEntriesByName(url, 'resource').filter(entry => entry.transferSize > 0);
        return transfers.length === 1;
      });
      const {editor, languages} = await import('./monaco/editor.js');
      const original = editor.getModels().find(model => model.getLanguageId() === 'holdfast');
      const active = editor.getEditors().find(item => item.getModel() === original);
      result.eager = original.getValue() === (earlyEdit ? edited : initial) &&
        $('examples').value === (example || 'squares');
      edit = source => original.setValue(source);
      if (earlyEdit) {
        const selection = active.getSelection();
        result.preserved = active.hasTextFocus() &&
          selection.selectionStartColumn === 6 && selection.positionColumn === 3;
        result.sanitized = await checkRichHover(languages, active);
        edit(initial);
      } else {
        await waitFor(() => {
          // Flush pending paints since Chromium's virtual clock can outrun animation frames.
          active.render();
          return highlightedModule();
        });
        result.highlighted = true;
      }
      $('examples').value = 'squares';
      $('examples').dispatchEvent(new Event('change'));
      const modified = editor.createModel(original.getValue() + '\\n// a change', 'holdfast');
      const container = document.createElement('div');
      document.body.append(container);
      const diff = editor.createDiffEditor(container, {dimension: {width: 600, height: 200}});
      diff.setModel({original, modified});
      await waitFor(() => diff.getLineChanges()?.length && workers.some(worker => worker.messages > 0));
      result.worker = workers.some(worker => new URL(worker.url).origin === location.origin &&
        new URL(worker.url).pathname.endsWith('/monaco/worker.js') && worker.type === 'module' &&
        worker.messages > 0 && worker.errors === 0);
      diff.dispose();
      modified.dispose();
      container.remove();
    } else {
      await waitFor(() => $('editor-notice').textContent.startsWith('Plain-text mode'));
      result.fallback = !$('source-fallback').hidden && $('editor').hidden;
      edit = source => {
        $('source-fallback').value = source;
        $('source-fallback').dispatchEvent(new Event('input'));
      };
      result.preserved = source.value === edited && document.activeElement === source &&
        source.selectionStart === 2 && source.selectionEnd === 5 && source.selectionDirection === 'backward';
      edit(initial);
    }
    $('compile-button').click();
    await waitFor(() => !$('download-output').disabled);
    result.compiled = true;
    $('intro-run').click();
    await waitFor(() => $('console-result').textContent.includes('49'));
    result.evaluated = true;
    if (!withEditor) {
      const value = $('console-result').querySelector('.result-value').getBoundingClientRect();
      result.mobileResult = innerWidth <= 820 && value.bottom <= innerHeight &&
        value.top >= document.querySelector('.topbar').getBoundingClientRect().bottom;
      $('toggle-source').click();
      result.collapsed = !$('editor-shell').checkVisibility();
      $('toggle-source').click();
      result.expanded = $('editor-shell').checkVisibility();
    }
    const examples = document.querySelectorAll('.example-link');
    result.examples = {};
    for (const link of examples) {
      const key = new URL(link.href).searchParams.get('example');
      link.click();
      if ($('examples').value !== key) throw new Error('Example link mismatch: ' + key);
      const value = await runConsole();
      if (link.querySelector(':scope > code').textContent !== $('expression').value + ' \\u2192 ' + value) {
        throw new Error('Example output mismatch: ' + key);
      }
      result.examples[key] = value;
    }
    result.grouping = await checkGrouping(edit);
    result.sameOrigin = performance.getEntriesByType('resource')
      .every(entry => new URL(entry.name).origin === location.origin);
  } catch (error) {
    result.error = String(error);
  }
  const report = document.createElement('pre');
  report.id = 'holdfast-browser-observation';
  report.textContent = JSON.stringify(result);
  document.body.append(report);
});
"""


def installed_browser() -> Path | None:
    """Find the same local Chromium engine for the audit and development tests."""
    for name in ("chromium", "chromium-browser", "google-chrome", "microsoft-edge", "msedge", "chrome"):
        if (binary := shutil.which(name)) is not None:
            return Path(binary).resolve()
    if sys.platform == "win32":
        for variable in ("ProgramFiles", "ProgramFiles(x86)", "LOCALAPPDATA"):
            directory = os.environ.get(variable, "")
            if directory:
                for relative in ("Microsoft/Edge/Application/msedge.exe", "Google/Chrome/Application/chrome.exe"):
                    binary = Path(directory) / relative
                    if binary.is_file():
                        return binary.resolve()
    return None


class _PlaygroundAssetHandler(SimpleHTTPRequestHandler):
    @override
    def guess_type(self, path: str | PathLike[str]) -> str:
        if Path(path).suffix.lower() == ".mjs":
            return "text/javascript"
        return super().guess_type(path)

    @override
    def log_message(self, format: str, *args: object) -> None:
        """Keep the HTTP fixture quiet."""


def smoke(root: Path, executable: Path, sha256: str) -> dict[str, object]:
    """Check the overview, direct links and editor failure in isolated browser profiles."""
    from toolchain.site import SiteFile, build_site, write_site

    executable = executable.resolve(strict=True)
    trace_browser.browser_identity(executable, sha256)
    files = build_site(root, require_monaco=True, minify=True)
    homepage = files["index.html"]
    files["index.html"] = SiteFile(homepage.body.replace(b"</head>", b'<script src="./browser-smoke.js"></script>\n</head>'),
                                   homepage.content_type)
    files["browser-smoke.js"] = SiteFile(_EDITOR_PROBE_SCRIPT, "text/javascript; charset=utf-8")
    observations = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-playground-browser-") as temporary:
        fixture = Path(temporary) / "site"
        write_site(files, fixture / "HoldFast")
        write_site({name: asset for name, asset in files.items() if name != "monaco/editor.js"}, fixture / "fallback")
        handler = partial(_PlaygroundAssetHandler, directory=fixture)
        with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                editor = {"eager": True, "styled": True, "worker": True, "singleTransfer": True}
                for name, route, expected_editor_features in (
                    ("HoldFast", "HoldFast/", {**editor, "highlighted": True}),
                    ("playground", "HoldFast/#playground", {**editor, "highlighted": True}),
                    ("example", "HoldFast/?example=division", {**editor, "preserved": True, "sanitized": True}),
                    ("fallback", "fallback/", {"fallback": True, "preserved": True, "mobileResult": True,
                                               "collapsed": True, "expanded": True}),
                ):
                    url = f"http://127.0.0.1:{server.server_port}/{route}"
                    options = ("--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1",)
                    if name == "fallback":
                        options += ("--window-size=390,844",)
                    browser_process = trace_browser.dump_dom(
                        executable, Path(temporary) / f"{name}-profile", url, virtual_time_ms=10000,
                        extra_args=options,
                    )
                    observed = trace_browser.read_observation(browser_process.stdout)
                    expected: dict[str, object] = {
                        **expected_editor_features,
                        "compiled": True, "evaluated": True, "sameOrigin": True, "visibleBeforeScroll": True,
                        "grouping": {"groups": "4", "full": "true", "staged": True, "repaired": "0"},
                        "examples": {"iteration": "1", "frames": "true", "grid": "19",
                                     "modular": "3", "quantifiers": "8", "triangle": "15"},
                    }
                    if observed != expected:
                        raise ValueError(f"unexpected browser smoke observations on {route}: {observed}")
                    observations[name] = observed
            finally:
                server.shutdown()
                thread.join()
    trace_browser.browser_identity(executable, sha256)
    return observations
