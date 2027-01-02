# SPDX-License-Identifier: Apache-2.0
"""Build the GitHub Pages artifact from the Playground assets and tracked Markdown."""

import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from html import escape
from pathlib import Path
from textwrap import shorten
from typing import cast, override
from urllib.parse import quote
from xml.etree import ElementTree

from markdown_it import MarkdownIt
from markdown_it.renderer import RendererHTML
from markdown_it.token import Token
from markdown_it.utils import EnvType, OptionsDict

from toolchain import corpus, site_monaco
from toolchain.site_highlight import CodeHighlighter
from toolchain.site_html import minify_html
from toolchain.site_links import (
    COMMON_STYLESHEET,
    LLMS_INDEX,
    SitePaths,
    add_heading_ids,
    relative_route,
)
from toolchain.site_markdown import rewrite_markdown

SITE_URL = "https://symbiogenesis.github.io/HoldFast/"
_SITE_NAME = "HoldFast"
_WEBSITE = {
    "@type": "WebSite", "@id": SITE_URL + "#website", "name": _SITE_NAME, "url": SITE_URL, "inLanguage": "en",
}
_LANGUAGE = {
    "@type": "ComputerLanguage", "@id": SITE_URL + "#language", "name": "HoldFast",
    "url": SITE_URL + "language/reference/",
}
_PREVIEW_IMAGE = "playground-preview.png"
_HTML_CONTENT_TYPE = "text/html; charset=utf-8"
_APP_SCRIPT_PREFIX = b'<script id="holdfast-app" '
_GUIDES = {
    "getting-started/": "Getting started",
    "effect-system/": "Effect system",
    "borrow-checking/": "Borrow checking",
    "graded-types/": "Graded types",
    "dependent-types/": "Dependent types",
    "formal-verification/": "Formal verification",
}
_NAVIGATION_LINKS = {**_GUIDES, "documentation/": "Documentation"}
_CONTENT_TYPES = {
    ".html": _HTML_CONTENT_TYPE,
    ".md": "text/markdown; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".mjs": "text/javascript; charset=utf-8",
    ".ttf": "font/ttf",
    ".txt": "text/plain; charset=utf-8",
    ".wasm": "application/wasm",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".gif": "image/gif",
    ".webp": "image/webp",
    ".xml": "application/xml; charset=utf-8",
}
_METADATA = re.compile(r"<!-- (seo-title|description): ([^\n]+?) -->")
_ANCHOR = r'<a id="([^\s"<>]+)">'
_ANCHOR_BLOCK = re.compile(_ANCHOR + r"</a>\s*")


@dataclass(frozen=True)
class SiteFile:
    body: bytes
    content_type: str


def source_modified_dates(root: Path) -> dict[str, str]:
    """Read the last change to each page source on the branch being published."""
    sources = ("--", "docs/index.html", "docs/*.md", "PLAN.md")
    # Compare merges with their first parent. A shallow boundary looks like a
    # root commit, so exclude root diffs instead of dating every file there.
    history = iter(corpus._git(
        root, "--no-replace-objects", "-c", "log.showRoot=false", "log", "--first-parent",
        "--no-renames", "--no-show-signature", "--format=%x00%cI", "--name-only", "-z", *sources,
    ))
    dates: dict[str, str] = {}
    timestamp = None
    for field in history:
        if not field:
            timestamp = next(history)
        elif timestamp is not None:
            dates.setdefault(field.removeprefix("\n"), timestamp)
    for source in corpus._git(root, "--no-replace-objects", "diff", "--name-only", "--no-renames", "-z", "HEAD", *sources):
        dates.pop(source, None)
    return dates


def build_site(root: Path, *, require_monaco: bool = False, minify: bool = False,
               modified: Mapping[str, str] | None = None) -> dict[str, SiteFile]:
    """Build one in-memory snapshot for Pages and the loopback asset allowlist."""
    root = root.resolve()
    paths = SitePaths(root)
    if modified is None:
        modified = dict[str, str]()
    page_dates = {"": modified.get("docs/index.html")}
    article_builder = _MarkdownArticleBuilder(paths, CodeHighlighter(root))
    monaco_assets = site_monaco.assets(root, required=require_monaco)
    files = {name: SiteFile(body, _CONTENT_TYPES[Path(name).suffix]) for name, body in monaco_assets.items()}
    common_css = _source_path(root, COMMON_STYLESHEET).read_bytes()
    for source, destination in paths.asset_paths.items():
        if destination in files:
            raise ValueError(f"tracked asset collides with Monaco bundle: {destination}")
        asset_bytes = _source_path(root, source).read_bytes()
        if destination == "index.html":
            asset_bytes = _homepage(asset_bytes, with_monaco=bool(monaco_assets), modified=page_dates[""])
        if destination in {"style.css", "topic.css"}:
            asset_bytes = common_css + b"\n" + asset_bytes
        files[destination] = SiteFile(asset_bytes, _CONTENT_TYPES.get(Path(destination).suffix, "application/octet-stream"))
    for source, route in paths.page_routes.items():
        markdown = _source_path(root, source).read_text(encoding="utf-8")
        if route:
            page_dates[route] = modified.get(source)
            article_html = article_builder.build_page(source, markdown, page_dates[route])
            files[route + "index.html"] = SiteFile(article_html.encode("utf-8"), _HTML_CONTENT_TYPE)
        published_markdown = rewrite_markdown(markdown, partial(paths.rewrite_url, source))
        files[route + "index.md"] = SiteFile(published_markdown.encode("utf-8"), _CONTENT_TYPES[".md"])
    files[LLMS_INDEX] = SiteFile(_llms_index(paths).encode("utf-8"), _CONTENT_TYPES[".txt"])
    sitemap = ElementTree.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    for route, timestamp in sorted(page_dates.items()):
        url = ElementTree.SubElement(sitemap, "url")
        ElementTree.SubElement(url, "loc").text = SITE_URL + quote(route)
        if timestamp is not None:
            ElementTree.SubElement(url, "lastmod").text = timestamp
    ElementTree.indent(sitemap, space="  ")
    files["sitemap.xml"] = SiteFile(ElementTree.tostring(sitemap, encoding="utf-8", xml_declaration=True) + b"\n",
                                   _CONTENT_TYPES[".xml"])
    if minify:
        styles_and_script = {name: files[name].body for name in paths.asset_paths.values()
                             if name in {"style.css", "topic.css"} or name.endswith(".mjs")}
        for name, body in site_monaco.minify_assets(root, styles_and_script).items():
            files[name] = SiteFile(body, files[name].content_type)
        for name, asset in files.items():
            if asset.content_type == _HTML_CONTENT_TYPE:
                files[name] = SiteFile(minify_html(asset.body), _HTML_CONTENT_TYPE)
    return files


def _llms_index(paths: SitePaths) -> str:
    def markdown_url(source: str) -> str:
        return SITE_URL + quote(paths.page_routes[source]) + "index.md"

    return f"""# HoldFast

> HoldFast is a systems programming language with ownership, borrowing, and mathematical proofs.

Use the language reference and surface grammar for language rules. The first-release contract
defines the supported release boundary. The project plan tracks implementation and qualification work.

[Full documentation index]({markdown_url('docs/README.md')})

## Playground and editor tools

- [Getting started with HoldFast]({markdown_url('docs/getting-started/index.md')}): Write a function, test an edge case and fix a division guard.
- [Playground overview]({markdown_url('docs/index.md')}): Runnable example, input and output, and what each mode checks.
- [Interactive HoldFast Playground]({SITE_URL}): Edit and run examples in a browser.
- [Native feature tour]({markdown_url('docs/tooling/feature-tour.md')}): Check a span copy, find a publication bug and repair a proof.
- [Playground contract]({markdown_url('docs/tooling/playground.md')}): Local setup, editor behavior, and compiler modes.

## Syntax and semantics

- [Language reference]({markdown_url('docs/language/reference.md')}): Syntax, semantics, and tool coverage.
- [Surface grammar]({markdown_url('docs/language/surface-grammar.md')}): Lexical rules, grammar, and formatting.
- [Effect system]({markdown_url('docs/effect-system/index.md')}): Read, write, and call bounds, inference, and confinement.

## Ownership and resource use

- [Borrow checking]({markdown_url('docs/borrow-checking/index.md')}): Ownership transfers, parameter modes, and loan lifetimes.
- [Graded types]({markdown_url('docs/graded-types/index.md')}): Exact, bounded, and type-only uses.

## Types and proofs

- [Dependent types]({markdown_url('docs/dependent-types/index.md')}): Length-indexed vectors and checked indexing.
- [Formal verification]({markdown_url('docs/formal-verification/index.md')}): Contracts, proof obligations, and Rocq replay.
- [Mathematical elaborator]({markdown_url('docs/tooling/elaboration-prototype.md')}): Supported dependent mathematics and proof replay.

## Compiler and assurance

- [Packet validator walkthrough]({markdown_url('docs/tooling/packet-walkthrough.md')}) shows the buffer and returned view for four packet inputs.
- [Verification strategy]({markdown_url('docs/assurance/verification-strategy.md')}): Mechanization and evidence boundaries.

## Release and roadmap

- [First-release contract]({markdown_url('docs/language/first-release.md')}): Release scope and qualification requirements.
- [Project plan]({markdown_url('PLAN.md')}): Outstanding work and acceptance conditions.
"""


def _homepage(html: bytes, *, with_monaco: bool, modified: str | None = None) -> bytes:
    if html.count(_APP_SCRIPT_PREFIX) != 1:
        raise ValueError("site homepage needs one HoldFast app script")
    structured_data = _json_ld({
        **_WEBSITE, "about": _LANGUAGE,
        "description": "HoldFast is a systems programming language for writing code and mathematical proofs in the same file.",
        "image": SITE_URL + _PREVIEW_IMAGE,
        "mainEntity": {
            "@type": "WebApplication", "@id": SITE_URL + "#playground", "name": "HoldFast Playground",
            "url": SITE_URL, "applicationCategory": "DeveloperApplication", "isAccessibleForFree": True,
            "browserRequirements": "JavaScript enabled",
            "description": "Edit HoldFast programs, evaluate expressions and inspect Gallina output in the browser.",
        },
    }, modified)
    app_script_prefix = _APP_SCRIPT_PREFIX + (b"data-monaco " if with_monaco else b"")
    return html.replace(_APP_SCRIPT_PREFIX, structured_data.encode("utf-8") + b"\n    " + app_script_prefix, 1)


def _json_ld(data: dict[str, object], modified: str | None) -> str:
    if modified is not None:
        data["dateModified"] = modified
    body = json.dumps({"@context": "https://schema.org", **data}, ensure_ascii=False, separators=(",", ":"))
    return '<script type="application/ld+json">' + body.replace("<", "\\u003c") + "</script>"


def _source_path(root: Path, source: str) -> Path:
    path = root / source
    if path.resolve() != path:
        raise ValueError(f"site source must be a regular file in the checkout: {source}")
    return path


def write_site(files: dict[str, SiteFile], output: Path) -> None:
    """Write the artifact to a fresh directory so deleted routes cannot survive a build."""
    output.mkdir(parents=True)
    for name, asset in files.items():
        path = output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(asset.body)


def _inline_text(token: Token) -> str:
    if token.children is None:
        return token.content
    return "".join(_inline_text(child) if child.type not in {"html_inline", "softbreak", "hardbreak"}
                   else " " for child in token.children)


def _paragraph_at(tokens: list[Token], index: int) -> Token | None:
    if index + 2 < len(tokens) and [token.type for token in tokens[index:index + 3]] == [
            "paragraph_open", "inline", "paragraph_close"]:
        return tokens[index + 1]
    return None


def _section_headings(tokens: list[Token]) -> list[tuple[str, str]]:
    headings = []
    for index, token in enumerate(tokens):
        if token.type == "heading_open" and token.tag == "h2":
            anchor = token.attrGet("id")
            if isinstance(anchor, str):
                headings.append((anchor, _inline_text(tokens[index + 1]).strip()))
    return headings


class _ArticleRenderer(RendererHTML):
    def __init__(self, highlighter: CodeHighlighter) -> None:
        self.highlighter = highlighter
        super().__init__()

    @override
    def fence(self, tokens: Sequence[Token], idx: int, options: OptionsDict, env: EnvType) -> str:
        token = tokens[idx]
        return self.highlighter.render_figure(token.content, token.info)

    code_block = fence

    @override
    def html_block(self, tokens: Sequence[Token], idx: int, options: OptionsDict, env: EnvType) -> str:
        content = tokens[idx].content
        if content.lstrip().startswith("<!--"):
            return ""
        lines = []
        for line in content.splitlines():
            if anchor := _ANCHOR_BLOCK.fullmatch(line.strip()):
                lines.append(f'<a id="{escape(anchor[1])}"></a>')
            else:
                lines.append(escape(line, quote=False))
        return "\n".join(lines) + "\n"

    @override
    def html_inline(self, tokens: Sequence[Token], idx: int, options: OptionsDict, env: EnvType) -> str:
        raw = tokens[idx].content
        if ((anchor := re.fullmatch(_ANCHOR, raw)) and idx + 1 < len(tokens)
                and tokens[idx + 1].type == "html_inline" and tokens[idx + 1].content == "</a>"):
            return f'<a id="{escape(anchor[1])}">'
        if (raw == "</a>" and idx > 0 and tokens[idx - 1].type == "html_inline"
                and re.fullmatch(_ANCHOR, tokens[idx - 1].content)):
            return "</a>"
        return escape(raw, quote=False)

    def table_open(self, tokens: Sequence[Token], idx: int, options: OptionsDict, env: EnvType) -> str:
        return ('<div class="topic-table" tabindex="0" role="region" aria-label="Table">'
                + self.renderToken(tokens, idx, options, env))

    def table_close(self, tokens: Sequence[Token], idx: int, options: OptionsDict, env: EnvType) -> str:
        return self.renderToken(tokens, idx, options, env).rstrip("\n") + "</div>\n"


class _MarkdownArticleBuilder:
    def __init__(self, paths: SitePaths, highlighter: CodeHighlighter) -> None:
        self.paths = paths
        self.markdown = MarkdownIt(
            "commonmark", {"html": True}, renderer_cls=lambda _: _ArticleRenderer(highlighter)
        ).enable(["table", "strikethrough"])
        self.renderer = cast("RendererHTML", self.markdown.renderer)

    def _rewrite_links(self, source: str, tokens: list[Token]) -> None:
        url_attributes = {"link_open": "href", "image": "src"}
        for token in tokens:
            attribute = url_attributes.get(token.type)
            if attribute is not None and isinstance(target := token.attrGet(attribute), str) and target:
                token.attrSet(attribute, self.paths.rewrite_url(source, target))
            if token.children is not None:
                self._rewrite_links(source, token.children)

    def _render_blocks(self, tokens: list[Token]) -> str:
        return self.renderer.render(tokens, self.markdown.options, {})

    def _render_inline(self, token: Token) -> str:
        return self.renderer.renderInline(token.children or [], self.markdown.options, {})

    def _render_guide_actions(self, token: Token) -> str:
        children = token.children or []
        first_link = next((child for child in children if child.type == "link_open"), None)
        if first_link is None:
            return self._render_blocks([Token("paragraph_open", "p", 1), token, Token("paragraph_close", "p", -1)])
        first_link.attrSet("class", "topic-action")
        actions = [child for child in children if child.type != "text" or child.content.strip() != "·"]
        return f'<div class="topic-actions">{self.renderer.renderInline(actions, self.markdown.options, {})}</div>'

    def build_page(self, source: str, markdown: str, modified: str | None) -> str:
        route = self.paths.page_routes[source]
        tokens = self.markdown.parse(markdown)
        add_heading_ids(tokens)
        self._rewrite_links(source, tokens)
        heading_index = next(
            (index for index, token in enumerate(tokens)
             if token.type == "heading_open" and token.tag == "h1" and token.level == 0), None
        )
        if heading_index is None:
            raise ValueError(f"{source}: a published document needs a level-one title")
        heading = tokens[heading_index + 1]
        title = _inline_text(heading).strip()
        anchor = escape(str(tokens[heading_index].attrGet("id")))
        metadata = dict(_METADATA.findall("\n".join(
            token.content for token in tokens[:heading_index] if token.type == "html_block"
        )))
        body_start = heading_index + 3
        lead_html = ""
        summary = title
        if intro := _paragraph_at(tokens, body_start):
            lead_html = f'<p class="topic-lead">{self._render_inline(intro)}</p>'
            summary = _inline_text(intro)
            body_start += 3
        actions_html = ""
        if route in _GUIDES and (action := _paragraph_at(tokens, body_start)):
            actions_html = self._render_guide_actions(action)
            body_start += 3
        body_tokens = tokens[:heading_index] + tokens[body_start:]
        heading_html = self._render_inline(heading)
        if route in _GUIDES:
            guide_label = escape(_GUIDES[route].capitalize())
            if heading_html.startswith(guide_label):
                heading_html = f'<span class="title-accent">{guide_label}</span>' + heading_html.removeprefix(guide_label)
        description = metadata.get("description", shorten(summary, width=160, placeholder="…"))
        search_title = metadata.get("seo-title", title)
        if _SITE_NAME.casefold() not in search_title.casefold():
            search_title += f" | {_SITE_NAME}"
        schema_type = "TechArticle"
        if source.endswith("/README.md"):
            schema_type = "CollectionPage"
        elif route == "plan/":
            schema_type = "WebPage"
        return _page_html(
            route=route, title=search_title, heading=title, description=description, schema_type=schema_type,
            intro_html=f'<h1 id="{anchor}">{heading_html}</h1>{lead_html}{actions_html}',
            toc_html=_table_of_contents(_section_headings(body_tokens)), content_html=self._render_blocks(body_tokens),
            source_url=self.paths.repository_source_url(source), modified=modified,
        )


def _table_of_contents(headings: list[tuple[str, str]]) -> str:
    if len(headings) < 4:
        return ""
    links = "\n".join(f'<li><a href="#{escape(quote(anchor))}">{escape(title)}</a></li>'
                      for anchor, title in headings)
    return f'<nav class="topic-toc" aria-label="On this page"><h2>On this page</h2><ul>\n{links}\n</ul></nav>'


def _breadcrumbs(route: str, heading: str) -> tuple[str, dict[str, object]]:
    trail = [("", _SITE_NAME)]
    if route != "documentation/":
        trail.append(("documentation/", "Documentation"))
    if route.startswith("extensions/") and route != "extensions/":
        trail.append(("extensions/", "Extension designs"))
    trail.append((route, heading))
    schema_items = []
    list_items = []
    for position, (path, label) in enumerate(trail, 1):
        schema_items.append({"@type": "ListItem", "position": position, "name": label, "item": SITE_URL + quote(path)})
        if path == route:
            list_items.append(f'<li aria-current="page">{escape(label)}</li>')
        else:
            list_items.append(f'<li><a href="{escape(relative_route(route, path))}">{escape(label)}</a></li>')
    breadcrumb_html = '<nav class="breadcrumbs" aria-label="Breadcrumb"><ol>' + "".join(list_items) + "</ol></nav>"
    return breadcrumb_html, {"@type": "BreadcrumbList", "itemListElement": schema_items}


def _page_html(*, route: str, title: str, heading: str, description: str, schema_type: str, intro_html: str, toc_html: str,
               content_html: str, source_url: str, modified: str | None) -> str:
    url = SITE_URL + quote(route)
    breadcrumb_html, breadcrumb_schema = _breadcrumbs(route, heading)
    schema: dict[str, object] = {
        "@type": schema_type, "url": url, "description": description, "inLanguage": "en",
        "isPartOf": _WEBSITE, "about": _LANGUAGE, "isBasedOn": source_url, "isAccessibleForFree": True,
    }
    if schema_type == "TechArticle":
        schema["@id"] = url + "#article"
        schema["headline"] = heading
        schema["mainEntityOfPage"] = {"@type": "WebPage", "@id": url, "name": title, "breadcrumb": breadcrumb_schema}
    else:
        schema["@id"] = url
        schema["name"] = heading
        schema["breadcrumb"] = breadcrumb_schema
    structured_data = _json_ld(schema, modified)
    open_graph_type = "article" if schema_type == "TechArticle" else "website"
    title, description = escape(title), escape(description)
    canonical_url = escape(url)
    home_url = escape(relative_route(route, ""))
    icon_url = escape(relative_route(route, "holdfast-icon.svg"))
    stylesheet_url = escape(relative_route(route, "topic.css"))
    llms_url = escape(relative_route(route, LLMS_INDEX))
    nav_links = []
    for path, label in _NAVIGATION_LINKS.items():
        current_attribute = ' aria-current="page"' if path == route else ""
        nav_links.append(f'<a class="nav-item" href="{escape(relative_route(route, path))}"{current_attribute}>{label}</a>')
    navigation_html = "\n                ".join(nav_links)
    return f"""<!doctype html>
<html lang="en">
<head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <meta name="color-scheme" content="dark">
    <meta name="referrer" content="no-referrer">
    <title>{title}</title>
    <meta name="description" content="{description}">
    <meta name="robots" content="max-image-preview:large">
    <link rel="canonical" href="{canonical_url}">
    <link rel="describedby" href="{llms_url}">
    <link rel="alternate" type="text/markdown" href="index.md">
    <meta property="og:type" content="{open_graph_type}">
    <meta property="og:site_name" content="{_SITE_NAME}">
    <meta property="og:title" content="{title}">
    <meta property="og:description" content="{description}">
    <meta property="og:url" content="{canonical_url}">
    <meta property="og:image" content="{SITE_URL}{_PREVIEW_IMAGE}">
    <meta property="og:image:type" content="image/png">
    <meta property="og:image:width" content="1200">
    <meta property="og:image:height" content="630">
    <meta property="og:image:alt" content="HoldFast Playground. Systems programming and formal proofs.">
    <meta name="twitter:card" content="summary_large_image">
    <link rel="icon" type="image/svg+xml" href="{icon_url}">
    <link rel="stylesheet" href="{stylesheet_url}">
    {structured_data}
</head>
<body class="topic-page">
    <header class="topic-header">
        <div class="topic-header-inner">
            <a class="brand" href="{home_url}" aria-label="HoldFast Playground home">
                <img class="brand-mark" src="{icon_url}" width="36" height="36" alt="">
                <span class="brand-wordmark">HoldFast<span class="brand-pill">Playground</span></span>
            </a>
            <nav class="topic-nav" aria-label="Documentation">
                {navigation_html}
            </nav>
        </div>
    </header>
    <main class="topic-main">
        <article>
            <header class="topic-intro">{breadcrumb_html}{intro_html}</header>
            <div class="topic-content">
{toc_html}
{content_html}
            </div>
            <footer class="topic-source">
                <a href="index.md">Read Markdown</a> · <a href="{escape(source_url)}">View source on GitHub</a>
            </footer>
        </article>
    </main>
</body>
</html>
"""
