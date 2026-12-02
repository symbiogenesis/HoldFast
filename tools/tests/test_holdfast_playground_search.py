# SPDX-License-Identifier: Apache-2.0
"""Check the generated GitHub Pages artifact, including its Markdown articles."""

import json
from dataclasses import dataclass
from functools import cache
from html.parser import HTMLParser
from pathlib import PurePosixPath
from typing import override
from urllib.parse import unquote, urljoin, urlsplit
from xml.etree import ElementTree

from markdown_it import MarkdownIt

from tests.harness import TOOLS, Case, ensure
from toolchain.corpus import read_index
from toolchain.site import SiteFile, build_site

_SITE = "https://symbiogenesis.github.io/HoldFast/"
_REPO = "https://github.com/symbiogenesis/HoldFast"
_TOPICS = {
    "borrow-checking/": ("borrow checking", "#argument-modes"),
    "graded-types/": ("graded types", "?example=vectors#playground"),
    "dependent-types/": ("dependent types", "?example=vectors#playground"),
    "formal-verification/": ("formal verification", "?example=dependent#playground"),
}
_ROOT = TOOLS.parent
_PREVIEW = "playground-preview.png"


@dataclass
class _Code:
    language: str
    text: str = ""
    highlighted: bool = False


class _Page(HTMLParser):
    def __init__(self, source: bytes) -> None:
        super().__init__()
        self.canonical: list[str] = []
        self.descriptions: list[str] = []
        self.robots: list[str] = []
        self.social: dict[str, str] = {}
        self.links: set[str] = set()
        self.resources: set[str] = set()
        self.stylesheets: list[str] = []
        self.structured_data: list[str] = []
        self.ids: set[str] = set()
        self.code: list[_Code] = []
        self.captions: list[str] = []
        self.tables = 0
        self.heading_count = 0
        self.scripts = 0
        self.title = ""
        self.heading = ""
        self._text_tag = ""
        self._code: _Code | None = None
        self.feed(source.decode("utf-8"))
        self.close()

    @override
    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        if (identifier := values.get("id")) is not None:
            self.ids.add(identifier)
        if tag in {"title", "h1", "figcaption"}:
            self._text_tag = tag
        if tag == "figcaption":
            self.captions.append("")
        if tag == "h1":
            self.heading_count += 1
        if tag == "script":
            if values.get("type") == "application/ld+json":
                self._text_tag = tag
                self.structured_data.append("")
            else:
                self.scripts += 1
        if tag == "table":
            self.tables += 1
        classes = (values.get("class") or "").split()
        if tag == "code":
            language = next((name.removeprefix("language-") for name in classes if name.startswith("language-")), "")
            if language:
                self._code = _Code(language)
                self.code.append(self._code)
        if tag == "span" and self._code is not None and any(name.startswith("tok-") for name in classes):
            self._code.highlighted = True
        if tag == "meta":
            content = values.get("content") or ""
            if values.get("name") == "description":
                self.descriptions.append(content)
            if values.get("name") in {"robots", "googlebot"}:
                self.robots.append(content.casefold())
            if (property_name := values.get("property")) is not None:
                self.social[property_name] = content
        if (href := values.get("href")) is not None:
            if tag == "a":
                self.links.add(href)
            if tag == "link" and values.get("rel") == "canonical":
                self.canonical.append(href)
            if tag == "link" and values.get("rel") in {"stylesheet", "icon"}:
                self.resources.add(href)
            if tag == "link" and values.get("rel") == "stylesheet":
                self.stylesheets.append(href)
        if tag in {"img", "script"} and (src := values.get("src")) is not None:
            self.resources.add(src)

    @override
    def handle_endtag(self, tag: str) -> None:
        if tag == self._text_tag:
            self._text_tag = ""
        if tag == "code":
            self._code = None

    @override
    def handle_data(self, data: str) -> None:
        if self._text_tag == "title":
            self.title += data
        if self._text_tag == "h1":
            self.heading += data
        if self._text_tag == "figcaption":
            self.captions[-1] += data
        if self._text_tag == "script":
            self.structured_data[-1] += data
        if self._code is not None:
            self._code.text += data


@cache
def _artifact() -> dict[str, SiteFile]:
    return build_site(_ROOT)


@cache
def _pages() -> dict[str, _Page]:
    return {path.removesuffix("index.html"): _Page(asset.body)
            for path, asset in _artifact().items() if path.endswith("index.html")}


def _expected_routes() -> set[str]:
    routes = {"", "documentation/", "plan/"}
    for name in read_index(_ROOT).indexed:
        if not name.startswith("docs/") or not name.endswith(".md") or name == "docs/README.md":
            continue
        path = PurePosixPath(name).relative_to("docs")
        if path.name in {"README.md", "index.md"}:
            routes.add(path.parent.as_posix() + "/")
        else:
            routes.add(path.with_suffix("").as_posix() + "/")
    return routes


def _local_link(url: str, reference: str) -> tuple[str, str] | None:
    site = urlsplit(_SITE)
    target = urlsplit(urljoin(url, reference))
    if target.netloc != site.netloc:
        return None
    ensure(target.path.startswith(site.path), f"{url}: {reference} escapes the Pages mount")
    return unquote(target.path.removeprefix(site.path)), unquote(target.fragment)


def _published_pages() -> None:
    pages = _pages()
    expected = _expected_routes()
    ensure(set(pages) == expected,
           f"missing page routes {expected - pages.keys()}, unexpected routes {pages.keys() - expected}")
    ensure(not any(path.endswith(".md") for path in _artifact()), "the artifact contains Markdown alongside HTML")
    titles: set[str] = set()
    descriptions: set[str] = set()
    for path, page in pages.items():
        url = _SITE + path
        ensure(page.canonical == [url], f"{url}: canonical URL differs from its Pages route")
        ensure(bool(page.title.strip()) and page.heading_count == 1 and bool(page.heading.strip()),
               f"{url}: expected a title and exactly one main heading")
        ensure(len(page.descriptions) == 1 and bool(page.descriptions[0].strip()),
               f"{url}: expected a single nonempty description")
        for directive in page.robots:
            ensure(not {"noindex", "nofollow", "none"}.intersection(directive.replace(",", " ").split()),
                   f"{url}: meta robots blocks indexing or discovery")
        ensure(page.social.get("og:url") == url and page.social.get("og:image") == _SITE + _PREVIEW,
               f"{url}: social card has the wrong page URL or preview image")
        ensure(page.social.get("og:title") == page.title and page.social.get("og:description") == page.descriptions[0],
               f"{url}: social card and search metadata disagree")
        ensure(not path or not page.scripts, f"{url}: article must render without scripts")
        titles.add(page.title.strip())
        descriptions.update(page.descriptions)
        for reference in page.links | page.resources:
            local = _local_link(url, reference)
            if local is None:
                continue
            relative, fragment = local
            if relative and relative + "/" in pages:
                relative += "/"
            route = relative.removesuffix("index.html")
            destination = route + "index.html" if route in pages else relative
            ensure(destination in _artifact(), f"{url}: missing published target {reference}")
            if fragment and route in pages:
                ensure(fragment in pages[route].ids, f"{url}: missing fragment in {reference}")

    ensure(len(titles) == len(descriptions) == len(pages), "search titles and descriptions must be unique")
    links = {urljoin(_SITE, link) for link in pages[""].links}
    for route in ("documentation/", "language/reference/", "tooling/elaboration-prototype/", "plan/"):
        ensure(_SITE + route in links, f"the Playground has no crawlable link to {route}")
    for path, (topic, example) in _TOPICS.items():
        url = _SITE + path
        page = pages[path]
        ensure(url in links, f"the Playground has no crawlable link to {url}")
        ensure(topic in page.title.casefold() and topic in " ".join(page.heading.casefold().split()),
               f"{url}: title and heading should identify the topic")
        guide_links = {urljoin(url, link) for link in page.links}
        ensure(_SITE in guide_links, f"{url}: missing link to the Playground home page")
        ensure(_SITE + example in guide_links, f"{url}: missing link to the matching Playground example")
        for related in _TOPICS.keys() - {path}:
            ensure(_SITE + related in guide_links, f"{url}: missing link to the {related} guide")


def _page_assets_and_structured_data() -> None:
    files = _artifact()
    ensure("common.css" not in files, "shared style source must be assembled into the two page stylesheets")
    for name in ("style.css", "topic.css"):
        body = files[name].body
        ensure(b".brand {" in body and b".tok-keyword" in body, f"{name}: missing shared styles")
        ensure((b".workspace {" in body) == (name == "style.css"), f"{name}: incorrect Playground styles")
    for route, page in _pages().items():
        url = _SITE + route
        style = "topic.css" if route else "style.css"
        ensure([urljoin(url, link) for link in page.stylesheets] == [_SITE + style],
               f"{url}: must request only the stylesheet for its page type")
        ensure(len(page.structured_data) == 1, f"{url}: expected one structured data block")
        data = json.loads(page.structured_data[0])
        ensure(data["@context"] == "https://schema.org" and data["url"] == url and data["inLanguage"] == "en",
               f"{url}: structured data must identify the canonical page and language")
        if route:
            ensure(data["isPartOf"] == {"@id": _SITE + "#website"} and data["description"] == page.descriptions[0],
                   f"{url}: structured data differs from page metadata")
            ensure(data.get("headline", data.get("name")) == page.heading,
                   f"{url}: structured data differs from the visible heading")
            ensure(page.descriptions[0] != page.heading, f"{url}: search description only repeats the heading")
            if route in _TOPICS:
                ensure(data["@type"] == "TechArticle" and data["mainEntityOfPage"] == url,
                       f"{url}: guide metadata must identify a canonical technical article")
        else:
            ensure(data["@type"] == "WebSite" and data["@id"] == _SITE + "#website"
                   and data["mainEntity"]["@type"] == "WebApplication" and data["mainEntity"]["url"] == url,
                   f"{url}: homepage metadata must identify the website and Playground app")


def _markdown_rendering() -> None:
    pages = _pages()
    guide = pages["borrow-checking/"]
    ensure({"disjoint-loans", "example-of-borrowing-two-elements-of-the-same-vector"} <= guide.ids,
           "guide must retain the existing explicit ID and the Markdown heading slug")
    ensure(guide.tables >= 2, "guide terms and loan modes must render as tables")
    code_source = (_ROOT / "docs/borrow-checking/index.md").read_text(encoding="utf-8")
    fence = code_source.partition("\n```hf\n")[2].partition("\n```")[0]
    ensure(bool(fence), "the Markdown guide must carry its HoldFast example")
    ensure(any(code.language == "holdfast" and code.highlighted and code.text.rstrip("\n") == fence
               for code in guide.code), "highlighting must preserve the HoldFast fence's code text")
    guide_links = {urljoin(_SITE + "borrow-checking/", link) for link in guide.links}
    ensure(_SITE + "language/reference/#loans-and-parameter-modes" in guide_links,
           "links to published Markdown must target the rendered page and fragment")
    fixture = "tools/tests/fixtures/nested-indexed-invalidation.hf"
    ensure(_REPO + "/blob/main/" + fixture in guide_links, "links to source code must lead to the GitHub file")
    reference = pages["language/reference/"]
    reference_source = (_ROOT / "docs/language/reference.md").read_text(encoding="utf-8")
    reference_fences = [token.content for token in MarkdownIt().parse(reference_source) if token.type == "fence"]
    ensure(bool(reference_fences) and reference.code == [
        _Code("holdfast", text, highlighted=True) for text in reference_fences
    ], "reference examples must render as highlighted HoldFast and preserve their source text")
    ensure(reference.captions == ["HoldFast"] * len(reference_fences),
           "reference examples must display the HoldFast language label")
    strategy = pages["assurance/verification-strategy/"]
    ensure(any(code.language == "text" and not code.highlighted and code.text.startswith("Authored source closure")
               for code in strategy.code), "plain-text diagrams must render without syntax token spans")


def _sitemap_and_preview() -> None:
    sitemap = ElementTree.fromstring(_artifact()["sitemap.xml"].body)  # noqa: S314
    namespace = {"site": "http://www.sitemaps.org/schemas/sitemap/0.9"}
    urls = [node.text for node in sitemap.findall("site:url/site:loc", namespace)]
    expected = {_SITE + path for path in _expected_routes()}
    ensure(len(urls) == len(expected) and set(urls) == expected,
           "the sitemap must list each canonical Playground page exactly once")
    preview = _artifact()[_PREVIEW].body
    ensure(preview.startswith(b"\x89PNG\r\n\x1a\n"), "the social preview must be a PNG")
    ensure(preview[12:16] == b"IHDR"
           and int.from_bytes(preview[16:20]) == 1200 and int.from_bytes(preview[20:24]) == 630,
           "the social preview must match the advertised 1200 by 630 dimensions")


def cases() -> list[Case]:
    return [Case("crawlable-playground-pages-and-links", _published_pages),
            Case("playground-page-assets-and-structured-data", _page_assets_and_structured_data),
            Case("markdown-site-tables-code-and-links", _markdown_rendering),
            Case("playground-sitemap-and-preview-assets", _sitemap_and_preview)]
