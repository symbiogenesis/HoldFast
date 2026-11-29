# SPDX-License-Identifier: Apache-2.0
"""Check the HTML, sitemap and links in the published Playground artifact."""

from html.parser import HTMLParser
from typing import override
from urllib.parse import urljoin, urlsplit
from xml.etree import ElementTree

from tests.harness import TOOLS, Case, ensure

_SITE = "https://symbiogenesis.github.io/HoldFast/"
_TOPICS = {
    "borrow-checking/": ("borrow checking", "#argument-modes"),
    "graded-types/": ("graded types", "?example=vectors#playground"),
    "dependent-types/": ("dependent types", "?example=vectors#playground"),
    "formal-verification/": ("formal verification", "?example=dependent#playground"),
}
_DOCS = TOOLS.parent / "docs"
_PREVIEW = "playground-preview.png"


class _Page(HTMLParser):
    def __init__(self, path: str) -> None:
        super().__init__()
        self.canonical: list[str] = []
        self.descriptions: list[str] = []
        self.robots: list[str] = []
        self.social: dict[str, str] = {}
        self.links: set[str] = set()
        self.resources: set[str] = set()
        self.ids: set[str] = set()
        self.heading_count = 0
        self.scripts = 0
        self.title = ""
        self.heading = ""
        self._text_tag = ""
        self.feed((_DOCS / path / "index.html").read_text(encoding="utf-8"))
        self.close()

    @override
    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        if (identifier := values.get("id")) is not None:
            self.ids.add(identifier)
        if tag in {"title", "h1"}:
            self._text_tag = tag
        if tag == "h1":
            self.heading_count += 1
        if tag == "script":
            self.scripts += 1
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
        if tag in {"img", "script"} and (src := values.get("src")) is not None:
            self.resources.add(src)

    @override
    def handle_endtag(self, tag: str) -> None:
        if tag == self._text_tag:
            self._text_tag = ""

    @override
    def handle_data(self, data: str) -> None:
        if self._text_tag == "title":
            self.title += data
        if self._text_tag == "h1":
            self.heading += data


def _published_pages() -> None:
    site = urlsplit(_SITE)
    pages = {path: _Page(path) for path in ("", *_TOPICS)}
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
        titles.add(page.title.strip())
        descriptions.update(page.descriptions)
        for reference in page.links | page.resources:
            target = urlsplit(urljoin(url, reference))
            if target.netloc != site.netloc:
                continue
            ensure(target.path.startswith(site.path), f"{url}: {reference} escapes the Pages mount")
            relative = target.path.removeprefix(site.path)
            destination = _DOCS / relative
            if destination.is_dir():
                destination /= "index.html"
            ensure(destination.is_file(), f"{url}: missing published target {reference}")
            if target.fragment and relative in pages:
                ensure(target.fragment in pages[relative].ids, f"{url}: missing fragment in {reference}")

    ensure(len(titles) == len(descriptions) == len(pages), "search titles and descriptions must be unique")
    links = {urljoin(_SITE, link) for link in pages[""].links}
    for path, (topic, example) in _TOPICS.items():
        url = _SITE + path
        page = pages[path]
        ensure(url in links, f"the Playground has no crawlable link to {url}")
        ensure(page.scripts == 0, f"{url}: a guide must render without scripts")
        ensure(topic in page.title.casefold() and topic in " ".join(page.heading.casefold().split()),
               f"{url}: title and heading should identify the topic")
        guide_links = {urljoin(url, link) for link in page.links}
        ensure(_SITE in guide_links, f"{url}: missing link to the Playground home page")
        ensure(_SITE + example in guide_links, f"{url}: missing link to the matching Playground example")
        for related in _TOPICS.keys() - {path}:
            ensure(_SITE + related in guide_links, f"{url}: missing link to the {related} guide")


def _sitemap_and_preview() -> None:
    # This is a checked-in static artifact, parsed from the local checkout.
    sitemap = ElementTree.fromstring((_DOCS / "sitemap.xml").read_bytes())  # noqa: S314
    namespace = {"site": "http://www.sitemaps.org/schemas/sitemap/0.9"}
    urls = [node.text for node in sitemap.findall("site:url/site:loc", namespace)]
    expected = {_SITE, *(_SITE + path for path in _TOPICS)}
    ensure(len(urls) == len(expected) and set(urls) == expected,
           "the sitemap must list each canonical Playground page exactly once")
    preview = (_DOCS / _PREVIEW).read_bytes()
    ensure(preview.startswith(b"\x89PNG\r\n\x1a\n"), "the social preview must be a PNG")
    ensure(preview[12:16] == b"IHDR"
           and int.from_bytes(preview[16:20]) == 1200 and int.from_bytes(preview[20:24]) == 630,
           "the social preview must match the advertised 1200 by 630 dimensions")


def cases() -> list[Case]:
    return [Case("crawlable-playground-pages-and-links", _published_pages),
            Case("playground-sitemap-and-preview-assets", _sitemap_and_preview)]
