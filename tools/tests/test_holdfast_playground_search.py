# SPDX-License-Identifier: Apache-2.0
"""Check the generated GitHub Pages artifact, including its Markdown articles."""

import json
import re
from dataclasses import dataclass
from functools import cache
from graphlib import TopologicalSorter
from html.parser import HTMLParser
from pathlib import PurePosixPath
from typing import override
from urllib.parse import parse_qs, unquote, urljoin, urlsplit
from xml.etree import ElementTree

from markdown_it import MarkdownIt
from markdown_it.token import Token

from tests.fanout_fixture import commit, committed_sandbox, git
from tests.harness import TOOLS, Case, ensure
from toolchain.corpus import read_index
from toolchain.site import SiteFile, _homepage, build_site, source_modified_dates
from toolchain.site_markdown import rewrite_markdown

_SITE = "https://symbiogenesis.github.io/HoldFast/"
_REPO = "https://github.com/symbiogenesis/HoldFast"
_TOPICS = {
    "effect-system/": ("effect system", "#playground"),
    "borrow-checking/": ("borrow checking", "#argument-modes"),
    "graded-types/": ("graded types", "?example=vectors#playground"),
    "dependent-types/": ("dependent types", "?example=vectors#playground"),
    "formal-verification/": ("formal verification", "?example=dependent#playground"),
}
_ROOT = TOOLS.parent
_PREVIEW = "playground-preview.png"
_MODIFIED = {
    "docs/index.html": "2026-12-01T12:30:00-06:00",
    "docs/index.md": "2026-12-02T07:00:00+00:00",
    "docs/README.md": "2026-12-03T14:15:00+01:00",
    "docs/tooling/testing.md": "2026-12-04T16:00:00+00:00",
    "PLAN.md": "2026-12-05T10:00:00-06:00",
}


@dataclass
class _Code:
    language: str
    text: str = ""
    highlighted: bool = False


class _Page(HTMLParser):
    def __init__(self, source: bytes) -> None:
        super().__init__()
        self.canonical: list[str] = []
        self.described_by: list[str] = []
        self.markdown_alternates: list[str] = []
        self.descriptions: list[str] = []
        self.robots: list[str] = []
        self.social: dict[str, str] = {}
        self.breadcrumbs: list[tuple[str, str | None]] = []
        self._in_breadcrumbs = False
        self._in_examples = False
        self.examples: set[str] = set()
        self.no_snippet: set[str] = set()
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
        if "data-nosnippet" in values:
            self.no_snippet.add(identifier or tag)
        if tag == "select":
            self._in_examples = identifier == "examples"
        if tag == "option" and self._in_examples and (example := values.get("value")) is not None:
            self.examples.add(example)
        if tag == "nav" and values.get("aria-label") == "Breadcrumb":
            self._in_breadcrumbs = True
        if self._in_breadcrumbs and (tag == "a" or values.get("aria-current") == "page"):
            self._text_tag = tag
            self.breadcrumbs.append(("", values.get("href")))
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
            if tag == "link" and values.get("rel") == "describedby":
                self.described_by.append(href)
            if tag == "link" and values.get("rel") == "alternate" and values.get("type") == "text/markdown":
                self.markdown_alternates.append(href)
            if tag == "link" and values.get("rel") in {"stylesheet", "icon", "preload", "modulepreload"}:
                self.resources.add(href)
            if tag == "link" and values.get("rel") == "stylesheet":
                self.stylesheets.append(href)
        if tag in {"img", "script"} and (src := values.get("src")) is not None:
            self.resources.add(src)

    @override
    def handle_endtag(self, tag: str) -> None:
        if tag == "select":
            self._in_examples = False
        if tag == "nav":
            self._in_breadcrumbs = False
        if tag == self._text_tag:
            self._text_tag = ""
        if tag == "code":
            self._code = None

    @override
    def handle_data(self, data: str) -> None:
        if self._in_breadcrumbs and self._text_tag in {"a", "li"}:
            label, href = self.breadcrumbs[-1]
            self.breadcrumbs[-1] = (label + data, href)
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
    return build_site(_ROOT, modified=_MODIFIED)


@cache
def _pages() -> dict[str, _Page]:
    return {path.removesuffix("index.html"): _Page(asset.body)
            for path, asset in _artifact().items() if path.endswith("index.html")}


def _expected_routes() -> set[str]:
    routes = {"", "documentation/", "plan/"}
    for name in read_index(_ROOT).indexed:
        if not name.startswith("docs/") or not name.endswith(".md") or name in {"docs/README.md", "docs/index.md"}:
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


def _check_links(url: str, references: set[str]) -> None:
    pages = _pages()
    for reference in references:
        local = _local_link(url, reference)
        if local is None:
            continue
        relative, fragment = local
        if relative and relative + "/" in pages:
            relative += "/"
        route = relative.removesuffix("index.html")
        query = parse_qs(urlsplit(reference).query, keep_blank_values=True)
        if "example" in query:
            examples = query["example"]
            ensure(not route and len(examples) == 1 and examples[0] != "" and examples[0] in pages[""].examples,
                   f"{url}: link must select a real Playground example: {reference}")
        destination = route + "index.html" if route in pages else relative
        ensure(destination in _artifact(), f"{url}: missing published target {reference}")
        if fragment:
            anchor_route = route.removesuffix("index.md")
            if anchor_route in pages:
                ensure(fragment in pages[anchor_route].ids, f"{url}: missing fragment in {reference}")


def _published_pages() -> None:
    pages = _pages()
    expected = _expected_routes()
    ensure(set(pages) == expected,
           f"missing page routes {expected - pages.keys()}, unexpected routes {pages.keys() - expected}")
    titles: set[str] = set()
    descriptions: set[str] = set()
    for path, page in pages.items():
        url = _SITE + path
        ensure(page.canonical == [url], f"{url}: canonical URL differs from its Pages route")
        ensure(bool(page.title.strip()) and page.heading_count == 1 and bool(page.heading.strip()),
               f"{url}: expected a title and exactly one main heading")
        ensure(page.title.casefold().count("holdfast") == 1, f"{url}: title must identify HoldFast once")
        ensure("max-image-preview:large" in page.robots, f"{url}: large search previews should be allowed")
        ensure(page.no_snippet == (set() if path else {"playground"}),
               f"{url}: exclude only the live workspace from search snippets")
        ensure(len(page.descriptions) == 1 and bool(page.descriptions[0].strip()),
               f"{url}: expected a single nonempty description")
        ensure(not page.descriptions[0].endswith(("…", "...")),
               f"{url}: write a complete description before the first Markdown heading")
        for directive in page.robots:
            ensure(not {"noindex", "nofollow", "none"}.intersection(directive.replace(",", " ").split()),
                   f"{url}: meta robots blocks indexing or discovery")
        ensure(page.social.get("og:url") == url and page.social.get("og:image") == _SITE + _PREVIEW,
               f"{url}: social card has the wrong page URL or preview image")
        ensure(page.social.get("og:site_name") == "HoldFast" and page.social.get("og:image:type") == "image/png",
               f"{url}: social card must identify the project and image format")
        ensure(page.social.get("og:title") == page.title and page.social.get("og:description") == page.descriptions[0],
               f"{url}: social card and search metadata disagree")
        ensure(not path or not page.scripts, f"{url}: article must render without scripts")
        titles.add(page.title.strip())
        descriptions.update(page.descriptions)
        _check_links(url, page.links | page.resources)

    ensure(len(titles) == len(descriptions) == len(pages), "search titles and descriptions must be unique")
    links = {urljoin(_SITE, link) for link in pages[""].links}
    for route in ("getting-started/", "documentation/", "language/reference/", "tooling/packet-walkthrough/",
                  "tooling/elaboration-prototype/", "tooling/feature-tour/", "tooling/model-checking/", "plan/"):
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
        for related in (_TOPICS.keys() | {"getting-started/"}) - {path}:
            ensure(_SITE + related in guide_links, f"{url}: missing link to the {related} guide")
    tutorial = pages["getting-started/"]
    exercises = {urljoin(_SITE + "getting-started/", href) for href in tutorial.links}
    ensure("tutorial" in tutorial.title.casefold() and _SITE + "?example=division#playground" in exercises,
           "the beginner tutorial must open the division example it teaches")


def _crawl_from_home() -> None:
    pages = {_SITE + route: page for route, page in _pages().items()}
    visited = set()
    pending = {_SITE}
    while pending:
        url = pending.pop()
        visited.add(url)
        links = {urljoin(url, href).partition("#")[0] for href in pages[url].links}
        pending.update((links & pages.keys()) - visited)
    ensure(visited == pages.keys(), f"pages unreachable from the Playground via HTML links: {pages.keys() - visited}")


def _check_breadcrumbs(route: str, page: _Page, trail: object) -> None:
    url = _SITE + route
    parents = [("HoldFast", _SITE)]
    if route != "documentation/":
        parents.append(("Documentation", _SITE + "documentation/"))
    if route.startswith("extensions/") and route != "extensions/":
        parents.append(("Extension designs", _SITE + "extensions/"))
    visible = [(label, urljoin(url, href) if href is not None else None) for label, href in page.breadcrumbs]
    ensure(visible == [*parents, (page.heading, None)], f"{url}: missing or incorrect breadcrumb links")
    items = [{"@type": "ListItem", "position": index, "name": label, "item": target or url}
             for index, (label, target) in enumerate(visible, 1)]
    ensure(trail == {"@type": "BreadcrumbList", "itemListElement": items},
           f"{url}: structured breadcrumbs differ from the visible links")


def _compiler_modules() -> None:
    files = _artifact()
    graph: dict[str, set[str]] = {}
    pending = ["app.mjs"]
    while pending:
        path = pending.pop()
        if path in graph:
            continue
        ensure(path in files and files[path].content_type.startswith("text/javascript"), f"missing module {path}")
        imports = re.findall(r'^import [^;]+? from "([^"]+)";', files[path].body.decode(), re.MULTILINE)
        graph[path] = set()
        for specifier in imports:
            target = urljoin(path, specifier)
            ensure(specifier.startswith("./") and target.startswith("compiler/"), f"{path} imports {specifier}")
            graph[path].add(target)
            pending.append(target)
    expected = {name for name in files if name.startswith("compiler/") and name.endswith(".mjs")}
    ensure(set(graph) == expected | {"app.mjs"}, "published unreachable compiler module")
    ensure(not graph["compiler/scalar.mjs"], "portable rules must be independent of the browser adapter")
    ensure(len(tuple(TopologicalSorter(graph).static_order())) == len(graph), "cyclic compiler modules")


def _page_assets_and_structured_data() -> None:
    files = _artifact()
    template = (_ROOT / "docs/index.html").read_bytes()
    for with_monaco in (False, True):
        homepage = _homepage(template, with_monaco=with_monaco)
        ensure((b"data-monaco" in homepage) == with_monaco
               and not any("monaco/" in asset for asset in _Page(homepage).resources),
               "the homepage must signal Monaco availability and let the app load its assets")
    mark = files["github.svg"]
    ensure(mark.content_type == "image/svg+xml" and mark.body == (_ROOT / "docs/github.svg").read_bytes(),
           "Pages must preserve the standalone GitHub mark and its license notice byte for byte")
    ensure(b'src="./github.svg"' in files["index.html"].body, "the homepage must load the licensed SVG asset")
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
        ensure(data["about"] == {"@type": "ComputerLanguage", "@id": _SITE + "#language", "name": "HoldFast",
                                 "url": _SITE + "language/reference/"},
               f"{url}: structured data must identify the HoldFast programming language")
        if route:
            ensure(data["isPartOf"] == {"@type": "WebSite", "@id": _SITE + "#website", "name": "HoldFast",
                                        "url": _SITE, "inLanguage": "en"} and data["description"] == page.descriptions[0],
                   f"{url}: structured data differs from page metadata")
            ensure(data["isAccessibleForFree"] is True and data["isBasedOn"] in page.links
                   and data["isBasedOn"].startswith(_REPO + "/blob/main/"),
                   f"{url}: structured data must identify the linked public source")
            ensure(data.get("headline", data.get("name")) == page.heading,
                   f"{url}: structured data differs from the visible heading")
            ensure(page.descriptions[0] != page.heading, f"{url}: search description only repeats the heading")
            if route in {"documentation/", "extensions/", "plan/"}:
                kind = "WebPage" if route == "plan/" else "CollectionPage"
                ensure(data["@type"] == kind and data["@id"] == url and page.social["og:type"] == "website",
                       f"{url}: wrong page type for an index or plan")
                _check_breadcrumbs(route, page, data["breadcrumb"])
            else:
                entity = data["mainEntityOfPage"]
                ensure(data["@type"] == "TechArticle" and page.social["og:type"] == "article"
                       and data["@id"] == url + "#article" and entity["name"] == page.title
                       and entity["@type"] == "WebPage" and entity["@id"] == url,
                       f"{url}: article metadata must identify the canonical page")
                _check_breadcrumbs(route, page, entity["breadcrumb"])
        else:
            ensure(data["@type"] == "WebSite" and data["@id"] == _SITE + "#website"
                   and data["description"].encode() in template and data["image"] == page.social["og:image"]
                   and data["name"] == "HoldFast" and data["mainEntity"]["name"] == page.heading
                   and data["mainEntity"]["@type"] == "WebApplication" and data["mainEntity"]["url"] == url
                   and data["mainEntity"]["@id"] == _SITE + "#playground",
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


def _markdown_links(tokens: list[Token]) -> set[str]:
    links: set[str] = set()
    for token in tokens:
        if token.type in {"link_open", "image"}:
            url = token.attrGet("href" if token.type == "link_open" else "src")
            if isinstance(url, str) and url:
                links.add(url)
        if token.children is not None:
            links.update(_markdown_links(token.children))
    return links


def _agent_discovery() -> None:
    files = _artifact()
    pages = _pages()
    parser = MarkdownIt("commonmark", {"html": True}).enable(["table", "strikethrough"])
    index_url = _SITE + "llms.txt"
    index = files["llms.txt"]
    ensure(index.content_type == "text/plain; charset=utf-8", "llms.txt must be served as UTF-8 plain text")
    index_tokens = parser.parse(index.body.decode("utf-8"))
    headings = [token.tag for token in index_tokens if token.type == "heading_open"]
    ensure(headings[:1] == ["h1"] and headings.count("h1") == 1 and "h2" in headings
           and any(token.type == "blockquote_open" for token in index_tokens),
           "llms.txt must have a title, summary, and sections")
    index_links = _markdown_links(index_tokens)
    index_paths = ("index.md", "getting-started/index.md", "documentation/index.md", "language/reference/index.md",
                   "tooling/packet-walkthrough/index.md", "tooling/feature-tour/index.md", "plan/index.md")
    ensure({_SITE + path for path in index_paths} <= index_links,
           "llms.txt must link directly to Markdown for the Playground, documentation, language rules, and project status")
    _check_links(index_url, index_links)

    expected = {route + "index.md" for route in _expected_routes()}
    ensure({path for path in files if path.endswith(".md")} == expected,
           "every page must have exactly one published Markdown file")
    for route, page in pages.items():
        url = _SITE + route
        ensure([urljoin(url, link) for link in page.described_by] == [index_url],
               f"{url}: must advertise llms.txt in a describedby link")
        page_links = {urljoin(url, reference) for reference in page.links}
        if not route:
            ensure(index_url in page_links, "the Playground must link to llms.txt")
        path = route + "index.md"
        markdown_url = _SITE + path
        ensure([urljoin(url, link) for link in page.markdown_alternates] == [markdown_url]
               and markdown_url in page_links, f"{url}: must advertise and link to its own Markdown")
        asset = files[path]
        ensure(asset.content_type == "text/markdown; charset=utf-8", f"{path}: wrong Markdown content type")
        tokens = parser.parse(asset.body.decode("utf-8"))
        _check_links(markdown_url, _markdown_links(tokens))

    home = parser.parse(files["index.md"].body.decode("utf-8"))
    home_links = {urljoin(_SITE + "index.md", link) for link in _markdown_links(home)}
    html_links = {urljoin(_SITE, link) for link in pages[""].links}
    examples = {"iteration", "frames", "grid", "modular", "quantifiers", "triangle"}
    featured = {_SITE + f"?example={example}#playground" for example in examples}
    ensure(featured <= html_links and featured | {_SITE + "?example=squares#playground"} <= home_links,
           "the Playground homepage and Markdown overview must link to the featured examples")
    ensure(any(token.type == "fence" and token.info == "hf" and "public const Nat Square(" in token.content
               for token in home), "the Playground overview must include the HoldFast example source")

    guide_path = "borrow-checking/index.md"
    authored = parser.parse((_ROOT / "docs" / guide_path).read_text(encoding="utf-8"))
    guide_source = files[guide_path].body.decode("utf-8")
    guide = parser.parse(guide_source)
    ensure([(token.info, token.content) for token in guide if token.type == "fence"]
           == [(token.info, token.content) for token in authored if token.type == "fence"],
           "the Markdown export must preserve HoldFast fence labels and bodies")
    ensure(sum(token.type == "table_open" for token in guide) >= 2
           and '<a id="disjoint-loans"></a>' in guide_source.splitlines(),
           "the Markdown export must preserve tables and explicit anchors")
    guide_links = {urljoin(_SITE + guide_path, link) for link in _markdown_links(guide)}
    ensure({_SITE + "language/reference/#loans-and-parameter-modes",
            _REPO + "/blob/main/tools/tests/fixtures/nested-indexed-invalidation.hf"} <= guide_links,
           "the Markdown export must rewrite section and source links to their published destinations")


def _markdown_destination_spans() -> None:
    source = r"""`[example](literal.md)` and [![alt](image.png)](page.md "Title").

<!-- [comment](literal.md) -->

| Label | Target |
| --- | --- |
| `a\|b` | [Open][note] and [View](table.md) |

[note]:
  note.md "Reference title"
"""
    expected = (source.replace("(image.png)", "(docs/image.png)")
                .replace('(page.md "Title")', '(docs/page.md "Title")')
                .replace("(table.md)", "(docs/table.md)")
                .replace('  note.md "Reference title"', '  docs/note.md "Reference title"'))
    ensure(rewrite_markdown(source, lambda url: "docs/" + url) == expected,
           "rewrite only the parsed link destinations, including linked images and reference definitions")


def _page_history() -> None:
    files = {"docs/index.html": "original", "docs/tooling/testing.md": "original", "PLAN.md": "original"}
    with committed_sandbox(files, configured=True) as (root, _):
        (root / "docs/index.html").write_text("updated", encoding="utf-8")
        (root / "docs/tooling/testing.md").write_text("updated", encoding="utf-8")
        git(root, "add", "docs")
        tip = commit(root, "update two pages")
        updated = git(root, "log", "-1", "--format=%cI")
        ensure(source_modified_dates(root) == {"docs/index.html": updated, "docs/tooling/testing.md": updated},
               "only pages changed since the root commit should have known modification dates")
        (root / "docs/index.html").write_text("uncommitted", encoding="utf-8")
        ensure(source_modified_dates(root) == {"docs/tooling/testing.md": updated},
               "uncommitted sources should not inherit the previous commit date")
        (root / ".git/shallow").write_text(tip + "\n", encoding="ascii")
        ensure(not source_modified_dates(root), "a shallow checkout boundary is not a page update")


def _sitemap_and_preview() -> None:
    sitemap = ElementTree.fromstring(_artifact()["sitemap.xml"].body)  # noqa: S314
    namespace = {"site": "http://www.sitemaps.org/schemas/sitemap/0.9"}
    urls = [node.text for node in sitemap.findall("site:url/site:loc", namespace)]
    expected = {_SITE + path for path in _expected_routes()}
    ensure(len(urls) == len(expected) and set(urls) == expected,
           "the sitemap must list each canonical Playground page exactly once")
    dates = {
        _SITE: _MODIFIED["docs/index.html"], _SITE + "documentation/": _MODIFIED["docs/README.md"],
        _SITE + "tooling/testing/": _MODIFIED["docs/tooling/testing.md"], _SITE + "plan/": _MODIFIED["PLAN.md"],
    }
    for entry in sitemap.findall("site:url", namespace):
        url = entry.findtext("site:loc", namespaces=namespace) or ""
        page = _pages()[url.removeprefix(_SITE)]
        data = json.loads(page.structured_data[0])
        ensure(entry.findtext("site:lastmod", namespaces=namespace) == data.get("dateModified") == dates.get(url),
               f"{url}: sitemap and structured dates must match the HTML source history")
    preview = _artifact()[_PREVIEW].body
    ensure(preview.startswith(b"\x89PNG\r\n\x1a\n"), "the social preview must be a PNG")
    ensure(preview[12:16] == b"IHDR"
           and int.from_bytes(preview[16:20]) == 1200 and int.from_bytes(preview[20:24]) == 630,
           "the social preview must match the advertised 1200 by 630 dimensions")


def cases() -> list[Case]:
    return [Case("crawlable-playground-pages-and-links", _published_pages),
            Case("all-canonical-pages-reachable-from-home", _crawl_from_home),
            Case("published-compiler-module-graph", _compiler_modules),
            Case("playground-page-assets-and-structured-data", _page_assets_and_structured_data),
            Case("markdown-site-tables-code-and-links", _markdown_rendering),
            Case("agent-index-and-markdown-alternates", _agent_discovery),
            Case("markdown-export-destination-spans", _markdown_destination_spans),
            Case("playground-page-history", _page_history),
            Case("playground-sitemap-and-preview-assets", _sitemap_and_preview)]
