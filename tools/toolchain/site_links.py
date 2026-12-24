# SPDX-License-Identifier: Apache-2.0
"""Map tracked documentation and its links to the generated Pages site."""

import posixpath
from itertools import pairwise
from pathlib import Path, PurePosixPath
from typing import TYPE_CHECKING
from urllib.parse import quote, unquote, urlsplit, urlunsplit

from toolchain import corpus

if TYPE_CHECKING:
    from markdown_it.token import Token

REPOSITORY_URL = "https://github.com/symbiogenesis/HoldFast"
COMMON_STYLESHEET = "docs/common.css"
LLMS_INDEX = "llms.txt"
_REPOSITORY_PATH = urlsplit(REPOSITORY_URL).path.casefold()
_HOMEPAGE_SOURCE = "docs/index.html"


def _document_route(source: str) -> str | None:
    if source == "PLAN.md":
        return "plan/"
    if source == "docs/README.md":
        return "documentation/"
    if not source.startswith("docs/") or not source.endswith(".md"):
        return None
    path = PurePosixPath(source).relative_to("docs")
    if path.name in {"README.md", "index.md"}:
        parent = path.parent.as_posix()
        return "" if parent == "." else f"{parent}/"
    return path.with_suffix("").as_posix() + "/"


def relative_route(from_route: str, to_route: str) -> str:
    """Link between site routes using the current page directory as the base."""
    path = quote(posixpath.relpath(to_route or ".", from_route or "."))
    return path + "/" if not to_route or to_route.endswith("/") else path


class SitePaths:
    """Public routes and source fallback URLs derived from the same Git index."""

    def __init__(self, root: Path) -> None:
        index = corpus.read_index(root)
        self.page_routes: dict[str, str] = {}
        self.asset_paths: dict[str, str] = {}
        self._tracked_paths = index.indexed
        self._repository_directories = {
            parent.as_posix()
            for name in (*index.files, *index.gitlinks)
            for parent in PurePosixPath(name).parents
        } | index.gitlinks.keys()
        output_sources = {"sitemap.xml": "generated sitemap", LLMS_INDEX: "generated agent index"}
        for source in sorted(self._tracked_paths):
            route = _document_route(source)
            if route is not None:
                self.page_routes[source] = route
                # The root already has a hand-authored HTML homepage.
                destinations = (route + "index.html", route + "index.md") if route else ("index.md",)
            elif source.startswith("docs/") and source not in {"docs/sitemap.xml", COMMON_STYLESHEET}:
                output_path = source.removeprefix("docs/")
                self.asset_paths[source] = output_path
                destinations = (output_path,)
            else:
                continue
            for output_path in destinations:
                if output_path in output_sources:
                    raise ValueError(f"site path {output_path} is shared by {output_sources[output_path]} and {source}")
                output_sources[output_path] = source

    def repository_source_url(self, source: str) -> str:
        if source == ".":
            return REPOSITORY_URL
        view = "tree" if source in self._repository_directories else "blob"
        return f"{REPOSITORY_URL}/{view}/main/{quote(source)}"

    def _published_path(self, source: str) -> str | None:
        if source == _HOMEPAGE_SOURCE and source in self.asset_paths:
            return ""
        if source in self.page_routes:
            return self.page_routes[source]
        if source in self.asset_paths:
            return self.asset_paths[source]
        for index_filename in ("index.md", "README.md", "index.html"):
            index_path = f"{source}/{index_filename}"
            if index_path in self.page_routes:
                return self.page_routes[index_path]
            if index_path == _HOMEPAGE_SOURCE and index_path in self.asset_paths:
                return ""
        return None

    def rewrite_url(self, source: str, href: str) -> str:
        """Rewrite a Markdown link relative to its source file, preserving URL suffixes."""
        url = urlsplit(href)
        is_external = bool(url.scheme or url.netloc)
        if is_external:
            if url.scheme != "https" or url.netloc.casefold() != "github.com":
                return href
            target = self._github_target(unquote(url.path))
            if target is None:
                return href
        elif not url.path:
            return href
        else:
            path = unquote(url.path)
            target = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
            if path.startswith("/") or target == ".." or target.startswith("../"):
                return href

        target_route = self._published_path(target)
        if target_route is not None:
            source_route = self.page_routes.get(source, "")
            return urlunsplit(("", "", relative_route(source_route, target_route), url.query, url.fragment))
        if is_external:
            return href
        repository_url = urlsplit(self.repository_source_url(target))
        return repository_url._replace(query=url.query, fragment=url.fragment).geturl()

    @staticmethod
    def _github_target(path: str) -> str | None:
        for view in ("blob", "tree"):
            prefix = f"{_REPOSITORY_PATH}/{view}/main/"
            if path.casefold().startswith(prefix):
                return path[len(prefix):].rstrip("/")
        return None


def add_heading_ids(tokens: list[Token]) -> None:
    """Use repository heading slugs and keep explicitly declared bookmarks addressable."""
    html_fragments = [token.content for token in tokens if token.type == "html_block"]
    html_fragments.extend(
        child.content
        for token in tokens
        for child in token.children or ()
        if child.type == "html_inline"
    )
    used_ids = {anchor for content in html_fragments for anchor in corpus.ANCHOR_RE.findall(content)}
    for token, inline in pairwise(tokens):
        if token.type != "heading_open":
            continue
        slug = corpus.slug(inline.content)
        heading_id = slug
        suffix = 1
        while heading_id in used_ids:
            heading_id = f"{slug}-{suffix}"
            suffix += 1
        token.attrSet("id", heading_id)
        used_ids.add(heading_id)
