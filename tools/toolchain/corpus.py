# SPDX-License-Identifier: Apache-2.0
"""Index tracked Markdown text, offsets, code masks, headings, non-code bookmarks and Git state."""

import bisect
import os
import re
import subprocess
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
from typing import TYPE_CHECKING

from toolchain import hashing, proofenv

if TYPE_CHECKING:
    from markdown_it import MarkdownIt

# Preserve semantic readers' line forms. Use in-memory CommonMark tokens for structure.
ANCHOR_RE = re.compile(r'<a id="([^"]+)"')

_TAG_RE = re.compile(r"<[^>]+>")
_PUNCT_RE = re.compile(r"[^\w\s-]")
_SPACE_RE = re.compile(r"\s+")


@cache
def _markdown() -> MarkdownIt:
    # The launcher imports corpus before entering the locked environment. Defer parser imports until read.
    from markdown_it import MarkdownIt

    # Structural readers need block maps and unexpanded inline content. Keep the shared
    # grammar and normalization, and parse inline links only once.
    return MarkdownIt("commonmark", {"html": True}).enable("table").disable("inline")


@dataclass(frozen=True)
class HoldFastFence:
    line: int
    info: str
    source: str


def _syntax(lines: list[str]) -> tuple[list[bool], list[tuple[int, str]], list[HoldFastFence]]:
    """Read code regions and headings from maintained token source maps."""
    fenced = [False] * len(lines)
    headings: list[tuple[int, str]] = []
    examples: list[HoldFastFence] = []
    tokens = _markdown().parse("\n".join(line.removesuffix("\r") for line in lines))
    for index, token in enumerate(tokens):
        if token.type not in {"fence", "code_block", "heading_open"}:
            continue
        if token.map is None:
            raise ValueError(f"Markdown {token.type} token has no source map")
        start, end = token.map
        if not 0 <= start < end <= len(lines):
            raise ValueError(f"Markdown {token.type} token has an invalid source map")
        if token.type in {"fence", "code_block"}:
            fenced[start:end] = [True] * (end - start)
            if token.type == "fence" and token.info.split()[:1] in (["holdfast-check"], ["holdfast-reject"]):
                examples.append(HoldFastFence(start + 1, token.info, token.content))
        else:
            if index + 1 == len(tokens) or tokens[index + 1].type != "inline":
                raise ValueError("Markdown heading has no inline content token")
            headings.append((start, tokens[index + 1].content))
    return fenced, headings, examples


def slug(heading: str) -> str:
    """Strip tags, backticks and punctuation, and hyphenate spaces.
    Links can target the resulting slug or a declared bookmark.
    """
    text = _TAG_RE.sub("", heading).replace("`", "").strip().lower()
    return _SPACE_RE.sub("-", _PUNCT_RE.sub("", text))


@dataclass
class Document:
    name: str
    raw: str
    lines: list[str]
    starts: list[int]
    fenced: list[bool]
    targets: set[str] = field(default_factory=set)
    headings: list[tuple[int, str]] = field(default_factory=list)
    holdfast_examples: list[HoldFastFence] = field(default_factory=list)

    def line_of(self, offset: int) -> int:
        """The 0-based line containing a raw-text offset."""
        return bisect.bisect_right(self.starts, offset) - 1


def _read(path: Path, name: str) -> Document:
    try:
        raw = path.read_text(encoding="utf-8", newline="")
    except UnicodeDecodeError as exc:
        # Include the document path when UTF-8 decoding fails.
        raise RuntimeError(f"{name} is not valid UTF-8: {exc}") from exc

    return from_text(raw, name)


def from_text(raw: str, name: str) -> Document:
    """Build a `Document` from decoded text, computing line offsets, code masks, and headings."""
    parts = raw.split("\n")
    starts = [0, *(match.end() for match in re.finditer("\n", raw))]
    body = parts[:-1] if parts[-1] == "" else parts
    lines = [part.removesuffix("\r") for part in body]

    try:
        fenced, headings, examples = _syntax(lines)
    except ValueError as exc:
        raise RuntimeError(f"{name}: {exc}") from exc
    return Document(name=name, raw=raw, lines=lines, starts=starts, fenced=fenced,
                    headings=headings, holdfast_examples=examples)


# Directory prefix excluded from Markdown corpus loading.
UNREAD_PREFIX = "model/"

# an index entry's mode, which is what tells a submodule from a file
GITLINK_MODE = "160000"
GIT_TIMEOUT = 30


class Corpus:
    """The tracked Markdown of the repository, and what a link may name in it."""

    def __init__(self, root: Path, docs: list[Document], gitlinks: dict[str, str],
                 tracked: list[str], indexed: set[str] | None = None) -> None:
        self.root = root
        self.docs = docs
        self.by_name = {d.name: d for d in docs}
        # Submodule path -> pinned commit (for link/pin checks without extra Git calls).
        self.gitlinks = gitlinks
        # Tracked working-tree files (non-Markdown/model included; checks filter their own exclusions).
        self.tracked = tracked
        # Stage-zero indexed blobs incl. working-tree deletions (excludes conflicted entries & gitlink commits).
        self.indexed = frozenset(tracked if indexed is None else indexed)

        # Semantic citations use each file's own heading and bookmark targets.
        for d in docs:
            for _, heading in d.headings:
                d.targets.add(slug(heading))

        self.buried: list[str] = []              # anchors code displays instead of declaring
        self.declared_twice: list[str] = []
        for d in docs:
            self._read_anchors(d)

    def _read_anchors(self, d: Document) -> None:
        here: dict[str, int] = {}
        for m in ANCHOR_RE.finditer(d.raw):
            i = d.line_of(m.start())
            ident = m.group(1)
            if d.fenced[i]:
                self.buried.append(
                    f"{d.name}:{i + 1} buries #{ident} in a code block, "
                    "where it is text and not a bookmark"
                )
                continue
            d.targets.add(ident)
            here[ident] = here.get(ident, 0) + 1
            if here[ident] == 2:
                self.declared_twice.append(
                    f"{d.name} declares #{ident} more than once; "
                    "a link to it resolves to whichever comes first"
                )

    def get(self, name: str) -> Document | None:
        return self.by_name.get(name)


def git_environment(root: Path) -> dict[str, str] | None:
    """WSL Git environment for Windows worktree pointers, or None. [Overlay](proofenv.py)"""
    overlay = proofenv.git_env(root)
    return {**os.environ, **overlay} if overlay else None


def _git(root: Path, *args: str) -> list[str]:
    """Read a NUL-framed listing without quoting or newline translation of paths."""
    try:
        proc = subprocess.run(
            [proofenv.git_executable(), *args], cwd=root, capture_output=True, check=False,
            env=git_environment(root), stdin=subprocess.DEVNULL, timeout=GIT_TIMEOUT,
        )
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"git {' '.join(args)} exceeded {GIT_TIMEOUT} seconds") from error
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git {' '.join(args)} failed: {detail}")
    return proc.stdout.decode("utf-8").split("\0")[:-1]


def git_revision(root: Path) -> str:
    """Read the actual HEAD without applying replacement objects."""
    revisions = _git(root, "--no-replace-objects", "log", "-1", "--format=%H%x00")
    if len(revisions) != 1 or re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", revisions[0]) is None:
        raise ValueError("HoldFast git revision is unavailable")
    return revisions[0]


def _verified_parent(parent: Path) -> bool:
    return parent.is_dir() and parent.resolve() == parent


def _read_optional(root: Path, name: str) -> Document | None:
    try:
        return _read(root / name, name)
    except FileNotFoundError:
        # Let each rule report files deleted after listing without aborting corpus loading.
        return None


def committed_source_closure(root: Path, revision: str) -> dict[str, str]:
    """Hash each tracked file and check its bytes against the named commit."""
    subjects = _git(root, "--no-replace-objects", "ls-tree", "-rz", "--full-tree", revision)
    if not subjects:
        raise ValueError("HoldFast source closure is empty")
    git_hash_algorithm = "sha1" if len(revision) == 40 else "sha256"

    parsed: list[tuple[str, Path, str]] = []
    first_for_parent: dict[Path, str] = {}
    for subject in subjects:
        entry, _, relative = subject.partition("\t")
        mode, kind, object_id = entry.split()
        path = root / relative
        if kind != "blob" or mode not in {"100644", "100755"}:
            raise ValueError(f"unsupported Git entry in source closure: {relative}")
        parent = path.parent
        first_for_parent.setdefault(parent, relative)
        parsed.append((relative, path, object_id))

    unique_parents = list(first_for_parent)
    if len(unique_parents) == 1:
        parent_ok = [_verified_parent(unique_parents[0])]
    else:
        parent_ok = list(hashing._hash_executor().map(_verified_parent, unique_parents))
    for parent, ok in zip(unique_parents, parent_ok, strict=True):
        if not ok:
            raise ValueError(f"missing or redirected source closure file: {first_for_parent[parent]}")

    try:
        digests = hashing.file_git_and_sha256_many([path for _, path, _ in parsed], git_hash_algorithm)
    except OSError as error:
        for relative, path, _ in parsed:
            try:
                hashing.file_git_and_sha256(path, git_hash_algorithm)
            except OSError as item_error:
                raise ValueError(f"missing or redirected source closure file: {relative}") from item_error
        raise ValueError(f"missing or redirected source closure file: {error.filename or ''}") from error
    out: dict[str, str] = {}
    for relative, path, object_id in parsed:
        git_digest, source_digest = digests[path]
        if git_digest != object_id:
            raise ValueError(f"source closure file differs from Git revision {revision}: {relative}")
        out[relative] = source_digest
    return out


def find_root(start: Path | None = None) -> Path:
    """Locate the repository root by walking upward from `start` (or this file)."""
    here = (start or Path(__file__)).resolve()
    for candidate in [here, *here.parents]:
        if (candidate / ".git").exists() and (candidate / "docs" / "language" / "reference.md").exists():
            return candidate
    raise SystemExit(
        f"no repository root above '{here}': expected a .git and docs/language/reference.md"
    )


@dataclass(frozen=True)
class Index:
    """Git-ordered files include deleted/unmerged entries. Indexed paths have stage-zero blobs. Gitlinks carry pins."""

    files: tuple[str, ...]
    gitlinks: dict[str, str]
    indexed: frozenset[str]


def read_index(root: Path) -> Index:
    """Read files, stage-zero membership and gitlink pins in one Git call without touching worktree files."""
    files: list[str] = []
    gitlinks: dict[str, str] = {}
    indexed: set[str] = set()
    seen: set[str] = set()
    for entry in _git(root, "ls-files", "--stage", "--full-name", "-z"):
        staged, _, path = entry.partition("\t")
        mode, oid, stage = staged.split()
        if stage == "0" and mode != GITLINK_MODE:
            indexed.add(path)
        # On conflict, keep the first stage's kind and pin, matching load.
        if path in seen:
            continue
        seen.add(path)
        if mode == GITLINK_MODE:
            gitlinks[path] = oid
        else:
            files.append(path)
    return Index(tuple(files), gitlinks, frozenset(indexed))


def load(root: Path) -> Corpus:
    """Load tracked Markdown and gitlinks. Leave deleted paths for rule-specific reporting."""
    # One listing supplies membership and gitlink pins, even for uninitialized submodules.
    index = read_index(root)
    if len(index.files) > 16:
        exists = list(hashing._hash_executor().map(lambda rel: (root / rel).is_file(), index.files))
    else:
        exists = [(root / rel).is_file() for rel in index.files]
    names: list[str] = []
    tracked: list[str] = []
    for path, present in zip(index.files, exists, strict=True):
        if not present:
            continue
        tracked.append(path)
        if path.endswith(".md") and not path.startswith(UNREAD_PREFIX):
            names.append(path)

    sorted_names = sorted(names)
    if len(sorted_names) > 4:
        maybe_docs = list(hashing._hash_executor().map(lambda name: _read_optional(root, name), sorted_names))
    else:
        maybe_docs = [_read_optional(root, name) for name in sorted_names]
    docs = [doc for doc in maybe_docs if doc is not None]
    return Corpus(root, docs, index.gitlinks, sorted(tracked), set(index.indexed))
