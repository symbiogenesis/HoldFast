# SPDX-License-Identifier: Apache-2.0
"""Shared findings and upstream requests for the repository dependency audit."""

import json
import re
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, cast, override
from urllib.error import HTTPError, URLError
from urllib.parse import unquote, urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener


@dataclass(frozen=True)
class Finding:
    """Report one dependency version, advisory, or coverage gap."""

    category: str
    name: str
    current: str
    latest: str
    status: str
    source: str
    detail: str = ""
    selected: str = ""


def _https(url: str) -> None:
    endpoint = urlsplit(url)
    if (endpoint.scheme != "https" or endpoint.hostname is None or endpoint.username is not None
            or endpoint.password is not None or endpoint.port not in {None, 443}):
        raise ValueError("upstream requests require HTTPS without embedded credentials")


class _HTTPSRedirect(HTTPRedirectHandler):
    @override
    def redirect_request(self, req: Request, fp: Any, code: int, msg: str,
                         headers: Any, newurl: str) -> Request | None:
        _https(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _response(url: str, limit: int, payload: bytes | None = None) -> tuple[bytes, str]:
    _https(url)
    request = Request(url, data=payload, headers={  # noqa: S310
        "User-Agent": "HoldFast-dependency-audit",
        "Accept": "application/json" if payload is not None else "*/*",
    })
    if payload is not None:
        request.add_header("Content-Type", "application/json")
    try:
        with build_opener(_HTTPSRedirect()).open(request, timeout=20) as response:
            content = cast("bytes", response.read(limit + 1))
            final_url = cast("str", response.geturl())
    except HTTPError as error:
        raise ValueError(f"{url} returned HTTP {error.code}") from error
    except (OSError, URLError) as error:
        raise ValueError(f"{url} could not be read: {error}") from error
    if len(content) > limit:
        raise ValueError(f"{url} exceeds the {limit}-byte response limit")
    return content, final_url


@lru_cache(maxsize=64)
def get_bytes(url: str, *, limit: int = 4_000_000) -> bytes:
    """Read bounded data from a public HTTPS upstream."""
    return _response(url, limit)[0]


def get_json(url: str, *, payload: object | None = None) -> dict[str, Any]:
    """Read a JSON object from an upstream API, or submit a read-only query."""
    data = (get_bytes(url, limit=32_000_000) if payload is None
            else _response(url, 32_000_000, json.dumps(payload).encode("utf-8"))[0])
    try:
        result: object = json.loads(data)
    except (UnicodeError, ValueError) as error:
        raise ValueError(f"{url} did not return valid JSON") from error
    if not isinstance(result, dict):
        raise ValueError(f"{url} returned JSON without an object at the root")  # noqa: TRY004
    return result


def _github_url(repo: str) -> str:
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo, re.ASCII) or set(repo.split("/")) & {".", ".."}:
        raise ValueError(f"invalid GitHub repository: {repo}")
    return f"https://github.com/{repo}"


@lru_cache(maxsize=64)
def github_release(repo: str) -> tuple[str, str]:
    """Resolve GitHub's latest stable release through its public release redirect."""
    url = _github_url(repo)
    _, final_url = _response(f"{url}/releases/latest", 4_000_000)
    location = urlsplit(final_url)
    prefix, delimiter, tag = unquote(location.path).partition("/releases/tag/")
    if location.hostname != "github.com" or prefix[1:].casefold() != repo.casefold() or not delimiter or not tag:
        raise ValueError(f"{url} did not resolve a latest stable release")
    return tag, final_url


@lru_cache(maxsize=64)
def github_refs(repo: str) -> dict[str, str]:
    """Read public Git commit and peeled tag references without REST API credentials."""
    url = _github_url(repo)
    data = get_bytes(f"{url}.git/info/refs?service=git-upload-pack", limit=8_000_000)
    refs: dict[str, str] = {}
    position = 0
    while position < len(data):
        try:
            length = int(data[position:position + 4], 16)
        except ValueError as error:
            raise ValueError(f"{url} returned an invalid Git reference advertisement") from error
        if length == 0:
            position += 4
            continue
        if not 4 <= length <= len(data) - position:
            raise ValueError(f"{url} returned an incomplete Git reference advertisement")
        record = data[position + 4:position + length]
        position += length
        fields = record.split(b"\0", 1)[0].rstrip(b"\n").split(b" ", 1)
        if len(fields) == 2 and re.fullmatch(rb"[0-9a-f]{40}", fields[0]):
            refs[fields[1].decode("utf-8")] = fields[0].decode("ascii")
    if "HEAD" not in refs:
        raise ValueError(f"{url} did not advertise its default branch")
    return refs


OSV = "https://api.osv.dev/v1/querybatch"


def osv(ecosystem: str, versions: list[tuple[str, str]]) -> dict[tuple[str, str], tuple[str, ...]]:
    """Return advisory IDs for each exact package version in the OSV query."""
    if not versions:
        return {}
    query = [{"package": {"ecosystem": ecosystem, "name": name}, "version": version}
             for name, version in versions]
    entries = get_json(OSV, payload={"queries": query}).get("results")
    if not isinstance(entries, list) or len(entries) != len(versions):
        raise ValueError("OSV returned an incomplete batch response")
    result: dict[tuple[str, str], tuple[str, ...]] = {}
    for pair, entry in zip(versions, entries, strict=True):
        if not isinstance(entry, dict) or entry.get("next_page_token"):
            raise ValueError("OSV returned an invalid or incomplete package result")
        records = entry.get("vulns", [])
        if not isinstance(records, list) or any(not isinstance(record, dict)
                                               or not isinstance(record.get("id"), str)
                                               for record in records):
            raise ValueError("OSV returned an invalid advisory record")
        result[pair] = tuple(sorted({record["id"] for record in records}))
    return result
