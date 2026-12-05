# SPDX-License-Identifier: Apache-2.0
"""Check the Pages HTML transform at whitespace-sensitive boundaries."""

from tests.harness import Case, ensure
from toolchain.site_html import minify_html


def _layout_indentation() -> None:
    fragments = [
        "<!-- SPDX notice\r\n    license terms -->",
        '<p title="a >\r\n    < b">\r\n    A &amp; B <em>in prose</em> and &#160; C.</p>',
        "<pre><code>one<span>x</span>\r\n    <span>y</span>\r\n</code></pre>",
        "<textarea>\r\n    two\r\n</textarea>",
        '<script type="application/ld+json">{\r\n    "name": "example"}</script>',
        '<style>p::after { content: ">\u00a0<"; }</style>',
        '<svg viewBox="0 0 2 2">\r\n    <text>a<tspan>b</tspan>\r\n    <tspan>c</tspan></text></svg>',
    ]
    source = "<main>\r\n    " + "\r\n    ".join(fragments) + "\r\n</main>"
    expected = "<main>\r\n" + "\r\n".join(fragments) + "\r\n</main>"
    result = minify_html(source.encode())
    ensure(result == expected.encode(), "only whitespace between the layout elements loses indentation")
    ensure(minify_html(result) == result, "compacting the HTML a second time must preserve its bytes")
    ensure(minify_html(b"<p><b>a</b>\n    <i>b</i></p>") == b"<p><b>a</b>\n<i>b</i></p>",
           "adjacent inline words retain a separator")


def cases() -> list[Case]:
    return [Case("pages-html-layout-indentation", _layout_indentation)]
