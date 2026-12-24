# SPDX-License-Identifier: Apache-2.0
"""Check source-level arithmetic and storage updates through the native parser."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache
from toolchain.ast import HoldFastError

_SOURCE = b"""module CheckedUpdates;

public i8 Diff(i8 x)
    requires x <= -73i8
    => x + 30i8 + 30i8 - x;

public byte Nested()
    ensures result == 11u8
{
    var buf = Span.AllocZeroed(6usize);
    let a = buf.Slice(1usize, 4usize);
    var b = a.Slice(1usize, 1usize);
    b[0usize] = 11u8;
    assert buf[1usize] == 0u8;
    return buf[2usize];
}

public byte Siblings() {
    var buf = Span.AllocZeroed(2usize);
    buf.Write(0usize, 11u8);
    var left = buf.Slice(0usize, 1usize);
    var right = buf.Slice(1usize, 1usize);
    left.Fill(0usize, 1usize, 3u8);
    right.Fill(0usize, 1usize, 22u8);
    return 11u8 / buf[0usize];
}

public byte Copy(ref Span<byte> src, ref Span<byte> buf, usize count)
    requires src.CanRead && src.CanWrite
    requires buf.CanRead && buf.CanWrite
    requires buf.Disjoint(src)
    requires count > 0usize
    requires count <= src.Length
    requires count <= buf.Length
    requires src[0usize] == 11u8
{
    src.Write(0usize, 3u8);
    buf.CopyPrefix(src, count);
    return 11u8 / buf[0usize];
}

public byte Relocate()
    ensures result == 7u8
{
    var src = Slots.AllocVacant<byte, 4>(0usize);
    var peer = Slots.AllocVacant<byte, 4>(8usize);
    var dst = Slots.AllocVacant<byte, 4>(16usize);
    src.Write(0usize, 7u8);
    src.Push(8u8);
    peer.Write(0usize, 7u8);
    CopyRepresentation(src, ref dst, 2usize);
    TransferType(ref src, ref dst, 2usize);
    return dst[0usize];
}
"""


def _checked_updates() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, _SOURCE, surface=True)
        checked = elaborate.elaborate(_SOURCE, parsed, require_word_proofs=True)
        for original, replacement, message in (
            (b"30i8", b"100i8", "may overflow"),
            (b"result == 11u8", b"result == 0u8", "not definitionally equal"),
            (b"1usize, 3u8", b"1usize, 0u8", "nonzero divisor"),
            (b"src.Write(0usize, 3u8", b"src.Write(0usize, 0u8", "nonzero divisor"),
            (b"result == 7u8", b"result == 8u8", "not definitionally equal"),
            (b"ref src, ref dst, 2usize", b"ref peer, ref dst, 1usize", "CopyRepresentation"),
        ):
            source = _SOURCE.replace(original, replacement)
            syntax = parser.parse_source(compiled, source, surface=True)
            with raises(HoldFastError, msg=f"accepted {replacement!r}") as failure:
                elaborate.elaborate(source, syntax)
            ensure(failure.exception.kind == "type" and message in failure.exception.message,
                   f"unexpected refusal of {replacement!r}: {failure.exception}")
    rocq_cache.replay_gallina("CheckedUpdates", checked.gallina, "", expected_reports=0)


def cases() -> list[Case]:
    return [Case("checked updates preserve nested, sibling, copied and transferred bytes", _checked_updates,
                 lane="toolchain")]
