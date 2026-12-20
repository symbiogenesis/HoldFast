# SPDX-License-Identifier: Apache-2.0
"""Offline examples and counterexamples for the three interface projections."""

from copy import deepcopy
from typing import cast

from tests.harness import Case, ensure, raises
from toolchain.freehold_inputs import InputError, JsonPath, project


def _ring() -> dict[str, object]:
    return {
        "schema": "vos.idl.ring/2", "profile_version": 1,
        "worlds": [{
            "world": "ring_reference",
            "ring": {"capacity": 64, "index_span": 256, "index_width_bytes": 1,
                     "max_batch_size": 8, "session_generation": 1},
            "operation_record_fields": ["validation_cost", "max_payload_bytes"],
            "operations": [
                {"name": "read_extent", "record": [24, 4096]},
                {"name": "write_extent", "record": [28, 4096]},
                {"name": "flush", "record": [8, 0]},
                {"name": "query_geometry", "record": [6, 64]},
                {"name": "poll_status", "record": [4, 0]},
            ],
        }],
    }


def _registers() -> dict[str, object]:
    rows = [
        ("version", 0, "ro"), ("block_bytes", 8, "ro"), ("block_count", 16, "ro"),
        ("status", 24, "ro"), ("result", 32, "ro"), ("block", 40, "rw"),
        ("command", 48, "wo"), ("ack", 56, "wo"), ("data", 256, "rw"),
    ]
    return {"schema": 1, "platform": {"blkdev": {
        "kind": "registers",
        "registers": [{"name": name, "offset": offset, "access": access} for name, offset, access in rows],
    }}}


def _packet() -> dict[str, object]:
    return {
        "schema": "vos.idl.holdfast-packet-call/1", "entry": "holdfast_packet_checked_entry",
        "byte_order": "little", "object_alignment": 8,
        "arguments": [
            {"role": "arena", "register": 10, "bytes": 136, "rights": "read-write"},
            {"role": "result", "register": 11, "bytes": 56, "rights": "read-write"},
            {"role": "destination_descriptor", "register": 12, "bytes": 40, "rights": "read-write"},
            {"role": "packet_descriptor", "register": 13, "bytes": 40, "rights": "read-only"},
        ],
        "descriptor_fields": {
            "cursor": {"offset": 0, "bytes": 8}, "logical_base": {"offset": 8, "bytes": 8},
            "length": {"offset": 16, "bytes": 8}, "tag": {"offset": 24, "bytes": 4},
            "read_permission": {"offset": 28, "bytes": 4}, "write_permission": {"offset": 32, "bytes": 4},
        },
        "result_fields": {
            "ok_flag": {"offset": 0, "bytes": 4}, "error_code": {"offset": 4, "bytes": 4},
            "copied_bytes": {"offset": 8, "bytes": 8},
        },
        "returned_view_descriptor_offset": 16,
    }


def _at(root: object, path: JsonPath) -> object:
    value = root
    for key in path:
        if isinstance(key, str):
            value = cast("dict[str, object]", value)[key]
        else:
            value = cast("list[object]", value)[key]
    return value


def _changed(root: object, path: JsonPath, replacement: object) -> object:
    changed = deepcopy(root)
    parent = _at(changed, path[:-1])
    key = path[-1]
    if isinstance(key, str):
        cast("dict[str, object]", parent)[key] = replacement
    else:
        cast("list[object]", parent)[key] = replacement
    return changed


def _reject(decoder: str, root: object, path: JsonPath, replacement: object) -> None:
    with raises(InputError) as caught:
        project(decoder, _changed(root, path, replacement))
    ensure(caught.exception.path == path, f"wrong origin for {path}: {caught.exception}")


def _bounds() -> None:
    root = _ring()
    decoder = "freehold-ring-v1"
    world = ("worlds", 0)
    ring = (*world, "ring")
    operations = (*world, "operations")
    facts = project(decoder, root)
    ensure(facts["Capacity"] == (64, (*ring, "capacity")), "lost capacity binding")
    ensure(facts["MaxPayload"] == facts["LimitReadExtent"] == (4096, (*operations, 0, "record", 1)),
           "ambiguous maximum or payload column")
    single = _changed(root, (*ring, "max_batch_size"), 1)
    for capacity in range(1, 129):
        if 256 % capacity:
            _reject(decoder, single, (*ring, "capacity"), capacity)
            continue
        changed = project(decoder, _changed(single, (*ring, "capacity"), capacity))
        mask = changed["SlotMask"][0]
        ensure(all(index & mask == index % capacity for index in range(256)), "slot mask changed indexing")
    reordered = _changed(root, (*world, "operation_record_fields"), ["max_payload_bytes", "validation_cost"])
    reordered = _changed(reordered, (*operations, 0, "name"), "write_extent")
    reordered = _changed(reordered, (*operations, 1, "name"), "read_extent")
    facts = project(decoder, reordered)
    ensure(facts["OpcodeReadExtent"] == (1, (*operations, 1, "name"))
           and facts["LimitReadExtent"] == (28, (*operations, 1, "record", 0)),
           "bound operation or payload by a hardcoded index")
    for capacity in (True, 0, 63, 256, 64.0):
        _reject(decoder, root, (*ring, "capacity"), capacity)
    _reject(decoder, root, ("profile_version",), True)
    _reject(decoder, root, (*world, "world"), "ring_dma")
    _reject(decoder, root, (*ring, "index_span"), 255)
    _reject(decoder, root, (*ring, "max_batch_size"), 65)
    _reject(decoder, root, (*ring, "session_generation"), 2**32)
    _reject(decoder, root, (*world, "operation_record_fields", 1), "validation_cost")
    _reject(decoder, root, (*operations, 1, "name"), "read_extent")
    _reject(decoder, root, (*operations, 1, "name"), "Bad() => true;")
    _reject(decoder, root, (*operations, 1, "record"), [1])
    _reject(decoder, root, (*operations, 1, "record", 1), 65537)


def _directions() -> None:
    root = _registers()
    decoder = "freehold-registers-v1"
    rows = ("platform", "blkdev", "registers")
    facts = project(decoder, root)
    ensure(facts["StatusReadable"][0] is True and facts["StatusWritable"][0] is False
           and facts["CommandReadable"][0] is False and facts["CommandWritable"][0] is True,
           "block register direction reversed")
    ensure(facts["CommandOffset"] == (48, (*rows, 6, "offset"))
           and facts["CommandReadable"][1] == (*rows, 6, "access"),
           "wrong origin for command register")
    _reject(decoder, root, ("schema",), True)
    _reject(decoder, root, (*rows, 3, "access"), "rw")
    _reject(decoder, root, (*rows, 6, "access"), "ro")
    _reject(decoder, root, (*rows, 6, "name"), "status")
    _reject(decoder, root, (*rows, 6, "offset"), 24)
    _reject(decoder, root, (*rows, 6, "offset"), 49)


def _protected_call() -> None:
    root = _packet()
    decoder = "freehold-packet-v1"
    facts = project(decoder, root)
    ensure(facts["PacketDescriptorBytes"] == (40, ("arguments", 3, "bytes"))
           and facts["PacketDescriptorWritable"][0] is False
           and facts["DestinationDescriptorWritable"][0] is True,
           "packet descriptor extent or rights changed")
    ensure(facts["DescriptorWritePermissionOffset"][0] == 32
           and facts["ReturnedViewDescriptorOffset"][0] + facts["PacketDescriptorBytes"][0]
           == facts["ResultBytes"][0], "descriptor or returned view misplaced")
    _reject(decoder, root, ("object_alignment",), 4)
    _reject(decoder, root, ("arguments", 3, "register"), 12)
    _reject(decoder, root, ("arguments", 3, "bytes"), 32)
    _reject(decoder, root, ("arguments", 3, "rights"), "read-write")
    _reject(decoder, root, ("descriptor_fields", "write_permission", "offset"), 28)
    _reject(decoder, root, ("result_fields", "copied_bytes", "bytes"), 8.0)
    _reject(decoder, root, ("returned_view_descriptor_offset",), 8)
    root["unrecognized_argument"] = True
    with raises(InputError):
        project(decoder, root)


def _closed_selection() -> None:
    with raises(InputError):
        project("unknown", _packet())
    for decoder, root in (("freehold-ring-v1", _ring()), ("freehold-registers-v1", _registers()),
                          ("freehold-packet-v1", _packet())):
        for invalid in (None, {}, [], "string"):
            with raises(InputError):
                project(decoder, invalid)
        for name, (value, origin) in project(decoder, root).items():
            ensure(type(value) in (bool, int) and _at(root, origin) is not None, f"invalid fact {name}")


def cases() -> list[Case]:
    return [
        Case("copy-bounds-operation-identity-and-modulo", _bounds),
        Case("block-register-offsets-and-direction", _directions),
        Case("protected-call-extents-offsets-and-rights", _protected_call),
        Case("closed-decoder-selection-and-resolvable-origins", _closed_selection),
    ]
