# SPDX-License-Identifier: Apache-2.0
"""Project selected FreeHold interface facts from bounded, duplicate-free JSON.

These readers check the premises of each projection. FreeHold owns whole-interface
validation, device behavior and the authority checks at each use.
"""

from dataclasses import dataclass

type JsonPath = tuple[str | int, ...]
type Facts = dict[str, tuple[int | bool, JsonPath]]


class InputError(ValueError):
    def __init__(self, path: JsonPath, message: str) -> None:
        self.path = path
        super().__init__("/" + "/".join(map(str, path)) + ": " + message)


@dataclass(frozen=True)
class _Node:
    value: object
    path: JsonPath = ()

    def __getitem__(self, key: str) -> _Node:
        if not isinstance(self.value, dict) or key not in self.value:
            raise InputError(self.path, f"expected object with field {key!r}")
        return _Node(self.value[key], (*self.path, key))

    def fields(self, *names: str) -> None:
        if not isinstance(self.value, dict) or self.value.keys() != set(names):
            raise InputError(self.path, f"expected exactly the fields {names}")

    def rows(self, limit: int) -> list[_Node]:
        if not isinstance(self.value, list) or not 1 <= len(self.value) <= limit:
            raise InputError(self.path, f"expected an array of 1 to {limit} entries")
        return [_Node(item, (*self.path, index)) for index, item in enumerate(self.value)]

    def expect(self, expected: str | int) -> None:
        if type(self.value) is not type(expected) or self.value != expected:
            raise InputError(self.path, f"expected {expected!r}")

    def name(self) -> str:
        if not isinstance(self.value, str) or not 1 <= len(self.value) <= 64:
            raise InputError(self.path, "expected a nonempty name of at most 64 characters")
        return self.value

    def nat(self, maximum: int = 2**32 - 1, *, minimum: int = 0) -> int:
        if type(self.value) is not int or not minimum <= self.value <= maximum:
            raise InputError(self.path, f"expected an integer in {minimum}..{maximum}")
        return self.value


def _identifier(name: str) -> str:
    """Called only with a member of a closed vocabulary."""
    return "".join(part.capitalize() for part in name.split("_"))


_OPERATIONS = ("read_extent", "write_extent", "flush", "query_geometry", "poll_status")


def _ring(root: _Node) -> Facts:
    root["schema"].expect("vos.idl.ring/2")
    root["profile_version"].expect(1)
    worlds = root["worlds"].rows(64)
    world = worlds[0]
    world["world"].expect("ring_reference")
    for other in worlds[1:]:
        if other["world"].name() == "ring_reference":
            raise InputError(other["world"].path, "duplicate ring_reference world")

    ring = world["ring"]
    ring["index_width_bytes"].expect(1)
    span = ring["index_span"].nat()
    if span != 256:
        raise InputError(ring["index_span"].path, "index span must cover one byte")
    capacity = ring["capacity"].nat(span // 2, minimum=1)
    if span % capacity:
        raise InputError(ring["capacity"].path, "capacity must divide the index span")
    batch = ring["max_batch_size"].nat(capacity, minimum=1)
    generation = ring["session_generation"].nat()

    columns = world["operation_record_fields"]
    fields: dict[str, int] = {}
    for index, field in enumerate(columns.rows(64)):
        name = field.name()
        if name in fields:
            raise InputError(field.path, "duplicate operation record field")
        fields[name] = index
    if "max_payload_bytes" not in fields:
        raise InputError(columns.path, "missing max_payload_bytes field")
    operations = world["operations"].rows(len(_OPERATIONS))
    if len(operations) != len(_OPERATIONS):
        raise InputError(world["operations"].path, "incomplete copy operation set")
    facts: Facts = {
        "Capacity": (capacity, ring["capacity"].path),
        "SlotMask": (capacity - 1, ring["capacity"].path),
        "IndexSpan": (span, ring["index_span"].path),
        "IndexMask": (span - 1, ring["index_span"].path),
        "MaxBatch": (batch, ring["max_batch_size"].path),
        "SessionGeneration": (generation, ring["session_generation"].path),
        "OperationCount": (len(operations), world["operations"].path),
    }
    limits: list[tuple[int, JsonPath]] = []
    for opcode, operation in enumerate(operations):
        name = operation["name"].name()
        if name not in _OPERATIONS or "Opcode" + _identifier(name) in facts:
            raise InputError(operation["name"].path, "unknown or repeated copy operation")
        record = operation["record"].rows(len(fields))
        if len(record) != len(fields):
            raise InputError(operation["record"].path, "incomplete operation record")
        for cell in record:
            cell.nat()
        payload = record[fields["max_payload_bytes"]]
        limits.append((payload.nat(65536), payload.path))
        facts["Opcode" + _identifier(name)] = (opcode, operation["name"].path)
        facts["Limit" + _identifier(name)] = limits[-1]
    largest = max(limits, key=lambda pair: pair[0])
    if not largest[0]:
        raise InputError(world["operations"].path, "copy service requires a nonempty payload domain")
    facts["MaxPayload"] = largest
    return facts


_ACCESS = {
    "version": "ro", "block_bytes": "ro", "block_count": "ro", "status": "ro", "result": "ro",
    "block": "rw", "command": "wo", "ack": "wo", "data": "rw",
}


def _registers(root: _Node) -> Facts:
    root["schema"].expect(1)
    device = root["platform"]["blkdev"]
    device["kind"].expect("registers")
    registers = device["registers"].rows(len(_ACCESS))
    if len(registers) != len(_ACCESS):
        raise InputError(device["registers"].path, "incomplete block register set")
    facts: Facts = {}
    offsets: set[int] = set()
    for register in registers:
        name = register["name"].name()
        if name not in _ACCESS or _identifier(name) + "Offset" in facts:
            raise InputError(register["name"].path, "unknown or repeated block register")
        offset = register["offset"].nat()
        if offset % 8 or offset in offsets:
            raise InputError(register["offset"].path, "expected a distinct aligned doubleword offset")
        offsets.add(offset)
        access = register["access"]
        access.expect(_ACCESS[name])
        prefix = _identifier(name)
        facts[prefix + "Offset"] = (offset, register["offset"].path)
        facts[prefix + "Readable"] = (access.value != "wo", access.path)
        facts[prefix + "Writable"] = (access.value != "ro", access.path)
    data, origin = facts["DataOffset"]
    if data != max(offsets):
        raise InputError(origin, "data window must follow all single-word registers")
    return facts


def _packet(root: _Node) -> Facts:
    """Validate the fixed protected ABI, including order, padding and exact rights."""
    root.fields("schema", "entry", "byte_order", "object_alignment", "arguments",
                "descriptor_fields", "result_fields", "returned_view_descriptor_offset")
    root["schema"].expect("vos.idl.holdfast-packet-call/1")
    root["entry"].expect("holdfast_packet_checked_entry")
    root["byte_order"].expect("little")
    root["object_alignment"].expect(8)
    root["returned_view_descriptor_offset"].expect(16)
    facts: Facts = {
        "ObjectAlignment": (root["object_alignment"].nat(), root["object_alignment"].path),
        "ReturnedViewDescriptorOffset": (root["returned_view_descriptor_offset"].nat(),
                                         root["returned_view_descriptor_offset"].path),
    }
    roles = ("arena", "result", "destination_descriptor", "packet_descriptor")
    arguments = root["arguments"].rows(len(roles))
    if len(arguments) != len(roles):
        raise InputError(root["arguments"].path, "incomplete packet call")
    for index, argument in enumerate(arguments):
        role = roles[index]
        argument.fields("role", "register", "bytes", "rights")
        argument["role"].expect(role)
        argument["register"].expect(10 + index)
        argument["bytes"].expect((136, 56, 40, 40)[index])
        rights = argument["rights"]
        rights.expect("read-only" if role == "packet_descriptor" else "read-write")
        prefix = _identifier(role)
        facts[prefix + "Register"] = (argument["register"].nat(), argument["register"].path)
        facts[prefix + "Bytes"] = (argument["bytes"].nat(), argument["bytes"].path)
        facts[prefix + "Readable"] = (rights.value in ("read-only", "read-write"), rights.path)
        facts[prefix + "Writable"] = (rights.value == "read-write", rights.path)

    for group, widths in (
        ("descriptor", {"cursor": 8, "logical_base": 8, "length": 8, "tag": 4,
                        "read_permission": 4, "write_permission": 4}),
        ("result", {"ok_flag": 4, "error_code": 4, "copied_bytes": 8}),
    ):
        fields = root[group + "_fields"]
        fields.fields(*widths)
        offset = 0
        for name, width in widths.items():
            field = fields[name]
            field.fields("offset", "bytes")
            field["offset"].expect(offset)
            field["bytes"].expect(width)
            prefix = group.capitalize() + _identifier(name)
            facts[prefix + "Offset"] = (field["offset"].nat(), field["offset"].path)
            facts[prefix + "Bytes"] = (field["bytes"].nat(), field["bytes"].path)
            offset += width
    return facts


def project(decoder: str, root: object) -> Facts:
    """Return typed values paired with their originating JSON paths."""
    match decoder:
        case "freehold-ring-v1":
            return _ring(_Node(root))
        case "freehold-registers-v1":
            return _registers(_Node(root))
        case "freehold-packet-v1":
            return _packet(_Node(root))
        case _:
            raise InputError((), "unsupported FreeHold decoder")
