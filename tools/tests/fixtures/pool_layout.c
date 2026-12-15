/* SPDX-License-Identifier: Apache-2.0 */
/* C11 storage for the [bounded pool traces](../../toolchain/bounded_pool.py).
   Headers, slots and references occupy separate fixed arrays. The caller
   supplies views into these arrays and retains the length of its copy. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t Word;
typedef unsigned char Byte;
typedef struct { Word id, capacity, epoch, references; } Header;
typedef struct { Word state, generation, length, readers, epoch; } Slot;
typedef struct { Word pool, index, generation, epoch; } Ref;
enum { Free, Live, Quarantined };

typedef struct {
    Header *header;
    Slot *slots;
    Ref *refs;
    Byte *bytes;
    size_t width;
} Pool;

typedef struct {
    Byte *data;
    size_t capacity, length;
} Copy;

typedef struct {
    enum {
        alloc, write, borrow_reader, end_reader, release, reclaim, add_surviving_ref, drop_surviving_ref,
        checkpoint, restore_checkpoint, copy_to_owned, overwrite_scratch
    } kind;
    Word pool, owner, index, generation, epoch;
    size_t length;
    Byte data[8];
} Op;

static void recycle(Slot *slot) {
    *slot = (Slot){.generation = slot->generation + 1};
}

static int pinned(Pool p, Word index) {
    for (Word i = 0; i < p.header->references; ++i) {
        if (p.refs[i].index == index) return 1;
    }
    return 0;
}

static const char *execute(Pool p, Copy *owned, Op op) {
    Header *h = p.header;
    if (op.owner != h->id) return "ErrCrossPool";
    if (op.kind == checkpoint) {
        ++h->epoch;
        return NULL;
    }
    if (op.kind == restore_checkpoint) {
        for (Word i = 0; i < h->references; ++i) {
            if (p.refs[i].epoch >= op.epoch) return "ErrRestoreHazard";
        }
        for (Word i = 0; i < h->capacity; ++i) {
            Slot *s = &p.slots[i];
            if (s->state == Live && s->epoch >= op.epoch && s->readers) return "ErrRestoreHazard";
        }
        for (Word i = 0; i < h->capacity; ++i) {
            Slot *s = &p.slots[i];
            if (s->state == Live && s->epoch >= op.epoch) recycle(s);
        }
        return NULL;
    }
    Word index = op.index;
    if (op.kind == drop_surviving_ref) {
        for (Word i = 0; i < h->references; ++i) {
            Ref r = p.refs[i];
            if (r.index == index && r.generation == op.generation && r.epoch == op.epoch) {
                Word tail = h->references - i - 1;
                if (tail) memmove(p.refs + i, p.refs + i + 1, tail * sizeof(Ref));
                --h->references;
                return NULL;
            }
        }
        return "ErrMissingReference";
    }
    if (op.kind == alloc) {
        index = 0;
        while (index < h->capacity && p.slots[index].state != Free) ++index;
        if (index == h->capacity) return "ErrCapacityExhausted";
    }
    if (index >= h->capacity) return "ErrInvalidSlot";
    Slot *s = &p.slots[index];
    Byte *payload = p.bytes + index * p.width;
    if (op.kind == alloc || op.kind == overwrite_scratch) {
        if (s->state != Free) return "ErrInvalidSlot";
        if (op.length > p.width || op.length > sizeof op.data) return "ErrManifestViolation";
        memcpy(payload, op.data, op.length);
        *s = (Slot){Live, s->generation, op.length, 0, h->epoch};
        return NULL;
    }
    if (op.kind == reclaim) {
        if (s->state == Free) return "ErrInvalidSlot";
        if (s->state != Quarantined || s->readers || pinned(p, index)) return "ErrNotQuiescent";
        recycle(s);
        return NULL;
    }
    if (s->generation != op.generation) return "ErrStaleGeneration";
    if (s->state != Live && !(s->state == Quarantined && op.kind == end_reader)) return "ErrInvalidSlot";
    switch (op.kind) {
    case write:
        if (s->readers || pinned(p, index)) return "ErrNotQuiescent";
        if (op.length > p.width || op.length > sizeof op.data) return "ErrManifestViolation";
        memcpy(payload, op.data, op.length);
        s->length = op.length;
        break;
    case borrow_reader:
        ++s->readers;
        break;
    case end_reader:
        if (!s->readers) return "ErrNoActiveReader";
        --s->readers;
        break;
    case release:
        s->state = Quarantined;
        s->length = 0;
        break;
    case add_surviving_ref:
        if (s->epoch != op.epoch) return "ErrInvalidEpoch";
        if (h->references == h->capacity) return "ErrManifestViolation";
        memmove(p.refs + 1, p.refs, h->references * sizeof(Ref));
        p.refs[0] = (Ref){h->id, index, s->generation, s->epoch};
        ++h->references;
        break;
    case copy_to_owned:
        if (s->length > owned->capacity) return "ErrManifestViolation";
        memcpy(owned->data, payload, s->length);
        owned->length = s->length;
        break;
    default:
        return "ErrUnsupported";
    }
    return NULL;
}

static void field(Word value) {
    printf(" %" PRIu64, value);
}

static void report(Pool *pools, size_t count, Copy owned, Word peak[4], const char *reason) {
    Word current[4] = {owned.length, 0, 0, 0};
    printf("%s", reason ? reason : "OK");
    field(owned.length);
    for (size_t j = 0; j < owned.length; ++j) field(owned.data[j]);
    for (size_t j = 0; j < count; ++j) {
        Pool p = pools[j];
        Header h = *p.header;
        field(h.id); field(h.capacity); field(h.epoch); field(h.references);
        for (Word i = 0; i < h.capacity; ++i) {
            Slot s = p.slots[i];
            field(s.state); field(s.generation); field(s.length); field(s.readers); field(s.epoch);
            for (Word k = 0; k < s.length; ++k) field(p.bytes[i * p.width + k]);
            if (s.state == Live) {
                current[0] += s.length;
                current[1] += s.length;
            }
            if (s.state != Free) current[2] += p.width;
            if (s.state == Quarantined) current[3] += p.width;
        }
        for (Word i = 0; i < h.references; ++i) {
            Ref r = p.refs[i];
            field(r.pool); field(r.index); field(r.generation); field(r.epoch);
        }
    }
    for (size_t i = 0; i < 4; ++i) {
        if (current[i] > peak[i]) peak[i] = current[i];
        field(current[i]);
    }
    for (size_t i = 0; i < 4; ++i) field(peak[i]);
    putchar('\n');
}

static void replay(Pool *pools, size_t count, Copy owned, const Op *ops, size_t steps) {
    Word peak[4] = {0};
    for (size_t i = 0; i < steps; ++i) {
        const char *reason = "ErrPoolNotFound";
        for (size_t j = 0; j < count; ++j) {
            if (pools[j].header->id == ops[i].pool) {
                reason = execute(pools[j], &owned, ops[i]);
                break;
            }
        }
        report(pools, count, owned, peak, reason);
        if (reason) break;
    }
}
