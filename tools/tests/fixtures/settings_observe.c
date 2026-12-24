/* SPDX-License-Identifier: Apache-2.0 */
#define OBSERVE_SETTINGS

static struct observations {
    struct holdfast_span_byte keys, values;
    unsigned long reads, writes, search_reads, probes, compares;
    int prepares, lookups, invalid;
} observed;

static int within(const struct holdfast_span_byte *part, const struct holdfast_span_byte *whole) {
    if (part->cursor < whole->cursor || part->length > whole->length) return 0;
    return part->cursor - whole->cursor <= whole->length - part->length;
}

static int allowed(const struct holdfast_span_byte *s, unsigned long i, int write) {
    int key = within(s, &observed.keys);
    if (!s->tag || !s->perm_read || (write && !s->perm_write) || i >= s->length ||
        s->cursor != s->base || !(key || within(s, &observed.values)) ||
        (observed.lookups && (write || !key))) {
        observed.invalid = 1;
        return 0;
    }
    if (write) ++observed.writes;
    else ++observed.reads;
    if (observed.lookups) ++observed.search_reads;
    return 1;
}
