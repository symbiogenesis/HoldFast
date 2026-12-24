/* SPDX-License-Identifier: Apache-2.0 */
#include <stddef.h>

/* The [settings interface](../../../docs/language/first-release.md#composing-sort-and-lookup)
   passes two span descriptors into one backing array. Only the sort implementation varies. */
_Static_assert(sizeof(unsigned long) == 8 && sizeof(int) == 4, "LP64 scalars");
_Static_assert(sizeof(struct holdfast_span_byte) == 40 && _Alignof(struct holdfast_span_byte) == 8 &&
               offsetof(struct holdfast_span_byte, cursor) == 0 &&
               offsetof(struct holdfast_span_byte, base) == 8 &&
               offsetof(struct holdfast_span_byte, length) == 16 &&
               offsetof(struct holdfast_span_byte, tag) == 24 &&
               offsetof(struct holdfast_span_byte, perm_read) == 28 &&
               offsetof(struct holdfast_span_byte, perm_write) == 32, "byte span layout");

int Sort(unsigned char *, struct holdfast_span_byte *, struct holdfast_span_byte *);
unsigned long LowerBound(unsigned char *, struct holdfast_span_byte *, unsigned char);
int Prepare(unsigned char *, struct holdfast_span_byte *, struct holdfast_span_byte *);
unsigned long Locate(unsigned char *, struct holdfast_span_byte *, unsigned char);
