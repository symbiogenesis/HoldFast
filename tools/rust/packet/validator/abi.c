/* SPDX-License-Identifier: Apache-2.0 */
#include <stddef.h>
#include <limits.h>
#include "packet.c"

typedef struct holdfast_span_byte Span;
typedef struct holdfast_ValidatedPacket Success;
typedef struct holdfast_Result_ValidatedPacket_ValidationError Outcome;
typedef void (*Entry)(unsigned char *, Outcome *, Span *, Span *);

_Static_assert(_Generic(&__holdfast_packet_raw_entry, Entry: 1, default: 0), "entry signature");
_Static_assert(CHAR_BIT == 8 && sizeof(int) == 4 && sizeof(unsigned long) == 8 &&
               sizeof(void *) == 8, "scalar ABI");
_Static_assert(VOS_ERR_FramingShort == 1 && VOS_ERR_BadMagicOrFlags == 2 &&
               VOS_ERR_LengthOutOfBounds == 3 && VOS_ERR_ChecksumRejected == 4, "error codes");

#define LAYOUT(T, size) _Static_assert(sizeof(T) == size && _Alignof(T) == 8, #T " layout")
#define FIELD(T, member, offset, kind) \
    _Static_assert(offsetof(T, member) == offset && \
                   _Generic(((T *)0)->member, kind: 1, default: 0), #T "." #member)

LAYOUT(Span, 40);
FIELD(Span, cursor, 0, unsigned long);
FIELD(Span, base, 8, unsigned long);
FIELD(Span, length, 16, unsigned long);
FIELD(Span, tag, 24, int);
FIELD(Span, perm_read, 28, int);
FIELD(Span, perm_write, 32, int);
LAYOUT(Success, 48);
FIELD(Success, CopiedBytes, 0, unsigned long);
FIELD(Success, PayloadView, 8, Span);
LAYOUT(Outcome, 56);
FIELD(Outcome, is_ok, 0, int);
FIELD(Outcome, err, 4, int);
FIELD(Outcome, ok, 8, Success);
