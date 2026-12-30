// SPDX-License-Identifier: Apache-2.0
// AAPCS64 leaf for [bounded search](../../docs/language/systems-profile.md#bounded-byte-search).
// x0..4 are base, length, byte, request and admitted ASIMD bit.
// Return the index (length on miss) and route + four times the block count.
.file "find_byte.S"
.text
.p2align 2
.global hf_find
.type hf_find, %function
hf_find:
    mov x5, #0
    mov x6, #1
    cmp x3, #1
    b.eq .Lscalar
    cmp x3, #2
    b.hi .Lrefuse
    cbnz x4, .Lvector
    cbz x3, .Lscalar
.Lrefuse:
    mov x6, #0
    b .Ldone
.Lvector:
    mov x6, #2
    dup v0.16b, w2
.Lblock:
    sub x7, x1, x5
    cmp x7, #32
    b.lo .Lscalar
    add x7, x0, x5
    ldp q1, q2, [x7]
    add x6, x6, #4
    cmeq v1.16b, v1.16b, v0.16b
    cmeq v2.16b, v2.16b, v0.16b
    orr v1.16b, v1.16b, v2.16b
    umaxv b1, v1.16b
    umov w7, v1.b[0]
    cbnz w7, .Lscalar
    add x5, x5, #32
    b .Lblock
.Lscalar:
    cmp x5, x1
    b.hs .Ldone
    ldrb w7, [x0, x5]
    cmp w7, w2
    b.eq .Ldone
    add x5, x5, #1
    b .Lscalar
.Ldone:
    mov x0, x5
    mov x1, x6
    ret
.size hf_find, .-hf_find
.section .note.GNU-stack,"",%progbits
