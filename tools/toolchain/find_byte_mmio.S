// SPDX-License-Identifier: Apache-2.0
// [Register and memory contract](../../docs/assurance/device-replay.md)
.file "find_byte_mmio.S"
.text
.p2align 2
.global hf_submit
.type hf_submit, %function
hf_submit:
    str w1, [x0, #4]
    str w2, [x0, #8]
    str w3, [x0, #12]
    str w4, [x0, #16]
    str w5, [x0, #20]
    str x6, [x0, #24]
    dmb oshst
    str w2, [x0]
    ret
.size hf_submit, .-hf_submit

.global hf_cancel
.type hf_cancel, %function
hf_cancel:
    dmb oshst
    str w1, [x0, #32]
    ret
.size hf_cancel, .-hf_cancel

.global hf_receive
.type hf_receive, %function
hf_receive:
    ldr w2, [x0, #40]
    dmb oshld
    ldr w3, [x0, #44]
    ldr w4, [x0, #48]
    ldr w5, [x0, #52]
    ldr w6, [x0, #56]
    ldr w7, [x0, #60]
    ldr x8, [x0, #64]
    dmb osh
    str w2, [x1]
    str w3, [x1, #4]
    str w4, [x1, #8]
    str w5, [x1, #12]
    str w6, [x1, #16]
    str w7, [x1, #20]
    str x8, [x1, #24]
    ret
.size hf_receive, .-hf_receive
.section .note.GNU-stack,"",%progbits
