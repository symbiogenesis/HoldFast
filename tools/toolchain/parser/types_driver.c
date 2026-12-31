/* SPDX-License-Identifier: Apache-2.0 */
// Link the separately lowered [type grammar](Types.hf#Types).
unsigned long holdfast_types(unsigned char *data, struct holdfast_span_byte *symbols,
                             struct holdfast_span_byte *declarations, struct holdfast_span_byte *stack,
                             struct holdfast_span_byte *dst)
{
    return Types(data, symbols, declarations, stack, dst);
}
