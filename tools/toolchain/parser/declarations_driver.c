/* SPDX-License-Identifier: Apache-2.0 */
// Link the separately lowered [declaration parser](Declarations.hf#Outline).
unsigned long holdfast_outline(unsigned char *data, struct holdfast_span_byte *src,
                               struct holdfast_span_byte *tokens, struct holdfast_span_byte *stack,
                               struct holdfast_span_byte *dst)
{
    return Outline(data, src, tokens, stack, dst);
}

unsigned long holdfast_symbols(unsigned char *data, struct holdfast_span_byte *src,
                               struct holdfast_span_byte *tokens, struct holdfast_span_byte *dst)
{
    return Symbols(data, src, tokens, dst);
}
