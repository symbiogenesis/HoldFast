/* SPDX-License-Identifier: Apache-2.0 */
// Link the separately lowered [control and expression grammar](Expressions.hf#Expressions).
unsigned long holdfast_expressions(unsigned char *data, struct holdfast_span_byte *symbols,
                                   struct holdfast_span_byte *table, struct holdfast_span_byte *stack,
                                   struct holdfast_span_byte *dst)
{
    return Expressions(data, symbols, table, stack, dst);
}

unsigned long holdfast_statements(unsigned char *data, struct holdfast_span_byte *symbols,
                                  struct holdfast_span_byte *decls, struct holdfast_span_byte *stack,
                                  struct holdfast_span_byte *dst)
{
    return Statements(data, symbols, decls, stack, dst);
}
