/* SPDX-License-Identifier: Apache-2.0 */
#include "tree_sitter/parser.h"
#include <stdint.h>
#include <stdlib.h>
#include <wctype.h>

enum { BLOCK_COMMENT, RAW_STRING, INTERPOLATED_STRING };

void *tree_sitter_holdfast_external_scanner_create(void) { return NULL; }
void tree_sitter_holdfast_external_scanner_destroy(void *payload) { (void)payload; }
unsigned tree_sitter_holdfast_external_scanner_serialize(void *payload, char *buffer) {
    (void)payload;
    (void)buffer;
    return 0;
}
void tree_sitter_holdfast_external_scanner_deserialize(void *payload, const char *buffer, unsigned length) {
    (void)payload;
    (void)buffer;
    (void)length;
}

static void advance_character(TSLexer *lexer) { lexer->advance(lexer, false); }

static bool scan_block_comment(TSLexer *lexer) {
    if (lexer->lookahead != '/') return false;
    advance_character(lexer);
    if (lexer->lookahead != '*') return false;
    advance_character(lexer);
    unsigned comment_depth = 1;
    while (!lexer->eof(lexer)) {
        int32_t current = lexer->lookahead;
        advance_character(lexer);
        if (current == '/' && lexer->lookahead == '*') {
            if (++comment_depth > 256) return false;
            advance_character(lexer);
        } else if (current == '*' && lexer->lookahead == '/') {
            advance_character(lexer);
            if (--comment_depth == 0) return true;
        }
    }
    return false;
}

static bool scan_raw_string(TSLexer *lexer) {
    unsigned delimiter_length = 0;
    while (lexer->lookahead == '"') {
        ++delimiter_length;
        advance_character(lexer);
    }
    if (delimiter_length < 3) return false;
    while (!lexer->eof(lexer)) {
        unsigned closing_quotes = 0;
        while (lexer->lookahead == '"') {
            ++closing_quotes;
            advance_character(lexer);
        }
        if (closing_quotes >= delimiter_length) return closing_quotes == delimiter_length;
        if (!lexer->eof(lexer)) advance_character(lexer);
    }
    return false;
}

static bool scan_quoted_string(TSLexer *lexer, int32_t quote) {
    advance_character(lexer);
    while (!lexer->eof(lexer)) {
        int32_t current = lexer->lookahead;
        advance_character(lexer);
        if (current == quote) return true;
        if (current == '\\' && !lexer->eof(lexer)) advance_character(lexer);
    }
    return false;
}

static bool scan_interpolated_string(TSLexer *lexer) {
    if (lexer->lookahead != '$') return false;
    advance_character(lexer);
    if (lexer->lookahead != '"') return false;
    advance_character(lexer);
    unsigned interpolation_depth = 0;
    while (!lexer->eof(lexer)) {
        int32_t current = lexer->lookahead;
        if (interpolation_depth && current == '\'') {
            advance_character(lexer);
            if (lexer->lookahead == '\\') {
                advance_character(lexer);
                if (!lexer->eof(lexer)) advance_character(lexer);
            } else if (!lexer->eof(lexer)) {
                advance_character(lexer);
            }
            if (lexer->lookahead == '\'') advance_character(lexer);
            continue;
        }
        if (interpolation_depth && current == '"') {
            if (!scan_quoted_string(lexer, current)) return false;
            continue;
        }
        advance_character(lexer);
        if (current == '\\') {
            if (!lexer->eof(lexer)) advance_character(lexer);
        } else if (current == '"' && !interpolation_depth) {
            return true;
        } else if (current == '{') {
            if (!interpolation_depth && lexer->lookahead == '{') advance_character(lexer);
            else if (++interpolation_depth > 256) return false;
        } else if (current == '}') {
            if (interpolation_depth) --interpolation_depth;
            else if (lexer->lookahead == '}') advance_character(lexer);
            else return false;
        }
    }
    return false;
}

bool tree_sitter_holdfast_external_scanner_scan(void *payload, TSLexer *lexer, const bool *valid_symbols) {
    (void)payload;
    while (iswspace(lexer->lookahead)) lexer->advance(lexer, true);
    if (valid_symbols[BLOCK_COMMENT] && lexer->lookahead == '/') {
        lexer->result_symbol = BLOCK_COMMENT;
        return scan_block_comment(lexer);
    }
    if (valid_symbols[RAW_STRING] && lexer->lookahead == '"') {
        lexer->result_symbol = RAW_STRING;
        return scan_raw_string(lexer);
    }
    if (valid_symbols[INTERPOLATED_STRING] && lexer->lookahead == '$') {
        lexer->result_symbol = INTERPOLATED_STRING;
        return scan_interpolated_string(lexer);
    }
    return false;
}
