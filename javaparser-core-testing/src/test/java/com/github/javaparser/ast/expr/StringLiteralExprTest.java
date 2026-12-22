/*
 * Copyright (C) 2007-2010 Júlio Vilmar Gesser.
 * Copyright (C) 2011, 2013-2026 The JavaParser Team.
 *
 * This file is part of JavaParser.
 *
 * JavaParser can be used either under the terms of
 * a) the GNU Lesser General Public License as published by
 *     the Free Software Foundation, either version 3 of the License, or
 *     (at your option) any later version.
 * b) the terms of the Apache License
 *
 * You should have received a copy of both licenses in LICENCE.LGPL and
 * LICENCE.APACHE. Please refer to those files for details.
 *
 * JavaParser is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 */

package com.github.javaparser.ast.expr;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.StaticJavaParser;
import java.nio.charset.StandardCharsets;
import org.junit.jupiter.api.Test;

class StringLiteralExprTest {

    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter();

    @Test
    void unicodeEscapesArePreservedInStrings() {
        StringLiteralExpr omega = parser.parseExpression("\"xxx\\u03a9xxx\"");
        assertEquals("xxx\\u03a9xxx", omega.getValue());
    }

    @Test
    void setStringEscapesALoneHighSurrogate() {
        assertUtf8RoundTrip("\uD800", "\"\\uD800\"");
    }

    @Test
    void setStringEscapesALoneLowSurrogate() {
        assertUtf8RoundTrip("\uDC00", "\"\\uDC00\"");
    }

    @Test
    void setStringLeavesAValidSurrogatePairUnescaped() {
        String pair = new String(Character.toChars(0x1F4A9));
        assertUtf8RoundTrip(pair, "\"" + pair + "\"");
    }

    private void assertUtf8RoundTrip(String value, String expectedSource) {
        String source = new StringLiteralExpr().setString(value).toString();
        assertEquals(expectedSource, source);

        String saved = new String(source.getBytes(StandardCharsets.UTF_8), StandardCharsets.UTF_8);
        StringLiteralExpr parsed = parser.parseExpression(saved);
        assertEquals(value, parsed.asString());
    }

    @Test
    void spaceEscapeIsTranslated() {
        // JLS 3.10.7: \s is an escape sequence for a space in string literals, not only in text blocks
        StringLiteralExpr s = parser.parseExpression("\"a\\sb\\s\"");
        assertEquals("a b ", s.asString());
    }

    @Test
    void escapedBackslashBeforeSIsNotASpaceEscape() {
        StringLiteralExpr s = parser.parseExpression("\"a\\\\sb\"");
        assertEquals("a\\sb", s.asString());
    }
}
