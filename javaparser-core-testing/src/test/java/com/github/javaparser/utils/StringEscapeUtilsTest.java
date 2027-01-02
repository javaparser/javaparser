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

package com.github.javaparser.utils;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import org.junit.jupiter.api.Test;

class StringEscapeUtilsTest {

    @Test
    void unescapeJavaDecodesUnicodeEscapes() {
        assertEquals("A", StringEscapeUtils.unescapeJava("\\u0041"));
        assertEquals("A", StringEscapeUtils.unescapeJava("\\uu0041"));
        assertEquals("A", StringEscapeUtils.unescapeJava("\\u+0041"));
    }

    @Test
    void unescapeJavaRejectsSignedUnicodeEscapes() {
        // Integer.parseInt accepts a leading sign, but a sign is not a hex digit.
        assertThrows(IllegalArgumentException.class, () -> StringEscapeUtils.unescapeJava("\\u-001"));
        assertThrows(IllegalArgumentException.class, () -> StringEscapeUtils.unescapeJava("\\u-00A"));
        assertThrows(IllegalArgumentException.class, () -> StringEscapeUtils.unescapeJava("\\u++041"));
        assertThrows(IllegalArgumentException.class, () -> StringEscapeUtils.unescapeJava("\\uZZZZ"));
    }
}
