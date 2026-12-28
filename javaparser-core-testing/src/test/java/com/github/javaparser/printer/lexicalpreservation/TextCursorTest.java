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
package com.github.javaparser.printer.lexicalpreservation;

import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.GeneratedJavaParserConstants;
import org.junit.jupiter.api.Test;

class TextCursorTest {

    @Test
    void noElementMatchesBeforeTheFirstOne() {
        TextCursor cursor = cursorAt(0, "a", "b");

        assertTrue(cursor.isAtStart());
        assertFalse(cursor.previousIs(element -> true));
        assertFalse(cursor.findPrevious(element -> true).isPresent());
    }

    @Test
    void noElementMatchesAfterTheLastOne() {
        TextCursor cursor = cursorAt(2, "a", "b");

        assertTrue(cursor.isAtEnd());
        assertFalse(cursor.currentIs(element -> true));
        assertFalse(cursor.findNext(element -> true).isPresent());
    }

    @Test
    void theNextElementIsSearchedFromTheCurrentOne() {
        TextCursor cursor = cursorAt(1, "a", "b", "c");

        assertSame(cursor.current(), cursor.findNext(element -> true).get());
        assertEquals("c", cursor.findNext(element -> !isB(element)).get().expand());
    }

    @Test
    void thePreviousElementIsSearchedBeforeTheCurrentOne() {
        TextCursor cursor = cursorAt(2, "a", "b", "b");

        assertEquals("b", cursor.findPrevious(element -> true).get().expand());
        assertEquals("a", cursor.findPrevious(element -> !isB(element)).get().expand());
    }

    @Test
    void theCursorSeesTheChangesOfTheText() {
        NodeText text = textOf("a", "b");
        TextCursor cursor = new TextCursor(text);

        text.removeElement(0);

        assertEquals("b", cursor.current().expand());
    }

    /**
     * Creates a cursor on the element of the given index.
     */
    private TextCursor cursorAt(int index, String... identifiers) {
        TextCursor cursor = new TextCursor(textOf(identifiers));
        cursor.moveTo(index);
        return cursor;
    }

    /**
     * Creates a text made of identifiers.
     */
    private NodeText textOf(String... identifiers) {
        NodeText text = new NodeText();
        for (String identifier : identifiers) {
            text.addToken(GeneratedJavaParserConstants.IDENTIFIER, identifier);
        }
        return text;
    }

    /**
     * Returns true if the element is the identifier "b".
     */
    private boolean isB(TextElement element) {
        return element.expand().equals("b");
    }
}
