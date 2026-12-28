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

import java.util.Optional;
import java.util.function.Predicate;

/**
 * A position in the text of a node. The cursor is on an element of the text, called the current element, or after the
 * last one.
 *
 * <p>It only moves in the text and reads the elements before and after the position. It never changes the text: this is
 * the role of {@link Difference}, which moves the cursor when an insertion or a removal shifts the current element.
 */
class TextCursor {

    /**
     * The elements of the text. This is the live list of the text, not a copy, so the cursor sees the changes of the text.
     */
    private final TextElementList elements;

    private int index = 0;

    /**
     * Creates a cursor on the first element of the given text.
     */
    TextCursor(NodeText text) {
        this.elements = new TextElementList(text.getElements());
    }

    //
    // Position
    //
    /**
     * Returns the index of the current element in the text.
     */
    int index() {
        return index;
    }

    /**
     * Returns true if there is no element before the cursor.
     */
    boolean isAtStart() {
        return index == 0;
    }

    /**
     * Returns true if there is no current element, because the cursor is after the last element of the text.
     */
    boolean isAtEnd() {
        return index >= elements.size();
    }

    /**
     * Moves to the next element.
     */
    void moveForward() {
        index++;
    }

    /**
     * Moves to the previous element.
     */
    void moveBack() {
        index--;
    }

    /**
     * Moves to the element of the given index.
     */
    void moveTo(int index) {
        this.index = index;
    }

    //
    // Reading
    //
    /**
     * Returns the current element. The cursor must not be at the end of the text.
     */
    TextElement current() {
        return elements.get(index);
    }

    /**
     * Returns true if there is a current element and if it matches the predicate.
     */
    boolean currentIs(Predicate<TextElement> predicate) {
        return !isAtEnd() && predicate.test(current());
    }

    /**
     * Returns true if there is an element just before the current one and if it matches the predicate.
     */
    boolean previousIs(Predicate<TextElement> predicate) {
        return !isAtStart() && predicate.test(elements.get(index - 1));
    }

    /**
     * Returns the first element that matches the predicate, from the current one, included, to the end of the text.
     */
    Optional<TextElement> findNext(Predicate<TextElement> predicate) {
        return elementAt(elements.findNext(index, predicate));
    }

    /**
     * Returns the first element that matches the predicate, from the one just before the cursor back to the start of the
     * text.
     */
    Optional<TextElement> findPrevious(Predicate<TextElement> predicate) {
        return elementAt(elements.findPrevious(index - 1, predicate));
    }

    /*
     * Returns the element of the given index, or nothing if the index is the one of an unsuccessful search.
     */
    private Optional<TextElement> elementAt(int foundIndex) {
        return elements.isValidIndex(foundIndex) ? Optional.of(elements.get(foundIndex)) : Optional.empty();
    }
}
