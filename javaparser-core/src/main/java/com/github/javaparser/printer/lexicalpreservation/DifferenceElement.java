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

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.printer.concretesyntaxmodel.CsmElement;
import com.github.javaparser.printer.concretesyntaxmodel.CsmIndent;
import com.github.javaparser.printer.concretesyntaxmodel.CsmToken;
import com.github.javaparser.printer.concretesyntaxmodel.CsmUnindent;
import com.github.javaparser.printer.lexicalpreservation.LexicalDifferenceCalculator.CsmChild;

public interface DifferenceElement {

    static DifferenceElement added(CsmElement element) {
        return new Added(element);
    }

    static DifferenceElement removed(CsmElement element) {
        return new Removed(element);
    }

    static DifferenceElement kept(CsmElement element) {
        return new Kept(element);
    }

    /**
     * Return the CsmElement considered in this DifferenceElement.
     */
    CsmElement getElement();

    boolean isAdded();

    boolean isRemoved();

    boolean isKept();

    /**
     * Returns true if the element is a node.
     */
    default boolean isChild() {
        return getElement() instanceof CsmChild;
    }

    /**
     * Returns true if the element is a node of a primitive type.
     */
    default boolean isPrimitiveType() {
        return isChild() && getChild() instanceof PrimitiveType;
    }

    /**
     * Returns true if the element is a token.
     */
    default boolean isToken() {
        return getElement() instanceof CsmToken;
    }

    /**
     * Returns true if the element is an end of line token.
     */
    default boolean isNewLine() {
        return isToken() && ((CsmToken) getElement()).isNewLine();
    }

    /**
     * Returns true if the element is a space, a tab or an end of line token.
     */
    default boolean isWhiteSpace() {
        return isToken() && ((CsmToken) getElement()).isWhiteSpace();
    }

    /**
     * Returns true if the element is an indentation.
     */
    default boolean isIndent() {
        return getElement() instanceof CsmIndent;
    }

    /**
     * Returns true if the element is an unindentation.
     */
    default boolean isUnindent() {
        return getElement() instanceof CsmUnindent;
    }

    /**
     * Returns the node of this element.
     *
     * @throws IllegalStateException if the element is not a node
     */
    default Node getChild() {
        if (isChild()) {
            return ((CsmChild) getElement()).getChild();
        }
        throw new IllegalStateException(getClass().getSimpleName() + " is not a " + CsmChild.class.getSimpleName());
    }

    /**
     * Returns the token type of this element.
     *
     * @throws IllegalStateException if the element is not a token
     */
    default int getTokenType() {
        if (isToken()) {
            return ((CsmToken) getElement()).getTokenType();
        }
        throw new IllegalStateException(getClass().getSimpleName() + " is not a " + CsmToken.class.getSimpleName());
    }

    /*
     * If the {@code DifferenceElement} wraps an EOL token then this method returns a new wrapped {@code CsmElement}
     * with the specified line separator. The line separator parameter must be a {@code CsmToken} with a valid line
     * separator. By default this method returns the instance itself.
     */
    default DifferenceElement replaceEolTokens(CsmElement lineSeparator) {
        return this;
    }
}
