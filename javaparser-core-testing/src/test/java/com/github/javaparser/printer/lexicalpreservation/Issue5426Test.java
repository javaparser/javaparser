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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.NormalAnnotationExpr;
import org.junit.jupiter.api.Test;

/**
 * An annotation without pair may be written with parentheses, as in {@code @X()}, although the concrete syntax model
 * does not print them. They are kept until the annotation has lost its last pair.
 */
class Issue5426Test extends AbstractLexicalPreservingTest {

    // ---- Changes which keep the empty parentheses

    /**
     * The parentheses are kept with a new name.
     */
    @Test
    void renameTheAnnotation() {
        considerAnnotation("@X()");

        annotation().setName("Y");

        assertAnnotation("@Y()");
    }

    /**
     * The parentheses are kept with a new qualified name.
     */
    @Test
    void renameTheAnnotationWithAQualifiedName() {
        considerAnnotation("@X()");

        annotation().setName("p.Y");

        assertAnnotation("@p.Y()");
    }

    /**
     * The space between the parentheses is kept too.
     */
    @Test
    void renameTheAnnotationWithASpaceBetweenTheParentheses() {
        considerAnnotation("@X( )");

        annotation().setName("Y");

        assertAnnotation("@Y( )");
    }

    /**
     * The comment between the parentheses is kept too.
     */
    @Test
    void renameTheAnnotationWithACommentBetweenTheParentheses() {
        considerAnnotation("@X(/* c */)");

        annotation().setName("Y");

        assertAnnotation("@Y(/* c */)");
    }

    /**
     * A comment does not change the parentheses.
     */
    @Test
    void addAComment() {
        considerAnnotation("@X()");

        annotation().setLineComment(" new");

        assertAnnotation("// new\n@X()");
    }

    /**
     * An empty list replaced by another empty list changes nothing.
     */
    @Test
    void replaceTheEmptyListOfPairs() {
        considerAnnotation("@X()");

        annotation().setPairs(new NodeList<>());

        assertAnnotation("@X()");
    }

    // ---- Changes of the pairs

    /**
     * The first pair is written between the existing parentheses.
     */
    @Test
    void addTheFirstPair() {
        considerAnnotation("@X()");

        annotation().addPair("a", "1");

        assertAnnotation("@X(a = 1)");
    }

    /**
     * The second pair is written after the first one.
     */
    @Test
    void addTwoPairs() {
        considerAnnotation("@X()");

        annotation().addPair("a", "1");
        annotation().addPair("b", "2");

        assertAnnotation("@X(a = 1, b = 2)");
    }

    /**
     * The comment between the parentheses is kept after the new pair.
     */
    @Test
    void addAPairWithACommentBetweenTheParentheses() {
        considerAnnotation("@X( /* c */)");

        annotation().addPair("a", "1");

        assertAnnotation("@X(a = 1 /* c */)");
    }

    /**
     * The parentheses are removed with the last pair, even when they were written without pair at first.
     */
    @Test
    void removeTheAddedPair() {
        considerAnnotation("@X()");
        annotation().addPair("a", "1");

        annotation().getPairs().removeLast();

        assertAnnotation("@X");
    }

    /**
     * The parentheses are written again when a pair is added after the last one has been removed.
     */
    @Test
    void addAPairAfterTheRemovalOfTheLastOne() {
        considerAnnotation("@X(a = 1)");
        annotation().getPairs().removeLast();
        assertAnnotation("@X");

        annotation().addPair("b", "2");

        assertAnnotation("@X(b = 2)");
    }

    /**
     * Considers a class with the given annotation.
     */
    private void considerAnnotation(String annotation) {
        considerCode(annotation + "\nclass A {}\n");
    }

    /**
     * Returns the annotation of the class.
     */
    private NormalAnnotationExpr annotation() {
        return cu.findFirst(NormalAnnotationExpr.class).get();
    }

    /**
     * Verifies the text printed for the annotation, in front of the unchanged class.
     */
    private void assertAnnotation(String expected) {
        assertEqualsStringIgnoringEol(expected + "\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }
}
