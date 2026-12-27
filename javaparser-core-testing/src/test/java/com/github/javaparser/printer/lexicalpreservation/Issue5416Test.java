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

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * The LexicalPreservingPrinter must find a Markdown comment whose content starts with white spaces.
 */
class Issue5416Test extends AbstractLexicalPreservingTest {

    private static final String CODE = "class A {\n    int a;\n    int z;\n}\n";

    /**
     * The comment is removed with the white spaces of its content, and its node is kept.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                " /// Doc.",
                "    /// Doc.",
                "\t/// Doc.",
                "\n/// Doc.",
                "\r\n/// Doc.",
                "\n\n/// Doc.",
                " /// Doc.\n",
                "\n    /// Doc.\n    /// Other."
            })
    void removeTheComment(String content) {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment(content));

        field(0).removeComment();

        assertEquals(CODE, LexicalPreservingPrinter.print(cu));
    }

    /**
     * The white spaces of the content are replaced with the comment.
     */
    @ParameterizedTest
    @ValueSource(strings = {" /// Doc.", "\n/// Doc."})
    void replaceTheCommentWithALineComment(String content) {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment(content));

        field(0).setComment(new LineComment(" new"));

        assertEquals("class A {\n    // new\n    int a;\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The old content is not kept in front of the new Markdown comment.
     */
    @ParameterizedTest
    @ValueSource(strings = {" /// Doc.", "\n/// Doc."})
    void replaceTheCommentWithAMarkdownComment(String content) {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment(content));

        field(0).setComment(new MarkdownComment("/// New."));

        assertEquals("class A {\n    /// New.\n    int a;\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The new content is printed in place of the old one.
     */
    @ParameterizedTest
    @ValueSource(strings = {" /// Doc.", "\n/// Doc."})
    void changeTheContent(String content) {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment(content));

        field(0).getComment().get().setContent("/// New.");

        assertEquals("class A {\n    /// New.\n    int a;\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Only the comment of the changed node is removed when another node has the same one.
     */
    @Test
    void removeOneOfTwoSameComments() {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment(" /// Doc."));
        field(1).setComment(new MarkdownComment(" /// Doc."));

        field(1).removeComment();

        assertEquals("class A {\n     /// Doc.\n    int a;\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The line break that ends the content belongs to the comment, so it is removed with the node.
     */
    @Test
    void removeTheNodeWithItsComment() {
        considerCode(CODE);
        field(0).setComment(new MarkdownComment("/// Doc.\n"));

        field(0).remove();

        assertEquals("class A {\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * A parsed comment, whose tokens have a range, is still found after its content was changed.
     */
    @Test
    void removeAParsedCommentWhoseContentWasChanged() {
        considerCode("class A {\n    /// Old.\n    int a;\n    int z;\n}\n");
        field(0).getComment().get().setContent("\n/// Doc.");

        field(0).removeComment();

        assertEquals(CODE, LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comment of a compilation unit is written at the beginning of its own text, not in the one of a container.
     */
    @Test
    void removeTheCommentOfACompilationUnit() {
        considerCode("package p;\n" + CODE);
        cu.setComment(new MarkdownComment("\n/// Doc."));

        cu.removeComment();

        assertEquals("package p;\n" + CODE, LexicalPreservingPrinter.print(cu));
    }

    /**
     * Returns the field at the given index in the parsed code.
     */
    private FieldDeclaration field(int index) {
        return cu.findAll(FieldDeclaration.class).get(index);
    }
}
