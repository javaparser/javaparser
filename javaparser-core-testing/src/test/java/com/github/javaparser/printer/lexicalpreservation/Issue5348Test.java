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
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.MarkdownComment;
import org.junit.jupiter.api.Test;

/**
 * The LexicalPreservingPrinter must find a Markdown comment whose last line also appears inside it.
 */
class Issue5348Test extends AbstractLexicalPreservingTest {

    private static final String COMMENT = "    /// First.\n    ///\n    /// Second.\n    ///\n";

    /**
     * The blank line that ends the comment also separates its two paragraphs.
     */
    @Test
    void removeACommentWhoseLastLineIsRepeated() {
        considerCode("class A {\n" + COMMENT + "    int a;\n}\n");

        field(0).removeComment();

        assertEqualsStringIgnoringEol("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Same comment as above, replaced by another one.
     */
    @Test
    void replaceACommentWhoseLastLineIsRepeated() {
        considerCode("class A {\n" + COMMENT + "    int a;\n}\n");

        field(0).setComment(new MarkdownComment("/// Other."));

        assertEqualsStringIgnoringEol("class A {\n    /// Other.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The last line is repeated several times, and is also the first one.
     */
    @Test
    void removeACommentWhoseLinesAreAllTheSame() {
        considerCode("class A {\n    /// Same.\n    /// Same.\n    /// Same.\n    /// Same.\n    int a;\n}\n");

        field(0).removeComment();

        assertEqualsStringIgnoringEol("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * An inner line is not the last one, but the content of the comment ends with its text.
     */
    @Test
    void removeACommentWhoseLastLineEndsWithAnInnerLine() {
        considerCode("class A {\n    /// First.\n    /// Same.\n    ////// Same.\n    int a;\n}\n");

        field(0).removeComment();

        assertEqualsStringIgnoringEol("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Only the comment of the changed node is removed when another node has the same one.
     */
    @Test
    void removeOneOfTwoIdenticalComments() {
        considerCode("class A {\n" + COMMENT + "    int a;\n" + COMMENT + "    int b;\n}\n");

        field(1).removeComment();

        assertEqualsStringIgnoringEol(
                "class A {\n" + COMMENT + "    int a;\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The search does not stop on an orphan comment that starts like the searched one.
     */
    @Test
    void removeACommentWrittenAfterAnOrphanCommentWithTheSameFirstLines() {
        considerCode("class A {\n    /// First.\n    ///\n\n" + COMMENT + "    int a;\n}\n");

        field(0).removeComment();

        assertEqualsStringIgnoringEol(
                "class A {\n    /// First.\n    ///\n\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The content of the comment contains the line separators of the source code.
     */
    @Test
    void removeACommentWhoseLastLineIsRepeatedWithWindowsLineSeparators() {
        considerCode(("class A {\n" + COMMENT + "    int a;\n}\n").replace("\n", "\r\n"));

        field(0).removeComment();

        assertEquals("class A {\r\n    int a;\r\n}\r\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Returns the field at the given position in the code.
     */
    private FieldDeclaration field(int index) {
        return cu.findAll(FieldDeclaration.class).get(index);
    }
}
