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

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import org.junit.jupiter.api.Test;

/**
 * The LexicalPreservingPrinter must find a Markdown comment whose content ends with a line break.
 */
class Issue5411Test extends AbstractLexicalPreservingTest {

    private static final String CODE = "class A {\n    int a;\n    int z;\n}\n";

    /**
     * The line break of the content is removed with the comment.
     */
    @Test
    void removeACommentThatEndsWithALineBreak() {
        considerCode(CODE);
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n"));

        field.removeComment();

        assertEqualsStringIgnoringEol(CODE, LexicalPreservingPrinter.print(cu));
    }

    /**
     * The line break of the content is replaced with the comment.
     */
    @Test
    void replaceACommentThatEndsWithALineBreak() {
        considerCode(CODE);
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n"));

        field.setComment(new LineComment(" new"));

        assertEqualsStringIgnoringEol(
                "class A {\n    // new\n    int a;\n    int z;\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
