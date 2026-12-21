/*
 * Copyright (C) 2007-2010 Júlio Vilmar Gesser.
 * Copyright (C) 2011, 2013-2026 The JavaParser Team.
 *
 * This file is part of JavaParser.
 *
 * JavaParser can be used either under the terms of
 * a) the GNU Lesser General Public License as published by
 *     the Free Software Foundation, either version 3 of the License, or
 *     (at your option any later version.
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
import com.github.javaparser.ast.comments.MarkdownComment;
import org.junit.jupiter.api.Test;

/**
 * A parsed Markdown comment whose last line also appears inside it must still be found when it is replaced or
 * removed, instead of the search giving up on the inner line that looks like the end of the comment.
 */
class Issue5348Test extends AbstractLexicalPreservingTest {

    private static final String CODE = "class A {\n    /// First.\n    ///\n    /// Second.\n    ///\n    int a;\n}\n";

    @Test
    void removeMarkdownCommentWithRepeatedLastLine() {
        considerCode(CODE);
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.removeComment();

        assertEqualsStringIgnoringEol("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void replaceMarkdownCommentWithRepeatedLastLine() {
        considerCode(CODE);
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setComment(new MarkdownComment("/// Other."));

        assertEqualsStringIgnoringEol("class A {\n    /// Other.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
