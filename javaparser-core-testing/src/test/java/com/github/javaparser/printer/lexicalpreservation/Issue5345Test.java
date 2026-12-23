/*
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
import com.github.javaparser.ast.comments.MarkdownComment;
import org.junit.jupiter.api.Test;

/**
 * A Markdown comment built in code has no indentation on its following lines, unlike a parsed one. Every line
 * must still be printed with the indentation of the commented member.
 */
class Issue5345Test extends AbstractLexicalPreservingTest {

    @Test
    void multiLineMarkdownCommentSetOnNode() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n/// Two."));

        assertEqualsStringIgnoringEol(
                "class A {\n    /// Doc.\n    /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void multiLineMarkdownCommentReplacingParsedMarkdownComment() {
        considerCode("class A {\n    /// Doc.\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Other.\n/// Two."));

        assertEqualsStringIgnoringEol(
                "class A {\n    /// Other.\n    /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void replaceMultiLineMarkdownCommentSetOnNode() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n/// Two."));

        field.setComment(new MarkdownComment("/// Other."));

        assertEqualsStringIgnoringEol("class A {\n    /// Other.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removeMultiLineMarkdownCommentSetOnNode() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n/// Two."));

        field.removeComment();

        assertEqualsStringIgnoringEol("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void markdownCommentWithIndentationBeforeFirstLine() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("  /// Doc.\n/// Two."));

        assertEqualsStringIgnoringEol(
                "class A {\n    /// Doc.\n    /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void markdownCommentEndingWithLineBreak() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new MarkdownComment("/// Doc.\n"));

        assertEqualsStringIgnoringEol(
                "class A {\n    /// Doc.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
