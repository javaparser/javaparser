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

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * A Markdown comment built in code has no indentation on its following lines. Every line must still be printed with the
 * indentation of the commented node.
 */
class Issue5345Test extends AbstractLexicalPreservingTest {

    @Test
    void commentAdded() {
        assertAdded("/// Doc.\n/// Two.", "    /// Doc.\n    /// Two.\n");
    }

    @Test
    void commentWithWindowsEndOfLineAdded() {
        assertAdded("/// Doc.\r\n/// Two.", "    /// Doc.\r\n    /// Two.\n");
    }

    @Test
    void commentAlreadyIndentedAdded() {
        assertAdded("/// Doc.\n    /// Two.", "    /// Doc.\n    /// Two.\n");
    }

    @Test
    void indentationInFrontOfTheFirstLineIsReplaced() {
        assertAdded("  /// Doc.\n/// Two.", "    /// Doc.\n    /// Two.\n");
    }

    @Test
    void blankLineIsNotIndented() {
        assertAdded("/// Doc.\n\n/// Two.", "    /// Doc.\n\n    /// Two.\n");
    }

    @Test
    void emptyLineIsKeptAfterFinalLineBreak() {
        assertAdded("/// Doc.\n", "    /// Doc.\n\n");
    }

    @Test
    void whitespaceOfTheMarkdownTextIsKept() {
        assertAdded("/// Doc.\n///     code  \n///", "    /// Doc.\n    ///     code  \n    ///\n");
    }

    @Test
    void parsedCommentReplaced() {
        considerCode("class A {\n    /// Doc.\n    int a;\n}\n");

        field().setComment(new MarkdownComment("/// Other.\n/// Two."));

        assertEquals("class A {\n    /// Other.\n    /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void contentChanged() {
        considerCode("class A {\n    /// Doc.\n    int a;\n}\n");

        field().getComment().get().setContent("/// Other.\n/// Two.");

        assertEquals("class A {\n    /// Other.\n    /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedWithItsComment() {
        considerCode("class A {\n    void m() {\n        a();\n    }\n}\n");
        Statement statement = StaticJavaParser.parseStatement("b();");
        statement.setComment(new MarkdownComment("/// Doc.\n/// Two."));

        cu.findFirst(BlockStmt.class).get().addStatement(statement);

        assertEquals(
                "class A {\n    void m() {\n        a();\n        /// Doc.\n        /// Two.\n        b();\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentCopiedFromSourceWithOtherIndentation() {
        Comment comment = StaticJavaParser.parse("class B {\n  /// Doc.\n  /// Two.\n  int b;\n}\n")
                .findFirst(FieldDeclaration.class)
                .get()
                .getComment()
                .get();
        considerCode("class A {\n\tint a;\n}\n");

        field().setComment(comment.clone());

        assertEquals("class A {\n\t/// Doc.\n\t/// Two.\n\tint a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentAddedThenReplaced() {
        considerCode("class A {\n    int a;\n}\n");
        field().setComment(new MarkdownComment("/// Doc.\n/// Two."));

        field().setComment(new MarkdownComment("/// Other."));

        assertEquals("class A {\n    /// Other.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentAddedThenRemoved() {
        considerCode("class A {\n    int a;\n}\n");
        field().setComment(new MarkdownComment("/// Doc.\n/// Two."));

        field().removeComment();

        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void unchangedCommentKeepsItsIndentation() {
        considerCode("class A {\n    /// Doc.\n  /// Two.\n    int a;\n}\n");

        cu.getType(0).setName("B");

        assertEquals("class B {\n    /// Doc.\n  /// Two.\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /*
     * Adds a comment with the given content to an indented field, and checks the lines printed in front of the field.
     */
    private void assertAdded(String content, String expectedLines) {
        considerCode("class A {\n    int a;\n}\n");

        field().setComment(new MarkdownComment(content));

        assertEquals("class A {\n" + expectedLines + "    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /*
     * Returns the first field of the code.
     */
    private FieldDeclaration field() {
        return cu.findFirst(FieldDeclaration.class).get();
    }
}
