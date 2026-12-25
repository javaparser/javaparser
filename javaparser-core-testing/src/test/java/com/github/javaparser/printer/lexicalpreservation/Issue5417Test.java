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
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/**
 * The LexicalPreservingPrinter must print the new content of the comment of a node, and still find this comment when it
 * is removed or replaced afterwards.
 */
class Issue5417Test extends AbstractLexicalPreservingTest {

    /**
     * The new content is printed in place of the old one, for each type of comment.
     */
    @ParameterizedTest
    @CsvSource({"// old, // new", "/* old */, /* new */", "/** old */, /** new */", "/// old, /// new"})
    void changeTheContent(String oldComment, String newComment) {
        considerCode("class A {\n    " + oldComment + "\n    int a;\n}\n");

        changeContent(commentOf(field(0)), "old", "new");

        assertEquals("class A {\n    " + newComment + "\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comment is removed, not its node, for each type of comment.
     */
    @ParameterizedTest
    @CsvSource({"// old", "/* old */", "/** old */", "/// old"})
    void changeTheContentThenRemoveTheComment(String comment) {
        considerCode("class A {\n    " + comment + "\n    int a;\n}\n");

        changeContent(commentOf(field(0)), "old", "new");
        field(0).removeComment();

        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comment is replaced without exception, for each type of comment.
     */
    @ParameterizedTest
    @CsvSource({"// old", "/* old */", "/** old */", "/// old"})
    void changeTheContentThenReplaceTheComment(String comment) {
        considerCode("class A {\n    " + comment + "\n    int a;\n}\n");

        changeContent(commentOf(field(0)), "old", "new");
        field(0).setComment(new LineComment(" other"));

        assertEquals("class A {\n    // other\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Each change starts from the tokens written by the previous one.
     */
    @Test
    void changeTheContentSeveralTimesThenRemoveTheComment() {
        considerCode("class A {\n    // old\n    int a;\n}\n");
        Comment comment = commentOf(field(0));

        comment.setContent(" first");
        comment.setContent("");
        comment.setContent(" last");
        assertEquals("class A {\n    // last\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));

        comment.remove();
        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The following lines of the new content have the indentation of the node.
     */
    @Test
    void changeAJavadocToSeveralLines() {
        considerCode("class A {\n    /** old */\n    int a;\n}\n");

        commentOf(field(0)).setContent("\n * First.\n * Second.\n ");

        assertEquals(
                "class A {\n    /**\n     * First.\n     * Second.\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * All the lines of a Markdown comment are replaced, each one being a token.
     */
    @Test
    void changeAMarkdownCommentOfSeveralLines() {
        considerCode("class A {\n    /// First.\n    /// old\n    int a;\n}\n");

        changeContent(commentOf(field(0)), "old", "new");
        assertEquals("class A {\n    /// First.\n    /// new\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));

        field(0).removeComment();
        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The text is unchanged when the new content cannot be the one of a Markdown comment.
     */
    @Test
    void keepTheTextWhenTheNewContentIsRejected() {
        String code = "class A {\n    /// old\n    int a;\n}\n";
        considerCode(code);

        assertThrows(IllegalArgumentException.class, () -> commentOf(field(0)).setContent("new"));

        assertEquals(code, LexicalPreservingPrinter.print(cu));
    }

    /**
     * The line separators around the comment are kept.
     */
    @Test
    void changeTheContentWithWindowsLineSeparators() {
        considerCode("class A {\r\n    // old\r\n    int a;\r\n}\r\n");

        commentOf(field(0)).setContent(" new");

        assertEquals("class A {\r\n    // new\r\n    int a;\r\n}\r\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Only the changed comment is removed when another node gets the same content.
     */
    @Test
    void changeTheContentToTheOneOfAnotherComment() {
        considerCode("class A {\n    // old\n    int a;\n    // other\n    int b;\n}\n");

        commentOf(field(0)).setContent(" other");
        field(0).removeComment();

        assertEquals("class A {\n    int a;\n    // other\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comments set in code have no range: the one of the method must not be changed with the one of its statement.
     */
    @Test
    void changeOneOfTwoIdenticalCommentsSetInCode() {
        considerCode("class A {\n    void m() {\n        a();\n    }\n}\n");
        ExpressionStmt call = cu.findFirst(ExpressionStmt.class).get();
        cu.findFirst(MethodDeclaration.class).get().setLineComment(" same");
        call.setLineComment(" same");

        commentOf(call).setContent(" new");

        assertEquals(
                "class A {\n    // same\n    void m() {\n        // new\n        a();\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comment is written after its node, on the same line.
     */
    @Test
    void changeATrailingComment() {
        considerCode("class A {\n    int a; // old\n    int b;\n}\n");

        commentOf(field(0)).setContent(" new");

        assertEquals("class A {\n    int a; // new\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * A compilation unit has no container, so its comment is in its own text.
     */
    @Test
    void changeTheCommentOfTheCompilationUnitThenRemoveIt() {
        considerCode("// old\npackage p;\n");

        commentOf(cu).setContent(" new");
        assertEquals("// new\npackage p;\n", LexicalPreservingPrinter.print(cu));

        cu.removeComment();
        assertEquals("package p;\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The node was parsed separately, so its comment is observed only once the node is added.
     */
    @Test
    void changeTheCommentOfAnAddedNodeThenRemoveIt() {
        considerCode("class A {\n    int a;\n}\n");
        BodyDeclaration<?> added = parser.parseBodyDeclaration("// old\nint b;");
        cu.getType(0).addMember(added);
        String codeWithComment = LexicalPreservingPrinter.print(cu);

        commentOf(added).setContent(" new");
        assertEquals(codeWithComment.replace("old", "new"), LexicalPreservingPrinter.print(cu));

        added.removeComment();
        assertEquals(codeWithComment.replace("    // old\n", ""), LexicalPreservingPrinter.print(cu));
    }

    /**
     * Changes the content of a comment as its user would do, by replacing a word.
     */
    private void changeContent(Comment comment, String oldWord, String newWord) {
        comment.setContent(comment.getContent().replace(oldWord, newWord));
    }

    /**
     * Returns the comment of the given node.
     */
    private Comment commentOf(Node node) {
        return node.getComment().get();
    }

    /**
     * Returns the field at the given position in the code.
     */
    private FieldDeclaration field(int index) {
        return cu.findAll(FieldDeclaration.class).get(index);
    }
}
