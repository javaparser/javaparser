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

import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * A comment is a single element of the text where it is written, whatever the number of its tokens, and it is found by
 * identity.
 */
class CommentTextElementTest extends AbstractLexicalPreservingTest {

    /**
     * The comment of a node and an orphan comment are the same kind of element, which is not a child.
     */
    @Test
    void attachedAndOrphanCommentsAreCommentElements() {
        considerBlock("{\n    // of a\n    a();\n    // orphan\n}");
        Comment attached = block().getStatement(0).getComment().get();
        Comment orphan = block().getOrphanComments().get(0);

        assertCommentElement(attached);
        assertCommentElement(orphan);
    }

    /**
     * The ends of line and the indentations of a Markdown comment are in the text of the comment.
     */
    @Test
    void markdownCommentOfSeveralLinesIsOneElement() {
        considerBlock("{\n    /// one\n    /// two\n    a();\n}");
        Comment comment = block().getStatement(0).getComment().get();

        assertCommentElement(comment);
        assertEquals("/// one\n        /// two", NodeText.of(comment).get().expand());
    }

    /**
     * The last variable is removed with its comment, and the comment of the first one is kept.
     */
    @Test
    void removeTheLastVariableWhenBothHaveAComment() {
        considerField("int a /* a */, /* b */ b;");

        field().getVariables().remove(1);

        assertField("int a /* a */ ;");
    }

    /**
     * The first variable is removed with its separator. Both comments are kept: the parser does not attach the first one to
     * the removed variable, but leaves it in the field.
     */
    @Test
    void removeTheFirstVariableWhenBothHaveAComment() {
        considerField("int a /* a */, /* b */ b;");

        field().getVariables().remove(0);

        assertField("int /* a */ /* b */ b;");
    }

    /**
     * A statement added after a Markdown comment is not written between its lines.
     */
    @Test
    void addStatementAfterMarkdownCommentAtTheEndOfTheLine() {
        considerBlock("{\n    a(); /// one\n    /// two\n    b(); c();\n}");

        block().addStatement(1, StaticJavaParser.parseStatement("added();"));

        assertBlock("{\n    a(); /// one\n    /// two\n    added();\n    b(); c();\n}");
    }

    /**
     * The Markdown comment written at the end of the line of the previous statement is kept, not only its first line.
     */
    @Test
    void replaceStatementAfterMarkdownCommentAtTheEndOfTheLine() {
        considerBlock("{\n    a(); /// one\n    /// two\n    b(); c();\n}");

        block().setStatement(1, StaticJavaParser.parseStatement("replaced();"));

        assertBlock("{\n    a(); /// one\n    /// two\n    replaced(); c();\n}");
    }

    /**
     * All the lines of a Markdown comment written inside a type are replaced by the new content.
     */
    @Test
    void changeContentOfMarkdownCommentInsideType() {
        considerField("List<\n    /// one\n    /// two\n    String> a;");

        field().getAllContainedComments().get(0).setContent("/// new");

        assertField("List<\n    /// new\n    String> a;");
    }

    /**
     * The comment of a node is still written after the removal of the previous node, and it can be removed.
     */
    @Test
    void removeCommentKeptAfterTheRemovalOfThePreviousNode() {
        considerField("int a /* c */, b;");
        VariableDeclarator last = field().getVariable(1);
        field().getVariables().remove(0);

        last.removeComment();

        assertField("int b;");
    }

    /**
     * The content of a comment can be changed while its node is out of the tree.
     */
    @Test
    void changeContentOfTheCommentOfARemovedNode() {
        considerBlock("{\n    a();\n    // old\n    b();\n}");
        Statement statement = block().getStatement(1);
        statement.remove();

        statement.getComment().get().setContent(" new");
        block().addStatement(statement);

        assertBlock("{\n    a();\n    // new\n    b();\n}");
    }

    /**
     * Sets up a method with the given body.
     */
    private void considerBlock(String block) {
        considerCode("class A {\n    void m() " + block.replace("\n", "\n    ") + "\n}\n");
    }

    /**
     * Sets up a class with the given field.
     */
    private void considerField(String field) {
        considerCode("class A {\n    " + field + "\n}\n");
    }

    /**
     * The body of the method.
     */
    private BlockStmt block() {
        return cu.findFirst(BlockStmt.class).get();
    }

    /**
     * The field of the class.
     */
    private FieldDeclaration field() {
        return cu.findFirst(FieldDeclaration.class).get();
    }

    /**
     * The class is printed with the expected body of the method.
     */
    private void assertBlock(String expected) {
        assertEquals(
                "class A {\n    void m() " + expected.replace("\n", "\n    ") + "\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * The class is printed with the expected field.
     */
    private void assertField(String expected) {
        assertEquals("class A {\n    " + expected + "\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The comment is one element of the text of the block, and this element is not a child.
     */
    private void assertCommentElement(Comment comment) {
        NodeText blockText = NodeText.of(block()).get();
        TextElement element = blockText.getTextElement(blockText.findChild(comment));
        assertTrue(element instanceof CommentTextElement);
        assertTrue(element.isComment());
        assertFalse(element.isChild());
    }
}
