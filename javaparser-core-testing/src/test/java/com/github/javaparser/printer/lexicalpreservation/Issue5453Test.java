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

import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.FieldAccessExpr;
import com.github.javaparser.ast.expr.NameExpr;
import org.junit.jupiter.api.Test;

/**
 * A comment printed just after a division sign is separated from it by a space. Otherwise the sign and the beginning of
 * the comment are read as a line comment.
 */
class Issue5453Test extends AbstractLexicalPreservingTest {

    // The comment is added to an operand of the source code

    /**
     * The case of the issue.
     */
    @Test
    void commentOfRightOperand() {
        considerInitializer("a/b");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a/ /* c */ b");
    }

    /**
     * The space in front of the division sign does not separate it from the comment.
     */
    @Test
    void commentOfRightOperandWithSpaceBeforeTheSignOnly() {
        considerInitializer("a /b");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a / /* c */ b");
    }

    /**
     * The comment belongs to the first node of the right operand, not to the operand itself.
     */
    @Test
    void commentInsideRightOperand() {
        considerInitializer("a/b.d");
        FieldAccessExpr right = binaryExpr().getRight().asFieldAccessExpr();

        right.getScope().setComment(new BlockComment(" c "));

        assertInitializer("a/ /* c */ b.d");
    }

    /**
     * The comment is written in front of the parenthesis.
     */
    @Test
    void commentOfRightOperandBetweenParentheses() {
        considerInitializer("a/(b)");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a/ /* c */ (b)");
    }

    /**
     * Only the division sign followed by the comment gets a space.
     */
    @Test
    void commentOfLastOperandOfTwoDivisions() {
        considerInitializer("a/b/d");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a/b/ /* c */ d");
    }

    // The right operand is replaced with a node that already has a comment

    /**
     * The new operand stays on the line, after its block comment.
     */
    @Test
    void replacedOperandWithBlockComment() {
        considerInitializer("a/b");

        binaryExpr().setRight(commentedName(new BlockComment(" c ")));

        assertInitializer("a/ /* c */ z");
    }

    /**
     * The new operand is on the line after its line comment.
     */
    @Test
    void replacedOperandWithLineComment() {
        considerInitializer("a/b");

        binaryExpr().setRight(commentedName(new LineComment(" c")));

        assertInitializer("a/ // c\n    z");
    }

    /**
     * The new operand is on the line after its Javadoc comment.
     */
    @Test
    void replacedOperandWithJavadocComment() {
        considerInitializer("a/b");

        binaryExpr().setRight(commentedName(new TraditionalJavadocComment(" c ")));

        assertInitializer("a/ /** c */\n    z");
    }

    /**
     * The new operand is on the line after its Markdown comment.
     */
    @Test
    void replacedOperandWithMarkdownComment() {
        considerInitializer("a/b");

        binaryExpr().setRight(commentedName(new MarkdownComment("/// c")));

        assertInitializer("a/ /// c\n    z");
    }

    // The operator is changed in front of a comment of the source code

    /**
     * No comment is added: the new division sign is written in front of an existing one.
     */
    @Test
    void operatorChangedToDivisionInFrontOfComment() {
        considerInitializer("a*/* c */b");

        binaryExpr().setOperator(BinaryExpr.Operator.DIVIDE);

        assertInitializer("a/ /* c */b");
    }

    // No space is needed

    /**
     * The space is not part of the text of the expression, so it disappears with the comment.
     */
    @Test
    void commentAddedThenRemoved() {
        considerInitializer("a/b");
        binaryExpr().getRight().setComment(new BlockComment(" c "));

        binaryExpr().getRight().removeComment();

        assertInitializer("a/b");
    }

    /**
     * The source code already has a space after the division sign.
     */
    @Test
    void divisionWithSpaces() {
        considerInitializer("a / b");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a / /* c */ b");
    }

    /**
     * Another operator does not form a comment sign with the comment.
     */
    @Test
    void multiplicationWithoutSpaces() {
        considerInitializer("a*b");

        binaryExpr().getRight().setComment(new BlockComment(" c "));

        assertInitializer("a*/* c */ b");
    }

    // Parses a field initialized with the given expression
    private void considerInitializer(String initializer) {
        considerCode(field(initializer));
    }

    // Checks the initializer of the field in the whole printed code
    private void assertInitializer(String expected) {
        assertEquals(field(expected), LexicalPreservingPrinter.print(cu));
    }

    // The code of a class with a field initialized with the given expression
    private static String field(String initializer) {
        return "class A {\n    int x = " + initializer + ";\n}\n";
    }

    // An operand that is not in the parsed code yet, with its comment
    private static Expression commentedName(Comment comment) {
        NameExpr name = new NameExpr("z");
        name.setComment(comment);
        return name;
    }

    // The first binary expression of the parsed code, which is the outermost one
    private BinaryExpr binaryExpr() {
        return cu.findFirst(BinaryExpr.class).get();
    }
}
