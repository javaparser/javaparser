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

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * A block comment added inside a line does not break the line. The other comments, and a block comment added at the
 * beginning of a line, are still followed by an end of line.
 */
class Issue5375Test extends AbstractLexicalPreservingTest {

    // The comment is added with its node

    /**
     * The argument stays on the line of the call, after its comment.
     */
    @Test
    void blockCommentOfAddedArgument() {
        considerStatements("foo(1);");

        call().addArgument(commented(new IntegerLiteralExpr("2"), new BlockComment(" two ")));

        assertStatements("foo(1, /* two */ 2);");
    }

    /**
     * The argument is the first element of its line, so its comment has its own line.
     */
    @Test
    void blockCommentOfArgumentAddedAfterAnotherLine() {
        considerStatements("foo(\n                1);");

        call().setArgument(0, commented(new IntegerLiteralExpr("2"), new BlockComment(" two ")));

        assertStatements("foo(\n                /* two */\n                2);");
    }

    /**
     * The end of line is needed: the line comment would swallow the argument.
     */
    @Test
    void lineCommentOfAddedArgument() {
        considerStatements("foo(1);");

        call().addArgument(commented(new IntegerLiteralExpr("2"), new LineComment(" two")));

        assertStatements("foo(1, // two\n        2);");
    }

    /**
     * The statement starts a line, so its comment has its own line.
     */
    @Test
    void blockCommentOfAddedStatement() {
        considerStatements("foo(1);");

        body().addStatement(commented(parser.parseStatement("bar();"), new BlockComment(" bar ")));

        assertStatements("foo(1);\n        /* bar */\n        bar();");
    }

    /**
     * The expression is the first element of its statement: the beginning of the line is in the text of the body.
     */
    @Test
    void blockCommentOfExpressionOfAddedStatement() {
        considerStatements("foo(1);");
        Expression expression = commented(parser.parseExpression("bar()"), new BlockComment(" bar "));

        body().addStatement(new ExpressionStmt(expression));

        assertStatements("foo(1);\n        /* bar */\n        bar();");
    }

    /**
     * The orphan comment in front of an argument does not break the line.
     */
    @Test
    void orphanBlockCommentBetweenArgumentsOfAddedStatement() {
        considerStatements("foo(1);");

        body().addStatement(parser.parseStatement("bar(1 /* one */, /* two */ 2);"));

        assertStatements("foo(1);\n        bar(1, /* one */ /* two */ 2);");
    }

    /**
     * The orphan comment in front of the closing brace does not break the line.
     */
    @Test
    void orphanBlockCommentAtTheEndOfAddedArray() {
        considerStatements("foo(1);");

        body().addStatement(parser.parseStatement("int[] a = { 1 /* one */ };"));

        assertStatements("foo(1);\n        int[] a = { 1 /* one */ };");
    }

    // The comment is added to a node of the source code

    /**
     * The name stays on the line of the package declaration.
     */
    @Test
    void blockCommentSetOnPackageName() {
        considerCode("package a.b;\n");

        cu.getPackageDeclaration().get().getName().setComment(new BlockComment("c"));

        assertPrinted("package /*c*/ a.b;\n");
    }

    /**
     * The name stays on the line of the import declaration.
     */
    @Test
    void blockCommentSetOnImportName() {
        considerCode("import a.b;\n");

        cu.getImport(0).getName().setComment(new BlockComment("c"));

        assertPrinted("import /*c*/ a.b;\n");
    }

    /**
     * The name stays on the line of its type.
     */
    @Test
    void blockCommentSetOnParameterName() {
        considerCode("class A {\n    void m(int p) {}\n}\n");

        parameter().getName().setComment(new BlockComment("c"));

        assertPrinted("class A {\n    void m(int /*c*/ p) {}\n}\n");
    }

    /**
     * The type is the first element of its parameter: the beginning of the line is in the text of the method.
     */
    @Test
    void blockCommentSetOnParameterType() {
        considerCode("class A {\n    void m(int p) {}\n}\n");

        parameter().getType().setComment(new BlockComment("c"));

        assertPrinted("class A {\n    void m(/*c*/ int p) {}\n}\n");
    }

    /**
     * The method starts a line, so its comment has its own line.
     */
    @Test
    void blockCommentSetOnMethod() {
        considerCode("class A {\n    void m() {}\n}\n");

        method().setComment(new BlockComment("c"));

        assertPrinted("class A {\n    /*c*/\n    void m() {}\n}\n");
    }

    /**
     * The opening brace stays on the line of the method.
     */
    @Test
    void blockCommentSetOnMethodBody() {
        considerCode("class A {\n    void m() {\n    }\n}\n");

        body().setComment(new BlockComment("c"));

        assertPrinted("class A {\n    void m() /*c*/ {\n    }\n}\n");
    }

    /**
     * The second statement stays on the line of the first one.
     */
    @Test
    void blockCommentSetOnSecondStatementOfLine() {
        considerStatements("foo(1); bar();");

        secondStatement().setComment(new BlockComment("c"));

        assertStatements("foo(1); /*c*/ bar();");
    }

    /**
     * The end of line is needed: the line comment would swallow the statement.
     */
    @Test
    void lineCommentSetInsideLine() {
        considerStatements("foo(1); bar();");

        secondStatement().setComment(new LineComment("c"));

        assertStatements("foo(1); //c\n        bar();");
    }

    /**
     * The end of line is needed: the Markdown comment would swallow the statement.
     */
    @Test
    void markdownCommentSetInsideLine() {
        considerStatements("foo(1); bar();");

        secondStatement().setComment(new MarkdownComment("/// c"));

        assertStatements("foo(1); /// c\n        bar();");
    }

    /**
     * A Javadoc comment is still followed by an end of line.
     */
    @Test
    void javadocCommentSetInsideLine() {
        considerStatements("foo(1); bar();");

        secondStatement().setComment(new TraditionalJavadocComment("c"));

        assertStatements("foo(1); /**c*/\n        bar();");
    }

    // The comment added inside a line is changed

    /**
     * The space written after the comment is removed with it.
     */
    @Test
    void addedBlockCommentRemoved() {
        considerStatements("foo(1); bar();");
        secondStatement().setComment(new BlockComment("c"));

        secondStatement().removeComment();

        assertStatements("foo(1); bar();");
    }

    /**
     * The new comment takes the place of the old one.
     */
    @Test
    void addedBlockCommentReplacedWithBlockComment() {
        considerStatements("foo(1); bar();");
        secondStatement().setComment(new BlockComment("c"));

        secondStatement().setComment(new BlockComment("d"));

        assertStatements("foo(1); /*d*/ bar();");
    }

    /**
     * The line comment is followed by an end of line, unlike the block comment it replaces.
     */
    @Test
    void addedBlockCommentReplacedWithLineComment() {
        considerStatements("foo(1); bar();");
        secondStatement().setComment(new BlockComment("c"));

        secondStatement().setComment(new LineComment("d"));

        assertStatements("foo(1); //d\n        bar();");
    }

    // Parses a method that contains the given statements
    private void considerStatements(String statements) {
        considerCode(method(statements));
    }

    // Checks the statements of the method
    private void assertStatements(String expected) {
        assertPrinted(method(expected));
    }

    // Checks the whole printed code
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }

    // The code of a class with a method that contains the given statements
    private static String method(String statements) {
        return "class A {\n    void m() {\n        " + statements + "\n    }\n}\n";
    }

    // Sets the comment of a node that is not in the parsed code yet
    private static <T extends Node> T commented(T node, Comment comment) {
        node.setComment(comment);
        return node;
    }

    // The first method call of the parsed code
    private MethodCallExpr call() {
        return cu.findFirst(MethodCallExpr.class).get();
    }

    // The method of the parsed code
    private MethodDeclaration method() {
        return cu.findFirst(MethodDeclaration.class).get();
    }

    // The body of the method
    private BlockStmt body() {
        return method().getBody().get();
    }

    // The second statement of the method
    private Statement secondStatement() {
        return body().getStatement(1);
    }

    // The only parameter of the method
    private Parameter parameter() {
        return method().getParameter(0);
    }
}
