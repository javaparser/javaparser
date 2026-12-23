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

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.EnumConstantDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.LambdaExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.IfStmt;
import com.github.javaparser.ast.stmt.ReturnStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.stmt.TryStmt;
import org.junit.jupiter.api.Test;

/**
 * The comment of an added node is written in the text of its container, like the comment of a parsed node, so it can be
 * removed or replaced.
 */
class Issue5372Test extends AbstractLexicalPreservingTest {

    @Test
    void commentOfStatementParsedSeparatelyRemoved() {
        Statement added = addStatement(parser.parseStatement("// b\nint b;"));

        added.removeComment();

        assertPrinted(block("        int a;\n", "        int b;\n"));
    }

    @Test
    void commentOfStatementParsedSeparatelyReplaced() {
        Statement added = addStatement(parser.parseStatement("// b\nint b;"));

        added.setLineComment(" c");

        assertPrinted(block("        int a;\n", "        // c\n        int b;\n"));
    }

    @Test
    void commentOfStatementParsedSeparatelySetToNullThenSet() {
        Statement added = addStatement(parser.parseStatement("// b\nint b;"));

        added.setComment(null);
        added.setLineComment(" c");

        assertPrinted(block("        int a;\n", "        // c\n        int b;\n"));
    }

    @Test
    void commentOfStatementRemovedAfterPrinting() {
        Statement added = addStatement(parser.parseStatement("// b\nint b;"));
        LexicalPreservingPrinter.print(cu);

        added.removeComment();

        assertPrinted(block("        int a;\n", "        int b;\n"));
    }

    @Test
    void commentOfStatementBuiltInCodeRemoved() {
        Statement added = addStatement(new ReturnStmt().setLineComment(" b"));

        added.removeComment();

        assertPrinted(block("        int a;\n", "        return;\n"));
    }

    @Test
    void commentOfStatementBuiltInCodeReplaced() {
        Statement added = addStatement(new ReturnStmt().setLineComment(" b"));

        added.setLineComment(" c");

        assertPrinted(block("        int a;\n", "        // c\n        return;\n"));
    }

    @Test
    void commentOfStatementBuiltInCodeSetToNullThenSet() {
        Statement added = addStatement(new ReturnStmt().setLineComment(" b"));

        added.setComment(null);
        added.setLineComment(" c");

        assertPrinted(block("        int a;\n", "        // c\n        return;\n"));
    }

    @Test
    void blockCommentOfStatementRemoved() {
        Statement added = addStatement(parser.parseStatement("/* b */\nint b;"));

        added.removeComment();

        assertPrinted(block("        int a;\n", "        int b;\n"));
    }

    @Test
    void commentOfStatementInsideAddedStatementRemoved() {
        Statement added = addStatement(parser.parseStatement("{\n    // b\n    int b;\n}"));

        added.asBlockStmt().getStatement(0).removeComment();

        assertPrinted(block("        int a;\n", "        {\n            int b;\n        }\n"));
    }

    @Test
    void commentOfReplacingStatementRemoved() {
        considerCode(block("        int a;\n"));
        Statement added = parser.parseStatement("// b\nint b;");
        statements().set(0, added);

        added.removeComment();

        assertPrinted(block("        int b;\n"));
    }

    @Test
    void commentOfMemberRemoved() {
        BodyDeclaration<?> added = addMember("// b\nint b;");

        added.removeComment();

        assertPrinted("class A {\n    int a;\n    \n    int b;\n}\n");
    }

    @Test
    void javadocOfMemberReplaced() {
        BodyDeclaration<?> added = addMember("/**\n * b\n */\nint b;");

        added.setLineComment(" c");

        assertPrinted("class A {\n    int a;\n    \n    // c\n    int b;\n}\n");
    }

    @Test
    void javadocOfMemberTakesTheIndentationOfItsType() {
        addMember("/**\n * b\n */\nint b;");

        assertPrinted("class A {\n    int a;\n    \n    /**\n     * b\n     */\n    int b;\n}\n");
    }

    @Test
    void markdownCommentOfMemberRemoved() {
        BodyDeclaration<?> added = addMember("/// b\n/// c\nint b;");

        added.removeComment();

        assertPrinted("class A {\n    int a;\n    \n    int b;\n}\n");
    }

    @Test
    void commentOfEnumConstantRemoved() {
        considerCode("enum A {\n    X\n}\n");
        EnumConstantDeclaration added = new EnumConstantDeclaration("Y");
        added.setLineComment(" y");
        cu.getType(0).asEnumDeclaration().addEntry(added);

        added.removeComment();

        assertPrinted("enum A {\n    X,\n    Y\n}\n");
    }

    @Test
    void commentOfConditionReplaced() {
        considerCode(block("        if (a) {}\n"));
        Expression condition = new NameExpr("b");
        condition.setBlockComment(" b ");
        cu.findFirst(IfStmt.class).get().setCondition(condition);

        condition.setComment(new BlockComment(" c "));

        assertPrinted(block("        if (/* c */\n        b) {}\n"));
    }

    @Test
    void commentOfBodyKeepsTheIndentationOfTheMethod() {
        considerCode(block("        int a;\n"));
        BlockStmt body = parser.parseBlock("{\nint b;\n}");
        body.setLineComment(" b");

        cu.findFirst(MethodDeclaration.class).get().setBody(body);

        assertPrinted("class A {\n    void m() // b\n    {\n        int b;\n    }\n}\n");
    }

    @Test
    void commentsOfStatementsSetAsAWholePrinted() {
        considerCode(block("        int a;\n"));

        cu.findFirst(BlockStmt.class)
                .get()
                .setStatements(
                        new NodeList<>(parser.parseStatement("// b\nint b;"), parser.parseStatement("// c\nint c;")));

        assertPrinted(block("        // b\n        int b;\n", "        // c\n        int c;\n"));
    }

    @Test
    void commentOfExpressionOfLambdaBodyPrinted() {
        considerCode("class A {\n    Runnable r = () -> f();\n}\n");
        Expression expression = parser.parseExpression("g()");
        expression.setBlockComment(" g ");

        cu.findFirst(LambdaExpr.class).get().setBody(new ExpressionStmt(expression));

        assertPrinted("class A {\n    Runnable r = () -> /* g */\n    g();\n}\n");
    }

    @Test
    void commentOfParameterPrinted() {
        considerCode("class A {\n    void m() {}\n}\n");
        Parameter parameter = parser.parseParameter("int p");
        parameter.setBlockComment(" p ");

        cu.findFirst(MethodDeclaration.class).get().addParameter(parameter);

        assertPrinted("class A {\n    void m(/* p */\n    int p) {}\n}\n");
    }

    @Test
    void commentOfStatementMovedIntoStatementBuiltInCodeKept() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        BlockStmt tryBlock = new BlockStmt();
        tryBlock.addStatement(statements().remove(0));
        statements().add(new TryStmt(tryBlock, new NodeList<>(), new BlockStmt()));

        assertPrinted(block(
                "        int b;\n",
                "        try {\n            // a\n            int a;\n        } finally {\n        }\n"));
    }

    @Test
    void commentOfCompilationUnitBuiltInCodePrinted() {
        cu = new CompilationUnit();
        cu.setBlockComment(" License ");
        cu.addClass("A");
        LexicalPreservingPrinter.setup(cu);

        assertPrinted("/* License */\npublic class A {\n}\n".replace("\n", System.lineSeparator()));
    }

    // Adds a statement to a parsed method that contains one statement
    private Statement addStatement(Node statement) {
        considerCode(block("        int a;\n"));
        statements().add((Statement) statement);
        return (Statement) statement;
    }

    // Adds a member parsed separately to a parsed class that contains one member
    private BodyDeclaration<?> addMember(String code) {
        considerCode("class A {\n    int a;\n}\n");
        BodyDeclaration<?> member = parser.parseBodyDeclaration(code);
        cu.getType(0).addMember(member);
        return member;
    }

    // Returns the source of a class whose method has the given statements
    private static String block(String... statements) {
        return "class A {\n    void m() {\n" + String.join("", statements) + "    }\n}\n";
    }

    // Returns the statements of the method
    private NodeList<Statement> statements() {
        return cu.findFirst(BlockStmt.class).get().getStatements();
    }

    // Verifies the printed source, line separators included
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
