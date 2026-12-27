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
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.IfStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * The trailing comment of a statement that ends its container, such as the last statement of a switch entry or the
 * statement of an if without braces, is written in the text of an ancestor. It can be removed or replaced without losing
 * the statement, and it is removed with the statement.
 */
class Issue5394Test extends AbstractLexicalPreservingTest {

    private static final String TWO_ENTRIES = "case 1:\n    a(); // one\n    b(); // two\ncase 2:\n    c(); // three\n";

    @Test
    void removeTheCommentOfTheLastStatementOfAnEntry() {
        considerSwitch(TWO_ENTRIES);

        statement("b").removeComment();

        assertPrintedCode("switch(x){case 1:a();//one\nb();case 2:c();//three\n}");
    }

    @Test
    void removeTheCommentOfTheLastStatementOfTheSwitch() {
        considerSwitch(TWO_ENTRIES);

        statement("c").removeComment();

        assertPrintedCode("switch(x){case 1:a();//one\nb();//two\ncase 2:c();}");
    }

    @Test
    void removeTheCommentOfTheOnlyStatementOfAnEntry() {
        considerSwitch("case 1:\n    a(); // one\ncase 2:\n    b();\n");

        statement("a").removeComment();

        assertPrintedCode("switch(x){case 1:a();case 2:b();}");
    }

    @Test
    void removeTheCommentOfAnIfWithoutBraces() {
        considerBody("if (x > 0)\n    a(); // one\nb();\n");

        statement("a").removeComment();

        assertPrintedCode("if(x>0)a();b();");
    }

    @Test
    void removeTheCommentOfAnIfWithoutBracesThatEndsAnEntry() {
        considerSwitch("case 1:\n    if (x > 0)\n        a(); // one\ncase 2:\n    b();\n");

        statement("a").removeComment();

        assertPrintedCode("switch(x){case 1:if(x>0)a();case 2:b();}");
    }

    @Test
    void replaceTheCommentOfTheLastStatementOfAnEntry() {
        considerSwitch(TWO_ENTRIES);

        statement("b").setLineComment(" new");

        assertPrintedSwitch("case 1:\n    a(); // one\n    b(); // new\ncase 2:\n    c(); // three\n");
    }

    @Test
    void replaceTheCommentOfTheLastStatementOfTheSwitch() {
        considerSwitch(TWO_ENTRIES);

        statement("c").setLineComment(" new");

        assertPrintedSwitch("case 1:\n    a(); // one\n    b(); // two\ncase 2:\n    c(); // new\n");
    }

    @Test
    void replaceTheCommentWithABlockComment() {
        considerSwitch(TWO_ENTRIES);

        statement("b").setBlockComment(" new ");

        assertPrintedSwitch("case 1:\n    a(); // one\n    b(); /* new */\ncase 2:\n    c(); // three\n");
    }

    @Test
    void replaceTheCommentTwice() {
        considerSwitch(TWO_ENTRIES);

        statement("b").setLineComment(" new");
        statement("b").setLineComment(" newer");

        assertPrintedSwitch("case 1:\n    a(); // one\n    b(); // newer\ncase 2:\n    c(); // three\n");
    }

    @Test
    void replaceOneOfSeveralNewCommentsWithTheSameText() {
        considerSwitch(TWO_ENTRIES);
        statement("a").setLineComment(" same");
        statement("b").setLineComment(" same");
        statement("c").setLineComment(" same");

        statement("b").setLineComment(" new");

        assertPrintedSwitch("case 1:\n    a(); // same\n    b(); // new\ncase 2:\n    c(); // same\n");
    }

    @Test
    void replaceTheCommentOfAnElseWithoutBraces() {
        considerBody("if (x > 0)\n    a(); // one\nelse\n    b(); // two\nc();\n");

        statement("b").setLineComment(" new");

        assertPrintedBody("if (x > 0)\n    a(); // one\nelse\n    b(); // new\nc();\n");
    }

    @Test
    void removeTheLastStatementOfAnEntry() {
        considerSwitch(TWO_ENTRIES);

        statement("b").remove();

        assertPrintedCode("switch(x){case 1:a();//one\ncase 2:c();//three\n}");
    }

    @Test
    void removeTheOnlyStatementOfAnEntry() {
        considerSwitch("case 1:\n    a(); // one\ncase 2:\n    b();\n");

        statement("a").remove();

        assertPrintedSwitch("case 1:\ncase 2:\n    b();\n");
    }

    @Test
    void keepTheCommentOfTheContainerWhenItsLastStatementIsRemoved() {
        considerSwitch("case 1:\n    a();\n    b(); /* entry */\ncase 2:\n    c();\n");

        statement("b").remove();

        assertPrintedCode("switch(x){case 1:a();/*entry*/case 2:c();}");
    }

    @Test
    void replaceTheLastStatementOfAnEntry() {
        considerSwitch(TWO_ENTRIES);

        statement("b").replace(StaticJavaParser.parseStatement("n();"));

        assertPrintedSwitch("case 1:\n    a(); // one\n    n();\ncase 2:\n    c(); // three\n");
    }

    @Test
    void replaceTheStatementOfAnIfWithoutBraces() {
        considerBody("if (x > 0)\n    a(); // one\nb();\n");

        cu.findFirst(IfStmt.class).get().setThenStmt(StaticJavaParser.parseStatement("n();"));

        assertPrintedBody("if (x > 0)\n    n();\nb();\n");
    }

    /**
     * Parses a class whose method has the given body, written without indentation.
     */
    private void considerBody(String body) {
        considerCode(classWithBody(body));
    }

    /**
     * Parses a class whose method only contains a switch with the given entries, written without indentation.
     */
    private void considerSwitch(String entries) {
        considerBody(switchWithEntries(entries));
    }

    /**
     * Returns the source code of a class whose method has the given body.
     */
    private static String classWithBody(String body) {
        return "class A {\nvoid m(int x) {\n" + body + "}\n}\n";
    }

    /**
     * Returns the source code of a switch with the given entries.
     */
    private static String switchWithEntries(String entries) {
        return "switch (x) {\n" + entries + "}\n";
    }

    /**
     * Returns the statement that only calls the given method.
     */
    private Statement statement(String method) {
        return cu.findFirst(MethodCallExpr.class, call -> call.getNameAsString().equals(method))
                .flatMap(call -> call.findAncestor(Statement.class))
                .get();
    }

    /**
     * Asserts the exact text printed for the body of the method.
     */
    private void assertPrintedBody(String expectedBody) {
        assertEquals(classWithBody(expectedBody), LexicalPreservingPrinter.print(cu));
    }

    /**
     * Asserts the exact text printed for the entries of the switch.
     */
    private void assertPrintedSwitch(String expectedEntries) {
        assertPrintedBody(switchWithEntries(expectedEntries));
    }

    /**
     * Asserts the code and the comments printed for the body of the method, whatever the layout: white spaces are
     * ignored, except the end of line that ends a line comment.
     */
    private void assertPrintedCode(String expectedBody) {
        String printed = LexicalPreservingPrinter.print(cu);
        assertEquals(withoutLayout(classWithBody(expectedBody)), withoutLayout(printed));
        // The printed code is still valid, and has the comments of the tree
        MethodDeclaration method = StaticJavaParser.parse(printed)
                .findFirst(MethodDeclaration.class)
                .get();
        assertEquals(
                cu.getAllContainedComments().size(),
                method.getAllContainedComments().size());
    }

    /**
     * Removes the white spaces of a source code, except the end of line that ends a line comment.
     */
    private static String withoutLayout(String code) {
        return code.replaceAll("(//[^\\n]*)\\n", "$1<EOL>").replaceAll("\\s", "");
    }
}
