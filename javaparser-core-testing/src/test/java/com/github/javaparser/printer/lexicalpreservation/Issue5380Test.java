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

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * The comment of a node is searched next to that node, so the comment of another node of the same container is not
 * changed when both comments have the same content.
 */
class Issue5380Test extends AbstractLexicalPreservingTest {

    @Test
    void commentOfFirstStatementRemoved() {
        NodeList<Statement> statements = statementsWithSameComment();

        statements.get(0).removeComment();

        assertPrinted("        int a;\n        // x\n        int b;\n");
    }

    @Test
    void commentOfSecondStatementRemoved() {
        NodeList<Statement> statements = statementsWithSameComment();

        statements.get(1).removeComment();

        assertPrinted("        // x\n        int a;\n        int b;\n");
    }

    @Test
    void commentOfFirstStatementReplaced() {
        NodeList<Statement> statements = statementsWithSameComment();

        statements.get(0).setLineComment(" y");

        assertPrinted("        // y\n        int a;\n        // x\n        int b;\n");
    }

    @Test
    void commentOfSecondStatementReplaced() {
        NodeList<Statement> statements = statementsWithSameComment();

        statements.get(1).setLineComment(" y");

        assertPrinted("        // x\n        int a;\n        // y\n        int b;\n");
    }

    @Test
    void trailingCommentReplaced() {
        considerStatements("        int a; // x\n        // x\n        int b;\n");

        statements().get(0).setLineComment(" y");

        assertPrinted("        int a; // y\n        // x\n        int b;\n");
    }

    // Gives a comment with the same content, and no range, to the two statements of a method
    private NodeList<Statement> statementsWithSameComment() {
        considerStatements("        int a;\n        int b;\n");
        NodeList<Statement> statements = statements();
        statements.get(0).setLineComment(" x");
        statements.get(1).setLineComment(" x");
        return statements;
    }

    // Parses a class whose method has the given statements
    private void considerStatements(String statements) {
        considerCode(method(statements));
    }

    // Returns the statements of the method
    private NodeList<Statement> statements() {
        return cu.findFirst(BlockStmt.class).get().getStatements();
    }

    // Returns the source of a class whose method has the given statements
    private static String method(String statements) {
        return "class A {\n    void m() {\n" + statements + "    }\n}\n";
    }

    // Verifies the printed statements, line separators included
    private void assertPrinted(String expectedStatements) {
        assertEquals(method(expectedStatements), LexicalPreservingPrinter.print(cu));
    }
}
