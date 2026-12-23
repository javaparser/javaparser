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
 * Removing a node removes its comment and the line of that comment, and nothing else.
 */
class Issue4376Test extends AbstractLexicalPreservingTest {

    @Test
    void firstStatementWithLineCommentRemoved() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        statements().remove(0);

        assertPrinted(block("        int b;\n"));
    }

    @Test
    void middleStatementWithLineCommentRemoved() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n", "        // c\n        int c;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n", "        // c\n        int c;\n"));
    }

    @Test
    void lastStatementWithLineCommentRemoved() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void statementWithLineCommentRemovedFromCrLfSource() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n").replace("\n", "\r\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n").replace("\n", "\r\n"));
    }

    @Test
    void statementWithBlockCommentOnSeveralLinesRemoved() {
        considerCode(block("        int a;\n", "        /*\n         * b\n         */\n        int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void statementWithBlockCommentOnTheSameLineRemoved() {
        considerCode(block("        int a;\n", "        /* b */ int b;\n", "        int c;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n", "        int c;\n"));
    }

    @Test
    void lastStatementWithBlockCommentOnTheSameLineRemoved() {
        considerCode(block("        int a;\n", "        /* b */ int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void trailingCommentOfTheRemovedStatementRemoved() {
        considerCode(block("        int a; // a\n", "        int b; // b\n"));

        statements().remove(0);

        assertPrinted(block("        int b; // b\n"));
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
