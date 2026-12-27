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

import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.stmt.BlockStmt;
import org.junit.jupiter.api.Test;

/**
 * The line, or the space, of the comment of a replaced node is removed with the comment.
 */
class Issue5368Test extends AbstractLexicalPreservingTest {

    @Test
    void commentOnTheLineAbove() {
        replaceSecondStatement("        // b\n        int b;\n", "foo();");

        assertPrinted("        foo();\n");
    }

    @Test
    void commentOnTheSameLine() {
        replaceSecondStatement("        /* b */ int b;\n", "foo();");

        assertPrinted("        foo();\n");
    }

    @Test
    void commentOnSeveralLines() {
        replaceSecondStatement("        /*\n         * b\n         */\n        int b;\n", "foo();");

        assertPrinted("        foo();\n");
    }

    @Test
    void trailingComment() {
        replaceSecondStatement("        int b; // b\n", "foo();");

        assertPrinted("        foo();\n");
    }

    @Test
    void newStatementIsCommentedToo() {
        replaceSecondStatement("        // b\n        int b;\n", "// c\nfoo();");

        assertPrinted("        // c\n        foo();\n");
    }

    @Test
    void commentOfMember() {
        considerCode("class A {\n    int a;\n\n    /** b */\n    int b;\n}\n");
        BodyDeclaration<?> member = parser.parseBodyDeclaration("int c;");

        cu.getType(0).getMembers().set(1, member);

        assertEquals("class A {\n    int a;\n\n    int c;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void markdownCommentOfMember() {
        considerCode("class A {\n    int a;\n\n    /// b\n    /// b\n    int b;\n}\n");
        BodyDeclaration<?> member = parser.parseBodyDeclaration("int c;");

        cu.getType(0).getMembers().set(1, member);

        assertEquals("class A {\n    int a;\n\n    int c;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    // Replaces the second of the three statements of a method, written with the given source
    private void replaceSecondStatement(String source, String replacement) {
        considerCode(method(source));
        cu.findFirst(BlockStmt.class).get().getStatements().set(1, parser.parseStatement(replacement));
    }

    // Returns the source of a class whose method has the given statement between two others
    private static String method(String statement) {
        return "class A {\n    void m() {\n        int a; // a\n" + statement + "        int z;\n    }\n}\n";
    }

    // Verifies the printed source of the second statement, line separators included
    private void assertPrinted(String expectedStatement) {
        assertEquals(method(expectedStatement), LexicalPreservingPrinter.print(cu));
    }
}
