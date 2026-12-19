/*
 * Copyright (C) 2007-2010 Júlio Vilmar Gesser.
 * Copyright (C) 2011, 2013-2026 The JavaParser Team.
 *
 * This file is part of JavaParser.
 *
 * JavaParser can be used either under the terms of
 * a) the GNU Lesser General Public License as published by
 *    the Free Software Foundation, either version 3 of the License, or
 *    (at your option) any later version.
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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;

import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

public class Issue4376Test extends AbstractLexicalPreservingTest {

    private static final String CODE = "class A{\n"
            + "\t    void f(){\n"
            + "\t\t    // first comment\n"
            + "\t\t    int a = 1;\n"
            + "\t\t    // second comment\n"
            + "\t\t    int b = 2;\n"
            + "\t\t    // third comment\n"
            + "\t\t    int c = 3;\n"
            + "\t    }\n"
            + "}\n";

    @Test
    void movingTheLastStatementBackToTheEndKeepsItsComment() {
        considerCode(CODE);

        BlockStmt block = cu.findFirst(BlockStmt.class).get();
        Statement last = block.getStatements().removeLast();
        block.addStatement(last);

        assertEqualsStringIgnoringEol(CODE, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void movingTheFirstStatementToTheEndPrintsItsCommentOnce() {
        considerCode(CODE);

        BlockStmt block = cu.findFirst(BlockStmt.class).get();
        Statement first = block.getStatements().removeFirst();
        block.addStatement(first);

        // The empty line is left by the removal of the statement, as it is the case for any statement with a comment
        assertEqualsStringIgnoringEol(
                "class A{\n"
                        + "\t    void f(){\n"
                        + "\n"
                        + "\t\t    // second comment\n"
                        + "\t\t    int b = 2;\n"
                        + "\t\t    // third comment\n"
                        + "\t\t    int c = 3;\n"
                        + "\t\t    // first comment\n"
                        + "\t\t    int a = 1;\n"
                        + "\t    }\n"
                        + "}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingAndReaddingTheOnlyStatementPrintsItsCommentOnce() {
        String code = "class A{\n"
                + "    void f(){\n"
                + "        // only comment\n"
                + "        int c = 3;\n"
                + "    }\n"
                + "}\n";
        considerCode(code);

        BlockStmt block = cu.findFirst(BlockStmt.class).get();
        Statement last = block.getStatements().removeLast();
        block.addStatement(last);

        assertEqualsStringIgnoringEol(code, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingAndReaddingTheOnlyStatementPrintsItsCommentBehindTheCommentThatStayed() {
        // The first comment line stays in the text of the block when the statement is removed. The second one is the
        // comment of the statement: it is removed with it and has to be printed again, behind the first one.
        String code = "class A{\n"
                + "    void f(){\n"
                + "        // first comment\n"
                + "        // second comment\n"
                + "        int c = 3;\n"
                + "    }\n"
                + "}\n";
        considerCode(code);

        BlockStmt block = cu.findFirst(BlockStmt.class).get();
        Statement last = block.getStatements().removeLast();
        block.addStatement(last);

        assertEqualsStringIgnoringEol(code, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentOfANodeAddedInTheMiddleOfALineIsNotPrintedOnALineOfItsOwn() {
        considerCode("class A{\n" + "    void m(/* p */int p, int q) {}\n" + "}\n");

        MethodDeclaration method = cu.findFirst(MethodDeclaration.class).get();
        Parameter first = method.getParameters().removeFirst();
        method.getParameters().addFirst(first);

        assertEqualsStringIgnoringEol(
                "class A{\n" + "    void m(int p, int q) {}\n" + "}\n", LexicalPreservingPrinter.print(cu));
    }
}
