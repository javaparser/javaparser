/*
 * Copyright (C) 2013-2026 The JavaParser Team.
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

import static com.github.javaparser.StaticJavaParser.parseBodyDeclaration;
import static com.github.javaparser.StaticJavaParser.parseStatement;
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.ImportDeclaration;
import com.github.javaparser.ast.body.EnumConstantDeclaration;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.stmt.SwitchEntry;
import org.junit.jupiter.api.Test;

/**
 * The lexical preservation keeps the layout of the source code: a node added on a line shared by several nodes stays on
 * this line, even if the concrete syntax model writes line breaks around it.
 */
class Issue5338Test extends AbstractLexicalPreservingTest {

    @Test
    void importAddedBetweenPackageAndType() {
        considerCode("package foo; class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo; import c.D; class A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedAfterImportOfTheSameLine() {
        considerCode("package foo; import a.B; class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo; import a.B; import c.D; class A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void severalImportsAddedOneAfterTheOther() {
        considerCode("package foo; class A {}\n");

        cu.addImport("c.D");
        cu.addImport("e.F");

        assertEquals("package foo; import c.D; import e.F; class A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedThenRemoved() {
        considerCode("package foo; class A {}\n");

        cu.addImport("c.D");
        cu.getImports().remove(0);

        assertEquals("package foo; class A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedBetweenStatementsOfTheSameLine() {
        considerCode("class A {\n    void m() {\n        a(); b();\n    }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(1, parseStatement("c();"));

        assertEquals(
                "class A {\n    void m() {\n        a(); c(); b();\n    }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedBeforeTheFirstStatementOfOneLineBlock() {
        considerCode("class A {\n    void m() { a(); b(); }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(0, parseStatement("c();"));

        assertEquals("class A {\n    void m() { c(); a(); b(); }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedAfterTheLastStatementOfOneLineBlock() {
        considerCode("class A {\n    void m() { a(); b(); }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(parseStatement("c();"));

        assertEquals("class A {\n    void m() { a(); b(); c(); }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedToEmptyBlockIsWrittenOnItsOwnLine() {
        considerCode("class A {\n    void m() { }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(parseStatement("c();"));

        assertEquals("class A {\n    void m() {\n        c();\n    }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void memberAddedBetweenMembersOfTheSameLine() {
        considerCode("class A {\n    int a; int b;\n}\n");

        cu.getType(0).getMembers().add(1, parseBodyDeclaration("int c;"));

        assertEquals("class A {\n    int a; int c; int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void constantAddedBetweenConstantsOfTheSameLine() {
        considerCode("enum E { A, B }\n");

        cu.findFirst(EnumDeclaration.class).get().getEntries().add(1, new EnumConstantDeclaration("C"));

        assertEquals("enum E { A, C, B }\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void annotationAddedToMethodAnnotatedOnTheSameLine() {
        considerCode("class A {\n    @X void m() {}\n}\n");

        cu.findFirst(MethodDeclaration.class).get().addMarkerAnnotation("Y");

        assertEquals("class A {\n    @X @Y void m() {}\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void nodeAddedAtTheStartOfTheLineIsWrittenOnItsOwnLine() {
        considerCode("import a.B; import a.C;\n\nclass A {}\n");

        cu.getImports().add(0, new ImportDeclaration("c.D", false, false));

        assertEquals("import c.D;\nimport a.B; import a.C;\n\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void nodeAddedBetweenNodesOfDifferentLinesIsWrittenOnItsOwnLine() {
        considerCode("package foo; import a.B;\nclass A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo; import a.B;\nimport c.D;\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedAtTheEndOfSwitchEntryOfOneLineSwitch() {
        considerCode("class A {\n    void m() {\n        switch (x) { case 1: a(); case 2: b(); }\n    }\n}\n");

        cu.findFirst(SwitchEntry.class).get().addStatement(parseStatement("c();"));

        assertEquals(
                "class A {\n    void m() {\n        switch (x) { case 1: a(); c(); case 2: b(); }\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedAtTheEndOfSwitchEntryFollowedByLineBreakIsWrittenOnItsOwnLine() {
        considerCode("class A {\n    void m() {\n        switch (x) {\n            case 1:\n                a();\n"
                + "            case 2:\n                b();\n        }\n    }\n}\n");

        cu.findFirst(SwitchEntry.class).get().addStatement(parseStatement("c();"));

        assertEquals(
                "class A {\n    void m() {\n        switch (x) {\n            case 1:\n                a();\n"
                        + "                c();\n            case 2:\n                b();\n        }\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedAtTheEndOfFileWithoutFinalLineBreak() {
        considerCode("package foo; import a.B;");

        cu.addImport("c.D");

        assertEquals("package foo; import a.B; import c.D;", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedBeforeTheCommentOfTheNextStatement() {
        considerCode("class A {\n    void m() { /* a */ a(); }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(0, parseStatement("c();"));

        assertEquals("class A {\n    void m() { c(); /* a */ a(); }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementMovedBeforeTheCommentOfTheNextStatement() {
        considerCode(
                "class A {\n    void m() { /* a */ a(); }\n    void n() {\n        c();\n        d();\n    }\n}\n");

        Statement moved = cu.findAll(BlockStmt.class).get(1).getStatement(0);
        moved.remove();
        cu.findFirst(BlockStmt.class).get().addStatement(0, moved);

        assertEquals(
                "class A {\n    void m() { c(); /* a */ a(); }\n    void n() {\n        d();\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedBeforeTheCommentOfTheType() {
        considerCode("package foo; /** A */ class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo; import c.D; /** A */ class A {}\n", LexicalPreservingPrinter.print(cu));
    }
}
