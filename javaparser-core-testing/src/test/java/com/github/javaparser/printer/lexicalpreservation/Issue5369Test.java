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

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ReturnStmt;
import com.github.javaparser.ast.stmt.SwitchEntry;
import com.github.javaparser.ast.stmt.SwitchStmt;
import org.junit.jupiter.api.Test;

/**
 * The removal of a node that shares its line keeps the layout of this line: its indentation, its end of line and the
 * other nodes.
 */
class Issue5369Test extends AbstractLexicalPreservingTest {

    @Test
    void lastStatementOfTheLine() {
        considerStatements("        int a; int b;\n        int c;\n");

        removeStatements(1);

        assertStatements("        int a;\n        int c;\n");
    }

    @Test
    void firstStatementOfTheLine() {
        considerStatements("        int a; int b;\n        int c;\n");

        removeStatements(0);

        assertStatements("        int b;\n        int c;\n");
    }

    @Test
    void lastStatementOfTheLineWithItsComment() {
        considerStatements("        int a; /* b */ int b;\n        int c;\n");

        removeStatements(1);

        assertStatements("        int a;\n        int c;\n");
    }

    @Test
    void firstStatementOfTheLineWithItsComment() {
        considerStatements("        /* a */ int a; int b;\n        int c;\n");

        removeStatements(0);

        assertStatements("        int b;\n        int c;\n");
    }

    @Test
    void firstStatementOfTheLineWithItsCommentOnTheLineAbove() {
        considerStatements("        // a\n        int a; int b;\n        int c;\n");

        removeStatements(0);

        assertStatements("        int b;\n        int c;\n");
    }

    @Test
    void middleStatementOfTheLine() {
        considerStatements("        int a; int b; int c;\n");

        removeStatements(1);

        assertStatements("        int a; int c;\n");
    }

    @Test
    void lastStatementOfTheBlock() {
        considerStatements("        int a; int b;\n");

        removeStatements(1);

        assertStatements("        int a;\n");
    }

    @Test
    void lastStatementOfTheLineBeforeAnEmptyLine() {
        considerStatements("        int a; int b;\n\n        int c;\n");

        removeStatements(1);

        assertStatements("        int a;\n\n        int c;\n");
    }

    @Test
    void lastStatementOfTheLineWithItsTrailingComment() {
        considerStatements("        int a; int b; // b\n        int c;\n");

        removeStatements(1);

        assertStatements("        int a;\n        int c;\n");
    }

    /**
     * The first statement is alone on its line once the other one has been removed, so the whole line is removed.
     */
    @Test
    void allTheStatementsOfTheLineFromTheLastOne() {
        considerStatements("        int a; int b;\n        int c;\n");

        removeStatements(1, 0);

        assertStatements("        int c;\n");
    }

    @Test
    void allTheStatementsOfTheBlockWithAComment() {
        considerStatements("        a(); /* b */ b();\n");

        removeStatements(1, 0);

        assertStatements("");
    }

    /**
     * The closing brace keeps its indentation when the block becomes empty (see issue 5393).
     */
    @Test
    void onlyStatementOfTheBlock() {
        considerStatements("        a();\n");

        removeStatements(0);

        assertStatements("");
    }

    /**
     * The closing brace keeps its indentation when the switch becomes empty (see issue 5393).
     */
    @Test
    void onlyEntryOfTheSwitch() {
        considerStatements("        switch (x) {\n            case 1:\n                a();\n        }\n");

        cu.findFirst(SwitchStmt.class).get().getEntries().remove(0);

        assertStatements("        switch (x) {\n        }\n");
    }

    @Test
    void statementsOfAOneLineBlock() {
        considerCode("class A {\n    void m() { a(); b(); c(); }\n}\n");

        removeStatements(1);
        assertPrinted("class A {\n    void m() { a(); c(); }\n}\n");

        removeStatements(1);
        assertPrinted("class A {\n    void m() { a(); }\n}\n");
    }

    @Test
    void replacedStatementWithItsComment() {
        considerStatements("        a(); /* b */ b();\n");

        cu.findFirst(BlockStmt.class).get().setStatement(1, new ReturnStmt());

        assertStatements("        a(); return;\n");
    }

    @Test
    void lastFieldOfTheLine() {
        considerCode("class A {\n    int a; int b;\n    int c;\n}\n");

        cu.getType(0).getMember(1).remove();

        assertPrinted("class A {\n    int a;\n    int c;\n}\n");
    }

    @Test
    void firstFieldOfTheLine() {
        considerCode("class A {\n    int a; int b;\n    int c;\n}\n");

        cu.getType(0).getMember(0).remove();

        assertPrinted("class A {\n    int b;\n    int c;\n}\n");
    }

    @Test
    void methodThatStartsOnTheLastLineOfThePreviousOne() {
        considerCode("class A {\n    void a() {\n    } void b() {\n    }\n    void c() {}\n}\n");

        cu.getType(0).getMember(1).remove();

        assertPrinted("class A {\n    void a() {\n    }\n    void c() {}\n}\n");
    }

    @Test
    void lastImportOfTheLine() {
        considerCode("import a.A; import b.B;\nimport c.C;\n");

        cu.getImports().remove(1);

        assertPrinted("import a.A;\nimport c.C;\n");
    }

    @Test
    void importOnTheLineOfThePackage() {
        considerCode("package p; import a.A;\nclass X {}\n");

        cu.getImports().remove(0);

        assertPrinted("package p;\nclass X {}\n");
    }

    @Test
    void lastTypeOfTheLine() {
        considerCode("class X {} class Y {}\nclass Z {}\n");

        cu.getTypes().remove(1);

        assertPrinted("class X {}\nclass Z {}\n");
    }

    @Test
    void lastStatementOfASwitchEntryAfterALineComment() {
        considerStatements("        switch (x) {\n            case 1:\n                a(); // a\n"
                + "                b();\n            case 2:\n        }\n");

        cu.findFirst(SwitchEntry.class).get().getStatements().remove(1);

        assertStatements("        switch (x) {\n            case 1:\n                a(); // a\n            case 2:\n"
                + "        }\n");
    }

    /**
     * The end of line after the line comment is kept, otherwise the next entry would become a part of the comment.
     */
    @Test
    void lastStatementOfASwitchEntryBetweenALineCommentAndTheNextEntry() {
        considerStatements("        switch (x) { case 1: a(); // a\n        b(); case 2: }\n");

        cu.findFirst(SwitchEntry.class).get().getStatements().remove(1);

        assertStatements("        switch (x) { case 1: a(); // a\n case 2: }\n");
    }

    private void considerStatements(String statements) {
        considerCode("class A {\n    void m() {\n" + statements + "    }\n}\n");
    }

    /*
     * Removes one statement after the other. Each index is the one of the list left by the previous removal.
     */
    private void removeStatements(int... indexes) {
        for (int index : indexes) {
            cu.findFirst(BlockStmt.class).get().getStatements().remove(index);
        }
    }

    private void assertStatements(String expectedStatements) {
        assertPrinted("class A {\n    void m() {\n" + expectedStatements + "    }\n}\n");
    }

    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
