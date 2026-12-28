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
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import org.junit.jupiter.api.Test;

/**
 * An added statement or member has the indentation of the others, even when it is added in front of them or when the line
 * above it is empty. The empty line that separates an added member from the others has no indentation.
 */
public class Issue3746Test extends AbstractLexicalPreservingTest {

    @Test
    void test() {
        considerCode("public class MyClass {\n" + " String s0;\n" + " // Comment\n" + " String s1;\n" + "}");

        considerCode(
                "class A {\n" + "  void foo() {\n" + "    int first = 1;\n" + "    int second = 2;\n" + "  }\n" + "}");

        String expected = "class A {\n" + "  void foo() {\n" + "    foo();\n" + "    int second = 2;\n" + "  }\n" + "}";
        BlockStmt block = cu.findAll(BlockStmt.class).get(0);
        ExpressionStmt newStmt = new ExpressionStmt(new MethodCallExpr("foo"));
        block.addStatement(1, newStmt);
        block.getStatement(0).remove();
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementAddedInFrontOfTheFirstOne() {
        considerCode("class A {\n  void foo() {\n    int first = 1;\n    int second = 2;\n  }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(0, new ExpressionStmt(new MethodCallExpr("foo")));

        assertPrinted("class A {\n  void foo() {\n    foo();\n    int first = 1;\n    int second = 2;\n  }\n}\n");
    }

    @Test
    void statementAddedInFrontOfTheFirstOneAfterAnEmptyLine() {
        considerCode("class A {\n    void m() {\n\n        b();\n    }\n}\n");

        cu.findFirst(BlockStmt.class).get().addStatement(0, StaticJavaParser.parseStatement("a();"));

        assertPrinted("class A {\n    void m() {\n        a();\n\n        b();\n    }\n}\n");
    }

    @Test
    void addedAfterTheLastMember() {
        considerCode("class A {\n    int y;\n    int z;\n}\n");

        addMember(2, "int a;");

        assertPrinted("class A {\n    int y;\n    int z;\n\n    int a;\n}\n");
    }

    @Test
    void addedInFrontOfTheFirstMember() {
        considerCode("class A {\n    int y;\n    int z;\n}\n");

        addMember(0, "int a;");

        assertPrinted("class A {\n    int a;\n\n    int y;\n    int z;\n}\n");
    }

    @Test
    void addedInFrontOfTheFirstMemberAfterAnEmptyLine() {
        considerCode("class A {\n\n    int z;\n}\n");

        addMember(0, "int a;");

        assertPrinted("class A {\n\n    int a;\n\n    int z;\n}\n");
    }

    @Test
    void addedInFrontOfTheFirstMemberOfAnAnnotatedTypeAfterAnEmptyLine() {
        considerCode("@X\nclass A {\n\n\tint z;\n}\n");

        addMember(0, "int a;");

        assertPrinted("@X\nclass A {\n\n\tint a;\n\n\tint z;\n}\n");
    }

    @Test
    void addedInFrontOfTheOrphanCommentOfAType() {
        considerCode("class A {\n\n    // orphan\n\n    int z;\n}\n");

        addMember(0, "int a;");

        assertPrinted("class A {\n\n    int a;\n\n    // orphan\n\n    int z;\n}\n");
    }

    @Test
    void addedBetweenTwoMembers() {
        considerCode("class A {\n    int y;\n    int z;\n}\n");

        addMember(1, "int a;");

        assertPrinted("class A {\n    int y;\n    int a;\n\n    int z;\n}\n");
    }

    @Test
    void addedBetweenTwoMembersSeparatedByAnEmptyLine() {
        considerCode("class A {\n    int y;\n\n    int z;\n}\n");

        addMember(1, "int a;");

        assertPrinted("class A {\n    int y;\n\n    int a;\n\n    int z;\n}\n");
    }

    @Test
    void addedBetweenTwoMembersSeparatedByTwoEmptyLines() {
        considerCode("class A {\n    int y;\n\n\n    int z;\n}\n");

        addMember(1, "int a;");

        assertPrinted("class A {\n    int y;\n\n    int a;\n\n\n    int z;\n}\n");
    }

    @Test
    void twoMembersAdded() {
        considerCode("class A {\n    int z;\n}\n");

        addMember(1, "int a;");
        addMember(2, "int b;");

        assertPrinted("class A {\n    int z;\n\n    int a;\n\n    int b;\n}\n");
    }

    @Test
    void addedToATypeIndentedWithTabs() {
        considerCode("class A {\n\tint z;\n}\n");

        addMember(1, "int a;");

        assertPrinted("class A {\n\tint z;\n\n\tint a;\n}\n");
    }

    @Test
    void addedToATypeWithWindowsEndsOfLine() {
        considerCode("class A {\r\n    int z;\r\n}\r\n");

        addMember(1, "int a;");

        assertPrinted("class A {\r\n    int z;\r\n\r\n    int a;\r\n}\r\n");
    }

    @Test
    void addedAfterTheConstantsOfAnEnum() {
        considerCode("enum A {\n    X\n}\n");

        addMember(0, "int a;");

        assertPrinted("enum A {\n    X;\n\n    int a;\n}\n");
    }

    /*
     * Parses a member separately and adds it to the first type at the given index.
     */
    private void addMember(int index, String code) {
        cu.getType(0).getMembers().add(index, StaticJavaParser.parseBodyDeclaration(code));
    }

    /*
     * Checks the text of the whole compilation unit.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
