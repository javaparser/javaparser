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
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * The nodes of a list set as a whole are observed, like the nodes added to the list one by one, so their changes are
 * printed.
 */
class Issue5379Test extends AbstractLexicalPreservingTest {

    @Test
    void nameChangedAfterPrinting() {
        Statement statement = setStatement("int b;");
        LexicalPreservingPrinter.print(cu);

        rename(statement);

        assertPrinted(method("        int z;\n"));
    }

    @Test
    void commentRemovedBeforePrinting() {
        Statement statement = setStatement("// b\nint b;");

        statement.removeComment();

        assertPrinted(method("        int b;\n"));
    }

    @Test
    void commentRemovedAfterPrinting() {
        Statement statement = setStatement("// b\nint b;");
        LexicalPreservingPrinter.print(cu);

        statement.removeComment();

        assertPrinted(method("        int b;\n"));
    }

    @Test
    void commentReplaced() {
        Statement statement = setStatement("// b\nint b;");

        statement.setLineComment(" c");

        assertPrinted(method("        // c\n        int b;\n"));
    }

    @Test
    void statementAddedToNestedBlockAfterPrinting() {
        Statement statement = setStatement("{\n    int b;\n}");
        LexicalPreservingPrinter.print(cu);

        statement.asBlockStmt().addStatement(parser.parseStatement("int c;"));

        assertPrinted(method("        {\n            int b;\n            int c;\n        }\n"));
    }

    @Test
    void memberChangedAfterPrinting() {
        considerCode("class A {\n    int a;\n}\n");
        BodyDeclaration<?> member = parser.parseBodyDeclaration("int b;");
        cu.getType(0).setMembers(new NodeList<>(member));
        LexicalPreservingPrinter.print(cu);

        rename(member);

        assertPrinted("class A {\n    int z;\n}\n");
    }

    @Test
    void parameterChangedAfterPrinting() {
        considerCode("class A {\n    void m() {}\n}\n");
        Parameter parameter = parser.parseParameter("int p");
        cu.findFirst(MethodDeclaration.class).get().setParameters(new NodeList<>(parameter));
        LexicalPreservingPrinter.print(cu);

        parameter.setName("z");

        assertPrinted("class A {\n    void m(int z) {}\n}\n");
    }

    @Test
    void memberOfAnonymousClassBodySetForTheFirstTimeObserved() {
        considerCode("class A {\n    Object o = new B();\n}\n");
        BodyDeclaration<?> member = parser.parseBodyDeclaration("int b;");
        cu.findFirst(ObjectCreationExpr.class).get().setAnonymousClassBody(new NodeList<>(member));
        String printed = LexicalPreservingPrinter.print(cu);

        rename(member);

        assertPrinted(printed.replace("int b;", "int z;"));
    }

    // Sets the statements of a parsed method, as a whole, to the given one
    private Statement setStatement(String code) {
        considerCode(method("        int a;\n"));
        Statement statement = parser.parseStatement(code);
        cu.findFirst(BlockStmt.class).get().setStatements(new NodeList<>(statement));
        return statement;
    }

    // Renames the first variable declared in the given node
    private static void rename(Node node) {
        node.findFirst(VariableDeclarator.class).get().setName("z");
    }

    // Returns the source of a class whose method has the given statements
    private static String method(String statements) {
        return "class A {\n    void m() {\n" + statements + "    }\n}\n";
    }

    // Verifies the printed source, line separators included
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
