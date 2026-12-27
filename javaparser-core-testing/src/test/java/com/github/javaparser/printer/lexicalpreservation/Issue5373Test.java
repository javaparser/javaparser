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
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import org.junit.jupiter.api.Test;

/**
 * A cloned node has its own text, with the layout of the original, so a change made to one of them does not change the
 * other one.
 */
class Issue5373Test extends AbstractLexicalPreservingTest {

    private static final String COMMENTED_METHOD = "    // doc\n    void m( ) {\n        // in\n        int  b;\n"
            + "        /* k */ foo(  1 );\n        // end\n    }\n";

    @Test
    void unchangedCloneKeepsTheLayoutOfTheOriginal() {
        addCloneOfStatement("        // c\n        int  b;\n");

        assertPrinted("        // c\n        int  b;\n        // c\n        int  b;\n");
    }

    @Test
    void propertyOfCloneChanged() {
        Statement clone = addCloneOfStatement("        int  b;\n");

        rename(clone);

        assertPrinted("        int  b;\n        int  z;\n");
    }

    @Test
    void propertyOfOriginalChanged() {
        addCloneOfStatement("        int  b;\n");

        rename(statements().get(0));

        assertPrinted("        int  z;\n        int  b;\n");
    }

    @Test
    void sharedTypeOfClonedVariablesChanged() {
        Statement clone = addCloneOfStatement("        Foo  a, b;\n");

        clone.findFirst(ClassOrInterfaceType.class).get().setName("Bar");

        assertPrinted("        Foo  a, b;\n        Bar  a, b;\n");
    }

    @Test
    void elementAddedToListOfClone() {
        Statement clone = addCloneOfStatement("        foo(1);\n");

        call(clone).addArgument(new IntegerLiteralExpr("2"));

        assertPrinted("        foo(1);\n        foo(1, 2);\n");
    }

    @Test
    void elementRemovedFromListOfClone() {
        Statement clone = addCloneOfStatement("        foo(1, 2);\n");

        call(clone).getArguments().remove(0);

        assertPrinted("        foo(1, 2);\n        foo(2);\n");
    }

    @Test
    void elementAddedToListOfOriginal() {
        addCloneOfStatement("        foo(1);\n");

        call(statements().get(0)).addArgument(new IntegerLiteralExpr("2"));

        assertPrinted("        foo(1, 2);\n        foo(1);\n");
    }

    @Test
    void commentOfCloneReplaced() {
        Statement clone = addCloneOfStatement("        // c\n        int b;\n");

        clone.setLineComment(" d");

        assertPrinted("        // c\n        int b;\n        // d\n        int b;\n");
    }

    @Test
    void commentOfCloneRemoved() {
        Statement clone = addCloneOfStatement("        // c\n        int b;\n");

        clone.removeComment();

        assertPrinted("        // c\n        int b;\n        int b;\n");
    }

    @Test
    void commentOfOriginalReplaced() {
        addCloneOfStatement("        // c\n        int b;\n");

        statements().get(0).setLineComment(" d");

        assertPrinted("        // d\n        int b;\n        // c\n        int b;\n");
    }

    @Test
    void addedCloneRemoved() {
        Statement clone = addCloneOfStatement("        // c\n        int b;\n");

        clone.remove();

        assertPrinted("        // c\n        int b;\n");
    }

    @Test
    void originalRemoved() {
        Statement clone = addCloneOfStatement("        int  b;\n");

        statements().remove(0);
        rename(clone);

        assertPrinted("        int  z;\n");
    }

    @Test
    void addedCloneMoved() {
        considerStatements("        // c\n        int b;\n        int y;\n");
        Statement clone = statements().get(0).clone();
        statements().add(clone);

        clone.remove();
        statements().add(1, clone);

        assertPrinted("        // c\n        int b;\n        // c\n        int b;\n        int y;\n");
    }

    @Test
    void statementReplacedByItsCloneThenChanged() {
        considerStatements("        int  b;\n");
        Statement clone = statements().get(0).clone();
        statements().set(0, clone);

        rename(clone);

        assertPrinted("        int  z;\n");
    }

    @Test
    void commentedStatementReplacedByItsClone() {
        considerStatements("        // c\n        int  b;\n        int  y;\n");

        statements().set(0, statements().get(0).clone());

        assertPrinted("        // c\n        int  b;\n        int  y;\n");
    }

    @Test
    void statementReplacedByEqualStatementThenChanged() {
        considerStatements("        int  b;\n");
        Statement equalStatement = parser.parseStatement("int b;");
        statements().set(0, equalStatement);

        rename(equalStatement);

        assertPrinted("        int z;\n");
    }

    @Test
    void cloneInListSetAsAWhole() {
        considerStatements("        // c\n        int  b;\n");
        Statement original = statements().get(0);
        Statement clone = original.clone();
        cu.findFirst(BlockStmt.class).get().setStatements(new NodeList<>(original, clone));

        rename(clone);

        assertPrinted("        // c\n        int  b;\n        // c\n        int  z;\n");
    }

    @Test
    void nodeNestedInClonedMemberChanged() {
        BodyDeclaration<?> clone = addCloneOfCommentedMethod();

        rename(clone);

        assertClonedMethodPrinted(COMMENTED_METHOD.replace("int  b", "int  z"));
    }

    @Test
    void commentNestedInClonedMemberRemoved() {
        BodyDeclaration<?> clone = addCloneOfCommentedMethod();

        clone.findFirst(BlockStmt.class).get().getStatement(0).removeComment();

        assertClonedMethodPrinted(COMMENTED_METHOD.replace("        // in\n", ""));
    }

    @Test
    void orphanCommentNestedInClonedMemberRemoved() {
        BodyDeclaration<?> clone = addCloneOfCommentedMethod();

        clone.findFirst(BlockStmt.class).get().getOrphanComments().get(0).remove();

        assertClonedMethodPrinted(COMMENTED_METHOD.replace("        // end\n", ""));
    }

    @Test
    void originalOfClonedCompilationUnitChanged() {
        String code = "class A {\n" + COMMENTED_METHOD + "}\n";
        considerCode(code);
        CompilationUnit clone = cu.clone();

        rename(cu);

        assertEquals(code, LexicalPreservingPrinter.print(clone));
        assertEquals(code.replace("int  b", "int  z"), LexicalPreservingPrinter.print(cu));
    }

    @Test
    void clonedCompilationUnitChanged() {
        String code = "class A {\n" + COMMENTED_METHOD + "}\n";
        considerCode(code);
        CompilationUnit clone = LexicalPreservingPrinter.setup(cu.clone());

        rename(clone);

        assertEquals(code.replace("int  b", "int  z"), LexicalPreservingPrinter.print(clone));
        assertEquals(code, LexicalPreservingPrinter.print(cu));
    }

    // Adds, at the end of a method that has only the given statement, the clone of that statement
    private Statement addCloneOfStatement(String statement) {
        considerStatements(statement);
        Statement clone = statements().get(0).clone();
        statements().add(clone);
        return clone;
    }

    // Adds, at the end of a class that has only the commented method, the clone of that method
    private BodyDeclaration<?> addCloneOfCommentedMethod() {
        considerCode("class A {\n" + COMMENTED_METHOD + "}\n");
        BodyDeclaration<?> clone = cu.getType(0).getMember(0).clone();
        cu.getType(0).addMember(clone);
        return clone;
    }

    // Parses a class whose method has the given statements
    private void considerStatements(String statements) {
        considerCode(method(statements));
    }

    // Returns the statements of the method
    private NodeList<Statement> statements() {
        return cu.findFirst(BlockStmt.class).get().getStatements();
    }

    // Returns the first method call of the given node
    private static MethodCallExpr call(Node node) {
        return node.findFirst(MethodCallExpr.class).get();
    }

    // Renames the first variable declared in the given node
    private static void rename(Node node) {
        node.findFirst(VariableDeclarator.class).get().setName("z");
    }

    // Returns the source of a class whose method has the given statements
    private static String method(String statements) {
        return "class A {\n    void m() {\n" + statements + "    }\n}\n";
    }

    // Verifies the printed statements, line separators included
    private void assertPrinted(String expectedStatements) {
        assertEquals(method(expectedStatements), LexicalPreservingPrinter.print(cu));
    }

    // Verifies the printed source of the cloned method, and that the original one is unchanged
    private void assertClonedMethodPrinted(String expectedClone) {
        assertEquals(
                "class A {\n" + COMMENTED_METHOD + "    \n" + expectedClone + "}\n",
                LexicalPreservingPrinter.print(cu));
    }
}
