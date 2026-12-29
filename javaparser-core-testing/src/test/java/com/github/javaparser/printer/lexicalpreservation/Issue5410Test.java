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

import com.github.javaparser.ast.ImportDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.BreakStmt;
import com.github.javaparser.ast.stmt.IfStmt;
import com.github.javaparser.ast.stmt.ReturnStmt;
import com.github.javaparser.ast.stmt.SwitchStmt;
import org.junit.jupiter.api.Test;

/**
 * A comment written after a removed or replaced node is only removed when it belongs to this node.
 */
class Issue5410Test extends AbstractLexicalPreservingTest {

    @Test
    void renameATypeFollowedByAComment() {
        considerCode("class Box /* n */ <T> {\n}\n");

        cu.getType(0).setName("New");

        assertPrinted("class New /* n */ <T> {\n}\n");
    }

    @Test
    void renameAMethodFollowedByAComment() {
        considerMember("void m /*n*/ () { }");

        cu.findFirst(MethodDeclaration.class).get().setName("k");

        assertMember("void k /*n*/ () { }");
    }

    @Test
    void renameAVariableFollowedByAComment() {
        considerMember("int i /*n*/ = 1;");

        cu.findFirst(FieldDeclaration.class).get().getVariable(0).setName("k");

        assertMember("int k /*n*/ = 1;");
    }

    @Test
    void renameACallFollowedByAComment() {
        considerMember("int i = foo /*n*/ (1);");

        cu.findFirst(MethodCallExpr.class).get().setName("k");

        assertMember("int i = k /*n*/ (1);");
    }

    @Test
    void replaceATypeFollowedByAComment() {
        considerMember("int /*n*/ m() { }");

        cu.findFirst(MethodDeclaration.class).get().setType("long");

        assertMember("long /*n*/ m() { }");
    }

    @Test
    void replaceAnOperandFollowedByAComment() {
        considerMember("int i = 1 /*n*/ + 2;");

        cu.findFirst(BinaryExpr.class).get().setLeft(new IntegerLiteralExpr("3"));

        assertMember("int i = 3 /*n*/ + 2;");
    }

    @Test
    void replaceAnArgumentFollowedByAComment() {
        considerMember("int i = foo(1 /*n*/, 2);");

        cu.findFirst(MethodCallExpr.class).get().setArgument(0, new IntegerLiteralExpr("3"));

        assertMember("int i = foo(3 /*n*/, 2);");
    }

    @Test
    void replaceAConditionFollowedByAComment() {
        considerMember("void m() { if (x /*n*/) a(); }");

        cu.findFirst(IfStmt.class).get().setCondition(new NameExpr("y"));

        assertMember("void m() { if (y /*n*/) a(); }");
    }

    /**
     * The line comment belongs to the name, so it leaves the tree with it.
     */
    @Test
    void replaceANodeWithItsOwnTrailingComment() {
        considerMember("int i // n\n        = 1;");

        cu.findFirst(FieldDeclaration.class).get().getVariable(0).setName("k");

        assertMember("int k\n        = 1;");
    }

    @Test
    void removeAMemberFollowedByTheCommentOfTheNextOne() {
        considerMember("int a; /* c */ int z;");

        removeMember(0);

        assertMember("/* c */ int z;");
    }

    /**
     * The comment set in code is written at the end of the line of the previous member. The next member must not become a
     * part of it.
     */
    @Test
    void removeAMemberFollowedByTheLineCommentSetOnTheNextOne() {
        considerMember("int a; int z;");
        cu.getType(0).getMember(1).setComment(new LineComment(" c"));

        removeMember(0);

        assertMember("// c\n    int z;");
    }

    @Test
    void removeAMemberFollowedByTheMarkdownCommentOfTheNextOne() {
        considerMember("int a; /// c\n    /// d\n    int b;");

        removeMember(0);

        assertMember("/// c\n    /// d\n    int b;");
    }

    @Test
    void removeAMemberWithItsOwnTrailingComment() {
        considerMember("int a; // a\n    int z; // z");

        removeMember(0);

        assertMember("int z; // z");
    }

    /**
     * The comment of the statement is removed with the entry that contains this statement.
     */
    @Test
    void removeANodeFollowedByTheCommentOfItsLastDescendant() {
        considerMember("void m() {\n        switch (x) {\n            case 1:\n                a(); // one\n"
                + "            case 2:\n                b(); // two\n        }\n    }");

        cu.findFirst(SwitchStmt.class).get().getEntries().remove(1);

        assertMember(
                "void m() {\n        switch (x) {\n            case 1:\n                a(); // one\n        }\n    }");
    }

    @Test
    void removeTheOnlyArgumentFollowedByAComment() {
        considerMember("int i = f(1 /* c */);");

        cu.findFirst(MethodCallExpr.class).get().getArguments().remove(0);

        assertMember("int i = f(/* c */);");
    }

    @Test
    void removeTheFirstArgumentFollowedByAComment() {
        considerMember("int i = f(1 /* c */, 2);");

        cu.findFirst(MethodCallExpr.class).get().getArguments().remove(0);

        assertMember("int i = f(/* c */ 2);");
    }

    @Test
    void removeAStatementAddedBeforeAComment() {
        considerMember("void m() { /* a */ a(); }");
        block().addStatement(0, new ReturnStmt());

        block().getStatement(0).remove();

        assertMember("void m() { /* a */ a(); }");
    }

    @Test
    void replaceAStatementAddedBeforeAComment() {
        considerMember("void m() { /* a */ a(); }");
        block().addStatement(0, new ReturnStmt());

        block().setStatement(0, new BreakStmt());

        assertMember("void m() { break; /* a */ a(); }");
    }

    @Test
    void removeAnImportAddedBeforeAComment() {
        considerCode("package p; /* a */ import a.A;\n");
        cu.getImports().addFirst(new ImportDeclaration("b.B", false, false));

        cu.getImports().remove(0);

        assertPrinted("package p; /* a */ import a.A;\n");
    }

    private void considerMember(String member) {
        considerCode("class A {\n    " + member + "\n}\n");
    }

    private void removeMember(int index) {
        cu.getType(0).getMember(index).remove();
    }

    private BlockStmt block() {
        return cu.findFirst(BlockStmt.class).get();
    }

    private void assertMember(String expectedMember) {
        assertPrinted("class A {\n    " + expectedMember + "\n}\n");
    }

    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
