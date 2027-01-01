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

package com.github.javaparser.ast.visitor;

import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.Position;
import com.github.javaparser.Range;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.stmt.LocalEnumDeclarationStmt;
import org.junit.jupiter.api.Test;

class NodeFinderVisitorTest {

    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter();

    NodeFinderVisitor finder = new NodeFinderVisitor(NodeFinderVisitor.fConveringNode);

    @Test
    void testNoCoveringNode() {
        CompilationUnit cu = parser.parse("class X { }");
        Position position = new Position(0, 0);
        Range range = new Range(position, position);
        cu.accept(finder, range);
        assertTrue(finder.getSelectedNode() == null);
    }

    @Test
    void testClassOrInterfaceDeclarationIsCovering() {
        CompilationUnit cu = parser.parse("class X { }");
        ClassOrInterfaceDeclaration cid =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        Range range = new Range(Position.HOME, Position.HOME);
        cu.accept(finder, range);
        assertEquals(cid, finder.getSelectedNode());
    }

    @Test
    void testClassOrInterfaceDeclarationIsCovering2() {
        CompilationUnit cu = parser.parse("class X { }");
        ClassOrInterfaceDeclaration cid =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        cu.accept(finder, range(1, 11));
        assertEquals(cid, finder.getSelectedNode());
    }

    @Test
    void testClassOrInterfaceDeclarationCovering() {
        CompilationUnit cu = parser.parse("class X {\n" + "  Boolean f;\n" + "}");

        ClassOrInterfaceDeclaration cid =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        cu.accept(finder, range(2, 11));
        assertEquals(cid, finder.getSelectedNode());
    }

    @Test
    void testNoCoveringOrCoveredNode2() {
        CompilationUnit cu = parser.parse("class X {\n" + "  void f() {\n" + "     int i = 0;\n" + "  }\n" + "}");
        MethodDeclaration md = cu.findFirst(MethodDeclaration.class).get();
        cu.accept(finder, range(3, 11));
        System.out.println(finder.getSelectedNode().toString());
        assertEquals(md.getBody().get(), finder.getSelectedNode());
    }

    @Test
    void testLocalEnumDeclarationStmtIsCovering() {
        LocalEnumDeclarationStmt stmt = new LocalEnumDeclarationStmt(new EnumDeclaration().setName("E"));
        NodeFinderVisitor localFinder = new NodeFinderVisitor((n, r) -> n == stmt);

        stmt.accept(localFinder, new Range(Position.HOME, Position.HOME));

        assertEquals(stmt, localFinder.getSelectedNode());
    }

    @Test
    void testLocalEnumDeclarationStmtReturnsEarlyWhenEnumDeclarationAlreadyCovering() {
        EnumDeclaration enumDeclaration = new EnumDeclaration().setName("E");
        LocalEnumDeclarationStmt stmt = new LocalEnumDeclarationStmt(enumDeclaration);
        NodeFinderVisitor localFinder = new NodeFinderVisitor((n, r) -> n == enumDeclaration);

        stmt.accept(localFinder, new Range(Position.HOME, Position.HOME));

        assertEquals(enumDeclaration, localFinder.getSelectedNode());
    }

    @Test
    void testCreatingAnotherFinderDoesNotReplaceThePredicate() {
        CompilationUnit cu = parser.parse("class X { void f() { } }");
        ClassOrInterfaceDeclaration cid =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        MethodDeclaration md = cu.findFirst(MethodDeclaration.class).get();
        // Both finders exist before the first one is used
        NodeFinderVisitor classFinder = new NodeFinderVisitor((n, r) -> n == cid);
        NodeFinderVisitor methodFinder = new NodeFinderVisitor((n, r) -> n == md);

        cu.accept(classFinder, range(1, 1));
        cu.accept(methodFinder, range(1, 1));

        assertSame(cid, classFinder.getSelectedNode());
        assertSame(md, methodFinder.getSelectedNode());
    }

    private Range range(int line, int length) {
        return range(line, 1, length);
    }

    private Range range(int line, int begin, int length) {
        return new Range(new Position(line, begin), new Position(line, length));
    }
}
