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

import static java.util.stream.Collectors.toList;
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.EnumConstantDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.ArrayInitializerExpr;
import com.github.javaparser.ast.expr.MethodCallExpr;
import java.util.Arrays;
import java.util.List;
import org.junit.jupiter.api.Test;

/**
 * The trailing comment of an element removed from a comma separated list is removed with that element, although it is
 * written after the comma, and the comments of the other elements are kept.
 */
class Issue5367Test extends AbstractLexicalPreservingTest {

    @Test
    void firstConstant() {
        considerConstants("    A, // a\n    B, // b\n    C // c\n");

        constants().remove(0);

        assertPrintedConstants("    B, // b\n    C // c\n");
    }

    @Test
    void middleConstant() {
        considerConstants("    A, // a\n    B, // b\n    C // c\n");

        constants().remove(1);

        assertPrintedConstants("    A, // a\n    C // c\n");
    }

    @Test
    void lastConstant() {
        considerConstants("    A, // a\n    B, // b\n    C // c\n");

        constants().remove(2);

        assertPrintedConstants("    A, // a\n    B // b\n");
    }

    @Test
    void lastConstantFollowedByMembers() {
        considerCode("enum E {\n    A, // a\n    B; // b\n    int i;\n}\n");

        constants().remove(1);

        assertPrintedComments("// a");
    }

    @Test
    void consecutiveConstants() {
        considerConstants("    A, // a\n    B, // b\n    C, // c\n    D // d\n");

        constants().remove(1);
        constants().remove(1);

        assertPrintedConstants("    A, // a\n    D // d\n");
    }

    @Test
    void constantsThatAreNotConsecutive() {
        considerConstants("    A, // a\n    B, // b\n    C, // c\n    D // d\n");

        constants().remove(2);
        constants().remove(0);

        assertPrintedConstants("    B, // b\n    D // d\n");
    }

    @Test
    void constantsWithSameComment() {
        considerConstants("    A, // x\n    B, // x\n    C // x\n");

        constants().remove(1);

        assertPrintedConstants("    A, // x\n    C // x\n");
    }

    @Test
    void constantsOnTheSameLine() {
        considerConstants("    A, B, // b\n    C\n");

        constants().remove(0);

        assertPrintedComments("// b");
    }

    @Test
    void commentAboveTheConstant() {
        considerConstants("    // a\n    A,\n    // b\n    B,\n    // c\n    C\n");

        constants().remove(1);

        assertPrintedConstants("    // a\n    A,\n    // c\n    C\n");
    }

    // The parser attributes a block comment to the node that follows it, so the comment is not the one of B
    @Test
    void blockCommentOfTheNextConstant() {
        considerConstants("    A,\n    B, /* c */\n    C\n");

        constants().remove(1);

        assertPrintedComments("/* c */");
    }

    @Test
    void replacedConstant() {
        considerConstants("    A, // a\n    B, // b\n    C // c\n");

        constants().set(1, new EnumConstantDeclaration("X"));

        assertPrintedConstants("    A, // a\n    X,\n    C // c\n");
    }

    @Test
    void constantRemovedThenAddedAgain() {
        considerConstants("    A, // a\n    B, // b\n    C // c\n");

        EnumConstantDeclaration constant = constants().remove(1);
        constants().add(1, constant);

        assertPrintedConstants("    A, // a\n    // b\n    B,\n    C // c\n");
    }

    @Test
    void firstParameter() {
        considerParameters();

        parameters().remove(0);

        assertPrintedComments("// q", "// r");
    }

    @Test
    void middleParameter() {
        considerParameters();

        parameters().remove(1);

        assertPrintedComments("// p", "// r");
    }

    @Test
    void lastParameter() {
        considerParameters();

        parameters().remove(2);

        assertPrintedComments("// p", "// q");
    }

    @Test
    void argument() {
        considerCode("class X {\n    int i = f(\n        1, // p\n        2, // q\n        3 // r\n    );\n}\n");

        cu.findFirst(MethodCallExpr.class).get().getArguments().remove(1);

        assertPrintedComments("// p", "// r");
    }

    @Test
    void arrayInitializerValue() {
        considerCode("class X {\n    int[] v = {\n        1, // p\n        2, // q\n        3 // r\n    };\n}\n");

        cu.findFirst(ArrayInitializerExpr.class).get().getValues().remove(1);

        assertPrintedComments("// p", "// r");
    }

    // Parses an enumeration that has the given constants
    private void considerConstants(String constants) {
        considerCode(enumeration(constants));
    }

    // Parses a method that has three commented parameters, one per line
    private void considerParameters() {
        considerCode(
                "class X {\n    void m(\n        int p, // p\n        int q, // q\n        int r // r\n    ) {}\n}\n");
    }

    // Returns the constants of the enumeration
    private NodeList<EnumConstantDeclaration> constants() {
        return cu.getType(0).asEnumDeclaration().getEntries();
    }

    // Returns the parameters of the method
    private NodeList<Parameter> parameters() {
        return cu.findFirst(MethodDeclaration.class).get().getParameters();
    }

    // Returns the source of an enumeration that has the given constants
    private static String enumeration(String constants) {
        return "enum E {\n" + constants + "}\n";
    }

    // Verifies the printed constants, line separators included
    private void assertPrintedConstants(String expectedConstants) {
        assertEquals(enumeration(expectedConstants), LexicalPreservingPrinter.print(cu));
    }

    // Verifies the comments of the printed code, whatever the white spaces around them
    private void assertPrintedComments(String... expectedComments) {
        List<String> comments = StaticJavaParser.parse(LexicalPreservingPrinter.print(cu)).getAllComments().stream()
                .map(comment -> comment.asString().trim())
                .sorted()
                .collect(toList());
        assertEquals(Arrays.asList(expectedComments), comments);
    }
}
