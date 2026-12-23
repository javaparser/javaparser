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

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import org.junit.jupiter.api.Test;

/**
 * The comment of a type member goes with that member when members are removed or inserted.
 */
class Issue5350Test extends AbstractLexicalPreservingTest {

    @Test
    void firstMemberWithCommentRemoved() {
        considerCode("class A {\n    // a\n    int a;\n\n    // b\n    int b;\n}\n");

        members().remove(0);

        assertPrinted("class A {\n    // b\n    int b;\n}\n");
    }

    @Test
    void firstMemberWithJavadocRemoved() {
        considerCode("class A {\n    /**\n     * a\n     */\n    void a() {}\n\n    void b() {}\n}\n");

        members().remove(0);

        assertPrinted("class A {\n    void b() {}\n}\n");
    }

    @Test
    void memberWithCommentRemovedWhenNoEmptyLineSeparatesTheMembers() {
        considerCode("class A {\n    int a;\n    // b\n    int b;\n    int c;\n}\n");

        members().remove(1);

        assertPrinted("class A {\n    int a;\n    int c;\n}\n");
    }

    @Test
    void memberRemovedAfterItsCommentWasSet() {
        considerCode("class A {\n    int a;\n    int b;\n}\n");

        members().get(0).setLineComment(" a");
        members().remove(0);

        assertPrinted("class A {\n    int b;\n}\n");
    }

    @Test
    void firstEnumConstantWithCommentRemoved() {
        considerCode("enum E {\n    // a\n    A,\n    // b\n    B\n}\n");

        cu.getType(0).asEnumDeclaration().getEntries().remove(0);

        assertPrinted("enum E {\n    // b\n    B\n}\n");
    }

    @Test
    void memberInsertedBeforeMemberWithComment() {
        considerCode("class A {\n    /** Doc. */\n    int a;\n}\n");

        members().addFirst(parser.parseBodyDeclaration("int z;"));

        assertPrinted("class A {\n    int z;\n    \n    /** Doc. */\n    int a;\n}\n");
    }

    @Test
    void commentThatFollowsTheOpeningBraceKept() {
        considerCode("class A { // note\n    int a;\n    int b;\n}\n");

        members().remove(0);

        assertPrinted("class A { // note\n    int b;\n}\n");
    }

    // Returns the members of the class
    private NodeList<BodyDeclaration<?>> members() {
        return cu.getType(0).getMembers();
    }

    // Verifies the printed source
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
