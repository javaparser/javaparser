/*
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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/*
 * The comment of a member is not part of the concrete syntax model, so removing the member left
 * its comment behind documenting the next member, and inserting a member before a commented
 * member put the new member between the comment and the member it documents.
 */
class Issue5350Test extends AbstractLexicalPreservingTest {

    @ParameterizedTest
    @ValueSource(strings = {"/** Doc. */", "/* Doc. */", "// Doc.", "/// Doc."})
    void commentIsRemovedWithItsMember(String comment) {
        considerCode("class A {\n    " + comment + "\n    int a;\n    int b;\n}\n");

        cu.findFirst(FieldDeclaration.class).get().remove();

        assertEqualsStringIgnoringEol("class A {\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void multiLineMarkdownCommentIsRemovedWithItsMember() {
        considerCode("class A {\n    /// First.\n    /// Second.\n    int a;\n    int b;\n}\n");

        cu.findFirst(FieldDeclaration.class).get().remove();

        assertEqualsStringIgnoringEol("class A {\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentIsRemovedWithAMemberBetweenTwoOthers() {
        considerCode("class A {\n    int x;\n    /** Doc. */\n    int a;\n    int b;\n}\n");

        cu.findAll(FieldDeclaration.class).get(1).remove();

        assertEqualsStringIgnoringEol("class A {\n    int x;\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void orphanCommentInFrontOfTheMembersCommentIsKept() {
        considerCode("class A {\n    /* orphan */\n    /** Doc. */\n    int a;\n    int b;\n}\n");

        cu.findFirst(FieldDeclaration.class).get().remove();

        assertEqualsStringIgnoringEol(
                "class A {\n    /* orphan */\n\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void commentSetInCodeIsRemovedWithItsMember() {
        considerCode("class A {\n    int a;\n    int b;\n}\n");
        FieldDeclaration a = cu.findFirst(FieldDeclaration.class).get();
        a.setJavadocComment("Doc.");
        LexicalPreservingPrinter.print(cu);

        a.remove();

        assertEqualsStringIgnoringEol("class A {\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void memberAddedFirstGoesBeforeTheCommentOfTheFirstMember() {
        considerCode("class A {\n    /** Doc. */\n    int a;\n    int b;\n}\n");

        cu.findFirst(ClassOrInterfaceDeclaration.class)
                .get()
                .getMembers()
                .addFirst(StaticJavaParser.parseBodyDeclaration("int z;").asFieldDeclaration());

        assertEqualsStringIgnoringEol(
                "class A {\n    int z;\n    \n    /** Doc. */\n    int a;\n    int b;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void memberAddedBeforeACommentedMemberGoesBeforeItsComment() {
        considerCode("class A {\n    int x;\n    /** Doc. */\n    int a;\n    int b;\n}\n");
        ClassOrInterfaceDeclaration cls = cu.findFirst(ClassOrInterfaceDeclaration.class).get();

        cls.getMembers()
                .addBefore(
                        StaticJavaParser.parseBodyDeclaration("int z;").asFieldDeclaration(),
                        cls.getMembers().get(1));

        assertEqualsStringIgnoringEol(
                "class A {\n    int x;\n    int z;\n    \n    /** Doc. */\n    int a;\n    int b;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void memberAddedFirstGoesBeforeAMultiLineMarkdownComment() {
        considerCode("class A {\n    /// First.\n    /// Second.\n    int a;\n    int b;\n}\n");

        cu.findFirst(ClassOrInterfaceDeclaration.class)
                .get()
                .getMembers()
                .addFirst(StaticJavaParser.parseBodyDeclaration("int z;").asFieldDeclaration());

        assertEqualsStringIgnoringEol(
                "class A {\n    int z;\n    \n    /// First.\n    /// Second.\n    int a;\n    int b;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }
}
