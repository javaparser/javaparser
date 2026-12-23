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

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.javadoc.Javadoc;
import com.github.javaparser.javadoc.description.JavadocDescription;
import org.junit.jupiter.api.Test;

/**
 * A Javadoc built in code has no indentation on its following lines. Every line must still be printed with the
 * indentation of the commented member.
 */
class Issue5342Test extends AbstractLexicalPreservingTest {

    @Test
    void javadocReplaced() {
        considerCode("class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment(field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {\n    /**\n     * Doc.\n     * \n     * @since 1\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocAdded() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment(new Javadoc(JavadocDescription.parseText("Doc.")));

        assertEquals("class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocAddedThenReplaced() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setJavadocComment(new Javadoc(JavadocDescription.parseText("Doc.")));

        field.setJavadocComment(new Javadoc(JavadocDescription.parseText("Other.")));

        assertEquals("class A {\n    /**\n     * Other.\n     */\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocAddedThenRemoved() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setJavadocComment(new Javadoc(JavadocDescription.parseText("Doc.")));

        field.removeComment();

        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocReplacedOnNestedMember() {
        considerCode("class A {\n    class B {\n        /**\n         * Doc.\n         */\n        int b;\n    }\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment(field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {\n    class B {\n        /**\n         * Doc.\n         * \n         * @since 1\n"
                        + "         */\n        int b;\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocReplacedOnMemberIndentedWithTabs() {
        considerCode("class A {\n\t/**\n\t * Doc.\n\t */\n\tint a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment(field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {\n\t/**\n\t * Doc.\n\t * \n\t * @since 1\n\t */\n\tint a;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void javadocReplacedWithExplicitIndentation() {
        considerCode("class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment("    ", field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {\n    /**\n     * Doc.\n     * \n     * @since 1\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }
}
