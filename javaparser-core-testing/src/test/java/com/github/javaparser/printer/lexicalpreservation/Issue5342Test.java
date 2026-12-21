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

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.javadoc.Javadoc;
import com.github.javaparser.javadoc.description.JavadocDescription;
import org.junit.jupiter.api.Test;

/**
 * A Javadoc set with setJavadocComment(Javadoc) is built without indentation, so its following lines must still be
 * printed with the indentation of the commented member.
 */
class Issue5342Test {

    @Test
    void javadocReplacedOnIndentedMemberKeepsIndentation() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n");
        LexicalPreservingPrinter.setup(cu);

        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setJavadocComment(field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {\n    /**\n     * Doc.\n     * \n     * @since 1\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu).replace("\r\n", "\n"));
    }

    @Test
    void javadocAddedToIndentedMemberIsIndented() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    int a;\n}\n");
        LexicalPreservingPrinter.setup(cu);

        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setJavadocComment(new Javadoc(JavadocDescription.parseText("Doc.")));

        assertEquals(
                "class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu).replace("\r\n", "\n"));
    }

    @Test
    void javadocSetWithExplicitIndentationIsNotIndentedTwice() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    int a;\n}\n");
        LexicalPreservingPrinter.setup(cu);

        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setJavadocComment("    ", new Javadoc(JavadocDescription.parseText("Doc.")));

        assertEquals(
                "class A {\n    /**\n     * Doc.\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu).replace("\r\n", "\n"));
    }

    @Test
    void blockCommentAddedToIndentedMemberIsIndented() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    int a;\n}\n");
        LexicalPreservingPrinter.setup(cu);

        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setComment(new BlockComment("\n * Doc.\n "));

        assertEquals(
                "class A {\n    /*\n     * Doc.\n     */\n    int a;\n}\n",
                LexicalPreservingPrinter.print(cu).replace("\r\n", "\n"));
    }
}
