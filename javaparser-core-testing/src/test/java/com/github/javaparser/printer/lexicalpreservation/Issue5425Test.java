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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertFalse;

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.expr.MarkerAnnotationExpr;
import org.junit.jupiter.api.Test;

/**
 * The name of a marker annotation is a node, as in the other annotations, so the annotation can be changed.
 */
class Issue5425Test extends AbstractLexicalPreservingTest {

    // ---- Comment of the annotation

    /**
     * The comment is added in front of the annotation.
     */
    @Test
    void addAComment() {
        considerCode("@Deprecated\nclass A {}\n");

        annotation().setLineComment(" new");

        assertPrinted("// new\n@Deprecated\nclass A {}\n");
    }

    /**
     * A qualified name is one node too.
     */
    @Test
    void addACommentToAQualifiedAnnotation() {
        considerCode("@java.lang.Deprecated\nclass A {}\n");

        annotation().setLineComment(" new");

        assertPrinted("// new\n@java.lang.Deprecated\nclass A {}\n");
    }

    /**
     * The new comment takes the place of the old one.
     */
    @Test
    void replaceTheCommentOnAField() {
        considerCode("class A {\n    @Deprecated // old\n    int a;\n}\n");

        annotation().setLineComment(" new");

        assertPrinted("class A {\n    @Deprecated // new\n    int a;\n}\n");
    }

    /**
     * The comment of the annotation of a method is replaced in the same way.
     */
    @Test
    void replaceTheCommentOnAMethod() {
        considerCode("class A {\n    @Deprecated // old\n    void m() {}\n}\n");

        annotation().setLineComment(" new");

        assertPrinted("class A {\n    @Deprecated // new\n    void m() {}\n}\n");
    }

    /**
     * The comment of the annotation of a parameter is replaced in the same way.
     */
    @Test
    void replaceTheCommentOnAParameter() {
        considerCode("class A {\n    void m(@Deprecated // old\n            int p) {}\n}\n");

        annotation().setLineComment(" new");

        assertPrinted("class A {\n    void m(@Deprecated // new\n            int p) {}\n}\n");
    }

    /**
     * The comment written in the source code is removed. The layout of the rest of the line is not verified here.
     */
    @Test
    void removeTheComment() {
        considerCode("class A {\n    @Deprecated // old\n    int a;\n}\n");

        annotation().removeComment();

        assertFalse(LexicalPreservingPrinter.print(cu).contains("old"));
    }

    /**
     * The source code is unchanged when the added comment is removed.
     */
    @Test
    void removeAnAddedComment() {
        considerCode("@Deprecated\nclass A {}\n");
        annotation().setLineComment(" new");

        annotation().removeComment();

        assertPrinted("@Deprecated\nclass A {}\n");
    }

    // ---- Name of the annotation

    /**
     * The comment of the annotation is kept when the annotation is renamed.
     */
    @Test
    void renameACommentedAnnotation() {
        considerCode("class A {\n    @Deprecated // old\n    int a;\n}\n");

        annotation().setName("p.Y");

        assertPrinted("class A {\n    @p.Y // old\n    int a;\n}\n");
    }

    /**
     * The name of an annotation created by code is a node too, so a change of its identifier is printed.
     */
    @Test
    void changeTheIdentifierOfAnAddedAnnotation() {
        considerCode("class A {\n    int a;\n}\n");
        cu.findFirst(FieldDeclaration.class).get().addMarkerAnnotation("X");

        annotation().getName().setIdentifier("Y");

        assertPrinted("class A {\n    @Y\n    int a;\n}\n");
    }

    /**
     * Returns the only marker annotation of the source code.
     */
    private MarkerAnnotationExpr annotation() {
        return cu.findFirst(MarkerAnnotationExpr.class).get();
    }

    /**
     * Verifies the text printed for the whole source code.
     */
    private void assertPrinted(String expected) {
        assertEqualsStringIgnoringEol(expected, LexicalPreservingPrinter.print(cu));
    }
}
