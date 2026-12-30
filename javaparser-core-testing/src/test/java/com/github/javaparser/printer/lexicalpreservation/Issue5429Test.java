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
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.SimpleName;
import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * A node keeps the indentation of its line when a comment is added in front of it, even when the line starts in the
 * text of an ancestor.
 */
class Issue5429Test extends AbstractLexicalPreservingTest {

    /**
     * The annotation is the first element of the field: its indentation is in the text of the class.
     */
    @Test
    void commentOfTheFirstAnnotation() {
        considerCode("class A {\n    @X(1)\n    int a;\n}\n");

        cu.findFirst(AnnotationExpr.class).get().setLineComment(" new");

        assertPrinted("class A {\n    // new\n    @X(1)\n    int a;\n}\n");
    }

    /**
     * The return type is the first element of the method.
     */
    @Test
    void commentOfAReturnType() {
        considerCode("class A {\n    int m() { }\n}\n");

        returnType().setComment(new LineComment(" new"));

        assertPrinted("class A {\n    // new\n    int m() { }\n}\n");
    }

    /**
     * The rest of the line moves to a new line, with the indentation of the statement.
     */
    @Test
    void commentOfAnOperand() {
        considerCode("class A {\n    void m() {\n        x = a * b;\n    }\n}\n");

        cu.findAll(NameExpr.class).get(2).setLineComment(" new");

        assertPrinted("class A {\n    void m() {\n        x = a * // new\n        b;\n    }\n}\n");
    }

    /**
     * The indentation added with the comment is removed with it.
     */
    @Test
    void addThenRemoveTheComment() {
        considerCode("class A {\n    @X(1)\n    int a;\n}\n");
        AnnotationExpr annotation = cu.findFirst(AnnotationExpr.class).get();

        annotation.setLineComment(" new");
        annotation.removeComment();

        assertPrinted("class A {\n    @X(1)\n    int a;\n}\n");
    }

    /**
     * The end of line and the indentation were added after a parenthesis or a dot: both are removed.
     */
    @ParameterizedTest
    @ValueSource(strings = {"foo(x);", "a.b(x);", "f(a, x);", "y = x;"})
    void addThenRemoveTheCommentOfAName(String statement) {
        String code = "class A {\n    void m() {\n        " + statement + "\n    }\n}\n";
        considerCode(code);

        for (SimpleName name : cu.findAll(SimpleName.class)) {
            name.setLineComment(" new");
            name.removeComment();
        }

        assertPrinted(code);
    }

    /**
     * Every line of the new comment has the indentation of the method.
     */
    @Test
    void replaceTheCommentWithAJavadocCommentOfSeveralLines() {
        considerCode("class A {\n    int m() { }\n}\n");

        returnType().setComment(new LineComment(" old"));
        returnType().setComment(new TraditionalJavadocComment("\n * a\n * b\n "));

        assertPrinted("class A {\n    /**\n     * a\n     * b\n     */\n    int m() { }\n}\n");
    }

    /**
     * No space is in front of the comment: the indentation of the next line is what separates "else" from the statement.
     */
    @Test
    void removeACommentWithoutSpaceInFrontOfIt() {
        considerCode(
                "class A {\n    void m() {\n        if (b) f();\n        else// old\n            g();\n    }\n}\n");

        cu.getAllContainedComments().get(0).remove();

        CompilationUnit expected = parser.parse("class A { void m() { if (b) f(); else g(); } }");
        assertEquals(expected, parser.parse(LexicalPreservingPrinter.print(cu)));
    }

    /**
     * Returns the return type of the only method of the source code.
     */
    private Type returnType() {
        return cu.findFirst(MethodDeclaration.class).get().getType();
    }

    /**
     * Verifies the printed source code, line separators included.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
