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

import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.expr.MethodReferenceExpr;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * The comments of a file that contains nothing else can be removed, and the file can still be changed afterwards.
 */
class Issue5427Test extends AbstractLexicalPreservingTest {

    /**
     * The line of the comment is removed with it, so nothing is left.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                "// old",
                "/* old */",
                "/** old */",
                "/// old",
                "// old\n",
                "// old\r\n",
                "/* old */\n",
                "/* old */ \n",
                "/** old */\n",
                "// old\n  "
            })
    void removeTheOnlyComment(String code) {
        considerCode(code);

        removeFirstComment();

        assertPrinted("");
    }

    /**
     * The file becomes empty with the last removal only.
     */
    @Test
    void removeAllTheComments() {
        considerCode("// a\n// b\n");

        removeFirstComment();
        assertPrinted("// b\n");

        removeFirstComment();
        assertPrinted("");
    }

    /**
     * An empty line is not the one of the comment: it is kept.
     */
    @ParameterizedTest
    @ValueSource(strings = {"// old\n\n", "\n// old\n"})
    void keepAnEmptyLine(String code) {
        considerCode(code);

        removeFirstComment();

        assertPrinted("\n");
    }

    /**
     * The emptied file accepts new declarations.
     */
    @Test
    void addDeclarationsAfterTheRemoval() {
        considerCode("// old\n");

        removeFirstComment();
        cu.addImport("a.B");
        assertPrinted("import a.B;\n");

        cu.addClass("A");
        assertPrinted("import a.B;\n\npublic class A {\n}\n");
    }

    /**
     * The emptied file accepts a new comment, which can be removed too.
     */
    @Test
    void addACommentAfterTheRemoval() {
        considerCode("// old\n");

        removeFirstComment();
        cu.setComment(new LineComment(" new"));
        assertPrinted("// new\n");

        cu.removeComment();
        assertPrinted("");
    }

    /**
     * The file was already empty when it was parsed.
     */
    @Test
    void addThenRemoveACommentInAnEmptyFile() {
        considerCode("");

        cu.setComment(new LineComment(" new"));
        cu.removeComment();

        assertPrinted("");
    }

    /**
     * The syntax model and the source code do not have the same token for "new": a new comment does not compare them.
     */
    @Test
    void addACommentToAConstructorReference() {
        considerCode("class A {\n    Object o = f(B::new);\n}\n");

        cu.findFirst(MethodReferenceExpr.class).get().setBlockComment(" new ");

        assertPrinted("class A {\n    Object o = f(/* new */ B::new);\n}\n");
    }

    /**
     * Removes the first comment of the source code.
     */
    private void removeFirstComment() {
        cu.getAllContainedComments().get(0).remove();
    }

    /**
     * Verifies the printed source code, line separators included.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
