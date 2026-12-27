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

import com.github.javaparser.ast.expr.BooleanLiteralExpr;
import com.github.javaparser.ast.expr.DoubleLiteralExpr;
import com.github.javaparser.ast.expr.LiteralExpr;
import com.github.javaparser.ast.expr.LongLiteralExpr;
import org.junit.jupiter.api.Test;

/**
 * The comment of a long, double or boolean literal can be changed, and the literal is printed as it was written.
 */
class Issue5434Test extends AbstractLexicalPreservingTest {

    // ---- Long literal

    /**
     * The block comment is added in front of the unchanged long.
     */
    @Test
    void addTheBlockCommentOfALong() {
        considerLiteral("1L");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n1L");
    }

    /**
     * The line comment is added in front of the unchanged long.
     */
    @Test
    void addTheLineCommentOfALong() {
        considerLiteral("1L");

        literal().setLineComment(" c");

        assertLiteral("// c\n1L");
    }

    /**
     * The new comment takes the place of the old one.
     */
    @Test
    void replaceTheBlockCommentOfALong() {
        considerLiteral("/* c */ 1L");

        literal().setBlockComment(" d ");

        assertLiteral("/* d */ 1L");
    }

    /**
     * The new line comment takes the place of the old one, on its own line.
     */
    @Test
    void replaceTheLineCommentOfALong() {
        considerLiteral("f(\n        // c\n        1L)");

        literal().setLineComment(" d");

        assertLiteral("f(\n        // d\n        1L)");
    }

    /**
     * Only the block comment is removed.
     */
    @Test
    void removeTheBlockCommentOfALong() {
        considerLiteral("/* c */ 1L");

        literal().removeComment();

        assertLiteral("1L");
    }

    /**
     * Only the line comment is removed, with its line.
     */
    @Test
    void removeTheLineCommentOfALong() {
        considerLiteral("f(\n        // c\n        1L)");

        literal().removeComment();

        assertLiteral("f(\n        1L)");
    }

    /**
     * A hexadecimal long keeps its notation.
     */
    @Test
    void addTheCommentOfAHexadecimalLong() {
        considerLiteral("0x1L");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n0x1L");
    }

    /**
     * The minus sign is not part of the literal, so the comment is added after it.
     */
    @Test
    void addTheCommentOfANegativeLong() {
        considerLiteral("-1L");

        literal().setBlockComment(" c ");

        assertLiteral("-/* c */\n1L");
    }

    /**
     * The value of a long can still be changed after its comment.
     */
    @Test
    void changeTheCommentThenTheValueOfALong() {
        considerLiteral("1L");

        literal().setBlockComment(" c ");
        cu.findFirst(LongLiteralExpr.class).get().setValue("0x2L");

        assertLiteral("/* c */\n0x2L");
    }

    /**
     * The comment of a long created by the code can be changed too.
     */
    @Test
    void addTheCommentOfACreatedLong() {
        considerLiteral("null");

        literal().replace(new LongLiteralExpr("1L"));
        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n1L");
    }

    // ---- Double literal

    /**
     * The comment is added in front of the unchanged double.
     */
    @Test
    void addTheCommentOfADouble() {
        considerLiteral("1.0");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n1.0");
    }

    /**
     * The new comment takes the place of the old one.
     */
    @Test
    void replaceTheCommentOfADouble() {
        considerLiteral("/* c */ 1.0");

        literal().setBlockComment(" d ");

        assertLiteral("/* d */ 1.0");
    }

    /**
     * Only the comment is removed.
     */
    @Test
    void removeTheCommentOfADouble() {
        considerLiteral("/* c */ 1.0");

        literal().removeComment();

        assertLiteral("1.0");
    }

    /**
     * A float is a double literal for the parser, and it keeps its suffix.
     */
    @Test
    void addTheCommentOfAFloat() {
        considerLiteral("1f");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n1f");
    }

    /**
     * A hexadecimal double keeps its notation.
     */
    @Test
    void addTheCommentOfAHexadecimalDouble() {
        considerLiteral("0x1p3");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n0x1p3");
    }

    /**
     * The value of a double can still be changed after its comment, even with another notation.
     */
    @Test
    void changeTheCommentThenTheValueOfADouble() {
        considerLiteral("1.0");

        literal().setBlockComment(" c ");
        cu.findFirst(DoubleLiteralExpr.class).get().setValue("0x1p3");

        assertLiteral("/* c */\n0x1p3");
    }

    // ---- Boolean literal

    /**
     * The comment is added in front of the unchanged "true".
     */
    @Test
    void addTheCommentOfTrue() {
        considerLiteral("true");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\ntrue");
    }

    /**
     * The comment is added in front of the unchanged "false", which has not the same token type as "true".
     */
    @Test
    void addTheCommentOfFalse() {
        considerLiteral("false");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\nfalse");
    }

    /**
     * The new comment takes the place of the old one.
     */
    @Test
    void replaceTheCommentOfABoolean() {
        considerLiteral("/* c */ true");

        literal().setBlockComment(" d ");

        assertLiteral("/* d */ true");
    }

    /**
     * Only the comment is removed.
     */
    @Test
    void removeTheCommentOfABoolean() {
        considerLiteral("/* c */ true");

        literal().removeComment();

        assertLiteral("true");
    }

    /**
     * The new value of a commented boolean is printed, although its token type changes with its value.
     */
    @Test
    void changeTheValueOfACommentedBoolean() {
        considerLiteral("/* c */ true");

        cu.findFirst(BooleanLiteralExpr.class).get().setValue(false);

        assertLiteral("/* c */ false");
    }

    /**
     * The comment of a boolean can still be changed after its value.
     */
    @Test
    void changeTheValueThenTheCommentOfABoolean() {
        considerLiteral("true");

        cu.findFirst(BooleanLiteralExpr.class).get().setValue(false);
        literal().setBlockComment(" c ");

        assertLiteral("/* c */\nfalse");
    }

    /**
     * Considers a class with a field initialized with the given expression.
     */
    private void considerLiteral(String expression) {
        considerCode("class A {\n    Object o = " + expression + ";\n}\n");
    }

    /**
     * Returns the only literal of the source code.
     */
    private LiteralExpr literal() {
        return cu.findFirst(LiteralExpr.class).get();
    }

    /**
     * Verifies the text printed for the initializer of the field, in the unchanged class.
     */
    private void assertLiteral(String expected) {
        assertEqualsStringIgnoringEol(
                "class A {\n    Object o = " + expected + ";\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
