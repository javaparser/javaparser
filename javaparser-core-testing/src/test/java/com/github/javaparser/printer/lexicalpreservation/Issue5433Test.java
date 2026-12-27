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

import com.github.javaparser.ParserConfiguration.LanguageLevel;
import com.github.javaparser.ast.expr.CharLiteralExpr;
import com.github.javaparser.ast.expr.LiteralExpr;
import com.github.javaparser.ast.expr.StringLiteralExpr;
import com.github.javaparser.ast.expr.TextBlockLiteralExpr;
import org.junit.jupiter.api.Test;

/**
 * The value of a literal is kept when its comment changes.
 */
class Issue5433Test extends AbstractLexicalPreservingTest {

    // ---- String literal

    /**
     * The comment is added in front of the unchanged string.
     */
    @Test
    void addTheCommentOfAString() {
        considerLiteral("\"a\"");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n\"a\"");
    }

    /**
     * The new comment takes the place of the old one, not the place of the string.
     */
    @Test
    void replaceTheCommentOfAString() {
        considerLiteral("/* c */ \"a\"");

        literal().setBlockComment(" d ");

        assertLiteral("/* d */ \"a\"");
    }

    /**
     * Only the comment is removed.
     */
    @Test
    void removeTheCommentOfAString() {
        considerLiteral("/* c */ \"a\"");

        literal().removeComment();

        assertLiteral("\"a\"");
    }

    /**
     * The new value of a commented string is printed.
     */
    @Test
    void changeTheValueOfACommentedString() {
        considerLiteral("/* c */ \"a\"");

        cu.findFirst(StringLiteralExpr.class).get().setValue("b");

        assertLiteral("/* c */ \"b\"");
    }

    // ---- Character literal

    /**
     * The comment is added in front of the unchanged character.
     */
    @Test
    void addTheCommentOfACharacter() {
        considerLiteral("'a'");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n'a'");
    }

    /**
     * Only the comment is removed.
     */
    @Test
    void removeTheCommentOfACharacter() {
        considerLiteral("/* c */ 'a'");

        literal().removeComment();

        assertLiteral("'a'");
    }

    /**
     * The new value of a commented character is printed.
     */
    @Test
    void changeTheValueOfACommentedCharacter() {
        considerLiteral("/* c */ 'a'");

        cu.findFirst(CharLiteralExpr.class).get().setValue("b");

        assertLiteral("/* c */ 'b'");
    }

    // ---- Text block

    /**
     * The comment is added in front of the unchanged text block.
     */
    @Test
    void addTheCommentOfATextBlock() {
        considerLiteral("\"\"\"\n        a\n        \"\"\"");

        literal().setBlockComment(" c ");

        assertLiteral("/* c */\n\"\"\"\n        a\n        \"\"\"");
    }

    /**
     * Only the comment is removed.
     */
    @Test
    void removeTheCommentOfATextBlock() {
        considerLiteral("/* c */ \"\"\"\n        a\n        \"\"\"");

        literal().removeComment();

        assertLiteral("\"\"\"\n        a\n        \"\"\"");
    }

    /**
     * The new value of a commented text block is printed.
     */
    @Test
    void changeTheValueOfACommentedTextBlock() {
        considerLiteral("/* c */ \"\"\"\n        a\n        \"\"\"");

        cu.findFirst(TextBlockLiteralExpr.class).get().setValue("b\n");

        assertLiteral("/* c */ \"\"\"\nb\n\"\"\"");
    }

    /**
     * Considers a class with a field initialized with the given literal.
     */
    private void considerLiteral(String literal) {
        parser.getParserConfiguration().setLanguageLevel(LanguageLevel.JAVA_17);
        considerCode("class A {\n    Object o = " + literal + ";\n}\n");
    }

    /**
     * Returns the only literal of the source code.
     */
    private LiteralExpr literal() {
        return cu.findFirst(LiteralExpr.class).get();
    }

    /**
     * Verifies the text printed for the literal and its comment, in the unchanged class.
     */
    private void assertLiteral(String expected) {
        assertEqualsStringIgnoringEol(
                "class A {\n    Object o = " + expected + ";\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
