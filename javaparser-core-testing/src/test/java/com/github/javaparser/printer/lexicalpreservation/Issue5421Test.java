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
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ReceiverParameter;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.expr.Name;
import org.junit.jupiter.api.Test;

/**
 * The qualifier of the name of a receiver parameter is a part of this name (JLS 8.4).
 */
class Issue5421Test extends AbstractLexicalPreservingTest {

    /**
     * The range of a qualified name begins with its qualifier.
     */
    @Test
    void rangeOfAQualifiedName() {
        considerCode("class O { class I { I(O O.this) {} } }");

        assertEquals("O.this", receiver().getName().getTokenRange().get().toString());
    }

    /**
     * The range of a name without qualifier is the one of "this".
     */
    @Test
    void rangeOfANameWithoutQualifier() {
        considerCode("class O { void m(O this) {} }");

        assertEquals("this", receiver().getName().getTokenRange().get().toString());
    }

    /**
     * Without stored tokens there is no range, and the code is still parsed.
     */
    @Test
    void noRangeWithoutStoredTokens() {
        ParserConfiguration configuration = new ParserConfiguration().setStoreTokens(false);

        ParseResult<CompilationUnit> result =
                new JavaParser(configuration).parse("class O { class I { I(O O.this) {} } }");

        assertTrue(result.isSuccessful());
        Name name = result.getResult()
                .get()
                .findFirst(ReceiverParameter.class)
                .get()
                .getName();
        assertEquals("O.this", name.asString());
        assertFalse(name.getTokenRange().isPresent());
    }

    /**
     * The type is changed, the qualified name is kept.
     */
    @Test
    void changingTheType() {
        considerCode("class O { class I { I(O O.this) {} } }");

        receiver().setType(StaticJavaParser.parseType("P"));

        assertPrinted("class O { class I { I(P O.this) {} } }");
    }

    /**
     * The whole name is replaced, not only "this".
     */
    @Test
    void changingTheName() {
        considerCode("class O { class I { I(O O.this) {} } }");

        receiver().setName(new Name(new Name("P"), "this"));

        assertPrinted("class O { class I { I(O P.this) {} } }");
    }

    /**
     * An annotation is added in front of the type.
     */
    @Test
    void addingAnAnnotation() {
        considerCode("class O { class I { I(O O.this) {} } }");

        receiver().addMarkerAnnotation("A");

        assertPrinted("class O { class I { I(@A O O.this) {} } }");
    }

    /**
     * The qualifier is removed with its dot, "this" is kept.
     */
    @Test
    void removingTheQualifier() {
        considerCode("class O { class I { I(O O.this) {} } }");

        receiver().getName().removeQualifier();

        assertPrinted("class O { class I { I(O this) {} } }");
    }

    /**
     * The qualifier is replaced, the dot and "this" are kept.
     */
    @Test
    void changingTheQualifier() {
        considerCode("class O { class I { I(O O.this) {} } }");

        receiver().getName().setQualifier(new Name("P"));

        assertPrinted("class O { class I { I(O P.this) {} } }");
    }

    /**
     * A qualifier is added in front of "this".
     */
    @Test
    void addingAQualifier() {
        considerCode("class O { class I { I(O this) {} } }");

        receiver().getName().setQualifier(new Name("O"));

        assertPrinted("class O { class I { I(O O.this) {} } }");
    }

    /**
     * A line comment is added in front of "this", which goes to the next line.
     */
    @Test
    void addingALineComment() {
        considerCode("class O { void m(O this) {} }");

        receiver().getName().setComment(new LineComment(" c"));

        assertPrinted("class O { void m(O // c\nthis) {} }");
    }

    /** Returns the receiver parameter of the code. */
    private ReceiverParameter receiver() {
        return cu.findFirst(ReceiverParameter.class).get();
    }

    /** Verifies the code printed after the change. */
    private void assertPrinted(String expected) {
        assertEqualsStringIgnoringEol(expected, LexicalPreservingPrinter.print(cu));
    }
}
