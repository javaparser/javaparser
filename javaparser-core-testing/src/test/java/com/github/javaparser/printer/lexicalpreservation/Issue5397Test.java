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

import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.MarkerAnnotationExpr;
import com.github.javaparser.ast.expr.SimpleName;
import com.github.javaparser.ast.expr.TypePatternExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * The annotations of a type pattern are modifiers of the variable that it declares (JLS 14.30.1, 14.4 and 9.7.4): they
 * belong to the pattern, whatever their place around "final", and a change to the pattern keeps them.
 */
class Issue5397Test extends AbstractLexicalPreservingTest {

    @BeforeEach
    void setLanguageLevel() {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_21);
    }

    // ---- An annotation in front of a modifier

    @Test
    void renameVariable() {
        considerExpression("o instanceof @A final String s");

        pattern().setName("t");

        assertPrinted("o instanceof @A final String t");
    }

    @Test
    void renameVariableOfANestedPattern() {
        considerExpression("o instanceof Box(@A final String s)");

        pattern().setName("t");

        assertPrinted("o instanceof Box(@A final String t)");
    }

    @Test
    void renameType() {
        considerExpression("o instanceof @A final String s");

        pattern().getType().asClassOrInterfaceType().setName("Renamed");

        assertPrinted("o instanceof @A final Renamed s");
    }

    @Test
    void replaceType() {
        considerExpression("o instanceof @A final String s");

        pattern().setType(new ClassOrInterfaceType(null, "Integer"));

        assertPrinted("o instanceof @A final Integer s");
    }

    @Test
    void removeModifier() {
        considerExpression("o instanceof @A final String s");

        pattern().setModifiers(new NodeList<>());

        assertPrinted("o instanceof @A String s");
    }

    @Test
    void removeAnnotation() {
        considerExpression("o instanceof @A final String s");

        pattern().getAnnotation(0).remove();

        assertPrinted("o instanceof final String s");
    }

    @Test
    void removeOneOfSeveralAnnotations() {
        considerExpression("o instanceof @A @B final String s");

        pattern().getAnnotation(0).remove();

        assertPrinted("o instanceof @B final String s");
    }

    @Test
    void replaceAnnotation() {
        considerExpression("o instanceof @A final String s");

        pattern().setAnnotation(0, new MarkerAnnotationExpr("B"));

        assertPrinted("o instanceof @B final String s");
    }

    // ---- The other places of an annotation

    @Test
    void replaceTypeAfterAnAnnotation() {
        considerExpression("o instanceof final @A String s");

        pattern().setType(new ClassOrInterfaceType(null, "Integer"));

        assertPrinted("o instanceof final @A Integer s");
    }

    @Test
    void removeModifierBetweenTwoAnnotations() {
        considerExpression("o instanceof @A final @B String s");

        pattern().setModifiers(new NodeList<>());

        assertPrinted("o instanceof @A @B String s");
    }

    @Test
    void addAnnotationToAPatternWithoutAnnotation() {
        considerExpression("o instanceof String[] s");

        pattern().addAnnotation(new MarkerAnnotationExpr("A"));

        assertPrinted("o instanceof @A String[] s");
    }

    // ---- A pattern declared with "var" (issue 5399)

    @Test
    void prettyPrintAnnotatedVar() {
        considerExpression("o instanceof Box(@A var s)");

        assertEquals("@A var s", pattern().toString());
    }

    @Test
    void renameVariableOfAnAnnotatedVar() {
        considerExpression("o instanceof Box(@A final var s)");

        pattern().setName("t");

        assertPrinted("o instanceof Box(@A final var t)");
    }

    // ---- A pattern built by the caller

    // The caller can still annotate the type itself: the annotation is printed with it
    @Test
    void prettyPrintAnnotationSetOnTheType() {
        ClassOrInterfaceType type = new ClassOrInterfaceType(null, "String");
        type.addAnnotation(new MarkerAnnotationExpr("A"));

        TypePatternExpr pattern =
                new TypePatternExpr(new NodeList<>(Modifier.finalModifier()), type, new SimpleName("s"));

        assertEquals("final @A String s", pattern.toString());
    }

    // ---- Helpers

    // The type pattern of the considered expression
    private TypePatternExpr pattern() {
        return expression.findFirst(TypePatternExpr.class).get();
    }

    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(expression));
    }
}
