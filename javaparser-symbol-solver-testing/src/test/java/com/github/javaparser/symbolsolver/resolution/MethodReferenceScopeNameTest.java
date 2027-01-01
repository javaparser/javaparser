/*
 * Copyright (C) 2015-2016 Federico Tomassetti
 * Copyright (C) 2017-2026 The JavaParser Team.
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
package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/** Whether the scope of a method reference is a type or a variable does not depend on how the variable is named. */
class MethodReferenceScopeNameTest {

    private static final String CLASSES =
            "import java.util.*;" + "import java.util.stream.Stream;" + "class Bar { void add(String s) {} }";

    /** "Bar" ends with the name of the variable. */
    @Test
    void variableNamedLikeTheEndOfItsType() {
        assertCallType("void", "void t(List<String> l, Bar r) { l.forEach(r::add); }");
    }

    /** The name of the variable is unrelated to its type. */
    @Test
    void variableWithAnotherName() {
        assertCallType("void", "void t(List<String> l, Bar x) { l.forEach(x::add); }");
    }

    /** A type stays a type when its name is qualified. */
    @Test
    void qualifiedType() {
        assertCallType(
                "java.util.stream.Stream<java.lang.Integer>",
                "void t(Stream<String> s) { s.map(java.lang.String::length); }");
    }

    /** A type stays a type when it has type arguments. */
    @Test
    void typeWithTypeArguments() {
        assertCallType(
                "java.util.stream.Stream<java.lang.Integer>",
                "void t(Stream<List<String>> s) { s.map(List<String>::size); }");
    }

    /** An array type is never a variable. */
    @Test
    void arrayOfATypeWithTypeArguments() {
        assertCallType(
                "java.util.stream.Stream<java.lang.Integer>",
                "void t(Stream<List<String>[]> s) { s.map(List<String>[]::hashCode); }");
    }

    /** HashMap inherits the type Entry from Map, so the written name is not the one of the declaration. */
    @Test
    void inheritedMemberType() {
        assertCallType(
                "java.util.stream.Stream<java.lang.Integer>",
                "void t(Stream<Map.Entry<String, String>> s) { s.map(HashMap.Entry::hashCode); }");
    }

    /** The facade can be used without a symbol resolver in the parser configuration. */
    @Test
    void withoutSymbolResolver() {
        MethodCallExpr call =
                parseCall(new ParserConfiguration(), "void t(List<String> l, Bar x) { l.forEach(x::add); }");

        assertEquals(
                "void",
                JavaParserFacade.get(new ReflectionTypeSolver()).getType(call).describe());
    }

    /** Checks the type calculated for the only method call in {@code method}. */
    private static void assertCallType(String expectedType, String method) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));

        assertEquals(
                expectedType,
                parseCall(configuration, method).calculateResolvedType().describe());
    }

    /** The only method call in {@code method}. */
    private static MethodCallExpr parseCall(ParserConfiguration configuration, String method) {
        return new JavaParser(configuration)
                .parse(CLASSES + "class Example { " + method + " }")
                .getResult()
                .get()
                .findFirst(MethodCallExpr.class)
                .get();
    }
}
