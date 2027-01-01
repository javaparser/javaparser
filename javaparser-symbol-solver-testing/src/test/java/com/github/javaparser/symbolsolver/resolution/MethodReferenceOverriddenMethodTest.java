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
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.RepeatedTest;

/**
 * A method reference to a method that overrides another one with a more specific return type. The tests are repeated
 * because the result used to depend on the iteration order of a set.
 */
class MethodReferenceOverriddenMethodTest {

    private static final String CLASSES = "import java.util.stream.Stream;"
            + "class Base implements Cloneable { public Base clone() { return null; } }"
            + "class Sub extends Base { public Sub clone() { return null; } }"
            + "class Leaf extends Sub {}";

    /** The overriding method is declared by the scope type. */
    @RepeatedTest(20)
    void methodDeclaredByTheScopeType() {
        assertMapType("java.util.stream.Stream<Sub>", "void t(Stream<Sub> s) { s.map(Sub::clone); }");
    }

    /** The overriding method is itself inherited by the scope type. */
    @RepeatedTest(20)
    void methodInheritedByTheScopeType() {
        assertMapType("java.util.stream.Stream<Sub>", "void t(Stream<Leaf> s) { s.map(Leaf::clone); }");
    }

    /** The scope is a variable, and the type comes from the JDK. */
    @RepeatedTest(20)
    void methodOfAVariable() {
        assertMapType(
                "java.util.stream.Stream<java.lang.StringBuilder>",
                "void t(Stream<String> s, StringBuilder b) { s.map(b::append); }");
    }

    /** Checks the type calculated for the call to {@code map} in {@code method}. */
    private static void assertMapType(String expectedType, String method) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        MethodCallExpr call = new JavaParser(configuration)
                .parse(CLASSES + "class Example { " + method + " }")
                .getResult()
                .get()
                .findFirst(MethodCallExpr.class)
                .get();

        assertEquals(expectedType, call.calculateResolvedType().describe());
    }
}
