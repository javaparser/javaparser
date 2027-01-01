/*
 * Copyright (C) 2013-2026 The JavaParser Team.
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

package com.github.javaparser.symbolsolver;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.ConditionalExpr;
import com.github.javaparser.symbolsolver.resolution.AbstractResolutionTest;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/** The expected types are those computed by javac, one interface being kept when it computes an intersection. */
class Issue5542Test extends AbstractResolutionTest {

    /** Returns the type of the first conditional expression of the given statement. */
    private static String typeOf(String statement) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        CompilationUnit cu = new JavaParser(configuration)
                .parse("import java.io.Serializable;\n"
                        + "import java.util.function.*;\n"
                        + "class Test {\n"
                        + "    <X, Y extends X, N extends Number, M extends Number> void m(\n"
                        + "            boolean c, boolean b, Boolean bool, int i, Integer integer, Object o, Number number,\n"
                        + "            Serializable s, String str, X x, Y y, N n, M m,\n"
                        + "            Supplier<? extends X> xs, Supplier<? extends Integer> integers,\n"
                        + "            Supplier<? extends Boolean> bools) {\n"
                        + "        " + statement + "\n"
                        + "    }\n"
                        + "}")
                .getResult()
                .get();
        return cu.findFirst(ConditionalExpr.class).get().calculateResolvedType().describe();
    }

    @Test
    void booleanWrapperAndObject() {
        assertEquals("java.lang.Object", typeOf("Object r = c ? bool : o;"));
    }

    @Test
    void booleanAndObject() {
        assertEquals("java.lang.Object", typeOf("Object r = c ? b : o;"));
    }

    @Test
    void objectAndTypeVariable() {
        assertEquals("java.lang.Object", typeOf("Object r = c ? o : x;"));
    }

    @Test
    void typeVariableAndBoolean() {
        assertEquals("java.lang.Object", typeOf("Object r = c ? x : b;"));
    }

    @Test
    void typeVariablesWithTheSameBound() {
        assertEquals("java.lang.Number", typeOf("Object r = c ? n : m;"));
    }

    @Test
    void typeVariableAndTheOneItBounds() {
        assertEquals("X", typeOf("Object r = c ? x : y;"));
    }

    @Test
    void typeVariableAndItsBound() {
        assertEquals("X", typeOf("Object r = c ? y : x;"));
    }

    @Test
    void interfaceAndBoolean() {
        assertEquals("java.io.Serializable", typeOf("Object r = c ? s : b;"));
    }

    @Test
    void intAndString() {
        assertEquals("java.io.Serializable", typeOf("Object r = c ? i : str;"));
    }

    @Test
    void numberAndInt() {
        assertEquals("java.lang.Number", typeOf("Object r = c ? number : i;"));
    }

    @Test
    void intAndNull() {
        assertEquals("java.lang.Integer", typeOf("Object r = c ? i : null;"));
    }

    @Test
    void nullAndBoolean() {
        assertEquals("java.lang.Boolean", typeOf("Object r = c ? null : b;"));
    }

    @Test
    void booleanAndBooleanWrapper() {
        assertEquals("boolean", typeOf("Object r = c ? b : bool;"));
    }

    @Test
    void objectAndLambdaParameter() {
        assertEquals("java.lang.Object", typeOf("Function<Boolean, Object> f = p -> c ? o : p;"));
    }

    @Test
    void lambdaParameterAndString() {
        assertEquals("java.lang.String", typeOf("Function<String, Object> f = p -> c ? p : str;"));
    }

    @Test
    void lambdaParameterAndInt() {
        assertEquals("int", typeOf("Function<Integer, Object> f = p -> c ? p : 1;"));
    }

    @Test
    void wildcardAndItsBound() {
        assertEquals("X", typeOf("Object r = c ? xs.get() : x;"));
    }

    @Test
    void wildcardOfANumberAndInt() {
        assertEquals("int", typeOf("Object r = c ? integers.get() : i;"));
    }

    @Test
    void wildcardOfABooleanAndBoolean() {
        assertEquals("boolean", typeOf("Object r = c ? bools.get() : b;"));
    }

    @Test
    void wildcardAndNull() {
        assertEquals("? extends X", typeOf("Object r = c ? xs.get() : null;"));
    }
}
