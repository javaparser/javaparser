/*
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

package com.github.javaparser.symbolsolver;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/**
 * An array passed alone in the variadic position must not be widened or boxed component by component the way the
 * grouped scalar arguments of a variable arity call are. Per JLS 15.12.2.4 it is applicable either in the fixed
 * arity form, when it is assignable to the variadic parameter type ({@code double[]} for {@code double...}), or as
 * the single element of a variable arity invocation, when it is assignable to the component type ({@code int[]} is
 * a {@code Serializable}). So {@code m(new int[] {1})} does not match {@code m(double... v)}, but it does match
 * {@code m(java.io.Serializable... v)}.
 *
 * @see <a href="https://github.com/javaparser/javaparser/issues/5146">#5146</a>
 */
class Issue5146Test extends AbstractSymbolResolutionTest {

    private static MethodCallExpr firstCall(String code) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        CompilationUnit cu =
                new JavaParser(configuration).parse(code).getResult().get();
        return cu.findAll(MethodCallExpr.class).stream()
                .filter(call -> call.getNameAsString().equals("m"))
                .findFirst()
                .get();
    }

    private static String singleMethodClass(String parameter, String arguments) {
        return "class X {\n"
                + "    void m(" + parameter + " v) {}\n"
                + "    void t() {\n"
                + "        m(" + arguments + ");\n"
                + "    }\n"
                + "}";
    }

    @Test
    void incompatibleArrayDoesNotMatchVariadicParameterOverOtherOverload() {
        String code = "class X {\n"
                + "    void m(double... v) {}\n"
                + "    void m(Object o) {}\n"
                + "    void t() {\n"
                + "        m(new int[] {1});\n"
                + "    }\n"
                + "}";

        // javac resolves this to m(Object): an int[] is neither a double[] nor a double, so m(double...) is not
        // applicable.
        assertEquals("X.m(java.lang.Object)", firstCall(code).resolve().getQualifiedSignature());
    }

    // With no other overload javac reports a compilation error, so the call must not resolve at all.
    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "double...  | new int[] {1}",
                "Integer... | new int[] {1}",
                "Number...  | new int[] {1}",
                "int...     | new Integer[] {1}",
            })
    void incompatibleArrayDoesNotMatchVariadicParameter(String parameter, String arguments) {
        MethodCallExpr call = firstCall(singleMethodClass(parameter, arguments));
        assertThrows(UnsolvedSymbolException.class, call::resolve);
    }

    // Calls javac accepts, either in the fixed arity form or in the variable arity form.
    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                // single array as the only element of a variable arity invocation (JLS 15.12.2.4)
                "java.io.Serializable... | new int[] {1}      | X.m(java.io.Serializable...)",
                "Cloneable...            | new int[] {1}      | X.m(java.lang.Cloneable...)",
                "int[]...                | new int[] {1}      | X.m(int[]...)",
                "Object...               | new int[] {1}      | X.m(java.lang.Object...)",
                // single array assignable to the variadic parameter type (fixed arity form)
                "double...               | new double[] {1}   | X.m(double...)",
                "String...               | new String[] {\"a\"} | X.m(java.lang.String...)",
                "Object...               | new String[] {\"a\"} | X.m(java.lang.Object...)",
                // grouped scalar arguments, widened or boxed to the component type
                "double...               | 1, 2               | X.m(double...)",
                "Integer...              | 1, 2               | X.m(java.lang.Integer...)",
            })
    void compatibleArgumentsMatchVariadicParameter(String parameter, String arguments, String expected) {
        assertEquals(
                expected,
                firstCall(singleMethodClass(parameter, arguments)).resolve().getQualifiedSignature());
    }

    // A method applicable by strict invocation (JLS 15.12.2.2) wins over one that only takes the array as the single
    // element of a variable arity invocation (JLS 15.12.2.4); a variadic method that takes the array in the fixed
    // arity form still competes on its parameter type.
    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "Cloneable...            | Object | new int[] {1}    | X.m(java.lang.Object)",
                "int[]...                | Object | new int[] {1}    | X.m(java.lang.Object)",
                "java.io.Serializable... | Object | new int[] {1}    | X.m(java.lang.Object)",
                "Object...               | Object | new int[] {1}    | X.m(java.lang.Object)",
                "java.io.Serializable... | int[]  | new int[] {1}    | X.m(int[])",
                "double...               | Object | new double[] {1} | X.m(double...)",
            })
    void fixedArityOverloadIsPreferredOverVariableArityInvocation(
            String variadicParameter, String parameter, String arguments, String expected) {
        String code = "class X {\n"
                + "    void m(" + variadicParameter + " v) {}\n"
                + "    void m(" + parameter + " o) {}\n"
                + "    void t() {\n"
                + "        m(" + arguments + ");\n"
                + "    }\n"
                + "}";
        assertEquals(expected, firstCall(code).resolve().getQualifiedSignature());
    }
}
