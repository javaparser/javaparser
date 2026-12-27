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
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.resolution.MethodAmbiguityException;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/**
 * An overload whose functional interface cannot return what the lambda returns is not applicable (JLS 15.12.2.2 and
 * 15.27.3). Unless stated otherwise, the expected overloads are the ones selected by javac.
 *
 * @see <a href="https://github.com/javaparser/javaparser/issues/5444">Issue 5444</a>
 */
class Issue5444Test {

    private static final String TYPES = "import java.util.*;\n"
            + "interface Message {}\n"
            + "interface MessageSupplier { Message get(); }\n"
            + "interface Supplier<T> { T get(); }\n"
            + "interface IntSup { int get(); }\n"
            + "interface LongSup { long get(); }\n"
            + "interface ByteSup { byte get(); }\n"
            + "interface StrSup { String get(); }\n"
            + "interface ArrSup { int[] get(); }\n"
            + "interface ListSup { List<String> get(); }\n"
            + "interface ToMessage { Message apply(String s); }\n"
            + "interface ToInt { int apply(String s); }\n";

    @Test
    void expressionBody() {
        assertSelected("m(StrSup)", "void m(IntSup a) {}", "void m(StrSup a) {}", "m(() -> \"x\")");
    }

    @Test
    void blockBody() {
        assertSelected(
                "m(StrSup)", "void m(MessageSupplier a) {}", "void m(StrSup a) {}", "m(() -> { return \"x\"; })");
    }

    @Test
    void unboundedWildcard() {
        assertSelected("m(Supplier<?>)", "void m(MessageSupplier a) {}", "void m(Supplier<?> a) {}", "m(() -> \"x\")");
    }

    @Test
    void typeVariableOfTheMethod() {
        assertSelected("m(Supplier<T>)", "<T> void m(Supplier<T> a) {}", "void m(IntSup a) {}", "m(() -> \"x\")");
    }

    @Test
    void explicitlyTypedParameter() {
        assertSelected("m(ToInt)", "void m(ToMessage a) {}", "void m(ToInt a) {}", "m((String s) -> s.length())");
    }

    @Test
    void implicitlyTypedParameterIsNotPertinentToApplicability() {
        // javac reports an ambiguous call as well
        assertAmbiguous("void m(ToMessage a) {}", "void m(ToInt a) {}", "m(s -> s.length())");
    }

    @Test
    void parameterThatIsNotAFunctionalInterface() {
        assertSelected(
                "m(StrSup)",
                "void m(MessageSupplier a) {} void m(Object a) {}",
                "void m(StrSup a) {}",
                "m(() -> \"x\")");
    }

    @Test
    void boxedResult() {
        assertSelected(
                "m(Supplier<java.lang.Integer>)",
                "void m(StrSup a) {}",
                "void m(Supplier<Integer> a) {}",
                "m(() -> 1)");
    }

    @Test
    void unboxedAndWidenedResult() {
        assertSelected("m(LongSup)", "void m(StrSup a) {}", "void m(LongSup a) {}", "m(() -> Integer.valueOf(1))");
    }

    @Test
    void longResultIsNotAnInt() {
        assertSelected("m(LongSup)", "void m(IntSup a) {}", "void m(LongSup a) {}", "m(() -> 1L)");
    }

    @Test
    void intConstantResultCanBeAByte() {
        assertSelected("m(ByteSup)", "void m(ByteSup a) {}", "void m(StrSup a) {}", "m(() -> 1)");
    }

    @Test
    void nullResultIsNotAPrimitive() {
        assertSelected("m(StrSup)", "void m(IntSup a) {}", "void m(StrSup a) {}", "m(() -> null)");
    }

    @Test
    void everyResultIsChecked() {
        assertSelected(
                "m(StrSup)",
                "void m(MessageSupplier a) {}",
                "void m(StrSup a) {}",
                "m(() -> { if (hashCode() > 0) return null; return \"x\"; })");
    }

    @Test
    void arrayResult() {
        assertSelected("m(ArrSup)", "void m(StrSup a) {}", "void m(ArrSup a) {}", "m(() -> new int[0])");
    }

    @Test
    void genericResultInferredFromTheTarget() {
        assertSelected("m(ListSup)", "void m(StrSup a) {}", "void m(ListSup a) {}", "m(() -> Collections.emptyList())");
    }

    @Test
    void voidResult() {
        assertSelected("m(java.lang.Runnable)", "void m(Runnable a) {}", "void m(StrSup a) {}", "m(() -> notifyAll())");
    }

    @Test
    void returnOfANestedLambdaIsIgnored() {
        assertSelected(
                "m(MessageSupplier)",
                "void m(MessageSupplier a) {}",
                "void m(StrSup a) {}",
                "m(() -> { Supplier<String> s = () -> { return \"x\"; }; return new Message() {}; })");
    }

    @Test
    void variadicParameter() {
        assertSelected("m(StrSup...)", "void m(MessageSupplier... a) {}", "void m(StrSup... a) {}", "m(() -> \"x\")");
    }

    @Test
    void lambdaAfterAnotherArgument() {
        assertSelected(
                "m(java.lang.String, StrSup)",
                "void m(String s, MessageSupplier a) {}",
                "void m(String s, StrSup a) {}",
                "m(\"k\", () -> \"x\")");
    }

    @Test
    void unknownResultExcludesNothing() {
        assertAmbiguous("void m(MessageSupplier a) {}", "void m(StrSup a) {}", "m(() -> missing())");
    }

    /**
     * Asserts that the call selects the overload with the expected signature, whatever the order of the overloads.
     */
    private static void assertSelected(String expectedSignature, String overload1, String overload2, String call) {
        assertEquals(expectedSignature, resolve(overload1 + overload2, call));
        assertEquals(expectedSignature, resolve(overload2 + overload1, call));
    }

    /**
     * Asserts that the call is ambiguous, whatever the order of the overloads.
     */
    private static void assertAmbiguous(String overload1, String overload2, String call) {
        assertThrows(MethodAmbiguityException.class, () -> resolve(overload1 + overload2, call));
        assertThrows(MethodAmbiguityException.class, () -> resolve(overload2 + overload1, call));
    }

    /**
     * Resolves the call to {@code m} made from a class declaring the overloads, and returns the selected signature.
     */
    private static String resolve(String overloads, String call) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(configuration)
                .parse(TYPES + "class A { " + overloads + " void test() { " + call + "; } }")
                .getResult()
                .get()
                .findFirst(
                        MethodCallExpr.class,
                        methodCall -> methodCall.getNameAsString().equals("m"))
                .get()
                .resolve()
                .getSignature();
    }
}
