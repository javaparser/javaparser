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
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/**
 * A return statement applies to the innermost enclosing constructor, method or lambda (JLS 14.17), so one that belongs
 * to a lambda or a class declared in the body of a lambda says nothing about what the outer lambda returns (JLS
 * 15.27.2). The expected overloads are the ones selected by javac.
 *
 * @see <a href="https://github.com/javaparser/javaparser/issues/5508">Issue 5508</a>
 */
class Issue5508Test {

    private static final String CONSUMER = "Example.m(java.util.function.Consumer<java.lang.String>)";
    private static final String FUNCTION =
            "Example.m(java.util.function.Function<java.lang.String, java.lang.Integer>)";

    @Test
    void callWithoutOverload() {
        CompilationUnit cu = parse("void run(List<String> list) {"
                + " list.forEach(s -> { Supplier<Integer> length = () -> { return s.length(); }; }); }");

        assertEquals(
                "java.lang.Iterable.forEach(java.util.function.Consumer<? super T>)", resolvedSignature(cu, "forEach"));
        assertEquals("java.lang.String.length()", resolvedSignature(cu, "length"));
    }

    @Test
    void returnOfNestedLambda() {
        assertSelected(CONSUMER, "Supplier<String> r = () -> { return \"a\"; };");
    }

    @Test
    void returnOfAnonymousClassMethod() {
        assertSelected(CONSUMER, "Object o = new Object() { public String toString() { return \"a\"; } };");
    }

    @Test
    void returnOfLocalClassMethod() {
        assertSelected(CONSUMER, "class A { int f() { return 1; } }");
    }

    @Test
    void ownReturnAfterReturnOfNestedLambda() {
        assertSelected(FUNCTION, "Runnable r = () -> { return; }; return 1;");
    }

    @Test
    void ownReturnAfterReturnOfAnonymousClassMethod() {
        assertSelected(FUNCTION, "Runnable r = new Runnable() { public void run() { return; } }; return 1;");
    }

    @Test
    void ownReturnAfterReturnOfLocalClassMethod() {
        assertSelected(FUNCTION, "class A { void f() { return; } } return 1;");
    }

    @Test
    void ownReturnAfterReturnOfLocalClassConstructor() {
        assertSelected(FUNCTION, "class A { A() { return; } } return 1;");
    }

    @Test
    void ownReturnWithoutValueAfterReturnOfNestedLambda() {
        assertSelected(CONSUMER, "Supplier<String> r = () -> { return \"a\"; }; return;");
    }

    @Test
    void ownReturnInNestedBlock() {
        assertSelected(FUNCTION, "Runnable r = () -> { return; }; if (s.isEmpty()) { return 1; } return 2;");
    }

    @Test
    void onlyOwnReturnWithValue() {
        assertSelected(FUNCTION, "return 1;");
    }

    @Test
    void onlyOwnReturnWithoutValue() {
        assertSelected(CONSUMER, "return;");
    }

    @Test
    void noReturn() {
        assertSelected(CONSUMER, "");
    }

    @Test
    void typeOfCallWithReturnOfNestedLambda() {
        assertInteger("Supplier<String> r = () -> { return \"a\"; }; return 1;");
    }

    @Test
    void typeOfCallWithReturnWithoutValueOfNestedLambda() {
        assertInteger("Runnable r = () -> { return; }; return 1;");
    }

    @Test
    void typeOfCallWithReturnOfLocalClassConstructor() {
        assertInteger("class A { A() { return; } } return 1;");
    }

    /**
     * Checks the overload selected for a call whose argument is a lambda with the given statements as its body.
     */
    private static void assertSelected(String expectedSignature, String lambdaBody) {
        CompilationUnit cu = parse("void m(Consumer<String> c) {} void m(Function<String, Integer> f) {}"
                + " void run() { m(s -> { " + lambdaBody + " }); }");

        assertEquals(expectedSignature, resolvedSignature(cu, "m"));
    }

    /**
     * Checks that a call whose type is the one returned by its lambda argument has the type Integer, when the given
     * statements are the body of the lambda.
     */
    private static void assertInteger(String lambdaBody) {
        CompilationUnit cu = parse("<R> R apply(Function<String, R> f) { return null; }" + " void run() { apply(s -> { "
                + lambdaBody + " }).intValue(); }");

        assertEquals("java.lang.Integer.intValue()", resolvedSignature(cu, "intValue"));
    }

    /**
     * Parses a class with the given members.
     */
    private static CompilationUnit parse(String members) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(configuration)
                .parse("import java.util.*; import java.util.function.*; class Example { " + members + " }")
                .getResult()
                .get();
    }

    /**
     * Returns the qualified signature of the method that the first call with the given name is resolved to.
     */
    private static String resolvedSignature(CompilationUnit cu, String methodName) {
        return cu.findFirst(MethodCallExpr.class, call -> call.getNameAsString().equals(methodName))
                .get()
                .resolve()
                .getQualifiedSignature();
    }
}
