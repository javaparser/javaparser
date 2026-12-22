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

package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * Method calls whose scope has an interface type: the public instance methods of {@code java.lang.Object} are
 * members of every interface (JLS 9.2), so e.g. {@code runnable.hashCode()} resolves, while the protected ones,
 * e.g. {@code runnable.clone()}, do not. Access control (JLS 6.6.2) is not checked, so the protected methods of
 * Object resolve on a class.
 */
class MethodCallInterfaceScopeTest {

    private static final ReflectionTypeSolver TYPE_SOLVER = new ReflectionTypeSolver();

    private static MethodCallExpr parseCall(String code) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(TYPE_SOLVER));
        return new JavaParser(configuration)
                .parse("import java.util.*; " + code)
                .getResult()
                .get()
                .findFirst(MethodCallExpr.class)
                .get();
    }

    @ParameterizedTest
    @ValueSource(
            strings = {
                "class Test { void m(Runnable r) { Object o = r.clone(); } }",
                "class Test { void m(Runnable r) { r.finalize(); } }",
                "class Test { <T extends Runnable> void m(T t) { Object o = t.clone(); } }",
                "class Test { <U extends Runnable, T extends U> void m(T t) { Object o = t.clone(); } }",
                // JLS 4.9: a notional interface is induced; javac reports an access error instead
                "class Test { <T extends Runnable & AutoCloseable> void m(T t) { Object o = t.clone(); } }",
                "class Test { void m(List<? extends Runnable> l) { Object o = l.get(0).clone(); } }",
            })
    void protectedObjectMethodOfInterfaceIsNotResolved(String code) {
        MethodCallExpr call = parseCall(code);

        assertThrows(UnsolvedSymbolException.class, call::resolve);
        assertThrows(UnsolvedSymbolException.class, call::calculateResolvedType);
    }

    @ParameterizedTest
    @ValueSource(
            strings = {
                "class Test { void m(Runnable r) { int h = r.hashCode(); } }",
                "class Test { <T extends Runnable & AutoCloseable> void m(T t) { int h = t.hashCode(); } }",
                "interface Test { default void m() { int h = hashCode(); } }",
            })
    void publicObjectMethodOfInterfaceIsResolved(String code) {
        MethodCallExpr call = parseCall(code);

        assertEquals("java.lang.Object.hashCode()", call.resolve().getQualifiedSignature());
        assertEquals("int", call.calculateResolvedType().describe());
    }

    @ParameterizedTest
    @ValueSource(
            strings = {
                "class Test { void m(Number n) { Object o = n.clone(); } }",
                "class Test { <T> void m(T t) { Object o = t.clone(); } }",
                "class Test { <T extends Number & Runnable> void m(T t) { Object o = t.clone(); } }",
            })
    void protectedObjectMethodOfClassIsResolved(String code) {
        MethodCallExpr call = parseCall(code);

        assertEquals("java.lang.Object.clone()", call.resolve().getQualifiedSignature());
        assertEquals("java.lang.Object", call.calculateResolvedType().describe());
    }

    @Test
    void cloneOfArrayIsResolved() {
        // JLS 10.7: the clone method of an array is public and returns the array type
        MethodCallExpr call = parseCall("class Test { void m(int[] a) { int[] b = a.clone(); } }");

        assertEquals("clone", call.resolve().getName());
        assertEquals("int[]", call.calculateResolvedType().describe());
    }

    @Test
    void objectMethodRedeclaredByInterfaceIsResolved() {
        MethodCallExpr call =
                parseCall("interface Test extends Cloneable { Object clone(); default void m() { this.clone(); } }");

        assertEquals("Test.clone()", call.resolve().getQualifiedSignature());
        assertEquals("java.lang.Object", call.calculateResolvedType().describe());
    }

    @Test
    void objectMethodRedeclaredBySuperinterfaceIsResolved() {
        MethodCallExpr call = parseCall("interface Cloner { Object clone(); } "
                + "interface Test extends Cloner, Runnable { default void m() { this.clone(); } }");

        assertEquals("Cloner.clone()", call.resolve().getQualifiedSignature());
        assertEquals("java.lang.Object", call.calculateResolvedType().describe());
    }

    @ParameterizedTest
    @ValueSource(strings = {"<T extends Runnable & Finalizer>", "<T extends Finalizer & Runnable>"})
    void methodOfAnyInterfaceBoundIsResolvedOverProtectedObjectMethod(String typeParameters) {
        // The first bound finds the protected Object.finalize(), which is not a member of T: the other bound has
        // the applicable method, whatever the order of the bounds.
        MethodCallExpr call = parseCall("interface Finalizer { void finalize(Object... xs); } " + "class Test { "
                + typeParameters + " void m(T t) { t.finalize(); } }");

        assertEquals("Finalizer.finalize(java.lang.Object...)", call.resolve().getQualifiedSignature());
        assertEquals("void", call.calculateResolvedType().describe());
    }
}
