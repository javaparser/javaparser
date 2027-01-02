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

package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * Calls to methods whose variadic parameter is a parameterized type mentioning a type variable, such as
 * {@code <T> List<T> cat(List<T>... lists)}. The expected methods and types are those selected by javac.
 */
class VariadicParameterizedTypeResolutionTest extends AbstractResolutionTest {

    private static final String DECLARATIONS = "static <T> List<T> cat(List<T>... l) { return null; }"
            + "static <T> List<T> prefixed(T t, List<T>... l) { return null; }"
            + "static <T extends Number> List<T> numbers(List<T>... l) { return null; }"
            + "static <K, V> Map<K, V> merge(Map<K, V>... m) { return null; }"
            + "static <T> List<T> named(String name, List<T>... l) { return null; }"
            + "static <E> List<E> of(E a) { return null; }"
            + "static <E> List<E> of(E a, E b) { return null; }"
            + "static <E> List<E> of(E... a) { return null; }"
            + "static <T> String lower(List<? super T>... l) { return null; }"
            + "static Integer lower(Object... o) { return null; }"
            + "static <T> String same(Map<T, T>... m) { return null; }"
            + "static Integer same(Object... o) { return null; }"
            + "static <T> String strings(List<String> s, List<T>... l) { return null; }"
            + "static Integer strings(Object... o) { return null; }"
            + "static <T> String overloaded(List<T>... l) { return null; }"
            + "static Integer overloaded(Object... o) { return null; }"
            + "static <T> String fixed(List<T>... l) { return null; }"
            + "static <T> Integer fixed(List<T> l) { return null; }"
            + "static <T extends Comparable<T>> String bounded(List<T>... l) { return null; }"
            + "static Integer bounded(Object... o) { return null; }"
            + "static <T, V extends T> String related(Map<T, V>... m) { return null; }"
            + "static Integer related(Object... o) { return null; }"
            + "static <T> String keyed(Class<T> c, List<T>... l) { return null; }"
            + "static Integer keyed(Object... o) { return null; }"
            + "static <T> String sorted(Comparator<? super T> c, List<T>... l) { return null; }"
            + "static Integer sorted(Object... o) { return null; }"
            + "static <T> String pair(List<T>... l) { return null; }"
            + "static Integer pair(Object a, Object b) { return null; }"
            + "static <T> String nulls(List<T>... l) { return null; }"
            + "static Integer nulls(Object a, Object... o) { return null; }"
            + "static class Box<C> {"
            + "<T extends C> String sub(List<T>... l) { return null; }"
            + "Integer sub(Object... o) { return null; }"
            + "<T> String first(List<C> c, List<T>... l) { return null; }"
            + "Integer first(Object... o) { return null; }"
            + "String member(List<C>... l) { return null; }"
            + "Integer member(Object... o) { return null; } }";

    /** The same declarations, seen through reflection. */
    @SuppressWarnings({"unchecked", "unused"})
    public static class Compiled {
        public static <T> List<T> cat(List<T>... l) {
            return null;
        }

        public static <K, V> Map<K, V> merge(Map<K, V>... m) {
            return null;
        }

        public static <T> String keyed(Class<T> c, List<T>... l) {
            return null;
        }

        public static Integer keyed(Object... o) {
            return null;
        }

        public static <T> String same(Map<T, T>... m) {
            return null;
        }

        public static Integer same(Object... o) {
            return null;
        }
    }

    private MethodCallExpr parseCall(String call) {
        return parseCall(call, "");
    }

    private MethodCallExpr parseCall(String call, String additionalParameter) {
        String code = "import java.util.*; class A {" + DECLARATIONS
                + "<T, U> void test(List<T> t, List<U> u, ArrayList<U> au, List<? extends Number> w, List<String> s,"
                + " ArrayList<String> as, Map<T, U> tu, Map<String, String> ss,"
                + " List<Integer> i, List<Object> o, List raw, List<String>[] array, Box<String> box, Map<T, Integer> tm,"
                + " Comparator<U> cu, Comparator<? super T> ct, Class<T> kt,"
                + " Map<String, Integer> m" + additionalParameter + ") { " + call + "; } }";
        return JavaParserAdapter.of(createParserWithResolver(new ReflectionTypeSolver(false)))
                .parse(code)
                .findFirst(ExpressionStmt.class)
                .get()
                .getExpression()
                .asMethodCallExpr();
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "cat(s)              | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "cat(s, s)           | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "cat(as, s, s)       | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "cat(array)          | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "A.cat(s)            | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "A.cat(array)        | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "A.cat(s, s)         | cat(java.util.List<T>...)              | java.util.List<java.lang.String>",
                "prefixed(\"\", s, s) | prefixed(T, java.util.List<T>...)     | java.util.List<java.lang.String>",
                "cat(t, t)           | cat(java.util.List<T>...)              | java.util.List<T>",
                "cat(u, au)          | cat(java.util.List<T>...)              | java.util.List<U>",
                "cat(au, u)          | cat(java.util.List<T>...)              | java.util.List<U>",
                "named(\"\", s, s)    | named(java.lang.String, java.util.List<T>...) | java.util.List<java.lang.String>",
                "numbers(i, i)       | numbers(java.util.List<T>...)          | java.util.List<java.lang.Integer>",
                "merge(m)            | merge(java.util.Map<K, V>...)          | java.util.Map<java.lang.String, java.lang.Integer>",
                "merge(m, m)         | merge(java.util.Map<K, V>...)          | java.util.Map<java.lang.String, java.lang.Integer>",
                "overloaded(s, s)    | overloaded(java.util.List<T>...)       | java.lang.String",
                "fixed(s, s)         | fixed(java.util.List<T>...)            | java.lang.String",
            })
    void resolvesCallWithInferredTypeArguments(String call, String signature, String type) {
        MethodCallExpr expr = parseCall(call);
        assertEquals(signature, expr.resolve().getSignature());
        assertEquals(type, expr.calculateResolvedType().describe());
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "cat(s, s)           | java.util.List<java.lang.String>",
                "merge(m, m)         | java.util.Map<java.lang.String, java.lang.Integer>",
            })
    void resolvesCallToCompiledMethod(String call, String type) {
        MethodCallExpr expr = parseCall(Compiled.class.getCanonicalName() + "." + call);
        assertEquals(type, expr.calculateResolvedType().describe());
    }

    @ParameterizedTest
    @ValueSource(
            strings = {
                "cat(s, i)",
                "cat(s, o)",
                "cat(o, s)",
                "cat(t, u)",
                "prefixed(\"\", i, i)",
                "numbers(s)",
                "numbers(s, s)"
            })
    void rejectsArgumentsWithoutCommonTypeArguments(String call) {
        assertThrows(UnsolvedSymbolException.class, () -> parseCall(call).resolve());
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "overloaded(s, i) | overloaded(java.lang.Object...)",
                "overloaded(s, o) | overloaded(java.lang.Object...)",
                "overloaded(w, w) | overloaded(java.lang.Object...)",
                "overloaded(t, u) | overloaded(java.lang.Object...)",
                "bounded(s, s)    | bounded(java.util.List<T>...)",
                "bounded(t, t)    | bounded(java.lang.Object...)",
                "bounded(u, u)    | bounded(java.lang.Object...)",
                "related(ss, ss)  | related(java.util.Map<T, V>...)",
                "related(tm, tm)  | related(java.lang.Object...)",
                "keyed(String.class, s, s)  | keyed(java.lang.Class<T>, java.util.List<T>...)",
                "keyed(String.class, t, t)  | keyed(java.lang.Object...)",
                "keyed(Integer.class, u, u) | keyed(java.lang.Object...)",
                "sorted(cu, s, s) | sorted(java.lang.Object...)",
                "sorted(ct, s, s) | sorted(java.lang.Object...)",
                "lower(s, s)      | lower(java.util.List<? super T>...)",
                "lower(u, s)      | lower(java.lang.Object...)",
                "lower(s, u)      | lower(java.lang.Object...)",
                "same(tu, tu)     | same(java.lang.Object...)",
                "strings(u, s)    | strings(java.lang.Object...)",
                "box.first(i, s)  | first(java.lang.Object...)",
                "nulls(s, null)   | nulls(java.lang.Object, java.lang.Object...)",
                "pair(s, null)    | pair(java.lang.Object, java.lang.Object)",
                "box.sub(i, i)    | sub(java.lang.Object...)",
                "box.member(i)    | member(java.lang.Object...)",
                "box.member(i, i) | member(java.lang.Object...)",
                "fixed(s)         | fixed(java.util.List<T>)",
                "cat(raw)         | cat(java.util.List<T>...)",
                "cat()            | cat(java.util.List<T>...)",
            })
    void keepsTheOtherCandidatesAndForms(String call, String signature) {
        assertEquals(signature, parseCall(call).resolve().getSignature());
    }

    /** See <a href="https://github.com/javaparser/javaparser/issues/5534">issue 5534</a>. */
    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "of(1, null)         | of(E, E)    | java.util.List<java.lang.Integer>",
                "of(1, 1, null)      | of(E...)    | java.util.List<java.lang.Integer>",
            })
    void resolvesCallWithNullAfterTheVariadicParameter(String call, String signature, String type) {
        MethodCallExpr expr = parseCall(call);
        assertEquals(signature, expr.resolve().getSignature());
        assertEquals(type, expr.calculateResolvedType().describe());
    }

    @ParameterizedTest
    @ValueSource(strings = {"A.sorted(ct, s, s)", "Compiled.keyed(kt, s, s)", "Compiled.same(tu, tu)"})
    void doesNotNeedTheParameterTypesOfTheCaller(String call) {
        String qualifiedCall = call.replace("Compiled", Compiled.class.getCanonicalName());
        MethodCallExpr expr = parseCall(qualifiedCall, ", Unknown unknown");
        assertEquals(
                expr.getNameAsString() + "(java.lang.Object...)", expr.resolve().getSignature());
        assertEquals("java.lang.Integer", expr.calculateResolvedType().describe());
    }
}
