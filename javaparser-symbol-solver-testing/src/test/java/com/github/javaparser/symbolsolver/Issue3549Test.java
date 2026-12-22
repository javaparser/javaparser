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
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.MethodReferenceExpr;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Collections;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/**
 * Issue #3549: the clone() method of an array type T[] is a public member of that type, which overrides
 * Object.clone(), throws no checked exception and returns T[] (JLS 10.7). The declaration a call or a method
 * reference resolves to is that method, not Object.clone().
 */
class Issue3549Test {

    private final ReflectionTypeSolver typeSolver = new ReflectionTypeSolver();

    private JavaParser javaParser;

    @BeforeEach
    void setup() {
        JavaParserFacade.clearInstances();
        javaParser = new JavaParser(new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(typeSolver)));
    }

    private CompilationUnit parse(String code) {
        return javaParser
                .parse("import java.util.*; import java.util.function.*; " + code)
                .getResult()
                .get();
    }

    private static void assertArrayClone(String arrayType, ResolvedMethodDeclaration clone) {
        assertEquals("clone", clone.getName());
        assertEquals(arrayType, clone.getReturnType().describe());
        assertEquals(AccessSpecifier.PUBLIC, clone.accessSpecifier());
        assertTrue(clone.getSpecifiedExceptions().isEmpty());
        assertEquals(0, clone.getNumberOfParams());
        // javac invokes it with the erased descriptor of Object.clone(), e.g. [I.clone:()Ljava/lang/Object;
        assertEquals("()Ljava/lang/Object;", clone.toDescriptor());
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "int[]          | int[]",
                "String[]       | java.lang.String[]",
                "int[][]        | int[][]",
                "List<String>[] | java.util.List<java.lang.String>[]",
            })
    void callOnArrayResolvesToCloneOfArrayType(String declaredType, String arrayType) {
        MethodCallExpr call = parse("class Test { void m(" + declaredType + " a) { a.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get();

        assertArrayClone(arrayType, call.resolve());
        assertEquals(arrayType, call.calculateResolvedType().describe());
    }

    @Test
    void callOnArrayOfTypeVariableResolvesToCloneOfArrayType() {
        MethodCallExpr call = parse("class Test { <E> void m(E[] a) { a.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get();

        assertArrayClone("E[]", call.resolve());
    }

    @Test
    void callOnArrayCreationResolvesToCloneOfArrayType() {
        MethodCallExpr call = parse("class Test { void m() { new int[] {}.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get();

        assertArrayClone("int[]", call.resolve());
    }

    @Test
    void usageOfCallOnArrayHasNoCheckedException() {
        MethodCallExpr call = parse("class Test { void m(int[] a) { a.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get();

        MethodUsage usage = JavaParserFacade.get(typeSolver).solveMethodAsUsage(call);

        assertArrayClone("int[]", usage.getDeclaration());
        assertEquals("int[]", usage.returnType().describe());
        assertTrue(usage.exceptionTypes().isEmpty());
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "UnaryOperator<int[]> f = int[]::clone;                          | int[]",
                "Function<String[], Object> f = String[]::clone;                 | java.lang.String[]",
                "void m(int[] a) { Supplier<Object> f = a::clone; }              | int[]",
                "void m(long[][] a) { Supplier<long[][]> f = a::clone; }         | long[][]",
            })
    void methodReferenceOnArrayResolvesToCloneOfArrayType(String member, String arrayType) {
        MethodReferenceExpr reference = parse("class Test { " + member + " }")
                .findFirst(MethodReferenceExpr.class)
                .get();

        assertArrayClone(arrayType, reference.resolve());
    }

    @Test
    void methodReferenceUsageOnArrayHasNoCheckedException() {
        MethodReferenceExpr reference = parse("class Test { void m(int[] a) { Supplier<int[]> f = a::clone; } }")
                .findFirst(MethodReferenceExpr.class)
                .get();

        MethodUsage usage = JavaParserFacade.get(typeSolver).toMethodUsage(reference, Collections.emptyList());

        assertArrayClone("int[]", usage.getDeclaration());
        assertTrue(usage.exceptionTypes().isEmpty());
    }

    @Test
    void cloneOfArrayStillSelectsTheArrayOverload() {
        ObjectCreationExpr creation = parse(
                        "class Foo { Foo(int[] x) {} Foo(Object x) {} void m(int[] a) { new Foo(a.clone()); } }")
                .findFirst(ObjectCreationExpr.class)
                .get();

        assertEquals("Foo.Foo(int[])", creation.resolve().getQualifiedSignature());
    }

    @Test
    void otherMethodsOfObjectOnArrayAreUnchanged() {
        MethodCallExpr call = parse("class Test { void m(int[] a) { a.hashCode(); } }")
                .findFirst(MethodCallExpr.class)
                .get();

        assertEquals("java.lang.Object.hashCode()", call.resolve().getQualifiedSignature());
    }

    @Test
    void cloneOfClassIsUnchanged() {
        ResolvedMethodDeclaration clone = parse("class Test implements Cloneable {"
                        + " protected Test clone() { return this; }"
                        + " void m(Test t) { t.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get()
                .resolve();

        assertEquals("Test.clone()", clone.getQualifiedSignature());
        assertEquals(AccessSpecifier.PROTECTED, clone.accessSpecifier());
    }

    @Test
    void cloneOfObjectIsUnchanged() {
        ResolvedMethodDeclaration clone = parse("class Test { void m(Object o) { o.clone(); } }")
                .findFirst(MethodCallExpr.class)
                .get()
                .resolve();

        assertEquals("java.lang.Object.clone()", clone.getQualifiedSignature());
        assertEquals("java.lang.Object", clone.getReturnType().describe());
        assertEquals(AccessSpecifier.PROTECTED, clone.accessSpecifier());
        assertEquals(1, clone.getNumberOfSpecifiedExceptions());
    }
}
