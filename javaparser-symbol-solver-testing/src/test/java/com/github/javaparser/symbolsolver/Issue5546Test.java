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
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotSame;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.AnnotationDeclaration;
import com.github.javaparser.ast.expr.ConditionalExpr;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.symbolsolver.cache.NoCache;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JarTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.io.IOException;
import java.util.Arrays;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * Two declarations of the same type must be equal, even if the type has been solved twice. The type solver has no
 * cache, so each resolution creates a new declaration, as it happens when the garbage collector empties the cache.
 */
class Issue5546Test extends AbstractSymbolResolutionTest {

    private static final String JAR_INTERFACE = "com.github.javaparser.ast.nodeTypes.NodeWithAnnotations";
    private static final String JAR_ENUM = "com.github.javaparser.ast.Modifier";
    private static final String JAR_ANNOTATION = "com.github.javaparser.test.TestAnnotation";
    private static final String JDK_ENUM = "java.util.concurrent.TimeUnit";

    private TypeSolver typeSolver;

    @BeforeEach
    void setup() throws IOException {
        typeSolver = new CombinedTypeSolver(
                e -> false,
                Arrays.asList(
                        new ReflectionTypeSolver(),
                        new JarTypeSolver(adaptPath("src/test/resources/javaparser-core-3.0.0-alpha.2.jar")),
                        new JarTypeSolver(adaptPath("src/test/resources/test-artifact-1.0.0.jar"))),
                NoCache.create());
    }

    @Test
    void sameInterfaceOfAJar() {
        assertSolvedTwiceIsEqual(JAR_INTERFACE);
    }

    @Test
    void sameEnumOfAJar() {
        assertSolvedTwiceIsEqual(JAR_ENUM);
    }

    @Test
    void sameAnnotationOfAJar() {
        assertSolvedTwiceIsEqual(JAR_ANNOTATION);
    }

    @Test
    void sameEnumOfTheJdk() {
        assertSolvedTwiceIsEqual(JDK_ENUM);
    }

    @Test
    void sameAnnotationOfTheSourceCode() {
        AnnotationDeclaration annotation = annotationOf("@interface N {}");

        assertEqualDeclarations(declarationOf(annotation), declarationOf(annotation));
    }

    @Test
    void differentInterfacesOfAJar() {
        assertNotEquals(
                typeSolver.solveType(JAR_INTERFACE),
                typeSolver.solveType("com.github.javaparser.ast.nodeTypes.NodeWithName"));
    }

    @Test
    void differentEnumsOfTheJdk() {
        assertNotEquals(typeSolver.solveType(JDK_ENUM), typeSolver.solveType("java.lang.Thread.State"));
    }

    @Test
    void sameSourceCodeInDifferentPackages() {
        assertNotEquals(
                declarationOf(annotationOf("package p1; @interface N {}")),
                declarationOf(annotationOf("package p2; @interface N {}")));
    }

    @Test
    void conditionalExpressionOnAnInterfaceOfAJar() {
        assertEquals(
                JAR_INTERFACE + "<java.lang.String>",
                conditionalType(JAR_INTERFACE + "<String>", JAR_INTERFACE + "<String>"));
    }

    @Test
    void conditionalExpressionOnListsOfAnEnumOfAJar() {
        assertEquals(
                "java.util.List<" + JAR_ENUM + ">",
                conditionalType("java.util.List<" + JAR_ENUM + ">", "java.util.ArrayList<" + JAR_ENUM + ">"));
    }

    @Test
    void conditionalExpressionOnListsOfAnEnumOfTheJdk() {
        assertEquals(
                "java.util.List<" + JDK_ENUM + ">",
                conditionalType("java.util.List<" + JDK_ENUM + ">", "java.util.ArrayList<" + JDK_ENUM + ">"));
    }

    // The list is the second operand: the type of the first one is returned when the computation fails
    @Test
    void conditionalExpressionOnListsOfAnAnnotationOfAJar() {
        assertEquals(
                "java.util.List<" + JAR_ANNOTATION + ">",
                conditionalType(
                        "java.util.ArrayList<" + JAR_ANNOTATION + ">", "java.util.List<" + JAR_ANNOTATION + ">"));
    }

    // The list is the second operand: the type of the first one is returned when the computation fails
    @Test
    void conditionalExpressionOnListsOfAnAnnotationOfTheSourceCode() {
        assertEquals("java.util.List<N>", conditionalType("java.util.ArrayList<N>", "java.util.List<N>"));
    }

    /**
     * Checks that the two declarations given by a type solved twice are equal.
     */
    private void assertSolvedTwiceIsEqual(String typeName) {
        assertEqualDeclarations(typeSolver.solveType(typeName), typeSolver.solveType(typeName));
    }

    /**
     * Checks that two distinct declarations are equal and have the same hash code.
     */
    private void assertEqualDeclarations(
            ResolvedReferenceTypeDeclaration first, ResolvedReferenceTypeDeclaration second) {
        assertNotSame(first, second);
        assertEquals(first, second);
        assertEquals(first.hashCode(), second.hashCode());
    }

    /**
     * Returns the type of {@code c ? x : y}, where {@code x} and {@code y} have the given types.
     * The annotation {@code N} is declared in the same source code.
     */
    private String conditionalType(String thenType, String elseType) {
        CompilationUnit cu = parse("@interface N {} class A { Object m(boolean c, " + thenType + " x, " + elseType
                + " y) { return c ? x : y; } }");
        return cu.findFirst(ConditionalExpr.class).get().calculateResolvedType().describe();
    }

    /**
     * Returns the first annotation declared in the code.
     */
    private AnnotationDeclaration annotationOf(String code) {
        return parse(code).findFirst(AnnotationDeclaration.class).get();
    }

    /**
     * Returns a new resolved declaration of the annotation.
     */
    private ResolvedReferenceTypeDeclaration declarationOf(AnnotationDeclaration annotation) {
        return new JavaSymbolSolver(typeSolver).toTypeDeclaration(annotation);
    }

    /**
     * Parses the code with a symbol resolver based on the type solver.
     */
    private CompilationUnit parse(String code) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(typeSolver));
        return new JavaParser(configuration).parse(code).getResult().get();
    }
}
