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

package com.github.javaparser.symbolsolver.javaparsermodel.declarations;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ParserConfiguration.LanguageLevel;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.expr.ConditionalExpr;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.List;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.condition.EnabledForJreRange;
import org.junit.jupiter.api.condition.JRE;

/**
 * Two types declared in source code are not the same type only because their source code is the same.
 */
class SourceTypeDeclarationEqualityTest {

    @Test
    void conditionalExpressionOnClassesWithTheSameSourceCode() {
        assertEquals("java.lang.Object", conditionalType("static class C {}", "static class C {}"));
    }

    @Test
    void conditionalExpressionOnInterfacesWithTheSameSourceCode() {
        assertEquals("java.lang.Object", conditionalType("interface C {}", "interface C {}"));
    }

    // Same type as for two enums with different source codes
    @Test
    void conditionalExpressionOnEnumsWithTheSameSourceCode() {
        assertEquals(conditionalType("enum C { X }", "enum C { Y }"), conditionalType("enum C { X }", "enum C { X }"));
    }

    // java.lang.Record does not exist before Java 14
    @Test
    @EnabledForJreRange(min = JRE.JAVA_14)
    void conditionalExpressionOnRecordsWithTheSameSourceCode() {
        assertEquals("java.lang.Record", conditionalType("record C(int x) {}", "record C(int x) {}"));
    }

    @Test
    void classesOfDifferentPackages() {
        assertNotEquals(
                classesNamedC("package p1; class C {}").get(0),
                classesNamedC("package p2; class C {}").get(0));
    }

    @Test
    void sameClassParsedTwice() {
        ResolvedReferenceTypeDeclaration first =
                classesNamedC("package p; class C {}").get(0);
        ResolvedReferenceTypeDeclaration second =
                classesNamedC("package p; class C {}").get(0);

        assertEquals(first, second);
        assertEquals(first.hashCode(), second.hashCode());
    }

    // The two local classes have the same qualified name: A.C
    @Test
    void differentLocalClassesWithTheSameName() {
        List<ResolvedReferenceTypeDeclaration> classes =
                classesNamedC("class A { void m() { class C {} } void n() { class C { int i; } } }");

        assertEquals(classes.get(0).getQualifiedName(), classes.get(1).getQualifiedName());
        assertNotEquals(classes.get(0), classes.get(1));
    }

    /**
     * Returns the type of {@code c ? x : y}, where {@code x} and {@code y} have the types {@code A.C} and {@code B.C},
     * declared with the given source codes.
     */
    private String conditionalType(String declarationInA, String declarationInB) {
        CompilationUnit cu = parse("class A { " + declarationInA + " } class B { " + declarationInB + " } "
                + "class M { Object m(boolean c, A.C x, B.C y) { return c ? x : y; } }");
        return cu.findFirst(ConditionalExpr.class).get().calculateResolvedType().describe();
    }

    /**
     * Returns the resolved declarations of the classes named {@code C}, in the order of the source code.
     */
    private List<ResolvedReferenceTypeDeclaration> classesNamedC(String code) {
        return parse(code)
                .findAll(ClassOrInterfaceDeclaration.class, c -> c.getNameAsString()
                        .equals("C"))
                .stream()
                .map(ClassOrInterfaceDeclaration::resolve)
                .collect(Collectors.toList());
    }

    /**
     * Parses the code with a symbol resolver.
     */
    private CompilationUnit parse(String code) {
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(configuration).parse(code).getResult().get();
    }
}
