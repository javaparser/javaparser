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
package com.github.javaparser.symbolsolver.reflectionmodel;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.lang.annotation.Inherited;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.util.Set;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;

class ReflectionDeclaredAnnotationsTest {

    @Retention(RetentionPolicy.RUNTIME)
    @interface Ann {}

    @Inherited
    @Retention(RetentionPolicy.RUNTIME)
    @interface Inh {}

    @Ann
    static class AnnotatedClass {}

    @Ann
    interface AnnotatedInterface {}

    @Ann
    enum AnnotatedEnum {
        A
    }

    @Ann
    @interface AnnotatedAnnotation {}

    @Inh
    static class InheritingParent {}

    static class PlainClass {}

    private final TypeSolver typeSolver = new ReflectionTypeSolver(false);

    private void assertDeclaresAnn(ResolvedReferenceTypeDeclaration declaration) {
        Set<String> names = declaration.getDeclaredAnnotations().stream()
                .map(ResolvedAnnotationDeclaration::getQualifiedName)
                .collect(Collectors.toSet());
        assertEquals(1, names.size());
        assertTrue(names.contains(Ann.class.getCanonicalName()));
    }

    @Test
    void classDeclaredAnnotations() {
        assertDeclaresAnn(new ReflectionClassDeclaration(AnnotatedClass.class, typeSolver));
    }

    @Test
    void interfaceDeclaredAnnotations() {
        assertDeclaresAnn(new ReflectionInterfaceDeclaration(AnnotatedInterface.class, typeSolver));
    }

    @Test
    void enumDeclaredAnnotations() {
        assertDeclaresAnn(new ReflectionEnumDeclaration(AnnotatedEnum.class, typeSolver));
    }

    @Test
    void annotationDeclaredAnnotations() {
        assertDeclaresAnn(new ReflectionAnnotationDeclaration(AnnotatedAnnotation.class, typeSolver));
    }

    @Test
    void noDeclaredAnnotations() {
        assertTrue(new ReflectionClassDeclaration(PlainClass.class, typeSolver)
                .getDeclaredAnnotations()
                .isEmpty());
    }

    @Test
    void hasAnnotationInheritedFromReflectionSuperclass() {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(typeSolver));
        CompilationUnit cu = new JavaParser(configuration)
                .parse("class Child extends com.github.javaparser.symbolsolver.reflectionmodel"
                        + ".ReflectionDeclaredAnnotationsTest.InheritingParent {}")
                .getResult()
                .get();
        assertTrue(cu.getClassByName("Child")
                .get()
                .resolve()
                .hasAnnotation(Inh.class.getCanonicalName()));
    }
}
