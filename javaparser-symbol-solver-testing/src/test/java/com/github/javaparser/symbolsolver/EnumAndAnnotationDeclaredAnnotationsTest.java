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
package com.github.javaparser.symbolsolver;

import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedAnnotationDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.symbolsolver.javassistmodel.JavassistAnnotationDeclaration;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JarTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.io.IOException;
import java.util.Set;
import java.util.stream.Collectors;
import javassist.ClassPool;
import javassist.NotFoundException;
import org.junit.jupiter.api.Test;

class EnumAndAnnotationDeclaredAnnotationsTest extends AbstractSymbolResolutionTest {

    private static Set<String> names(ResolvedReferenceTypeDeclaration declaration) {
        return declaration.getDeclaredAnnotations().stream()
                .map(ResolvedAnnotationDeclaration::getQualifiedName)
                .collect(Collectors.toSet());
    }

    @Test
    void javaParserEnumDeclaredAnnotations() {
        TypeSolver typeSolver = new ReflectionTypeSolver(false);
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(typeSolver));
        CompilationUnit cu = new JavaParser(configuration)
                .parse("@Deprecated enum E { A }")
                .getResult()
                .get();
        ResolvedReferenceTypeDeclaration declaration =
                cu.findFirst(EnumDeclaration.class).get().resolve();
        assertTrue(names(declaration).contains("java.lang.Deprecated"));
    }

    @Test
    void javassistEnumDeclaredAnnotations() throws IOException {
        TypeSolver typeSolver = new CombinedTypeSolver(
                new JarTypeSolver(adaptPath("src/test/resources/test-artifact-1.0.0.jar")), new ReflectionTypeSolver());
        ResolvedReferenceTypeDeclaration declaration = typeSolver.solveType("com.github.javaparser.test.TestEnum");
        assertTrue(names(declaration).contains("com.github.javaparser.test.TestAnnotation"));
    }

    @Test
    void javassistAnnotationDeclaredAnnotations() throws NotFoundException {
        TypeSolver typeSolver = new ReflectionTypeSolver();
        JavassistAnnotationDeclaration override =
                new JavassistAnnotationDeclaration(ClassPool.getDefault().getCtClass("java.lang.Override"), typeSolver);
        assertTrue(names(override).contains("java.lang.annotation.Retention"));
    }
}
