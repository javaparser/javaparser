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

package com.github.javaparser.symbolsolver.javaparsermodel.declarations;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ParserConfiguration.LanguageLevel;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.RecordDeclaration;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Collection;
import java.util.List;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import org.junit.jupiter.api.Test;

/**
 * getDeclaredMethods() feeds the candidate list of method resolution, whose verdict depends on the order of
 * that list. The order must be the declaration order rather than one derived from identity hash codes.
 */
class DeclaredMethodsOrderTest {

    private static final List<String> NAMES =
            IntStream.range(0, 30).mapToObj(i -> "m" + i).collect(Collectors.toList());

    private static String methods() {
        return NAMES.stream().map(n -> "void " + n + "() {}").collect(Collectors.joining("\n"));
    }

    private static CompilationUnit parse(String code) {
        ParserConfiguration config = new ParserConfiguration()
                .setLanguageLevel(LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(config).parse(code).getResult().get();
    }

    private static void assertDeclarationOrder(Collection<ResolvedMethodDeclaration> declared) {
        assertEquals(
                NAMES,
                declared.stream().map(ResolvedMethodDeclaration::getName).collect(Collectors.toList()));
    }

    @Test
    void classDeclaration() {
        CompilationUnit cu = parse("class A {" + methods() + "}");
        assertDeclarationOrder(
                cu.findFirst(ClassOrInterfaceDeclaration.class).get().resolve().getDeclaredMethods());
    }

    @Test
    void recordDeclaration() {
        CompilationUnit cu = parse("record R() {" + methods() + "}");
        assertDeclarationOrder(
                cu.findFirst(RecordDeclaration.class).get().resolve().getDeclaredMethods());
    }

    @Test
    void anonymousClassDeclaration() {
        CompilationUnit cu = parse("class A { Object o = new Object() {" + methods() + "}; }");
        ObjectCreationExpr creation = cu.findFirst(ObjectCreationExpr.class).get();
        assertDeclarationOrder(new JavaParserAnonymousClassDeclaration(creation, new ReflectionTypeSolver())
                .getDeclaredMethods());
    }
}
