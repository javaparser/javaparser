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

package com.github.javaparser.ast.type;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.resolution.Context;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFactory;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Arrays;
import java.util.stream.Collectors;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

class ClassOrInterfaceTypeTest {

    private static final ParserConfiguration PARSER_CONFIGURATION = new ParserConfiguration();

    @BeforeAll
    public static void setup() {
        ReflectionTypeSolver reflectionTypeSolver = new ReflectionTypeSolver();
        JavaSymbolSolver javaSymbolSolver = new JavaSymbolSolver(reflectionTypeSolver);
        PARSER_CONFIGURATION.setSymbolResolver(javaSymbolSolver);
    }

    private JavaParser javaParser;

    @BeforeEach
    public void beforeEach() {
        javaParser = new JavaParser(PARSER_CONFIGURATION);
    }

    @Test
    void resolveClassType() {
        ParseResult<CompilationUnit> compilationUnit = javaParser.parse("class A {}");
        assertTrue(compilationUnit.getResult().isPresent());

        ClassOrInterfaceType classOrInterfaceType = StaticJavaParser.parseClassOrInterfaceType("String");
        classOrInterfaceType.setParentNode(compilationUnit.getResult().get());

        ResolvedReferenceType resolved = classOrInterfaceType.resolve().asReferenceType();
        assertEquals(String.class.getCanonicalName(), resolved.getQualifiedName());
    }

    @Test
    void onlySupertypeConversionDefersMissingTypeArguments() {
        CompilationUnit cu = javaParser
                .parse("class C extends java.util.HashMap<String, Missing> {}")
                .getResult()
                .get();
        ClassOrInterfaceType type = cu.findFirst(ClassOrInterfaceType.class).get();
        Context context = JavaParserFactory.getContext(type, new ReflectionTypeSolver());

        assertThrows(UnsolvedSymbolException.class, () -> type.convertToUsage(context));
        ResolvedReferenceType supertype = type.convertToSupertype(context);
        assertEquals("java.lang.String", supertype.typeParametersValues().get(0).describe());
        assertThrows(
                UnsolvedSymbolException.class,
                () -> supertype.typeParametersValues().get(1).describe());
    }

    @Test
    void tolerantLookupSkipsATypeParameterUsedAsASuperinterface() {
        CompilationUnit cu = javaParser
                .parse("class N<T> implements T, Runnable { void g() {} public void run() { g(); } }")
                .getResult()
                .get();
        ResolvedReferenceTypeDeclaration declaration = cu.getType(0).resolve();

        assertEquals(
                Arrays.asList("java.lang.Object", "java.lang.Runnable"),
                declaration.getAncestors(true).stream()
                        .map(ResolvedReferenceType::describe)
                        .collect(Collectors.toList()));
        assertThrows(UnsolvedSymbolException.class, () -> declaration.getAncestors(false));
        assertEquals("N.g()", cu.findFirst(MethodCallExpr.class).get().resolve().getQualifiedSignature());
    }

    @Test
    void superclassWithoutTypeArgumentsIsRaw() {
        CompilationUnit cu = javaParser
                .parse("class C extends java.util.ArrayList {}")
                .getResult()
                .get();
        ResolvedReferenceType superclass =
                cu.getType(0).resolve().asClass().getSuperClass().get();
        assertTrue(superclass.isRawType());
        assertEquals("java.util.ArrayList", superclass.describe());
    }

    @Test
    void testToDescriptor() {
        ParseResult<CompilationUnit> compilationUnit = javaParser.parse("class A {}");
        assertTrue(compilationUnit.getResult().isPresent());

        ClassOrInterfaceType classOrInterfaceType = StaticJavaParser.parseClassOrInterfaceType("String");
        classOrInterfaceType.setParentNode(compilationUnit.getResult().get());

        assertEquals("Ljava/lang/String;", classOrInterfaceType.toDescriptor());
    }

    @Test
    void testToDescriptorWithTypeVariables() {
        ParseResult<CompilationUnit> compilationUnit =
                javaParser.parse("public class A  { public static <T extends String> void method(T arg); }");

        assertEquals(
                "(Ljava/lang/String;)V",
                compilationUnit
                        .getResult()
                        .get()
                        .getType(0)
                        .getMethodsByName("method")
                        .get(0)
                        .toDescriptor());
    }
}
