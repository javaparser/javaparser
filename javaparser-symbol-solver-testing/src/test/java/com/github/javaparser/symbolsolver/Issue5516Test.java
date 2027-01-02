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
import com.github.javaparser.ast.expr.FieldAccessExpr;
import com.github.javaparser.resolution.types.ResolvedType;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * Issue #5516: VarType for-each var inference returns Object for non-generic subclasses of generic collections.
 *
 * When a class extends a generic collection without declaring its own type parameters
 * (e.g. {@code class StringList extends ArrayList<String>}), the for-each var inference
 * should walk the type hierarchy to find {@code Iterable<X>} and extract X.
 */
class Issue5516Test {

    private JavaParser javaParser;

    @BeforeEach
    void setup() {
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        javaParser = new JavaParser(configuration);
    }

    private CompilationUnit parse(String code) {
        return javaParser.parse(code).getResult().get();
    }

    @Test
    void forEachVarWithNonGenericSubclassOfArrayList() {
        String code = "import java.util.ArrayList;\n"
                + "class Top {\n"
                + "    static class StringList extends ArrayList<String> {}\n"
                + "    void eval() {\n"
                + "        StringList sl = new StringList();\n"
                + "        for (var s : sl) {\n"
                + "            System.out.println(s.length());\n"
                + "        }\n"
                + "    }\n"
                + "}";

        CompilationUnit cu = parse(code);
        FieldAccessExpr scope = cu.findFirst(FieldAccessExpr.class,
                fa -> fa.getScope().toString().equals("s")).get();
        ResolvedType scopeType = scope.getScope().calculateResolvedType();
        assertEquals("java.lang.String", scopeType.describe());
    }

    @Test
    void forEachVarWithLocalClassExtendingGenericCollection() {
        String code = "import java.util.ArrayList;\n"
                + "class Top {\n"
                + "    void eval() {\n"
                + "        class A { int v = 1; }\n"
                + "        class L extends ArrayList<A> {}\n"
                + "        L l = new L();\n"
                + "        for (var a : l) {\n"
                + "            System.out.println(a.v);\n"
                + "        }\n"
                + "    }\n"
                + "}";

        CompilationUnit cu = parse(code);
        FieldAccessExpr fieldAccess = cu.findFirst(FieldAccessExpr.class,
                fa -> fa.getNameAsString().equals("v") && fa.getScope().toString().equals("a")).get();
        ResolvedType scopeType = fieldAccess.getScope().calculateResolvedType();
        assertEquals("A", scopeType.asReferenceType().getTypeDeclaration().get().getName());
    }

    @Test
    void forEachVarWithRawTypeFallsBackToObject() {
        String code = "import java.util.ArrayList;\n"
                + "import java.util.List;\n"
                + "class Top {\n"
                + "    void eval() {\n"
                + "        List list = new ArrayList();\n"
                + "        for (var s : list) {\n"
                + "            s.hashCode();\n"
                + "        }\n"
                + "    }\n"
                + "}";

        CompilationUnit cu = parse(code);
        com.github.javaparser.ast.expr.MethodCallExpr hashCodeCall = cu.findFirst(
                com.github.javaparser.ast.expr.MethodCallExpr.class,
                mc -> mc.getNameAsString().equals("hashCode")).get();
        ResolvedType scopeType = hashCodeCall.getScope().get().calculateResolvedType();
        assertEquals("java.lang.Object", scopeType.describe());
    }
}
