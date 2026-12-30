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

package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.resolution.declarations.ResolvedValueDeclaration;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Arrays;
import java.util.List;
import java.util.function.Function;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;

/** Two statements with the same code are in the scope of different variables if one is declared between them. */
class IdenticalStatementsTest {

    /** What the function returns for the argument of each call of print, in a class with a field x of type int. */
    private static List<String> forEachArgument(String body, Function<Expression, String> function) {
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        CompilationUnit cu = new JavaParser(configuration)
                .parse("class A { int x; void m(Object o) { " + body + " } }")
                .getResult()
                .get();
        return cu.findAll(MethodCallExpr.class).stream()
                .map(call -> function.apply(call.getArgument(0)))
                .collect(Collectors.toList());
    }

    private static String type(Expression expression) {
        return expression.calculateResolvedType().describe();
    }

    private static String typeOfDeclaration(Expression expression) {
        return ((ResolvedValueDeclaration) expression.asNameExpr().resolve())
                .getType()
                .describe();
    }

    @Test
    void theTypeOfAVariable() {
        assertEquals(
                Arrays.asList("int", "java.lang.String"),
                forEachArgument("print(x); String x = null; print(x);", IdenticalStatementsTest::type));
    }

    @Test
    void theDeclarationOfAVariable() {
        assertEquals(
                Arrays.asList("int", "java.lang.String"),
                forEachArgument("print(x); String x = null; print(x);", IdenticalStatementsTest::typeOfDeclaration));
    }

    @Test
    void aPatternVariable() {
        assertEquals(
                Arrays.asList("int", "java.lang.String"),
                forEachArgument(
                        "print(x); if (!(o instanceof String x)) { return; } print(x);",
                        IdenticalStatementsTest::typeOfDeclaration));
    }
}
