/*
 * Copyright (C) 2007-2010 Júlio Vilmar Gesser.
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

package com.github.javaparser.ast.validator;

import static com.github.javaparser.ParseStart.COMPILATION_UNIT;
import static com.github.javaparser.ParseStart.STATEMENT;
import static com.github.javaparser.Providers.provider;
import static com.github.javaparser.utils.TestUtils.assertNoProblems;
import static com.github.javaparser.utils.TestUtils.assertProblems;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ParserConfiguration.LanguageLevel;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

class VarValidatorTest {
    public static final JavaParser javaParser =
            new JavaParser(new ParserConfiguration().setLanguageLevel(LanguageLevel.BLEEDING_EDGE));

    @Test
    void typePatternExpr() {
        ParseResult<Statement> result = javaParser.parse(
                STATEMENT, provider("switch (shape) {\n" + "  case Circle(var radius) -> { } \n" + "}"));

        assertNoProblems(result);
    }

    @Test
    void varLambdaParameterInFieldInitializer() {
        ParseResult<CompilationUnit> result = javaParser.parse(
                COMPILATION_UNIT,
                provider(
                        "class X {\n" + "  java.util.function.Function<Integer, Integer> f = (var x) -> x;\n" + "}\n"));

        assertNoProblems(result);
    }

    @Test
    void varLambdaParameterInMultiVariableDeclaration() {
        ParseResult<Statement> result = javaParser.parse(
                STATEMENT, provider("java.util.function.Function<Integer, Integer> f = (var x) -> x, g = null;"));

        assertNoProblems(result);
    }

    @Test
    void varNotAllowedInCatchParameterInsideInitializer() {
        ParseResult<Statement> result =
                javaParser.parse(STATEMENT, provider("Runnable r = () -> { try {} catch (var e) {} }, s = null;"));

        assertProblems(result, "(line 1,col 36) \"var\" is not allowed here.");
    }

    @Test
    void varNotAllowedInAnonymousClassMethodParameter() {
        ParseResult<Statement> result =
                javaParser.parse(STATEMENT, provider("Object o = new Object() { void m(var y) {} }, s = null;"));

        assertProblems(result, "(line 1,col 34) \"var\" is not allowed here.");
    }

    @Test
    void varLambdaParameterCannotHaveArrayBrackets() {
        ParseResult<Statement> result = javaParser.parse(STATEMENT, provider("x((var a[]) -> a);"));

        assertProblems(result, "(line 1,col 4) \"var\" cannot have extra array brackets.");
    }

    @Test
    void varLambdaParameterCannotBeVarargs() {
        ParseResult<Statement> result = javaParser.parse(STATEMENT, provider("x((var... a) -> a);"));

        assertProblems(result, "(line 1,col 4) \"var\" is not allowed here.");
    }

    @Test
    void varLambdaParameterCannotBeMixedWithDeclaredTypes() {
        ParseResult<Statement> result = javaParser.parse(STATEMENT, provider("x((var a, String b) -> a);"));

        assertProblems(result, "(line 1,col 4) \"var\" cannot be mixed with a declared type.");
    }
}
