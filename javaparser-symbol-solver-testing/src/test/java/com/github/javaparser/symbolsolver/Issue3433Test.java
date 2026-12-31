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
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/**
 * A type variable whose bound has the same generic type as the parameter that uses it, such as
 * {@code <T extends Collection<?>> void m(Collection<T> p)}, caused a StackOverflowError. The expected methods are the
 * ones selected by javac.
 *
 * @see <a href="https://github.com/javaparser/javaparser/issues/3433">Issue 3433</a>
 */
class Issue3433Test {

    @Test
    void singleMethod() {
        assertSelected(
                "Example.m(java.util.Collection<T>)", "<T extends Collection<?>> void m(Collection<T> options) {}");
    }

    @Test
    void overloadWithObject() {
        assertSelected(
                "Example.m(java.util.Collection<T>)",
                "void m(Object options) {} <T extends Collection<?>> void m(Collection<T> options) {}");
    }

    /**
     * Checks the method selected among {@code methods} for a call whose argument is a collection of collections.
     */
    private static void assertSelected(String expectedSignature, String methods) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        MethodCallExpr call = new JavaParser(configuration)
                .parse("import java.util.*; class Example { " + methods + " void init() {"
                        + " Collection<Collection<Object>> collections = new LinkedList<>(); m(collections); } }")
                .getResult()
                .get()
                .findFirst(MethodCallExpr.class)
                .get();

        assertEquals(expectedSignature, call.resolve().getQualifiedSignature());
    }
}
