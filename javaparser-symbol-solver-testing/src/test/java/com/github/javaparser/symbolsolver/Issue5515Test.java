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

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/**
 * Every type argument of the assigned type has to be contained by the matching one of the target type (JLS 4.10.2 and
 * 4.5.1), whether or not type variables come before it. The expected results are those of javac.
 *
 * @see <a href="https://github.com/javaparser/javaparser/issues/5515">Issue 5515</a>
 */
class Issue5515Test {

    @Test
    void typeArgumentAfterTwoDifferentTypeVariables() {
        assertFalse(isAssignable("Map<U, String>", "Map<T, Integer>"));
    }

    @Test
    void typeArgumentAfterTypeVariableOfTheTarget() {
        assertFalse(isAssignable("Map<N, String>", "Map<Integer, Integer>"));
    }

    @Test
    void typeArgumentAfterTypeVariableOfTheAssignedType() {
        assertFalse(isAssignable("Map<Integer, String>", "Map<N, Integer>"));
    }

    @Test
    void typeArgumentAfterSameTypeVariable() {
        assertFalse(isAssignable("Map<T, String>", "Map<T, Integer>"));
    }

    @Test
    void sameTypeArguments() {
        assertTrue(isAssignable("Map<T, String>", "HashMap<T, String>"));
    }

    @Test
    void wildcardAfterSameTypeVariable() {
        assertTrue(isAssignable("Map<T, ? extends Number>", "Map<T, Integer>"));
    }

    @Test
    void typeVariableWithRecursiveBound() {
        assertFalse(isAssignable("Comparable<String>", "C"));
    }

    @Test
    void typeVariableWithRecursiveBoundToItsBound() {
        assertTrue(isAssignable("Comparable<C>", "C"));
    }

    /**
     * Whether a variable of type {@code target} accepts a value of type {@code assigned}, both types being those of
     * parameters of a method that declares the type variables.
     */
    private static boolean isAssignable(String target, String assigned) {
        ParserConfiguration configuration =
                new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        MethodDeclaration method = new JavaParser(configuration)
                .parse("import java.util.*; class Example {"
                        + " <T, U, N extends Number, C extends Comparable<C>> void m(" + target + " target, "
                        + assigned + " assigned) {} }")
                .getResult()
                .get()
                .findFirst(MethodDeclaration.class)
                .get();
        return method.getParameter(0)
                .getType()
                .resolve()
                .isAssignableBy(method.getParameter(1).getType().resolve());
    }
}
