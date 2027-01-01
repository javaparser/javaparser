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
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

/** {@code this(...)} calls a constructor of the enum or the record it is in, not one of the class around it. */
class ConstructorInvocationInEnumAndRecordTest {

    private static String resolveFirstInvocation(String code) {
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        return new JavaParser(configuration)
                .parse(code)
                .getResult()
                .get()
                .findFirst(ExplicitConstructorInvocationStmt.class)
                .get()
                .resolve()
                .getQualifiedSignature();
    }

    @Test
    void inAnEnum() {
        assertEquals("E.E(int)", resolveFirstInvocation("enum E { P; E() { this(1); } E(int i) {} }"));
    }

    @Test
    void inAnEnumInsideOfAClass() {
        assertEquals(
                "A.E.E(int)",
                resolveFirstInvocation("class A { A(int i) {} enum E { P; E() { this(1); } E(int i) {} } }"));
    }

    @Test
    void inARecordInsideOfAClass() {
        assertEquals(
                "A.R.R(java.lang.String)",
                resolveFirstInvocation("class A { A(String s) {}"
                        + " record R(int a) { R() { this(\"\"); } R(String s) { this(1); } } }"));
    }

    @Test
    void inAClassInsideOfAnEnum() {
        assertEquals(
                "E.A.A(int)",
                resolveFirstInvocation("enum E { P; E() {} static class A { A() { this(1); } A(int i) {} } }"));
    }
}
