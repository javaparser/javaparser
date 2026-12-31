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

import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.UnaryExpr;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.List;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;

/**
 * The type of a bitwise complement is the promoted operand type (JLS 15.15.5), not the operand type
 * itself: byte, short, char and their boxed counterparts are promoted to int, long stays long.
 */
public class Issue5487Test extends AbstractSymbolResolutionTest {

    @Test
    public void test() {

        TypeSolver typeSolver = new ReflectionTypeSolver();
        ParserConfiguration config = new ParserConfiguration();
        config.setSymbolResolver(new JavaSymbolSolver(typeSolver));
        StaticJavaParser.setConfiguration(config);

        String s = "class A {\n"
                + "    void m(byte b, short sh, char c, int i, long l, Integer bi, Long bl) {\n"
                + "        Object o1 = ~b;\n"
                + "        Object o2 = ~sh;\n"
                + "        Object o3 = ~c;\n"
                + "        Object o4 = ~i;\n"
                + "        Object o5 = ~l;\n"
                + "        Object o6 = ~bi;\n"
                + "        Object o7 = ~bl;\n"
                + "    }\n"
                + "}";
        CompilationUnit cu = StaticJavaParser.parse(s);

        List<String> types = cu.findAll(UnaryExpr.class).stream()
                .filter(e -> e.getOperator() == UnaryExpr.Operator.BITWISE_COMPLEMENT)
                .map(e -> e.calculateResolvedType().describe())
                .collect(Collectors.toList());

        assertEquals(7, types.size());
        assertEquals("int", types.get(0));
        assertEquals("int", types.get(1));
        assertEquals("int", types.get(2));
        assertEquals("int", types.get(3));
        assertEquals("long", types.get(4));
        assertEquals("int", types.get(5));
        assertEquals("long", types.get(6));
    }
}
