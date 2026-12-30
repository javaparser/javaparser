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

import com.github.javaparser.ast.expr.UnaryExpr;
import org.junit.jupiter.api.Test;

/** The operand of {@code ~} has unary numeric promotion, and the type of the expression is the promoted one (JLS 15.15.5). */
class BitwiseComplementTest extends AbstractResolutionTest {

    private String typeOfComplement(String operandType) {
        return createParserWithResolver(defaultTypeSolver())
                .parse("class A { void m(" + operandType + " a) { Object o = ~a; } }")
                .getResult()
                .get()
                .findFirst(UnaryExpr.class)
                .get()
                .calculateResolvedType()
                .describe();
    }

    @Test
    void primitiveOperand() {
        assertEquals("int", typeOfComplement("byte"));
        assertEquals("int", typeOfComplement("short"));
        assertEquals("int", typeOfComplement("char"));
        assertEquals("int", typeOfComplement("int"));
        assertEquals("long", typeOfComplement("long"));
    }

    @Test
    void boxedOperand() {
        assertEquals("int", typeOfComplement("Byte"));
        assertEquals("int", typeOfComplement("Integer"));
        assertEquals("long", typeOfComplement("Long"));
    }
}
