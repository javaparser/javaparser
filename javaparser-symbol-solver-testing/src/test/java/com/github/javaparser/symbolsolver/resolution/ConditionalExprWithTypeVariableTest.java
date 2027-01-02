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

package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.ConditionalExpr;
import org.junit.jupiter.api.Test;

/** The operands have a type variable of the class around them as type argument. The expected types are those of javac. */
class ConditionalExprWithTypeVariableTest extends AbstractResolutionTest {

    private String typeOf(String conditional) {
        CompilationUnit cu = createParserWithResolver(defaultTypeSolver())
                .parse("import java.util.*; class A<K, V> { void m(boolean b) { Object o = " + conditional + "; } }")
                .getResult()
                .get();
        return cu.findFirst(ConditionalExpr.class).get().calculateResolvedType().describe();
    }

    @Test
    void typeVariable() {
        assertEquals("java.util.AbstractList<K>", typeOf("b ? new ArrayList<K>() : new LinkedList<K>()"));
    }

    @Test
    void typeVariableInsideOfATypeArgument() {
        assertEquals("java.util.AbstractList<K[]>", typeOf("b ? new ArrayList<K[]>() : new LinkedList<K[]>()"));
        assertEquals(
                "java.util.AbstractMap<K, java.util.List<V>>",
                typeOf("b ? new HashMap<K, List<V>>() : new TreeMap<K, List<V>>()"));
    }
}
