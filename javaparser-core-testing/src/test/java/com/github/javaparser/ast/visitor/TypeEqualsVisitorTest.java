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
package com.github.javaparser.ast.visitor;

import static com.github.javaparser.StaticJavaParser.parseVariableDeclarationExpr;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.api.Test;

class TypeEqualsVisitorTest {

    /**
     * Returns the type of the only variable of a declaration.
     */
    private static Type typeOf(String declaration) {
        return parseVariableDeclarationExpr(declaration).getVariable(0).getType();
    }

    /**
     * The brackets can be written after the type or after the name.
     */
    @Test
    void ignoresThePlaceOfTheBrackets() {
        assertTrue(TypeEqualsVisitor.equals(typeOf("int[] x"), typeOf("int x[]")));
    }

    /**
     * The place of the brackets does not matter at any level.
     */
    @Test
    void ignoresThePlaceOfTheBracketsOfEachLevel() {
        assertTrue(TypeEqualsVisitor.equals(typeOf("int[][] x"), typeOf("int[] x[]")));
    }

    /**
     * The comments do not change the type.
     */
    @Test
    void ignoresTheComments() {
        Type type = typeOf("int[] x");
        type.getElementType().setBlockComment(" c ");
        assertTrue(TypeEqualsVisitor.equals(type, typeOf("int[] x")));
    }

    /**
     * The element types are compared.
     */
    @Test
    void comparesTheElementTypes() {
        assertFalse(TypeEqualsVisitor.equals(typeOf("int[] x"), typeOf("long x[]")));
    }

    /**
     * The numbers of brackets are compared.
     */
    @Test
    void comparesTheNumberOfBrackets() {
        assertFalse(TypeEqualsVisitor.equals(typeOf("int[] x"), typeOf("int x[][]")));
    }

    /**
     * The annotations of the brackets belong to the type.
     */
    @Test
    void comparesTheAnnotationsOfTheBrackets() {
        assertFalse(TypeEqualsVisitor.equals(typeOf("int @A [] x"), typeOf("int x @B []")));
    }
}
