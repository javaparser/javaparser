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

package com.github.javaparser.ast.nodeTypes;

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.VariableDeclarationExpr;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.PrimitiveType;
import org.junit.jupiter.api.Test;

class NodeWithVariablesTest {

    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter();

    @Test
    void getCommonTypeWorksForNormalVariables() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
        assertEquals(PrimitiveType.intType(), declaration.getCommonType());
    }

    @Test
    void getCommonTypeWorksForArrayTypes() {
        parser.parseVariableDeclarationExpr("int a[],b[]").getCommonType();
    }

    @Test
    void getCommonTypeFailsOnArrayDifferences() {
        assertThrows(AssertionError.class, () -> parser.parseVariableDeclarationExpr("int a[],b[][]")
                .getCommonType());
    }

    @Test
    void getCommonTypeFailsOnDodgySetterUsage() {
        assertThrows(AssertionError.class, () -> {
            VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
            declaration.getVariable(1).setType(String.class);
            declaration.getCommonType();
        });
    }

    @Test
    void getCommonTypeFailsOnInvalidEmptyVariableList() {
        assertThrows(AssertionError.class, () -> {
            VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a");
            declaration.getVariables().clear();
            declaration.getCommonType();
        });
    }

    @Test
    void getElementTypeWorksForNormalVariables() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
        assertEquals(PrimitiveType.intType(), declaration.getElementType());
    }

    @Test
    void getElementTypeWorksForArrayTypes() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a[],b[]");
        assertEquals(PrimitiveType.intType(), declaration.getElementType());
    }

    @Test
    void getElementTypeIsOkayWithArrayDifferences() {
        parser.parseVariableDeclarationExpr("int a[],b[][]").getElementType();
    }

    @Test
    void getElementTypeFailsOnDodgySetterUsage() {
        assertThrows(AssertionError.class, () -> {
            VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
            declaration.getVariable(1).setType(String.class);
            declaration.getElementType();
        });
    }

    @Test
    void getElementTypeFailsOnInvalidEmptyVariableList() {
        assertThrows(AssertionError.class, () -> {
            VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a");
            declaration.getVariables().clear();
            declaration.getElementType();
        });
    }

    @Test
    void setAllTypesWorks() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int[] a[],b[][]");
        declaration.setAllTypes(parser.parseType("Dog"));
        assertEquals("Dog a, b", declaration.toString());
    }

    /**
     * The types of the variables are the same, whatever their comments.
     */
    @Test
    void getCommonTypeIgnoresTheComments() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
        declaration.getVariable(1).getType().setBlockComment(" c ");
        assertEquals(PrimitiveType.intType(), declaration.getCommonType());
    }

    /**
     * The element types of the variables are the same, whatever their comments.
     */
    @Test
    void getElementTypeIgnoresTheComments() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b[]");
        declaration.getVariable(0).getType().setBlockComment(" c ");
        assertEquals(PrimitiveType.intType(), declaration.getElementType().removeComment());
    }

    /**
     * A comment added to the type of one variable does not make it another type.
     */
    @Test
    void getMaximumCommonTypeIgnoresTheComments() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
        declaration.getVariable(1).getType().setBlockComment(" c ");
        assertEquals(PrimitiveType.intType(), declaration.getMaximumCommonType().get());
    }

    /**
     * "int[] a" and "int b[]" have the same type, wherever the brackets are written.
     */
    @Test
    void getMaximumCommonTypeIgnoresThePlaceOfTheBrackets() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int[] a,b");
        ArrayType type = new ArrayType(PrimitiveType.intType(), ArrayType.Origin.NAME, new NodeList<>());
        declaration.getVariable(1).setType(type);
        assertEquals("int[]", declaration.getMaximumCommonType().get().toString());
    }

    /**
     * The type is printed with its comment, instead of nothing.
     */
    @Test
    void printTheCommentedTypeOfTheFirstVariable() {
        VariableDeclarationExpr declaration = parser.parseVariableDeclarationExpr("int a,b");
        declaration.getVariable(0).getType().setBlockComment(" c ");
        assertEqualsStringIgnoringEol("/* c */\nint a, b", declaration.toString());
    }
}
