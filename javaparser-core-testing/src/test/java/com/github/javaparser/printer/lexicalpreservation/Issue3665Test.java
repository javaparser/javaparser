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

package com.github.javaparser.printer.lexicalpreservation;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.api.Test;

/**
 * The type arguments are printed when the list that holds them is emptied, then filled again.
 */
class Issue3665Test extends AbstractLexicalPreservingTest {

    /**
     * The example of the issue.
     */
    @Test
    void clearThenAdd() {
        considerStatement("List<Integer> list = new ArrayList<Integer>();");

        createdTypeArguments().clear();
        createdTypeArguments().add(new ClassOrInterfaceType(null, "Long"));

        assertPrinted("List<Integer> list = new ArrayList<Long>();");
    }

    /**
     * The last type argument can also be removed by its index.
     */
    @Test
    void removeThenAdd() {
        considerStatement("List<Integer> list = new ArrayList<Integer>();");

        createdTypeArguments().remove(0);
        createdTypeArguments().add(new ClassOrInterfaceType(null, "Long"));

        assertPrinted("List<Integer> list = new ArrayList<Long>();");
    }

    /**
     * All the type arguments are replaced, with the separator between them.
     */
    @Test
    void clearThenAddTwoTypeArguments() {
        considerStatement("Map<K, V> map = new HashMap<K, V>();");

        createdTypeArguments().clear();
        createdTypeArguments().add(new ClassOrInterfaceType(null, "Q"));
        createdTypeArguments().add(new ClassOrInterfaceType(null, "R"));

        assertPrinted("Map<K, V> map = new HashMap<Q, R>();");
    }

    /**
     * An empty list of type arguments is a diamond, not a raw type.
     */
    @Test
    void clear() {
        considerStatement("List<Integer> list = new ArrayList<Integer>();");

        createdTypeArguments().clear();

        assertPrinted("List<Integer> list = new ArrayList<>();");
    }

    /**
     * The type arguments of the type of a variable are changed in the same way.
     */
    @Test
    void clearThenAddOnTheTypeOfAVariable() {
        considerStatement("List<Integer> list = null;");
        NodeList<Type> typeArguments = statement
                .findFirst(ClassOrInterfaceType.class)
                .get()
                .getTypeArguments()
                .get();

        typeArguments.clear();
        typeArguments.add(new ClassOrInterfaceType(null, "Long"));

        assertPrinted("List<Long> list = null;");
    }

    /**
     * Returns the type arguments of the created object.
     */
    private NodeList<Type> createdTypeArguments() {
        return statement
                .findFirst(ObjectCreationExpr.class)
                .get()
                .getType()
                .getTypeArguments()
                .get();
    }

    /**
     * Verifies the text printed for the statement.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(statement));
    }
}
