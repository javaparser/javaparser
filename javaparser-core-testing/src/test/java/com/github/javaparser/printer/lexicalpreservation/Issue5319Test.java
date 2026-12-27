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

import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.expr.SimpleName;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.type.UnknownType;
import org.junit.jupiter.api.Test;

/**
 * An annotated type argument keeps its annotations (JLS 4.5.1) when the type that encloses it is changed or replaced.
 */
class Issue5319Test extends AbstractLexicalPreservingTest {

    @Test
    void replaceTypeOfAField() {
        considerCode("class X { java.util.List<@A String> f; }");
        VariableDeclarator variable = cu.findFirst(VariableDeclarator.class).get();

        variable.setType(collectionOfSameArguments(variable.getType()));

        assertPrinted("class X { Collection<@A String> f; }");
    }

    @Test
    void replaceReturnType() {
        considerCode("class X { java.util.List<@A String> m() { return null; } }");
        MethodDeclaration method = cu.findFirst(MethodDeclaration.class).get();

        method.setType(collectionOfSameArguments(method.getType()));

        assertPrinted("class X { Collection<@A String> m() { return null; } }");
    }

    @Test
    void renameTypeOfAField() {
        considerCode("class X { java.util.List<@A String> f; }");

        classType("List").setName("Set");

        assertPrinted("class X { java.util.Set<@A String> f; }");
    }

    @Test
    void renameReturnType() {
        considerCode("class X { java.util.List<@A String> m() { return null; } }");

        classType("List").setName("Collection");

        assertPrinted("class X { java.util.Collection<@A String> m() { return null; } }");
    }

    @Test
    void renameTypeWithAnAnnotatedWildcard() {
        considerCode("class X { java.util.List<@A ? extends Foo> f; }");

        classType("List").setName("Set");

        assertPrinted("class X { java.util.Set<@A ? extends Foo> f; }");
    }

    @Test
    void renameTypeArgumentOfAReturnType() {
        considerCode("class X { List<@A String> m() { return null; } }");

        classType("String").setName("Renamed");

        assertPrinted("class X { List<@A Renamed> m() { return null; } }");
    }

    @Test
    void replaceTypeArgumentsByADiamond() {
        considerCode("class X { Object o = new java.util.ArrayList<@A String>(); }");

        cu.findFirst(ObjectCreationExpr.class).get().getType().setTypeArguments(new UnknownType());

        assertPrinted("class X { Object o = new java.util.ArrayList<>(); }");
    }

    // A new type that takes over the type arguments of the given one
    private ClassOrInterfaceType collectionOfSameArguments(Type type) {
        return new ClassOrInterfaceType(
                null,
                new SimpleName("Collection"),
                type.asClassOrInterfaceType().getTypeArguments().get());
    }

    private ClassOrInterfaceType classType(String name) {
        return cu.findFirst(ClassOrInterfaceType.class, type -> type.getNameAsString()
                        .equals(name))
                .get();
    }

    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
