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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.MethodReferenceExpr;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.nodeTypes.NodeWithTypeArguments;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import org.junit.jupiter.api.Test;

/**
 * The type arguments of a node can be removed, with the angle brackets around them.
 */
class Issue5315Test extends AbstractLexicalPreservingTest {

    /**
     * The return type of a method becomes a raw type.
     */
    @Test
    void removeFromAReturnType() {
        assertRemoved(
                ClassOrInterfaceType.class,
                "class A { java.util.List<String> m() { return null; } }",
                "class A { java.util.List m() { return null; } }");
    }

    /**
     * The type of a field becomes a raw type.
     */
    @Test
    void removeFromAFieldType() {
        assertRemoved(ClassOrInterfaceType.class, "class A { B<P, Q> b; }", "class A { B b; }");
    }

    /**
     * The type of a new object becomes a raw type.
     */
    @Test
    void removeFromACreatedType() {
        assertRemoved(
                ClassOrInterfaceType.class, "class A { Object o = new B<P>(); }", "class A { Object o = new B(); }");
    }

    /**
     * The type arguments of a method call are removed.
     */
    @Test
    void removeFromAMethodCall() {
        assertRemoved(
                MethodCallExpr.class, "class A { Object o = foo.<String>bar(); }", "class A { Object o = foo.bar(); }");
    }

    /**
     * The type arguments of the constructor itself are removed.
     */
    @Test
    void removeFromAnObjectCreation() {
        assertRemoved(
                ObjectCreationExpr.class, "class A { Object o = new <String>A(); }", "class A { Object o = new A(); }");
    }

    /**
     * The type arguments of a method reference are removed.
     */
    @Test
    void removeFromAMethodReference() {
        assertRemoved(MethodReferenceExpr.class, "class A { B b = A::<String>m; }", "class A { B b = A::m; }");
    }

    /**
     * The type arguments of a call to another constructor are removed.
     */
    @Test
    void removeFromAConstructorInvocation() {
        assertRemoved(
                ExplicitConstructorInvocationStmt.class,
                "class A { A() { <String>this(1); } }",
                "class A { A() { this(1); } }");
    }

    /**
     * Verifies the text printed when the type arguments of the first node of the given class that has some are removed.
     */
    private <N extends Node & NodeWithTypeArguments<N>> void assertRemoved(
            Class<N> nodeClass, String code, String expected) {
        considerCode(code);

        cu.findFirst(nodeClass, node -> node.getTypeArguments().isPresent())
                .get()
                .removeTypeArguments();

        assertEqualsStringIgnoringEol(expected, LexicalPreservingPrinter.print(cu));
    }
}
