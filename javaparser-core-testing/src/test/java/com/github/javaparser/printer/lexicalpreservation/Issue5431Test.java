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
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import org.junit.jupiter.api.Test;

/**
 * A type can be changed between its three forms: raw type, diamond and explicit type arguments.
 */
class Issue5431Test extends AbstractLexicalPreservingTest {

    // ---- From a diamond

    /**
     * The first example of the issue.
     */
    @Test
    void diamondToTypeArgument() {
        considerExpression("new B<>()");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new B<Q>()");
    }

    /**
     * The type arguments are separated by a comma.
     */
    @Test
    void diamondToTwoTypeArguments() {
        considerExpression("new B<>()");

        createdType().setTypeArguments(type("Q"), type("R"));

        assertPrinted("new B<Q, R>()");
    }

    /**
     * The type arguments added one by one to the list stay between the brackets.
     */
    @Test
    void addTwoTypeArgumentsToADiamond() {
        considerExpression("new B<>()");

        createdType().getTypeArguments().get().add(type("Q"));
        createdType().getTypeArguments().get().add(type("R"));

        assertPrinted("new B<Q, R>()");
    }

    /**
     * The brackets of the diamond are removed.
     */
    @Test
    void diamondToRawType() {
        considerExpression("new B<>()");

        createdType().removeTypeArguments();

        assertPrinted("new B()");
    }

    // ---- From type arguments

    /**
     * The second example of the issue.
     */
    @Test
    void typeArgumentToDiamond() {
        considerExpression("new B<P>()");

        createdType().setDiamondOperator();

        assertPrinted("new B<>()");
    }

    /**
     * The separator is removed with the type arguments.
     */
    @Test
    void twoTypeArgumentsToDiamond() {
        considerExpression("new B<P, S>()");

        createdType().setDiamondOperator();

        assertPrinted("new B<>()");
    }

    /**
     * The brackets are removed with the type argument.
     */
    @Test
    void typeArgumentToRawType() {
        considerExpression("new B<P>()");

        createdType().removeTypeArguments();

        assertPrinted("new B()");
    }

    // ---- From a raw type

    /**
     * The brackets of the diamond are added.
     */
    @Test
    void rawTypeToDiamond() {
        considerExpression("new B()");

        createdType().setDiamondOperator();

        assertPrinted("new B<>()");
    }

    /**
     * The brackets are added with the type argument.
     */
    @Test
    void rawTypeToTypeArgument() {
        considerExpression("new B()");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new B<Q>()");
    }

    // ---- Around the type arguments

    /**
     * Successive changes start from the text printed for the previous one.
     */
    @Test
    void successiveChanges() {
        considerExpression("new B<>()");

        createdType().setTypeArguments(type("Q"));
        createdType().removeTypeArguments();
        createdType().setDiamondOperator();

        assertPrinted("new B<>()");
    }

    /**
     * The scope, the annotation and the layout of the rest of the expression are unchanged.
     */
    @Test
    void restOfTheExpressionIsKept() {
        considerExpression("new a.@X B<>( 1 ) { }");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new a.@X B<Q>( 1 ) { }");
    }

    // ---- Spaces and comments between the brackets

    /**
     * The space of the source code is written on both sides of the type argument.
     */
    @Test
    void typeArgumentAddedToASpacedDiamond() {
        considerExpression("new B< >()");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new B< Q >()");
    }

    /**
     * The spaces of the brackets are kept when the list is emptied, then filled again.
     */
    @Test
    void clearThenAddBetweenSpacedBrackets() {
        considerExpression("new B< P >()");

        createdType().getTypeArguments().get().clear();
        createdType().getTypeArguments().get().add(type("Q"));
        createdType().getTypeArguments().get().add(type("R"));

        assertPrinted("new B< Q, R >()");
    }

    /**
     * The type arguments are written before the comment, separated by a space.
     */
    @Test
    void typeArgumentAddedToACommentedDiamond() {
        considerExpression("new B</* c */>()");

        createdType().setTypeArguments(type("Q"), type("R"));

        assertPrinted("new B<Q, R /* c */>()");
    }

    /**
     * A line comment is separated from the type argument too.
     */
    @Test
    void typeArgumentAddedBeforeALineComment() {
        considerExpression("new B<// c\n>()");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new B<Q // c\n>()");
    }

    /**
     * The space between a type argument and its comment is removed with them.
     */
    @Test
    void commentedTypeArgumentToDiamond() {
        considerExpression("new B</* c */ P>()");

        createdType().setDiamondOperator();

        assertPrinted("new B<>()");
    }

    /**
     * Only the space before the closing bracket is written, and the type argument is replaced: no space is added.
     */
    @Test
    void replacedTypeArgumentKeepsItsSpaces() {
        considerExpression("new B<P >()");

        createdType().setTypeArguments(type("Q"));

        assertPrinted("new B<Q >()");
    }

    /**
     * The arguments of an expression follow the same rules.
     */
    @Test
    void argumentsFollowTheSameRules() {
        considerExpression("f(a( ), b(/* c */), c( 1 ), d(/* c */ 1), e( /* c */ 1 ), g())");
        for (Expression argument : ((MethodCallExpr) expression).getArguments()) {
            NodeList<Expression> arguments = ((MethodCallExpr) argument).getArguments();
            arguments.clear();
            arguments.add(new NameExpr("x"));
        }

        assertPrinted("f(a( x ), b(x /* c */), c( x ), d(x), e( x ), g(x))");
    }

    /**
     * The parameters of a method follow the same rules.
     */
    @Test
    void parametersFollowTheSameRules() {
        considerCode("class A {\n    void m( ) {}\n}\n");

        cu.findFirst(MethodDeclaration.class).get().addParameter("int", "i");

        assertEquals("class A {\n    void m( int i ) {}\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * A parameter with a position in another source code is written between the parentheses too.
     */
    @Test
    void parsedParameterAddedToACommentedList() {
        considerCode("class A {\n    void m(/* c */) {}\n}\n");
        Parameter parameter = parser.parse("\n\n\nclass B { void n(int i) {} }")
                .findFirst(Parameter.class)
                .get();

        cu.findFirst(MethodDeclaration.class).get().addParameter(parameter);

        assertEquals("class A {\n    void m(int i /* c */) {}\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The next argument takes the place of the first one, removed with its comment.
     */
    @Test
    void firstCommentedArgumentIsRemoved() {
        considerExpression("f(/* c */ 1, 2)");

        ((MethodCallExpr) expression).getArguments().remove(0);

        assertPrinted("f(2)");
    }

    /**
     * Returns the type of the created object.
     */
    private ClassOrInterfaceType createdType() {
        return ((ObjectCreationExpr) expression).getType();
    }

    /**
     * Returns a new type without type arguments.
     */
    private ClassOrInterfaceType type(String name) {
        return new ClassOrInterfaceType(null, name);
    }

    /**
     * Verifies the text printed for the expression.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(expression));
    }
}
