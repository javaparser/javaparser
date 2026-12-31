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

package com.github.javaparser.ast.expr;

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.ParseProblemException;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.TokenRange;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.type.UnknownType;
import java.util.Arrays;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;

class LambdaExprTest {

    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter();

    @Test
    void lambdaRange1() {
        Expression expression = parser.parseExpression("x -> y");
        assertRange("x", "y", expression);
    }

    @Test
    void lambdaRange2() {
        Expression expression = parser.parseExpression("(x) -> y");
        assertRange("(", "y", expression);
    }

    @Test
    void inferredParametersAreParsed() {
        LambdaExpr lambdaExpr = parser.parseExpression("(x, y) -> x").asLambdaExpr();
        assertEquals(2, lambdaExpr.getParameters().size());
        assertEquals("(x, y) -> x", lambdaExpr.toString());
    }

    @Test
    void inferredParametersCannotHaveBrackets() {
        // JLS 15.27.1: a concise lambda parameter is an identifier, without dims
        assertThrows(ParseProblemException.class, () -> parser.parseExpression("(x[], y) -> x"));
        assertThrows(ParseProblemException.class, () -> parser.parseExpression("(x, y[]) -> x"));
    }

    @Test
    void parametersWithoutArrowAreNotALambda() {
        // JLS 15.27: "->" is required, the parameters alone are not a lambda with an empty body
        ParseProblemException e = assertThrows(ParseProblemException.class, () -> parser.parseBlock("{();}"));
        assertTrue(e.getMessage().contains("Expected \"->\" after lambda parameters"));
        assertThrows(ParseProblemException.class, () -> parser.parseExpression("foo(())"));
        assertThrows(ParseProblemException.class, () -> parser.parseExpression("(Runnable) (int x)"));
        assertThrows(ParseProblemException.class, () -> parser.parseExpression("c ? (x, y) : z"));
    }

    private void assertRange(String startToken, String endToken, Node node) {
        TokenRange tokenRange = node.getTokenRange().get();
        assertEquals(startToken, tokenRange.getBegin().asString());
        assertEquals(endToken, tokenRange.getEnd().asString());
    }

    @Test
    void getExpressionBody() {
        LambdaExpr lambdaExpr = parser.parseExpression("x -> y").asLambdaExpr();
        assertEquals("Optional[y]", lambdaExpr.getExpressionBody().toString());
    }

    @Test
    void getNoExpressionBody() {
        LambdaExpr lambdaExpr = parser.parseExpression("x -> {y;}").asLambdaExpr();
        assertEquals("Optional.empty", lambdaExpr.getExpressionBody().toString());
    }

    @Test
    void returnStatements() {
        assertReturnStatements("x -> { if (x) { return 1; } return 2; }", "return 1;", "return 2;");
    }

    @Test
    void returnStatementWithoutValue() {
        assertReturnStatements("x -> { return; }", "return;");
    }

    @Test
    void noReturnStatementInAnExpressionBody() {
        assertReturnStatements("x -> y");
    }

    @Test
    void returnStatementOfANestedLambdaIsLeftOut() {
        assertReturnStatements("x -> { Runnable r = () -> { return; }; return 1; }", "return 1;");
    }

    @Test
    void returnStatementOfAnAnonymousClassIsLeftOut() {
        assertReturnStatements("x -> { Object o = new Object() { int f() { return 1; } }; return 2; }", "return 2;");
    }

    @Test
    void returnStatementOfALocalClassIsLeftOut() {
        assertReturnStatements("x -> { class A { int f() { return 1; } } return 2; }", "return 2;");
    }

    @Test
    void returnStatementOfAConstructorIsLeftOut() {
        assertReturnStatements("x -> { class A { A() { return; } } return 1; }", "return 1;");
    }

    @Test
    void returnStatementsOfANestedLambda() {
        LambdaExpr outer =
                parser.parseExpression("x -> { return y -> { return 1; }; }").asLambdaExpr();
        LambdaExpr nested = outer.findAll(LambdaExpr.class).get(1);
        assertEquals("[return 1;]", nested.getReturnStatements().toString());
    }

    /**
     * Checks the statements that return from the given lambda, in the order of the source.
     */
    private void assertReturnStatements(String lambda, String... expected) {
        LambdaExpr lambdaExpr = parser.parseExpression(lambda).asLambdaExpr();
        assertEquals(
                Arrays.asList(expected),
                lambdaExpr.getReturnStatements().stream().map(Node::toString).collect(Collectors.toList()));
    }

    @Test
    void oneParameterAndExpressionUtilityConstructor() {
        LambdaExpr expr = new LambdaExpr(new Parameter(new UnknownType(), "a"), parser.parseExpression("5"));
        assertEquals("a -> 5", expr.toString());
    }

    @Test
    void oneParameterAndStatementUtilityConstructor() {
        LambdaExpr expr = new LambdaExpr(new Parameter(new UnknownType(), "a"), parser.parseBlock("{return 5;}"));
        assertEqualsStringIgnoringEol("a -> {\n    return 5;\n}", expr.toString());
    }

    @Test
    void multipleParametersAndExpressionUtilityConstructor() {
        LambdaExpr expr = new LambdaExpr(
                new NodeList<>(new Parameter(new UnknownType(), "a"), new Parameter(new UnknownType(), "b")),
                parser.parseExpression("5"));
        assertEquals("(a, b) -> 5", expr.toString());
    }

    @Test
    void multipleParametersAndStatementUtilityConstructor() {
        LambdaExpr expr = new LambdaExpr(
                new NodeList<>(new Parameter(new UnknownType(), "a"), new Parameter(new UnknownType(), "b")),
                parser.parseBlock("{return 5;}"));
        assertEqualsStringIgnoringEol("(a, b) -> {\n    return 5;\n}", expr.toString());
    }

    @Test
    void zeroParametersAndStatementUtilityConstructor() {
        LambdaExpr expr = new LambdaExpr(new NodeList<>(), parser.parseBlock("{return 5;}"));
        assertEqualsStringIgnoringEol("() -> {\n    return 5;\n}", expr.toString());
    }
}
