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

package com.github.javaparser.issues;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.BooleanLiteralExpr;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.ast.expr.UnaryExpr;
import com.github.javaparser.ast.observer.AstObserverAdapter;
import com.github.javaparser.ast.stmt.ReturnStmt;
import java.util.ArrayList;
import java.util.List;
import org.junit.jupiter.api.Test;

public class Issue3482Test {

    /**
     * The generated UnaryExpr constructor assigns the expression before the operator, and
     * assigning the expression already fires parentChange on the observers of the wrapped
     * expression. An observer that prints the new parent therefore sees a UnaryExpr whose
     * operator is still null, which used to throw a NullPointerException in the default printer.
     */
    @Test
    public void printingANewlyAttachedParentInsideParentChangeDoesNotThrow() {
        ReturnStmt returnStmt = new ReturnStmt(new BooleanLiteralExpr(true));
        List<String> printedInsideCallback = new ArrayList<>();
        List<Boolean> operatorWasNullInsideCallback = new ArrayList<>();
        returnStmt.registerForSubtree(new AstObserverAdapter() {
            @Override
            public void parentChange(Node observedNode, Node previousParent, Node newParent) {
                if (newParent instanceof UnaryExpr) {
                    UnaryExpr unaryExpr = (UnaryExpr) newParent;
                    operatorWasNullInsideCallback.add(unaryExpr.getOperator() == null);
                    printedInsideCallback.add(unaryExpr.toString());
                }
            }
        });

        returnStmt.setExpression(
                new UnaryExpr(returnStmt.getExpression().get(), UnaryExpr.Operator.LOGICAL_COMPLEMENT));

        assertEquals("return !true;", returnStmt.toString());

        assertEquals(1, printedInsideCallback.size());
        assertTrue(operatorWasNullInsideCallback.get(0));
        assertEquals("true", printedInsideCallback.get(0));
    }

    /**
     * A UnaryExpr that finished construction keeps printing exactly as before.
     */
    @Test
    public void printingAFullyInitializedUnaryExprIsUnchanged() {
        Expression prefix = StaticJavaParser.parseExpression("!flag");
        assertEquals("!flag", prefix.toString());

        Expression postfix = StaticJavaParser.parseExpression("flag++");
        assertEquals("flag++", postfix.toString());
    }
}
