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

import com.github.javaparser.ast.expr.BinaryExpr;
import com.github.javaparser.ast.expr.BinaryExpr.Operator;
import com.github.javaparser.ast.expr.NameExpr;
import org.junit.jupiter.api.Test;

/**
 * An expression with a right shift operator can be changed, like the ones with the other binary operators.
 */
class Issue5471Test extends AbstractLexicalPreservingTest {

    /**
     * The case of the issue.
     */
    @Test
    void rightOperandOfSignedShift() {
        considerExpression("a >> b");

        binaryExpr().setRight(new NameExpr("z"));

        assertTransformedToString("a >> z", expression);
    }

    @Test
    void rightOperandOfUnsignedShift() {
        considerExpression("a >>> b");

        binaryExpr().setRight(new NameExpr("z"));

        assertTransformedToString("a >>> z", expression);
    }

    /**
     * The layout and the comments of the source code are kept.
     */
    @Test
    void leftOperandWithoutSpacesAndWithComment() {
        considerExpression("a>>/* c */ b");

        binaryExpr().setLeft(new NameExpr("z"));

        assertTransformedToString("z>>/* c */ b", expression);
    }

    @Test
    void signedShiftReplacedByUnsignedShift() {
        considerExpression("a >> b");

        binaryExpr().setOperator(Operator.UNSIGNED_RIGHT_SHIFT);

        assertTransformedToString("a >>> b", expression);
    }

    @Test
    void unsignedShiftReplacedByOtherOperator() {
        considerExpression("a >>> b");

        binaryExpr().setOperator(Operator.PLUS);

        assertTransformedToString("a + b", expression);
    }

    @Test
    void otherOperatorReplacedBySignedShift() {
        considerExpression("a > b");

        binaryExpr().setOperator(Operator.SIGNED_RIGHT_SHIFT);

        assertTransformedToString("a >> b", expression);
    }

    /**
     * The operator is changed twice: the second change starts from an operator that is not in the source code.
     */
    @Test
    void operatorChangedTwice() {
        considerExpression("a + b");

        binaryExpr().setOperator(Operator.SIGNED_RIGHT_SHIFT);
        binaryExpr().setOperator(Operator.UNSIGNED_RIGHT_SHIFT);

        assertTransformedToString("a >>> b", expression);
    }

    /**
     * The same characters close the type arguments of the left operand, which is not changed.
     */
    @Test
    void nestedTypeArgumentsInTheOtherOperand() {
        considerExpression("((A<B<C>>) a).d >> b");

        binaryExpr().setRight(new NameExpr("z"));

        assertTransformedToString("((A<B<C>>) a).d >> z", expression);
    }

    /*
     * The parsed expression.
     */
    private BinaryExpr binaryExpr() {
        return expression.asBinaryExpr();
    }
}
