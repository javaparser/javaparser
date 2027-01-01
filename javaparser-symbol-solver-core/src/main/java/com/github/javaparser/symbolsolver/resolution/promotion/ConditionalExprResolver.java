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

package com.github.javaparser.symbolsolver.resolution.promotion;

import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.promotion.ConditionalExprHandler;
import com.github.javaparser.resolution.types.ResolvedPrimitiveType;
import com.github.javaparser.resolution.types.ResolvedType;

/*
 * The conditional operator has three operand expressions.
 * ? appears between the first and second expressions,
 * and : appears between the second and third expressions.
 * There are three kinds of conditional expressions, classified according to the second and third operand expressions: boolean conditional expressions, numeric conditional expressions, and reference conditional expressions.
 * The classification rules are as follows:
 * 1/ If both the second and the third operand expressions are boolean expressions, the conditional expression is a boolean conditional expression.
 * 2/ If both the second and the third operand expressions are numeric expressions, the conditional expression is a numeric conditional expression.
 * 3/ Otherwise, the conditional expression is a reference conditional expression
 */
public class ConditionalExprResolver {
    private static final ResolvedPrimitiveType TYPE_BOOLEAN = ResolvedPrimitiveType.BOOLEAN;

    public static ConditionalExprHandler getConditionExprHandler(ResolvedType thenExpr, ResolvedType elseExpr) {
        return getConditionExprHandler(thenExpr, elseExpr, null);
    }

    /**
     * @param typeSolver used to compute the type of reference conditional expressions, may be null
     */
    public static ConditionalExprHandler getConditionExprHandler(
            ResolvedType thenExpr, ResolvedType elseExpr, TypeSolver typeSolver) {
        // the null type is neither a boolean nor a numeric type
        if (thenExpr.isNull() || elseExpr.isNull()) {
            return new ReferenceConditionalExprHandler(thenExpr, elseExpr, typeSolver);
        }
        ResolvedType thenType = upperBound(thenExpr);
        ResolvedType elseType = upperBound(elseExpr);
        // boolean conditional expressions: both types are boolean or Boolean
        if (TYPE_BOOLEAN.isAssignableBy(thenType) && TYPE_BOOLEAN.isAssignableBy(elseType)) {
            return new BooleanConditionalExprHandler(thenType, elseType);
        }
        // numeric conditional expressions
        if (thenType.isNumericType() && elseType.isNumericType()) {
            return new NumericConditionalExprHandler(thenType, elseType);
        }
        // reference conditional expressions
        return new ReferenceConditionalExprHandler(thenType, elseType, typeSolver);
    }

    /**
     * Returns the type of the values of an operand whose type is only known by its bound: the parameter of a lambda
     * expression, or a call that returns a wildcard, such as {@code supplier.get()} on a
     * {@code Supplier<? extends Integer>}, whose values are integers. Any other type is returned unchanged.
     */
    private static ResolvedType upperBound(ResolvedType type) {
        if (type.isConstraint()) {
            return type.asConstraintType().getBound();
        }
        if (type.isWildcard() && type.asWildcard().isExtends()) {
            return type.asWildcard().getBoundedType();
        }
        return type;
    }
}
