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

package com.github.javaparser.symbolsolver.javaparsermodel.contexts;

import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.resolution.TypeSolver;

/**
 * The context of a name used on its own, for example the {@code s} of {@code o instanceof String s && s}.
 * It exists so that the enclosing expression is asked which pattern variables it exposes to this name,
 * which is how a pattern variable used directly as an operand of {@code &&}, {@code ||} or {@code ?:}
 * becomes visible to the symbol solver.
 */
public class NameExprContext extends ExpressionContext<NameExpr> {

    public NameExprContext(NameExpr wrappedNode, TypeSolver typeSolver) {
        super(wrappedNode, typeSolver);
    }
}
