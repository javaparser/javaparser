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
package com.github.javaparser.ast.validator.language_level_validations.chunks;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.ForEachStmt;
import com.github.javaparser.ast.stmt.ForStmt;
import com.github.javaparser.ast.stmt.TryStmt;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.type.VarType;
import com.github.javaparser.ast.validator.ProblemReporter;
import com.github.javaparser.ast.validator.TypedValidator;
import java.util.Optional;

public class VarValidator implements TypedValidator<VarType> {

    private boolean varAllowedInLambdaParameters;

    public VarValidator(boolean varAllowedInLambdaParameters) {
        this.varAllowedInLambdaParameters = varAllowedInLambdaParameters;
    }

    @Override
    public void accept(VarType node, ProblemReporter reporter) {
        // Allowed in type pattern expression. For example
        // record Name(String fName, String lName, String mName) {};
        // Name host = new Name("William", "Michael", "Korando");
        // String printName = switch(person){
        //   case Name(var fName, var lName, var mName) -> lName + ", " + fName + " " + mName;
        // };
        if (node.hasParentNode() && node.getParentNode().get() instanceof TypePatternExpr) {
            return;
        }
        // Take the node that actually declares this var, skipping the ArrayType built
        // for declarations such as `var a[]`.
        Node container = node.getParentNode().orElse(null);
        boolean hasArrayBrackets = false;
        while (container instanceof ArrayType) {
            hasArrayBrackets = true;
            container = container.getParentNode().orElse(null);
        }
        if (container instanceof Parameter) {
            acceptParameter((Parameter) container, node, hasArrayBrackets, reporter);
            return;
        }
        if (!(container instanceof VariableDeclarator)) {
            reportIllegalPosition(node, reporter);
            return;
        }
        acceptVariableDeclarator((VariableDeclarator) container, node, reporter);
    }

    private void acceptParameter(
            Parameter parameter, VarType node, boolean hasArrayBrackets, ProblemReporter reporter) {
        Node parameterParent = parameter.getParentNode().orElse(null);
        if (!(parameterParent instanceof LambdaExpr)) {
            reportIllegalPosition(node, reporter);
            return;
        }
        if (!varAllowedInLambdaParameters) {
            reportIllegalPosition(node, reporter);
            return;
        }
        if (parameter.isVarArgs()) {
            reportIllegalPosition(node, reporter);
            return;
        }
        if (hasArrayBrackets) {
            reporter.report(node, "\"var\" cannot have extra array brackets.");
            return;
        }
        LambdaExpr lambda = (LambdaExpr) parameterParent;
        for (Parameter other : lambda.getParameters()) {
            if (other != parameter && !isVarParameter(other)) {
                reporter.report(node, "\"var\" cannot be mixed with a declared type.");
                return;
            }
        }
    }

    private boolean isVarParameter(Parameter parameter) {
        Type type = parameter.getType();
        while (type instanceof ArrayType) {
            type = ((ArrayType) type).getElementType();
        }
        return type instanceof VarType;
    }

    private void acceptVariableDeclarator(VariableDeclarator vd, VarType node, ProblemReporter reporter) {
        // All allowed locations are within a VariableDeclaration inside a
        // VariableDeclarationExpr inside something else.
        if (vd.getType().isArrayType()) {
            reporter.report(vd, "\"var\" cannot have extra array brackets.");
        }
        Optional<Node> variableDeclarationExpr = vd.getParentNode();
        if (!variableDeclarationExpr.isPresent()) {
            reportIllegalPosition(node, reporter);
            return;
        }
        variableDeclarationExpr.ifPresent(vdeNode -> {
            if (!(vdeNode instanceof VariableDeclarationExpr)) {
                reportIllegalPosition(node, reporter);
                return;
            }
            VariableDeclarationExpr vde = (VariableDeclarationExpr) vdeNode;
            if (vde.getVariables().size() > 1) {
                reporter.report(vde, "\"var\" only takes a single variable.");
            }
            Optional<Node> container = vdeNode.getParentNode();
            if (!container.isPresent()) {
                reportIllegalPosition(node, reporter);
                return;
            }
            container.ifPresent(c -> {
                boolean positionIsFine = c instanceof ForStmt
                        || c instanceof ForEachStmt
                        || c instanceof ExpressionStmt
                        || c instanceof TryStmt;
                if (!positionIsFine) {
                    reportIllegalPosition(node, reporter);
                }
                // A local variable declaration ends up inside an ExpressionStmt.
                if (c instanceof ExpressionStmt) {
                    if (!vd.getInitializer().isPresent()) {
                        reporter.report(node, "\"var\" needs an initializer.");
                    }
                    vd.getInitializer().ifPresent(initializer -> {
                        if (initializer instanceof NullLiteralExpr) {
                            reporter.report(node, "\"var\" cannot infer type from just null.");
                        }
                        if (initializer instanceof ArrayInitializerExpr) {
                            reporter.report(node, "\"var\" cannot infer array types.");
                        }
                    });
                }
            });
        });
    }

    private void reportIllegalPosition(VarType n, ProblemReporter reporter) {
        reporter.report(n, "\"var\" is not allowed here.");
    }
}
