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
package com.github.javaparser.symbolsolver.javaccomparison;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.nodeTypes.NodeWithSimpleName;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.stmt.LocalClassDeclarationStmt;
import com.github.javaparser.ast.stmt.LocalRecordDeclarationStmt;
import com.github.javaparser.resolution.declarations.*;
import com.github.javaparser.resolution.logic.InferenceVariableType;
import com.github.javaparser.resolution.types.*;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserAnonymousClassDeclaration;
import java.util.*;

/** Normalised names for JavaParser resolved types and declarations. Same format as JavacNames. */
final class JavaParserNames {

    /** Types nested deeper than this are cut: a guard against types that contain themselves. */
    private static final int MAX_DEPTH = 12;

    static String type(ResolvedType t) {
        return type(t, 0);
    }

    private static String type(ResolvedType t, int depth) {
        if (t == null) {
            return Answer.NULL_RESULT;
        }
        if (depth > MAX_DEPTH) {
            return Answer.TRUNCATED;
        }
        if (t.isPrimitive()) {
            return t.describe();
        }
        if (t.isVoid()) {
            return Answer.VOID;
        }
        if (t.isNull()) {
            return Answer.NULL;
        }
        if (t.isArray()) {
            return type(t.asArrayType().getComponentType(), depth + 1) + Answer.ARRAY;
        }
        if (t.isInferenceVariable() || t instanceof InferenceVariableType) {
            return Answer.INFERENCE_VARIABLE;
        }
        if (t.isTypeVariable()) {
            return t.asTypeParameter().getName();
        }
        if (t.isWildcard()) {
            ResolvedWildcard w = t.asWildcard();
            if (w.isSuper()) {
                return Answer.SUPER_WILDCARD + type(w.getBoundedType(), depth + 1);
            }
            if (w.isExtends()) {
                String b = type(w.getBoundedType(), depth + 1);
                return b.equals(Answer.OBJECT) ? Answer.UNBOUNDED_WILDCARD : Answer.EXTENDS_WILDCARD + b;
            }
            return Answer.UNBOUNDED_WILDCARD;
        }
        if (t.isConstraint()) {
            return type(t.asConstraintType().getBound(), depth + 1);
        }
        if (t instanceof ResolvedIntersectionType) {
            List<String> parts = new ArrayList<>();
            for (ResolvedType e : ((ResolvedIntersectionType) t).getElements()) {
                parts.add(type(e, depth + 1));
            }
            Collections.sort(parts);
            return String.join(Answer.INTERSECTION, parts);
        }
        if (t.isUnionType()) {
            List<String> parts = new ArrayList<>();
            for (ResolvedType e : t.asUnionType().getElements()) {
                parts.add(type(e, depth + 1));
            }
            Collections.sort(parts);
            return String.join(Answer.UNION, parts);
        }
        if (t.isReferenceType()) {
            ResolvedReferenceType rt = t.asReferenceType();
            Optional<ResolvedReferenceTypeDeclaration> d = rt.getTypeDeclaration();
            if (d.isPresent() && d.get() instanceof JavaParserAnonymousClassDeclaration) {
                // anonymous class: use the type it extends or implements
                Optional<Node> oce = d.get().toAst();
                if (oce.isPresent() && oce.get() instanceof ObjectCreationExpr) {
                    return type(((ObjectCreationExpr) oce.get()).getType().resolve(), depth + 1);
                }
                return Answer.ANONYMOUS_CLASS;
            }
            StringBuilder sb = new StringBuilder(d.isPresent() ? typeName(d.get()) : rt.getQualifiedName());
            if (!rt.isRawType()) {
                List<ResolvedType> args = rt.typeParametersValues();
                if (!args.isEmpty()) {
                    sb.append('<');
                    for (int i = 0; i < args.size(); i++) {
                        if (i > 0) {
                            sb.append(',');
                        }
                        sb.append(type(args.get(i), depth + 1));
                    }
                    sb.append('>');
                }
            }
            return sb.toString();
        }
        return "<" + t.getClass().getSimpleName() + ">";
    }

    static String typeName(ResolvedTypeDeclaration d) {
        if (d instanceof JavaParserAnonymousClassDeclaration) {
            return Answer.ANONYMOUS_CLASS;
        }
        if (d.toAst().filter(JavaParserNames::isInLocalOrAnonymousClass).isPresent()) {
            return Answer.LOCAL_CLASS + d.getName();
        }
        return d.getQualifiedName();
    }

    /** True for a local class, and for a class that is a member of a local or anonymous class, at any depth. */
    private static boolean isInLocalOrAnonymousClass(Node typeDeclaration) {
        return typeDeclaration
                .findAncestor(
                        ancestor -> ancestor instanceof LocalClassDeclarationStmt
                                || ancestor instanceof LocalRecordDeclarationStmt
                                || ancestor instanceof ObjectCreationExpr,
                        Node.class)
                .isPresent();
    }

    static String erased(ResolvedType t) {
        if (t.isArray()) {
            return erased(t.asArrayType().getComponentType()) + Answer.ARRAY;
        }
        if (t.isReferenceType()) {
            Optional<ResolvedReferenceTypeDeclaration> d = t.asReferenceType().getTypeDeclaration();
            return d.isPresent() ? typeName(d.get()) : t.asReferenceType().getQualifiedName();
        }
        if (t.isTypeVariable()) {
            List<ResolvedTypeParameterDeclaration.Bound> bounds =
                    t.asTypeParameter().getBounds();
            return bounds.isEmpty() ? Answer.OBJECT : erased(bounds.get(0).getType());
        }
        return type(t, 0);
    }

    static String value(ResolvedDeclaration d) {
        if (d == null) {
            return Answer.NULL_RESULT;
        }
        if (d.isType()) {
            return Answer.TYPE + typeName(d.asType());
        }
        if (d.isMethod()) {
            return "<method> " + d.getName();
        }
        if (d.isArrayLength()) {
            return Answer.ARRAY_LENGTH;
        }
        if (d.isField()) {
            return Answer.FIELD + typeName(d.asField().declaringType()) + Answer.MEMBER + d.getName();
        }
        if (d.isEnumConstant()) {
            return Answer.FIELD + erased(d.asEnumConstant().getType()) + Answer.MEMBER + d.getName();
        }
        // where its name is: the only position the two tools agree on, and two variables cannot share it
        String position = d.toAst()
                .flatMap(node -> nameOfVariable(node, d.getName()).getBegin())
                .map(begin -> begin.line + Answer.COLUMN + begin.column)
                .orElse(Answer.UNKNOWN_LINE);
        return Answer.LOCAL + d.getName() + Answer.LINE + position;
    }

    /** The node for the name of the variable that a node declares; the node itself if it declares none. */
    private static Node nameOfVariable(Node declaration, String name) {
        if (declaration instanceof NodeWithSimpleName) {
            return ((NodeWithSimpleName<?>) declaration).getName();
        }
        // "int a, b": the solver answers with the whole declaration
        return declaration.findAll(VariableDeclarator.class).stream()
                .filter(variable -> variable.getNameAsString().equals(name))
                .map(variable -> (Node) variable.getName())
                .findFirst()
                .orElse(declaration);
    }

    static String method(ResolvedMethodLikeDeclaration m) {
        if (m == null) {
            return Answer.NULL_RESULT;
        }
        StringBuilder sb = new StringBuilder(Answer.METHOD);
        ResolvedReferenceTypeDeclaration owner = m.declaringType();
        sb.append(typeName(owner)).append(Answer.MEMBER);
        sb.append(m instanceof ResolvedConstructorDeclaration ? Answer.CONSTRUCTOR : m.getName());
        sb.append('(');
        for (int i = 0; i < m.getNumberOfParams(); i++) {
            if (i > 0) {
                sb.append(',');
            }
            sb.append(erased(m.getParam(i).getType()));
        }
        return sb.append(')').toString();
    }
}
