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

import com.sun.source.util.TreePath;
import com.sun.source.util.Trees;
import com.sun.source.tree.LineMap;
import com.sun.tools.javac.code.Type;
import com.sun.tools.javac.tree.JCTree;
import java.util.*;
import javax.lang.model.element.*;
import javax.lang.model.type.*;

/** Normalised names for javac types and elements. The rules are described in the README of this module. */
final class JavacNames {

    /** The synthetic class of javac that declares the members of arrays, length and clone(). */
    static final String ARRAY_CLASS = "Array";

    /** Types nested deeper than this are cut: a guard against types that contain themselves. */
    private static final int MAX_DEPTH = 12;

    static String type(TypeMirror t) {
        if (t == null) {
            return Answer.NOT_AVAILABLE;
        }
        return type(t, 0);
    }

    private static String type(TypeMirror t, int depth) {
        if (depth > MAX_DEPTH) {
            return Answer.TRUNCATED;
        }
        switch (t.getKind()) {
            case BOOLEAN:
            case BYTE:
            case SHORT:
            case INT:
            case LONG:
            case CHAR:
            case FLOAT:
            case DOUBLE:
                return t.getKind().name().toLowerCase(Locale.ROOT);
            case VOID:
                return Answer.VOID;
            case NULL:
                return Answer.NULL;
            case ARRAY:
                return type(((ArrayType) t).getComponentType(), depth + 1) + Answer.ARRAY;
            case DECLARED: {
                DeclaredType dt = (DeclaredType) t;
                TypeElement te = (TypeElement) dt.asElement();
                StringBuilder sb = new StringBuilder();
                if (te.getNestingKind() == NestingKind.ANONYMOUS) {
                    // anonymous class: use the type it extends or implements
                    TypeMirror sup = te.getSuperclass();
                    if (!te.getInterfaces().isEmpty()) {
                        sup = te.getInterfaces().get(0);
                    }
                    return type(sup, depth + 1);
                }
                sb.append(typeName(te));
                List<? extends TypeMirror> args = dt.getTypeArguments();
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
                return sb.toString();
            }
            case TYPEVAR: {
                if (t instanceof Type.CapturedType) {
                    // by default compared as the wildcard it captures
                    String wildcard = type(((Type.CapturedType) t).wildcard, depth + 1);
                    return Answer.CAPTURES_DISTINGUISHED ? Answer.CAPTURE + wildcard : wildcard;
                }
                return ((TypeVariable) t).asElement().getSimpleName().toString();
            }
            case WILDCARD: {
                WildcardType w = (WildcardType) t;
                if (w.getSuperBound() != null) {
                    return Answer.SUPER_WILDCARD + type(w.getSuperBound(), depth + 1);
                }
                if (w.getExtendsBound() != null) {
                    String b = type(w.getExtendsBound(), depth + 1);
                    return b.equals(Answer.OBJECT) ? Answer.UNBOUNDED_WILDCARD : Answer.EXTENDS_WILDCARD + b;
                }
                return Answer.UNBOUNDED_WILDCARD;
            }
            case INTERSECTION: {
                List<String> parts = new ArrayList<>();
                for (TypeMirror b : ((IntersectionType) t).getBounds()) {
                    parts.add(type(b, depth + 1));
                }
                Collections.sort(parts);
                return String.join(Answer.INTERSECTION, parts);
            }
            case UNION: {
                List<String> parts = new ArrayList<>();
                for (TypeMirror b : ((UnionType) t).getAlternatives()) {
                    parts.add(type(b, depth + 1));
                }
                Collections.sort(parts);
                return String.join(Answer.UNION, parts);
            }
            case PACKAGE:
                return Answer.PACKAGE;
            default:
                // EXECUTABLE, ERROR, NONE, ...
                return Answer.notAvailable(t.getKind());
        }
    }

    static String typeName(TypeElement te) {
        if (te.getNestingKind() == NestingKind.ANONYMOUS) {
            return Answer.ANONYMOUS_CLASS;
        }
        if (isInLocalOrAnonymousClass(te)) {
            return Answer.LOCAL_CLASS + te.getSimpleName();
        }
        String q = te.getQualifiedName().toString();
        if (q.isEmpty()) {
            return Answer.LOCAL_CLASS + te.getSimpleName();
        }
        return q;
    }

    /** True for a local class, and for a class that is a member of a local or anonymous class, at any depth. */
    private static boolean isInLocalOrAnonymousClass(TypeElement te) {
        Element element = te;
        while (element instanceof TypeElement) {
            NestingKind nesting = ((TypeElement) element).getNestingKind();
            if (nesting == NestingKind.LOCAL || nesting == NestingKind.ANONYMOUS) {
                return true;
            }
            element = element.getEnclosingElement();
        }
        return false;
    }

    static String erased(TypeMirror t) {
        switch (t.getKind()) {
            case ARRAY:
                return erased(((ArrayType) t).getComponentType()) + Answer.ARRAY;
            case DECLARED:
                return typeName((TypeElement) ((DeclaredType) t).asElement());
            case TYPEVAR: {
                TypeMirror ub = ((TypeVariable) t).getUpperBound();
                if (ub.getKind() == TypeKind.INTERSECTION) {
                    ub = ((IntersectionType) ub).getBounds().get(0);
                }
                return erased(ub);
            }
            default:
                return type(t, 0);
        }
    }

    static String decl(Element el, Trees trees) {
        if (el == null) {
            return Answer.NOT_AVAILABLE;
        }
        switch (el.getKind()) {
            case FIELD:
            case ENUM_CONSTANT: {
                Element owner = el.getEnclosingElement();
                String name = el.getSimpleName().toString();
                if (name.equals("this") || name.equals("super") || name.equals("class")) {
                    return Answer.notAvailable(name);
                }
                if (owner instanceof TypeElement) {
                    String on = typeName((TypeElement) owner);
                    if (on.equals(ARRAY_CLASS) && name.equals("length")) {
                        return Answer.ARRAY_LENGTH;
                    }
                    return Answer.FIELD + on + Answer.MEMBER + name;
                }
                return Answer.FIELD + Answer.UNKNOWN_LINE + Answer.MEMBER + name;
            }
            case PARAMETER:
            case LOCAL_VARIABLE:
            case EXCEPTION_PARAMETER:
            case RESOURCE_VARIABLE:
            case BINDING_VARIABLE: {
                String name = el.getSimpleName().toString();
                if (name.equals("this") || name.equals("super")) {
                    return Answer.notAvailable(name);
                }
                String position = Answer.UNKNOWN_LINE;
                TreePath p = trees.getPath(el);
                if (p != null) {
                    // where its name is: the start of the tree is at the modifiers or at the type
                    long pos = p.getLeaf() instanceof JCTree.JCVariableDecl
                            ? ((JCTree.JCVariableDecl) p.getLeaf()).pos
                            : trees.getSourcePositions().getStartPosition(p.getCompilationUnit(), p.getLeaf());
                    if (pos >= 0) {
                        LineMap lines = p.getCompilationUnit().getLineMap();
                        long line = lines.getLineNumber(pos);
                        // not getColumnNumber, which expands the tabs
                        position = line + Answer.COLUMN + (pos - lines.getStartPosition(line) + 1);
                    }
                }
                return Answer.LOCAL + name + Answer.LINE + position;
            }
            case METHOD:
            case CONSTRUCTOR: {
                ExecutableElement ee = (ExecutableElement) el;
                StringBuilder sb = new StringBuilder(Answer.METHOD);
                String owner = typeName((TypeElement) ee.getEnclosingElement());
                // javac models T[].clone() as a method of a synthetic class named Array
                if (owner.equals(ARRAY_CLASS) && ee.getSimpleName().contentEquals(JavacExtract.CLONE)) {
                    owner = Answer.OBJECT;
                }
                // and int[]::new as a constructor of that class, which has no declaration
                if (owner.equals(ARRAY_CLASS) && el.getKind() == ElementKind.CONSTRUCTOR) {
                    return Answer.ARRAY_CONSTRUCTOR;
                }
                sb.append(owner).append(Answer.MEMBER);
                sb.append(
                        el.getKind() == ElementKind.CONSTRUCTOR
                                ? Answer.CONSTRUCTOR
                                : ee.getSimpleName().toString());
                sb.append('(');
                boolean first = true;
                for (VariableElement p : ee.getParameters()) {
                    if (!first) {
                        sb.append(',');
                    }
                    first = false;
                    sb.append(erased(p.asType()));
                }
                return sb.append(')').toString();
            }
            case CLASS:
            case INTERFACE:
            case ENUM:
            case ANNOTATION_TYPE:
            case RECORD:
                return Answer.TYPE + typeName((TypeElement) el);
            case TYPE_PARAMETER:
                return Answer.TYPE_VARIABLE;
            case PACKAGE:
                return Answer.PACKAGE;
            default:
                return Answer.notAvailable(el.getKind());
        }
    }
}
