/*
 * Copyright (C) 2015-2016 Federico Tomassetti
 * Copyright (C) 2017-2026 The JavaParser Team.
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

package com.github.javaparser.symbolsolver.resolution.typeinference;

import com.github.javaparser.ast.Node;
import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedTypeParameterDeclaration;
import com.github.javaparser.resolution.model.typesystem.ReferenceTypeImpl;
import com.github.javaparser.resolution.types.*;
import java.util.*;
import java.util.stream.Collectors;

/**
 * Infers the type arguments of a method call from the types of its arguments (JLS 18).
 *
 * <p>Each argument gives bounds to the type parameters it mentions. A type parameter is then replaced by the least
 * upper bound of its lower bounds or, if it has none, by its upper bound (JLS 18.4).
 */
public class MethodTypeArguments {

    private final TypeSolver typeSolver;

    private final Node callSite;

    // Two declarations of the same type parameter obtained by reflection are equal but do not have the same hash code,
    // so the type parameters are compared by name.
    private final SortedMap<ResolvedTypeParameterDeclaration, Set<ResolvedType>> lowerBounds =
            new TreeMap<>(Comparator.comparing(ResolvedTypeParameterDeclaration::getQualifiedName));
    private final SortedMap<ResolvedTypeParameterDeclaration, ResolvedType> upperBounds =
            new TreeMap<>(Comparator.comparing(ResolvedTypeParameterDeclaration::getQualifiedName));

    /**
     * @param callSite the node from which the method is called, which tells the type variables in scope
     */
    public MethodTypeArguments(TypeSolver typeSolver, Node callSite) {
        this.typeSolver = typeSolver;
        this.callSite = callSite;
    }

    /**
     * Returns the given method, its type parameters being replaced by the types inferred from the arguments.
     *
     * @param methodUsage   the called method
     * @param argumentTypes the types of all the arguments of the call
     */
    public MethodUsage infer(MethodUsage methodUsage, List<ResolvedType> argumentTypes) {
        int numberOfFixedParams = argumentTypes.size();

        if (methodUsage.getDeclaration().hasVariadicParameter()) {
            int numberOfParams = methodUsage.getDeclaration().getNumberOfParams();
            numberOfFixedParams = numberOfParams - 1;
            // the varargs parameter is an Array, so extract the inner type
            ResolvedType expectedType = methodUsage
                    .getDeclaration()
                    .getLastParam()
                    .getType()
                    .asArrayType()
                    .getComponentType();
            if (argumentTypes.size() == numberOfParams) {
                match(expectedType, variadicElementType(argumentTypes.get(numberOfParams - 1)));
            } else {
                // None or several arguments for the variadic parameter: each one is an element of the array
                for (int i = numberOfFixedParams; i < argumentTypes.size(); i++) {
                    match(expectedType, argumentTypes.get(i));
                }
            }
        }

        for (int i = 0; i < numberOfFixedParams; i++) {
            match(methodUsage.getParamType(i), argumentTypes.get(i));
        }
        return applyTo(methodUsage);
    }

    /**
     * Returns the type to match with the component type of the variadic parameter when it receives a single argument,
     * which is either the array itself or its only element (JLS 15.12.2).
     */
    private ResolvedType variadicElementType(ResolvedType argumentType) {
        // A String[] given to T... is the array itself (T is String).
        // An int[] given to T... is an element (T is int[]), because a type variable cannot be a primitive type.
        if (argumentType.isArray()
                && !argumentType.asArrayType().getComponentType().isPrimitive()) {
            return argumentType.asArrayType().getComponentType();
        }
        return argumentType;
    }

    /**
     * Matches the formal type {@code expectedType} against the actual type {@code actualType}, to collect the bounds
     * of the type variables of {@code expectedType}.
     *
     * <p>Supported cases for {@code expectedType}:
     * <ul>
     *   <li><b>Type variable</b> – the actual type, boxed if it is primitive, is a lower bound of the variable.
     *       {@code null} gives no lower bound.
     *       When {@code actualType} is a wildcard (e.g. the intermediate accumulation type {@code ?}
     *       in {@code Collector<T, ?, R>}), capture-conversion rules apply: a bounded wildcard
     *       ({@code ? extends Foo} or {@code ? super Foo}) contributes its upper bound, {@code Foo} or
     *       {@code Object}; an unbounded wildcard {@code ?} carries no type information and is
     *       skipped. A type variable matched against itself carries no type information either
     *       and is skipped.</li>
     *   <li><b>Array</b> – recurses on the component type (null actual types pass through as-is,
     *       see issue #2258).</li>
     *   <li><b>Reference type</b> – recurses on each type argument when the actual type also
     *       carries type arguments.</li>
     *   <li><b>Wildcard</b> – recurses on the bound of {@code ? extends B}; the actual type is an upper bound of the
     *       variable of {@code ? super T}.</li>
     *   <li><b>Primitive</b> – no binding needed; returns immediately.</li>
     * </ul>
     *
     * @param expectedType formal parameter type, possibly containing type variables
     * @param actualType   actual argument type at the call site
     * @throws UnsupportedOperationException if an unrecognised type combination is encountered
     */
    public void match(ResolvedType expectedType, ResolvedType actualType) {
        // The type of a lambda parameter, as in "x -> id(x)", is the one it was inferred to
        if (actualType.isConstraint()) {
            match(expectedType, actualType.asConstraintType().getBound());
            return;
        }
        if (expectedType.isTypeVariable()) {
            ResolvedType type = actualType;
            // in case of primitive type, the expected type must be compared with the boxed type of the actual type
            if (type.isPrimitive()) {
                ResolvedReferenceTypeDeclaration resolvedTypedeclaration =
                        typeSolver.solveType(type.asPrimitive().getBoxTypeQName());
                type = new ReferenceTypeImpl(resolvedTypedeclaration);
            }
            // null is accepted by any type, so it gives no lower bound (JLS 18.2.3): Object remains the upper bound
            if (type.isNull()) {
                addUpperBound(expectedType, new ReferenceTypeImpl(typeSolver.getSolvedJavaLangObject()));
                return;
            }
            // When the actual type is a wildcard (e.g. '?' in Collector<T, ?, R>), apply capture
            // conversion: use the upper bound of bounded wildcards, and skip unbounded ones
            // since no concrete type can be inferred from '?' alone (issue #3751).
            if (type.isWildcard()) {
                if (!type.asWildcard().isBounded()) {
                    return;
                }
                // The values of a "? super Foo" are only known to be Objects
                type = type.asWildcard().isExtends()
                        ? type.asWildcard().getBoundedType()
                        : new ReferenceTypeImpl(typeSolver.getSolvedJavaLangObject());
            }
            if (!type.isTypeVariable() && !type.isReferenceType() && !type.isArray()) {
                throw new UnsupportedOperationException(type.getClass().getCanonicalName());
            }
            // A type variable matched against itself carries no information. This happens when a
            // method reference argument is typed without solving lambdas: it then gets the formal
            // parameter type of the very method being resolved (e.g. Function<R, RR>). Recording
            // R -> R would make the least upper bound of R's candidates undefined (issue #4625).
            if (isSameTypeVariable(expectedType, type)) {
                return;
            }
            lowerBounds
                    .computeIfAbsent(expectedType.asTypeParameter(), k -> new LinkedHashSet<>())
                    .add(type);
        } else if (expectedType.isArray()) {
            // Issue 2258 : NullType must not fail this search
            if (!(actualType.isArray() || actualType.isNull())) {
                throw new UnsupportedOperationException(actualType.getClass().getCanonicalName());
            }
            match(
                    expectedType.asArrayType().getComponentType(),
                    actualType.isNull() ? actualType : actualType.asArrayType().getComponentType());
        } else if (expectedType.isReferenceType()) {
            // avoid cases where the actual type has no type parameters but the expected one has. Such as: "classX
            // extends classY<Integer>"
            if (actualType.isReferenceType()
                    && actualType.asReferenceType().typeParametersValues().size() > 0) {
                // Type arguments only correspond position by position on the same generic type: a
                // subtype such as "class Sub<X> extends HashMap<String, X>" is first viewed as its
                // HashMap<String, X> ancestor.
                Optional<ResolvedReferenceType> actualAsExpected = asAncestor(
                        actualType.asReferenceType(),
                        expectedType.asReferenceType().getQualifiedName());
                List<ResolvedType> expectedTypeArguments =
                        expectedType.asReferenceType().typeParametersValues();
                List<ResolvedType> actualTypeArguments = actualAsExpected
                        .map(ResolvedReferenceType::typeParametersValues)
                        .orElse(Collections.emptyList());
                // no such ancestor, or a raw one as in "class Sub<X> extends HashMap"
                if (actualTypeArguments.size() != expectedTypeArguments.size()) {
                    return;
                }
                for (int i = 0; i < expectedTypeArguments.size(); i++) {
                    match(expectedTypeArguments.get(i), actualTypeArguments.get(i));
                }
            }
        } else if (expectedType.isPrimitive()) {
            // nothing to do
        } else if (expectedType.isWildcard()) {
            // A type argument S matched against "? extends B" means S <: B, so the type variables
            // of B can be inferred from S (e.g. Supplier<Mono<String>> against
            // Supplier<? extends Mono<? extends T>> gives T = String, issue #4831).
            if (expectedType.asWildcard().isExtends()) {
                ResolvedType actualBound = actualType;
                if (actualType.isWildcard()) {
                    if (!actualType.asWildcard().isExtends()) {
                        return;
                    }
                    actualBound = actualType.asWildcard().getBoundedType();
                }
                match(expectedType.asWildcard().getBoundedType(), actualBound);
            } else if (expectedType.asWildcard().isSuper()) {
                // Conversely S matched against "? super B" means B <: S. Object is the only upper bound of a wildcard S
                // that is not "? extends", which gives no information.
                if (!actualType.isWildcard()) {
                    matchSupertype(expectedType.asWildcard().getBoundedType(), actualType);
                } else if (actualType.asWildcard().isExtends()) {
                    matchSupertype(
                            expectedType.asWildcard().getBoundedType(),
                            actualType.asWildcard().getBoundedType());
                }
            }
        } else {
            throw new UnsupportedOperationException(expectedType.getClass().getCanonicalName());
        }
    }

    /**
     * Matches the formal type {@code expectedType} against one of its supertypes (JLS 18.2.3). For example, a
     * {@code Comparator<Object>} given to a {@code Comparator<? super T>} accepts the {@code Integer} given by another
     * argument: it must not widen it.
     */
    private void matchSupertype(ResolvedType expectedType, ResolvedType supertype) {
        if (expectedType.isTypeVariable()) {
            addUpperBound(expectedType, supertype);
        } else if (expectedType.isArray() && supertype.isArray()) {
            matchSupertype(
                    expectedType.asArrayType().getComponentType(),
                    supertype.asArrayType().getComponentType());
        } else if (expectedType.isReferenceType()) {
            // The type arguments of a type are the same as those of its supertype: T is Integer in
            // List<T> <: List<Integer>
            match(expectedType, supertype);
        }
    }

    /** Returns the given method, its type parameters being replaced by the types inferred from the collected bounds. */
    public MethodUsage applyTo(MethodUsage methodUsage) {
        SortedMap<ResolvedTypeParameterDeclaration, ResolvedType> inferredTypes = new TreeMap<>(upperBounds);
        // The upper bound is only used for a type parameter without any lower bound (JLS 18.4)
        lowerBounds.forEach((typeParameter, types) -> inferredTypes.put(
                typeParameter, LeastUpperBoundLogic.of(typeSolver).lub(withoutUninferredTypes(types))));

        MethodUsage result = methodUsage;
        for (Map.Entry<ResolvedTypeParameterDeclaration, ResolvedType> entry : inferredTypes.entrySet()) {
            result = result.replaceTypeParameter(entry.getKey(), entry.getValue());
        }
        return result;
    }

    /**
     * Returns the given types without the type variables that are not in scope at the call site, unless there is nothing
     * else. Such a variable belongs to an argument whose own type was not inferred, as the {@code T} of
     * {@code Collections.emptyList()}, so it says nothing about the type expected here.
     */
    private Set<ResolvedType> withoutUninferredTypes(Set<ResolvedType> types) {
        Set<ResolvedType> inferredTypes = types.stream()
                .filter(type -> !type.isTypeVariable() || isInScope(type))
                .collect(Collectors.toCollection(LinkedHashSet::new));
        return inferredTypes.isEmpty() ? types : inferredTypes;
    }

    /** Returns true if the given type variable is declared by a method or a type that encloses the call site. */
    private boolean isInScope(ResolvedType typeVariable) {
        // A type variable of a compiled declaration has no node
        return typeVariable
                .asTypeParameter()
                .toAst()
                .flatMap(Node::getParentNode)
                .filter(declaration -> declaration.isAncestorOf(callSite))
                .isPresent();
    }

    /** Adds an upper bound to a type variable, of which only the most specific one is kept. */
    private void addUpperBound(ResolvedType typeVariable, ResolvedType bound) {
        upperBounds.merge(
                typeVariable.asTypeParameter(),
                bound,
                (previous, added) -> previous.isAssignableBy(added) ? added : previous);
    }

    /** Returns true if the given type is the given type variable. */
    private boolean isSameTypeVariable(ResolvedType typeVariable, ResolvedType type) {
        return type.isTypeVariable()
                && type.asTypeParameter()
                        .getQualifiedName()
                        .equals(typeVariable.asTypeParameter().getQualifiedName());
    }

    /** Returns the given type, or its ancestor, whose qualified name is the given one. */
    private Optional<ResolvedReferenceType> asAncestor(ResolvedReferenceType type, String qualifiedName) {
        if (type.getQualifiedName().equals(qualifiedName)) {
            return Optional.of(type);
        }
        return type.getAllAncestors().stream()
                .filter(ancestor -> ancestor.getQualifiedName().equals(qualifiedName))
                .findFirst();
    }
}
