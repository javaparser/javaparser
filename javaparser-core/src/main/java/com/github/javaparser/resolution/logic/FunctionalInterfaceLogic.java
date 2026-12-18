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
package com.github.javaparser.resolution.logic;

import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.types.ResolvedType;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.lang.reflect.Parameter;
import java.util.*;
import java.util.stream.Collectors;

/**
 * @author Federico Tomassetti
 */
public final class FunctionalInterfaceLogic {

    private static String JAVA_LANG_FUNCTIONAL_INTERFACE = FunctionalInterface.class.getCanonicalName();

    private FunctionalInterfaceLogic() {
        // prevent instantiation
    }

    /**
     * Get the functional method defined by the type, if any.
     *
     * <p>Per JLS §9.8, a functional interface is always an <em>interface</em>, which is a reference
     * type. Primitive types, array types, and void can therefore never be functional interfaces.
     * Passing such a type returns {@link Optional#empty()} immediately without throwing an exception.
     *
     * <p>Note: bounded type variables ({@code <T extends Runnable>}) and intersection types
     * ({@code Runnable & Serializable}) are not handled here and also return {@link Optional#empty()}.
     * Supporting those cases is a separate, more complex enhancement (see JLS §15.27.3).
     *
     * @param type the resolved type to inspect — may be any {@link ResolvedType} subclass
     * @return the single abstract method of the functional interface, or empty if the type is not
     *     a functional interface or is not a reference type at all
     * @see <a href="https://github.com/javaparser/javaparser/issues/3625">Issue #3625</a>
     */
    public static Optional<MethodUsage> getFunctionalMethod(ResolvedType type) {
        // Guard added to fix issue #3625:
        // asReferenceType() throws UnsupportedOperationException on non-reference types
        // (e.g. ResolvedArrayType, ResolvedPrimitiveType). Since a functional interface is by
        // definition an interface — a reference type — returning empty() here is both safe
        // and semantically correct.
        if (!type.isReferenceType()) {
            return Optional.empty();
        }
        Optional<ResolvedReferenceTypeDeclaration> optionalTypeDeclaration =
                type.asReferenceType().getTypeDeclaration();
        if (!optionalTypeDeclaration.isPresent()) {
            return Optional.empty();
        }
        ResolvedReferenceTypeDeclaration typeDeclaration = optionalTypeDeclaration.get();
        if (typeDeclaration.isInterface()) {
            return getFunctionalMethod(typeDeclaration);
        }
        return Optional.empty();
    }

    /**
     * Get the functional method defined by the type, if any.
     *
     * <p>Per JLS §9.8, the type is functional if one of its abstract methods {@code m} (those of
     * {@code Object} excluded) has a signature that is a subsignature of every method's signature, and is
     * return-type-substitutable for every method. Per JLS §9.9, when several methods qualify, the one whose
     * return type is the same as, or a subtype of, every method's return type is preferred.
     *
     * <p>Every method is compared with every other one, so the result does not depend on the iteration
     * order of {@link ResolvedReferenceTypeDeclaration#getAllMethods()}.
     */
    public static Optional<MethodUsage> getFunctionalMethod(ResolvedReferenceTypeDeclaration typeDeclaration) {
        // Remove methods inherited by Object:
        // consider the case of Comparator which defines equals. It would be considered a functional method.
        List<MethodUsage> methods = typeDeclaration.getAllMethods().stream()
                .filter(m -> m.getDeclaration().isAbstract())
                .filter(m -> !isPublicMemberOfObject(m))
                .collect(Collectors.toList());
        List<MethodUsage> candidates = methods.stream()
                .filter(candidate -> methods.stream()
                        .allMatch(other -> candidate.isSameSignature(other) || candidate.isSubSignature(other)))
                .collect(Collectors.toList());
        Optional<MethodUsage> mostSpecific = candidates.stream()
                .filter(candidate ->
                        methods.stream().allMatch(other -> isSameOrSubtype(candidate.returnType(), other.returnType())))
                .findFirst();
        if (mostSpecific.isPresent()) {
            return mostSpecific;
        }
        return candidates.stream()
                .filter(candidate -> methods.stream()
                        .allMatch(other -> isReturnTypeSubstitutable(candidate.returnType(), other.returnType())))
                .findFirst();
    }

    /**
     * Tells whether {@code returnType} is the same as {@code otherReturnType}, or is a reference type that is a
     * subtype of it, as required by the first rule of JLS §9.9.
     *
     * <p>Assignability alone is not enough, because it also accepts unchecked conversions: a raw type is
     * assignable to any parameterization of the same type, but per JLS §4.10.2 the supertypes of a raw type
     * are raw, so a raw type is never a subtype of a parameterized type.
     */
    private static boolean isSameOrSubtype(ResolvedType returnType, ResolvedType otherReturnType) {
        if (returnType.describe().equals(otherReturnType.describe())) {
            return true;
        }
        if (!returnType.isReferenceType() && !returnType.isArray()) {
            return false;
        }
        if (isRaw(returnType) && isParameterized(otherReturnType)) {
            return false;
        }
        return isReturnTypeSubstitutable(returnType, otherReturnType);
    }

    /**
     * Tells whether a method returning {@code returnType} is return-type-substitutable for a method returning
     * {@code otherReturnType} (JLS §8.4.5). Both types are the ones seen from the type being tested, so the
     * type arguments of its superinterfaces are already substituted.
     *
     * <p>For a reference type, the three cases of JLS §8.4.5 (subtype, unchecked conversion, erasure) are
     * all covered by assignability. A type variable left unsubstituted, such as the type parameter of a
     * generic method, accepts any reference type: adapting it to the type parameters of the other method
     * (JLS §8.4.4) is not implemented.
     */
    private static boolean isReturnTypeSubstitutable(ResolvedType returnType, ResolvedType otherReturnType) {
        if (returnType.isVoid() || returnType.isPrimitive()) {
            return returnType.describe().equals(otherReturnType.describe());
        }
        if (otherReturnType.isVoid() || otherReturnType.isPrimitive()) {
            return false;
        }
        return otherReturnType.isTypeVariable() || otherReturnType.isAssignableBy(returnType);
    }

    /**
     * Tells whether the type is a raw type (JLS §4.8).
     */
    private static boolean isRaw(ResolvedType type) {
        return type.isReferenceType() && type.asReferenceType().isRawType();
    }

    /**
     * Tells whether the type is a parameterized type, that is a generic type used with type arguments.
     */
    private static boolean isParameterized(ResolvedType type) {
        return type.isReferenceType()
                && !type.asReferenceType().isRawType()
                && !type.asReferenceType().typeParametersValues().isEmpty();
    }

    public static boolean isFunctionalInterfaceType(ResolvedType type) {
        if (type.isReferenceType()) {
            Optional<ResolvedReferenceTypeDeclaration> optionalTypeDeclaration =
                    type.asReferenceType().getTypeDeclaration();
            if (optionalTypeDeclaration.isPresent()
                    && optionalTypeDeclaration.get().hasAnnotation(JAVA_LANG_FUNCTIONAL_INTERFACE)) {
                return true;
            }
        }
        return getFunctionalMethod(type).isPresent();
    }

    private static String getSignature(Method m) {
        return String.format(
                "%s(%s)",
                m.getName(),
                String.join(
                        ", ",
                        Arrays.stream(m.getParameters())
                                .map(p -> toSignature(p))
                                .collect(Collectors.toList())));
    }

    private static String toSignature(Parameter p) {
        return p.getType().getCanonicalName();
    }

    private static List<String> OBJECT_PUBLIC_METHODS_SIGNATURES = Arrays.stream(Object.class.getDeclaredMethods())
            .filter(m -> Modifier.isPublic(m.getModifiers()))
            .map(method -> getSignature(method))
            .collect(Collectors.toList());

    private static boolean isPublicMemberOfObject(MethodUsage m) {
        return OBJECT_PUBLIC_METHODS_SIGNATURES.contains(m.getDeclaration().getSignature());
    }
}
