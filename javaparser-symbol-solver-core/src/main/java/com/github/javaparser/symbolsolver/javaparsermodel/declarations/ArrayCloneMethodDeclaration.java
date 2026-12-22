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

package com.github.javaparser.symbolsolver.javaparsermodel.declarations;

import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.declarations.ResolvedMethodDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedParameterDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedTypeParameterDeclaration;
import com.github.javaparser.resolution.types.ResolvedArrayType;
import com.github.javaparser.resolution.types.ResolvedType;
import java.util.Collections;
import java.util.List;
import java.util.function.Supplier;

/**
 * The {@code clone()} method of an array type {@code T[]}, which JLS §10.7 makes a member of every array type:
 * it overrides {@code Object.clone()}, is public, throws no checked exception and returns {@code T[]}.
 * <p>
 * No type declaration models an array type ({@link com.github.javaparser.resolution.declarations.ResolvedTypeDeclaration}
 * cannot be an array), so the methods of an array are looked up in {@code Object}. That lookup finds
 * {@code Object.clone()}, which this declaration then stands for: {@link #forReceiver(ResolvedMethodDeclaration,
 * Supplier)} and {@link #forReceiver(MethodUsage, ResolvedType)} replace it, and leave every other method as
 * it is.
 * <p>
 * Limitation: the declaring type is the one of {@code Object.clone()}, so {@link #getQualifiedSignature()} is
 * {@code java.lang.Object.clone()}. Like javac, which invokes it as {@code [I.clone:()Ljava/lang/Object;} on an
 * {@code int[]}, the descriptor is the erased one of {@code Object.clone()}.
 *
 * @see <a href="https://docs.oracle.com/javase/specs/jls/se21/html/jls-10.html#jls-10.7">JLS §10.7 Array Members</a>
 */
public final class ArrayCloneMethodDeclaration implements ResolvedMethodDeclaration {

    private static final String CLONE = "clone";

    private final ResolvedMethodDeclaration objectClone;

    private final ResolvedArrayType arrayType;

    private ArrayCloneMethodDeclaration(ResolvedMethodDeclaration objectClone, ResolvedArrayType arrayType) {
        this.objectClone = objectClone;
        this.arrayType = arrayType;
    }

    /**
     * The member of the receiver type that {@code method}, found by looking it up in {@code Object}, stands for:
     * the {@code clone()} method of the array type when the receiver is an array and {@code method} is
     * {@code Object.clone()}, otherwise {@code method} itself. The receiver type is only computed in the first
     * case.
     */
    public static ResolvedMethodDeclaration forReceiver(
            ResolvedMethodDeclaration method, Supplier<ResolvedType> receiverType) {
        if (isObjectClone(method)) {
            ResolvedType type = receiverType.get();
            if (type.isArray()) {
                return new ArrayCloneMethodDeclaration(method, type.asArrayType());
            }
        }
        return method;
    }

    /**
     * As {@link #forReceiver(ResolvedMethodDeclaration, Supplier)}, for a method usage.
     */
    public static MethodUsage forReceiver(MethodUsage method, ResolvedType receiverType) {
        ResolvedMethodDeclaration declaration = forReceiver(method.getDeclaration(), () -> receiverType);
        return declaration == method.getDeclaration() ? method : new MethodUsage(declaration);
    }

    private static boolean isObjectClone(ResolvedMethodDeclaration method) {
        return CLONE.equals(method.getName())
                && method.getNumberOfParams() == 0
                && method.declaringType().isJavaLangObject();
    }

    @Override
    public String getName() {
        return CLONE;
    }

    @Override
    public ResolvedReferenceTypeDeclaration declaringType() {
        return objectClone.declaringType();
    }

    @Override
    public ResolvedType getReturnType() {
        return arrayType;
    }

    @Override
    public AccessSpecifier accessSpecifier() {
        return AccessSpecifier.PUBLIC;
    }

    @Override
    public boolean isAbstract() {
        return false;
    }

    @Override
    public boolean isDefaultMethod() {
        return false;
    }

    @Override
    public boolean isStatic() {
        return false;
    }

    @Override
    public int getNumberOfParams() {
        return 0;
    }

    @Override
    public ResolvedParameterDeclaration getParam(int i) {
        throw new IllegalArgumentException("The clone method of an array has no parameter");
    }

    @Override
    public int getNumberOfSpecifiedExceptions() {
        return 0;
    }

    @Override
    public ResolvedType getSpecifiedException(int index) {
        throw new IllegalArgumentException("The clone method of an array throws no checked exception");
    }

    @Override
    public List<ResolvedTypeParameterDeclaration> getTypeParameters() {
        return Collections.emptyList();
    }

    @Override
    public String toDescriptor() {
        return objectClone.toDescriptor();
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }
        return arrayType.equals(((ArrayCloneMethodDeclaration) o).arrayType);
    }

    @Override
    public int hashCode() {
        return arrayType.hashCode();
    }

    @Override
    public String toString() {
        return "ArrayCloneMethodDeclaration{arrayType=" + arrayType.describe() + "}";
    }
}
