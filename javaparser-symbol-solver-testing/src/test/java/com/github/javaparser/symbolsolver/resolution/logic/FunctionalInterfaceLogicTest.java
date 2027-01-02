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

package com.github.javaparser.symbolsolver.resolution.logic;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.mockito.Mockito.mock;
import static org.mockito.Mockito.when;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.Navigator;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedInterfaceDeclaration;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.logic.FunctionalInterfaceLogic;
import com.github.javaparser.resolution.types.ResolvedArrayType;
import com.github.javaparser.resolution.types.ResolvedPrimitiveType;
import com.github.javaparser.symbolsolver.AbstractSymbolResolutionTest;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserInterfaceDeclaration;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Arrays;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

class FunctionalInterfaceLogicTest extends AbstractSymbolResolutionTest {

    private TypeSolver typeSolver;

    @BeforeEach
    void setup() throws Exception {
        CombinedTypeSolver combinedtypeSolver = new CombinedTypeSolver();
        combinedtypeSolver.add(new ReflectionTypeSolver());
        typeSolver = combinedtypeSolver;
    }

    /*
     * A simple example of a functional interface
     */
    @Test
    void simpleExampleOfFunctionnalInterface() {
        String code = "interface Runnable {\n" + "    void run();\n" + "}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * The following interface is not functional because it declares nothing which
     * is not already a member of Object
     */
    @Test
    void notFunctionalBecauseItDeclaresNothingWhichIsNotAlreadyAMemberOfObject() {
        String code = "interface NonFunc {\n" + "    boolean equals(Object obj);\n" + "}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl =
                cu.findFirst(ClassOrInterfaceDeclaration.class).get();
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertFalse(methodUsage.isPresent());
    }

    /*
     * its subinterface can be functional by declaring an abstract method which is
     * not a member of Object
     */
    @Test
    void subinterfaceCanBeFunctionalByDclaringAnAbstractMethodWhichIsNotAMemberOfObject() {
        String code = "interface NonFunc {\n"
                + "    boolean equals(Object obj);\n" + "}\n"
                + "interface Func extends NonFunc {\n"
                + "    int compare(String o1, String o2);\n" + "}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Func");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * the well known interface java.util.Comparator<T> is functional because it has
     * one abstract non-Object method:
     */
    @Test
    void isFunctionalBecauseItHasOneAbstractNonObjectMethod() {
        String code = "interface Comparator<T> {\n"
                + "    boolean equals(Object obj);\n"
                + "    int compare(T o1, T o2);\n" + "}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Comparator");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * The following interface is not functional because while it only declares one
     * abstract method which is not a member of Object, it declares two abstract
     * methods which are not public members of Object:
     */
    @Test
    void isNotFunctionalBecauseItDeclaresTwoAbstractMethodsWhichAreNotPublicMembersOfObject() {
        String code = "interface Foo {\n" + "    int m();\n" + "    Object clone();\n" + "}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Foo");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertFalse(methodUsage.isPresent());
    }

    /*
     * Z is a functional interface because while it inherits two abstract methods
     * which are not members of Object, they have the same signature, so the
     * inherited methods logically represent a single method:
     */
    @Test
    void isFunctionalInterfaceBecauseInheritedAbstractMethodsHaveTheSameSignature() {
        String code = "interface X { int m(Iterable<String> arg); }\n"
                + "interface Y { int m(Iterable<String> arg); }\n"
                + "interface Z extends X, Y {}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Z");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * Z is a functional interface in the following interface hierarchy because Y.m
     * is a subsignature of X.m and is return-type-substitutable for X.m (JLS §9.8).
     * The raw Iterable of X.m is not a subtype of Iterable<String> (JLS §4.10.2), so
     * Y.m is selected whatever the order of the methods (JLS §9.9).
     */
    @Test
    void isFunctionalInterfaceBecauseOfSubsignatureAndSubstitutableReturnType() {
        String code = "interface X { Iterable m(Iterable<String> arg); }\n"
                + "interface Y { Iterable<String> m(Iterable arg); }\n"
                + "interface Z extends X, Y {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertEquals("java.lang.Iterable<java.lang.String>", returnTypeOf(methodUsage));
        }
    }

    /*
     * the definition of "functional interface" respects the fact that an interface
     * may only have methods with override-equivalent signatures if one is
     * return-type-substitutable for all the others. Thus, in the following
     * interface hierarchy where Z causes a compile-time error, Z is not a
     * functional interface: (because none of its abstract members are
     * return-type-substitutable for all other abstract members)
     */
    @Test
    void isNotFunctionalInterfaceBecauseNoneOfItsAbstractMembersAreReturnTypeSubstitutableForAllOtherAbstractMembers() {
        String code = "interface X { long m(); }\n" + "interface Y { int m(); }\n" + "interface Z extends X, Y {}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Z");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertFalse(methodUsage.isPresent());
    }

    /*
     * In the following example, the declarations of Foo<T,N> and Bar are legal: in
     * each, the methods called m are not subsignatures of each other, but do have
     * different erasures. Still, the fact that the methods in each are not
     * subsignatures means Foo<T,N> and Bar are not functional interfaces. However,
     * Baz is a functional interface because the methods it inherits from
     * Foo<Integer,Integer> have the same signature and so logically represent a
     * single method.
     */
    @Test
    void bazIsAFunctionalInterfaceBecauseMethodsItInheritsFromFooHaveTheSameSignature() {
        String code = "interface Foo<T, N extends Number> {\n"
                + "    void m(T arg);\n"
                + "    void m(N arg);\n"
                + "}\n"
                + "interface Bar extends Foo<String, Integer> {}\n"
                + "interface Baz extends Foo<Integer, Integer> {}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Baz");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());

        classOrInterfaceDecl = Navigator.demandInterface(cu, "Bar");
        resolvedDecl = new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertFalse(methodUsage.isPresent());
    }

    /*
     * Functional: signatures are logically "the same"
     */
    @Test
    void withGenericMethodsWithSameSignatures() {
        String code = "interface Action<T> {};\n"
                + "interface X { <T> T execute(Action<T> a); }\n"
                + "interface Y { <S> S execute(Action<S> a); }\n"
                + "interface Exec extends X, Y {}\n";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Exec");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * Error: different signatures, same erasure. Neither signature is a subsignature of the other
     * (the methods declare a different number of type parameters), so the interface is not
     * functional: javac reports a name clash between the two execute methods.
     */
    @Test
    void withGenericMethodsWithDifferentSignaturesAndSameErasure() {
        String code = "interface Action<T> {};\n"
                + "interface X { <T>   T execute(Action<T> a); }\n"
                + "interface Y { <S,T> S execute(Action<S> a); }\n"
                + "interface Exec extends X, Y {}";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Exec");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertFalse(methodUsage.isPresent());
    }

    /*
     * Functional interfaces can be generic, such as
     * java.util.function.Predicate<T>. Such a functional interface may be
     * parameterized in a way that produces distinct abstract methods - that is,
     * multiple methods that cannot be legally overridden with a single declaration.
     * Per JLS §9.8, I.m is return-type-substitutable for J.m and K.m.
     */
    @Test
    void genericFunctionalInterfacesWithReturnTypeSubstituable() {
        String code = "interface I    { Object m(Class c); }\r\n"
                + "interface J<S> { S m(Class<?> c); }\r\n"
                + "interface K<T> { T m(Class<?> c); }\r\n"
                + "interface Functional<S,T> extends I, J<S>, K<T> {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Functional")) {
            assertEquals("java.lang.Object", returnTypeOf(methodUsage));
        }
    }

    /*
     * Regression tests for https://github.com/javaparser/javaparser/issues/3625
     *
     * Before the fix, getFunctionalMethod(ResolvedType) called asReferenceType() without first
     * checking whether the type actually was a reference type. Passing a primitive or an array
     * caused an UnsupportedOperationException to be thrown instead of returning Optional.empty().
     *
     * Since a functional interface must be an interface (JLS §9.8), which is always a reference
     * type, returning empty() for these types is semantically correct, not just a safe fallback.
     */

    /**
     * A primitive type (e.g. int) is not a reference type and therefore can never be a functional
     * interface. The method must return empty() instead of throwing UnsupportedOperationException.
     */
    @Test
    void getFunctionalMethodReturnEmptyForPrimitiveType() {
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(ResolvedPrimitiveType.INT);
        assertFalse(methodUsage.isPresent());
    }

    /**
     * An array type (e.g. int[]) is not a reference type and therefore can never be a functional
     * interface. The method must return empty() instead of throwing UnsupportedOperationException.
     */
    @Test
    void getFunctionalMethodReturnEmptyForArrayType() {
        Optional<MethodUsage> methodUsage =
                FunctionalInterfaceLogic.getFunctionalMethod(new ResolvedArrayType(ResolvedPrimitiveType.INT));
        assertFalse(methodUsage.isPresent());
    }

    @Test
    void genericFunctionalInterfacesWithGenericParameter() {
        String code =
                "    public interface Foo<T> extends java.util.function.Function<String, T> {\n" + "        @Override\n"
                        + "        T apply(String c);\n"
                        + "    }\n";

        CompilationUnit cu = StaticJavaParser.parse(code);
        ClassOrInterfaceDeclaration classOrInterfaceDecl = Navigator.demandInterface(cu, "Foo");
        ResolvedInterfaceDeclaration resolvedDecl =
                new JavaParserInterfaceDeclaration(classOrInterfaceDecl, typeSolver);
        Optional<MethodUsage> methodUsage = FunctionalInterfaceLogic.getFunctionalMethod(resolvedDecl);
        assertTrue(methodUsage.isPresent());
    }

    /*
     * Regression tests for https://github.com/javaparser/javaparser/issues/5210
     *
     * getFunctionalMethod compared every abstract method with the first one only, in the iteration order
     * of a HashSet, and compared the return types of the declarations rather than the return types seen
     * from the tested interface. The result changed from one run to the next, and could be an
     * UnsupportedOperationException. Each case below is checked with the methods visited in both orders.
     */

    /**
     * Collection is not functional. Its iterator() methods, declared by Collection and by Iterable, return
     * Iterator<E> and Iterator<T>; when they were compared first, an exception was thrown.
     */
    @Test
    void collectionIsNotFunctionalWhenItsIteratorMethodsAreComparedFirst() {
        ResolvedReferenceTypeDeclaration collection = typeSolver.solveType("java.util.Collection");
        Comparator<MethodUsage> iteratorFirst = Comparator.comparing(
                        (MethodUsage m) -> !m.getName().equals("iterator"))
                .thenComparing(MethodUsage::getQualifiedSignature);

        assertFalse(getFunctionalMethodInOrder(collection, iteratorFirst).isPresent());
        assertFalse(
                getFunctionalMethodInOrder(collection, iteratorFirst.reversed()).isPresent());
    }

    /**
     * Return types are compared as seen from the tested interface: Iterator<T> of X, seen from Y<E>,
     * is Iterator<E>.
     */
    @Test
    void inheritedReturnTypesAreComparedAsSeenFromTheInterface() {
        String code = "interface X<T> { java.util.Iterator<T> iterator(); }\n"
                + "interface Y<E> extends X<E> { java.util.Iterator<E> iterator(); }";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Y")) {
            assertEquals("java.util.Iterator<E>", returnTypeOf(methodUsage));
        }
    }

    /**
     * A covariant return type is selected (JLS §9.9).
     */
    @Test
    void covariantReturnTypeIsSelected() {
        String code =
                "interface X { Number get(); }\n" + "interface Y { Integer get(); }\n" + "interface Z extends X, Y {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertEquals("java.lang.Integer", returnTypeOf(methodUsage));
        }
    }

    /**
     * A covariant array return type is selected (JLS §9.9).
     */
    @Test
    void covariantArrayReturnTypeIsSelected() {
        String code = "interface X { Object[] get(); }\n"
                + "interface Y { String[] get(); }\n"
                + "interface Z extends X, Y {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertEquals("java.lang.String[]", returnTypeOf(methodUsage));
        }
    }

    /**
     * A raw return type is not a subtype of a parameterized one (JLS §4.10.2), so the parameterized
     * return type is selected (JLS §9.9).
     */
    @Test
    void parameterizedReturnTypeIsSelectedOverRawReturnType() {
        String code = "interface X { java.util.List get(); }\n"
                + "interface Y { java.util.List<String> get(); }\n"
                + "interface Z extends X, Y {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertEquals("java.util.List<java.lang.String>", returnTypeOf(methodUsage));
        }
    }

    /**
     * Example of JLS §9.9: no return type is a subtype of every other one, because the raw LinkedList is
     * not a subtype of List<?>, so LinkedList<String> is selected because it is return-type-substitutable
     * for both LinkedList and List<?>.
     */
    @Test
    void mostSubstitutableReturnTypeIsSelectedWhenNoneIsASubtypeOfEveryOther() {
        String code = "interface A { java.util.LinkedList get(); }\n"
                + "interface B { java.util.LinkedList<String> get(); }\n"
                + "interface C { java.util.List<?> get(); }\n"
                + "interface Z extends A, B, C {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertEquals("java.util.LinkedList<java.lang.String>", returnTypeOf(methodUsage));
        }
    }

    /**
     * No return type is return-type-substitutable for the other one, so the interface is not functional.
     */
    @Test
    void incompatibleParameterizedReturnTypesAreNotFunctional() {
        String code = "interface X { java.util.Iterator<String> get(); }\n"
                + "interface Y { java.util.Iterator<Integer> get(); }\n"
                + "interface Z extends X, Y {}";

        for (Optional<MethodUsage> methodUsage : getFunctionalMethodInBothOrders(code, "Z")) {
            assertFalse(methodUsage.isPresent());
        }
    }

    /**
     * The subsignature relation of JLS §8.4.2 is not symmetric: the signature of m(Iterable) is a
     * subsignature of the signature of m(Iterable<String>), because it is its erasure, but not the
     * other way round. Two methods with the same signature are subsignatures of each other, and
     * methods whose erasures differ are not subsignatures at all.
     */
    @Test
    void subSignatureIsNotSymmetric() {
        String code = "interface X { String m(Iterable<String> a); }\n"
                + "interface Y { Object m(Iterable a); }\n"
                + "interface Z { String m(Iterable<String> a); }\n"
                + "interface W { String m(java.util.List<String> a); }";
        CompilationUnit cu = StaticJavaParser.parse(code);
        MethodUsage x = declaredMethod(cu, "X");
        MethodUsage y = declaredMethod(cu, "Y");
        MethodUsage z = declaredMethod(cu, "Z");
        MethodUsage w = declaredMethod(cu, "W");

        assertFalse(x.isSubSignature(y));
        assertTrue(y.isSubSignature(x));
        assertTrue(x.isSubSignature(z));
        assertTrue(z.isSubSignature(x));
        assertFalse(x.isSubSignature(w));
        assertFalse(w.isSubSignature(x));
    }

    private MethodUsage declaredMethod(CompilationUnit cu, String interfaceName) {
        return new MethodUsage(
                new JavaParserInterfaceDeclaration(Navigator.demandInterface(cu, interfaceName), typeSolver)
                        .getDeclaredMethods()
                        .iterator()
                        .next());
    }

    /**
     * Searches the functional method of the interface twice: with its methods visited in ascending order of
     * their qualified signatures, then in descending order.
     */
    private List<Optional<MethodUsage>> getFunctionalMethodInBothOrders(String code, String interfaceName) {
        CompilationUnit cu = StaticJavaParser.parse(code);
        ResolvedInterfaceDeclaration declaration =
                new JavaParserInterfaceDeclaration(Navigator.demandInterface(cu, interfaceName), typeSolver);
        Comparator<MethodUsage> ascending = Comparator.comparing(MethodUsage::getQualifiedSignature);
        return Arrays.asList(
                getFunctionalMethodInOrder(declaration, ascending),
                getFunctionalMethodInOrder(declaration, ascending.reversed()));
    }

    /**
     * Searches the functional method of the declaration with its methods visited in the given order.
     * getAllMethods() returns a HashSet whose iteration order changes from one run to the next: the mock
     * returns the same methods in a fixed order.
     */
    private static Optional<MethodUsage> getFunctionalMethodInOrder(
            ResolvedReferenceTypeDeclaration declaration, Comparator<MethodUsage> order) {
        Set<MethodUsage> methods =
                declaration.getAllMethods().stream().sorted(order).collect(Collectors.toCollection(LinkedHashSet::new));
        ResolvedReferenceTypeDeclaration orderedDeclaration = mock(ResolvedReferenceTypeDeclaration.class);
        when(orderedDeclaration.getAllMethods()).thenReturn(methods);
        return FunctionalInterfaceLogic.getFunctionalMethod(orderedDeclaration);
    }

    /**
     * Describes the return type of the functional method, which must be present.
     */
    private static String returnTypeOf(Optional<MethodUsage> methodUsage) {
        assertTrue(methodUsage.isPresent());
        return methodUsage.get().returnType().describe();
    }
}
