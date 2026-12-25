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

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.core.Is.is;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.resolution.MethodUsage;
import com.github.javaparser.resolution.Navigator;
import com.github.javaparser.resolution.model.typesystem.ReferenceTypeImpl;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.AbstractResolutionTest;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

class JavaParserAnonymousClassDeclarationTest extends AbstractResolutionTest {

    private final ReflectionTypeSolver solver = new ReflectionTypeSolver();

    @Test
    void anonymousClassAsMethodArgument() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar1");
        MethodCallExpr methodCall = Navigator.findMethodCall(method, "of").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertThat(
                methodUsage.getDeclaration().getQualifiedSignature(),
                is("AnonymousClassDeclarations.ParDo.of(AnonymousClassDeclarations.DoFn<I, O>)"));
        assertThat(
                methodUsage.getQualifiedSignature(),
                is(
                        "AnonymousClassDeclarations.ParDo.of(AnonymousClassDeclarations.DoFn<java.lang.Integer, java.lang.Long>)"));
    }

    @Test
    void callingSuperClassInnerClassMethod() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar2");
        MethodCallExpr methodCall =
                Navigator.findMethodCall(method, "innerClassMethod").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertThat(
                methodUsage.getQualifiedSignature(),
                is("AnonymousClassDeclarations.DoFn.ProcessContext.innerClassMethod()"));
    }

    @Test
    void callingAnonymousClassInnerMethod() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar3");
        MethodCallExpr methodCall =
                Navigator.findMethodCall(method, "callAnnonClassInnerMethod").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertTrue(methodUsage.getQualifiedSignature().startsWith("AnonymousClassDeclarations"));
        assertTrue(methodUsage.getQualifiedSignature().contains("Anonymous-"));
        assertTrue(methodUsage.getQualifiedSignature().endsWith("callAnnonClassInnerMethod()"));
    }

    @Test
    void usingAnonymousSuperClassInnerType() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar4");
        MethodCallExpr methodCall = Navigator.findMethodCall(method, "toString").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertThat(methodUsage.getQualifiedSignature(), is("java.lang.Enum.toString()"));
    }

    @Test
    void usingAnonymousClassInnerType() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar5");
        MethodCallExpr methodCall = Navigator.findMethodCall(method, "toString").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertThat(methodUsage.getQualifiedSignature(), is("java.lang.Enum.toString()"));
    }

    @Test
    void callingScopedAnonymousClassInnerMethod() {
        CompilationUnit cu = parseSample("AnonymousClassDeclarations");
        ClassOrInterfaceDeclaration aClass = Navigator.demandClass(cu, "AnonymousClassDeclarations");
        MethodDeclaration method = Navigator.demandMethod(aClass, "fooBar6");
        MethodCallExpr methodCall =
                Navigator.findMethodCall(method, "innerClassMethod").get();

        CombinedTypeSolver combinedTypeSolver = new CombinedTypeSolver();
        combinedTypeSolver.add(new ReflectionTypeSolver());
        MethodUsage methodUsage = JavaParserFacade.get(combinedTypeSolver).solveMethodAsUsage(methodCall);

        assertThat(
                methodUsage.getQualifiedSignature(),
                is("AnonymousClassDeclarations.DoFn.ProcessContext.innerClassMethod()"));
    }

    private JavaParserAnonymousClassDeclaration anonymousClass(String code) {
        return new JavaParserAnonymousClassDeclaration(
                StaticJavaParser.parse(code).findFirst(ObjectCreationExpr.class).get(), solver);
    }

    @Test
    void anonymousImplementationDirectlyExtendsObjectAndImplementsOnlyTheNamedInterface() {
        JavaParserAnonymousClassDeclaration declaration = anonymousClass(
                "interface Parent {} interface Child<T> extends Parent {} class C { Object o = new Child<String>() {}; }");

        assertThat(declaration.getSuperClass().get().describe(), is("java.lang.Object"));
        assertThat(declaration.getInterfaces().size(), is(1));
        assertThat(declaration.getInterfaces().get(0).describe(), is("Child<java.lang.String>"));
        assertThat(declaration.getAncestors().size(), is(2));
        assertTrue(declaration.getAllInterfaces().stream()
                .anyMatch(i -> i.describe().equals("Parent")));
        assertTrue(declaration.canBeAssignedTo(solver.solveType("java.lang.Object")));
    }

    @Test
    void anonymousSubclassInheritsInterfacesThroughItsParameterizedSuperclass() {
        JavaParserAnonymousClassDeclaration declaration =
                anonymousClass("class C { Object o = new java.util.ArrayList<String>() {}; }");

        assertThat(declaration.getSuperClass().get().describe(), is("java.util.ArrayList<java.lang.String>"));
        assertTrue(declaration.getInterfaces().isEmpty());
        assertThat(declaration.getAncestors().size(), is(1));
        assertTrue(declaration.getAllInterfaces().stream()
                .anyMatch(i -> i.describe().equals("java.util.List<java.lang.String>")));
        assertTrue(solver.solveType("java.util.ArrayList").isAssignableBy(declaration));
        assertTrue(solver.solveType("java.util.List").isAssignableBy(declaration));
        assertFalse(solver.solveType("java.lang.Number").isAssignableBy(declaration));
        assertFalse(declaration.isAssignableBy(solver.solveType("java.util.ArrayList")));
    }

    @Test
    void anonymousSubclassOfRawTypeHasRawSuperclass() {
        JavaParserAnonymousClassDeclaration declaration =
                anonymousClass("class C { Object o = new java.util.ArrayList() {}; }");
        assertTrue(declaration.getSuperClass().get().isRawType());
    }

    @Test
    void anonymousClassIdentityBelongsToTheCreationExpression() {
        CompilationUnit cu =
                StaticJavaParser.parse("class C { Object a = new Object() {}; Object b = new Object() {}; }");
        ObjectCreationExpr first = cu.findAll(ObjectCreationExpr.class).get(0);
        ObjectCreationExpr second = cu.findAll(ObjectCreationExpr.class).get(1);
        JavaParserAnonymousClassDeclaration declaration = new JavaParserAnonymousClassDeclaration(first, solver);
        JavaParserAnonymousClassDeclaration same = new JavaParserAnonymousClassDeclaration(first, solver);
        JavaParserAnonymousClassDeclaration different = new JavaParserAnonymousClassDeclaration(second, solver);

        assertThat(new ReferenceTypeImpl(declaration), is(new ReferenceTypeImpl(same)));
        assertFalse(declaration.equals(different));
        assertFalse(declaration.getId().equals(different.getId()));
        assertThat(declaration.hashCode(), is(same.hashCode()));
        assertTrue(declaration.isAssignableBy(same));
        assertTrue(declaration.isAssignableBy(new ReferenceTypeImpl(same)));
        assertTrue(declaration.canBeAssignedTo(same));
        assertFalse(declaration.isAssignableBy(different));
        assertFalse(declaration.canBeAssignedTo(different));
    }

    @Test
    void anonymousComparatorInheritsObjectMethods() {
        CompilationUnit cu = StaticJavaParser.parse("class C { Object o = new java.util.Comparator<String>() {"
                + " public int compare(String a, String b) { this.toString(); equals(a); return 0; } }; }");
        assertThat(resolveCall(cu, "toString"), is("java.lang.Object.toString()"));
        assertThat(resolveCall(cu, "equals"), is("java.lang.Object.equals(java.lang.Object)"));
    }

    private String resolveCall(CompilationUnit cu, String name) {
        return JavaParserFacade.get(solver)
                .solve(Navigator.findMethodCall(cu, name).get())
                .getCorrespondingDeclaration()
                .getQualifiedSignature();
    }

    @Test
    void missingTypeArgumentDoesNotPreventResolvingUnrelatedMethods() {
        CompilationUnit cu = StaticJavaParser.parse("class C { Object o = new java.util.ArrayList<Missing>() {"
                + " void f() { size(); g(); } void g() {} }; }");
        assertThat(resolveCall(cu, "size"), is("java.util.ArrayList.size()"));
        assertTrue(resolveCall(cu, "g").endsWith(".g()"));
        assertThat(
                JavaParserFacade.get(solver)
                        .getType(Navigator.findMethodCall(cu, "size").get())
                        .describe(),
                is("int"));
    }

    @Test
    void missingTypeArgumentPreservesKnownArguments() {
        JavaParserAnonymousClassDeclaration declaration =
                anonymousClass("class C { Object o = new java.util.HashMap<String, Missing>() {}; }");
        assertThat(
                declaration.getSuperClass().get().typeParametersValues().get(0).describe(), is("java.lang.String"));
    }

    @Test
    void inheritedMethodReturnsSubstitutedType() {
        CompilationUnit cu = StaticJavaParser.parse("class C { Object o = new java.util.ArrayList<String>() {"
                + " String f() { return this.get(0); } }; }");
        assertThat(
                JavaParserFacade.get(solver)
                        .getType(Navigator.findMethodCall(cu, "get").get())
                        .describe(),
                is("java.lang.String"));
    }

    private String fieldType(String ancestors, String type) {
        CompilationUnit cu = StaticJavaParser.parse("import java.util.Date; import java.util.List; " + ancestors
                + " class B extends A {} class C extends B {} class D { Object o = new C() { " + type + " field; }; }");
        return fieldType(cu);
    }

    private String fieldType(CompilationUnit cu) {
        return JavaParserFacade.get(solver)
                .convertToUsage(cu.findFirst(ObjectCreationExpr.class)
                        .get()
                        .findFirst(FieldDeclaration.class)
                        .get()
                        .getVariable(0)
                        .getType())
                .describe();
    }

    @Test
    void explicitConstructorTypeArgumentsDoNotInterfereWithBodyTypeLookup() {
        CompilationUnit cu = StaticJavaParser.parse(
                "class G { <T> G(T value) {} } class C { Object o = new <String>G(\"a\") { String field; }; }");
        assertThat(fieldType(cu), is("java.lang.String"));
    }

    @Test
    void resolvesQualifiedMemberTypeThroughInheritedClass() {
        assertThat(fieldType("class A { static class Sub { static class Test {} } }", "Sub.Test"), is("A.Sub.Test"));
    }

    @Test
    void unresolvedAncestorDoesNotPreventLookingUpString() {
        assertThat(fieldType("class A extends Missing {}", "String"), is("java.lang.String"));
    }

    @Test
    void privateNestedTypeDoesNotShadowImport() {
        assertThat(fieldType("class A { private static class Date {} }", "Date"), is("java.util.Date"));
    }

    @Test
    void qualifiedSuperclassNameDoesNotShadowImportInAnonymousBody() {
        CompilationUnit cu = StaticJavaParser.parse(
                "import java.util.List; class C { Object o = new java.awt.List() { List<String> field; }; }");
        assertThat(fieldType(cu), is("java.util.List<java.lang.String>"));
    }

    @Test
    void instantiatedTypeArgumentsAreOutsideTheAnonymousBody() {
        CompilationUnit cu =
                StaticJavaParser.parse("class C { Object o = new java.util.ArrayList<String>() { class String {} }; }");
        ObjectCreationExpr creation = cu.findFirst(ObjectCreationExpr.class).get();
        assertThat(
                JavaParserFacade.get(solver).convertToUsage(creation.getType()).describe(),
                is("java.util.ArrayList<java.lang.String>"));
        assertThat(
                new JavaParserAnonymousClassDeclaration(creation, solver)
                        .getSuperClass()
                        .get()
                        .describe(),
                is("java.util.ArrayList<java.lang.String>"));
    }

    @Test
    void distantAncestorNameDoesNotShadowImport() {
        assertThat(
                fieldType("class A extends java.awt.List {}", "List<String>"), is("java.util.List<java.lang.String>"));
    }

    @Test
    void inheritsNestedTypeFromDistantAncestor() {
        assertThat(fieldType("class A { public static class Nested {} }", "Nested"), is("A.Nested"));
    }
}
