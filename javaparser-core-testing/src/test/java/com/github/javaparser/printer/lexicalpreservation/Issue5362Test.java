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

package com.github.javaparser.printer.lexicalpreservation;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.CastExpr;
import com.github.javaparser.ast.expr.MarkerAnnotationExpr;
import com.github.javaparser.ast.expr.TypePatternExpr;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.IntersectionType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.TypeParameter;
import com.github.javaparser.ast.type.WildcardType;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * The annotations written in front of a type are part of it (JLS 4.2, 4.3, 4.4 and 4.5.1): they are in its range, and
 * in its text when it is printed, changed, moved or removed.
 */
class Issue5362Test extends AbstractLexicalPreservingTest {

    @BeforeEach
    void setLanguageLevel() {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_21);
    }

    // ---- Range of an annotated type

    @Test
    void rangeOfAClassType() {
        considerExpression("(@A String) obj");

        assertSource("@A String", classType("String"));
    }

    @Test
    void rangeOfAClassTypeWithSeveralAnnotations() {
        considerExpression("(@A @B(1) String) obj");

        assertSource("@A @B(1) String", classType("String"));
    }

    @Test
    void rangeOfAClassTypeWithAnnotatedScope() {
        considerExpression("(@A Outer.@B Inner) obj");

        assertSource("@A Outer.@B Inner", classType("Inner"));
        assertSource("@A Outer", classType("Outer"));
    }

    @Test
    void rangeOfAClassTypeWithACommentAfterItsAnnotation() {
        considerExpression("(@A /* c */ String) obj");

        assertSource("@A /* c */ String", classType("String"));
    }

    @Test
    void rangeOfAPrimitiveType() {
        considerExpression("(@A int) 1");

        assertSource("@A int", first(PrimitiveType.class));
    }

    @Test
    void rangeOfAnArrayType() {
        considerExpression("(@A String[]) obj");

        assertSource("@A String[]", first(ArrayType.class));
    }

    @Test
    void rangeOfAnIntersectionType() {
        considerExpression("(@A Foo & @B Bar) obj");

        assertSource("@A Foo & @B Bar", first(IntersectionType.class));
    }

    @Test
    void rangeOfAWildcard() {
        considerCode("class X { List<@A ? extends Foo> l; }");

        assertSource("@A ? extends Foo", first(WildcardType.class));
    }

    @Test
    void rangeOfATypeParameter() {
        considerCode("class X<@A T extends Foo> {}");

        assertSource("@A T extends Foo", first(TypeParameter.class));
    }

    // The annotations and the modifiers belong to the pattern (JLS 9.7.4 and 14.30.1), not to its type
    @Test
    void rangeOfTheTypeOfAPatternLeavesOutAnAnnotation() {
        considerExpression("obj instanceof final @A String s");

        assertSource("String", classType("String"));
        assertSource("final @A String s", first(TypePatternExpr.class));
    }

    @Test
    void rangeOfTheTypeOfAPatternLeavesOutAModifier() {
        considerExpression("obj instanceof @A final String s");

        assertSource("String", classType("String"));
        assertSource("@A final String s", first(TypePatternExpr.class));
    }

    @Test
    void noRangeWithoutStoredTokens() {
        ParserConfiguration configuration = new ParserConfiguration().setStoreTokens(false);

        ParseResult<CompilationUnit> result =
                new JavaParser(configuration).parse("class X<@A T> { List<@A ?> l; Object o = (@A int) 1; }");

        assertTrue(result.isSuccessful());
        assertFalse(result.getResult()
                .get()
                .findFirst(TypeParameter.class)
                .get()
                .getTokenRange()
                .isPresent());
    }

    // ---- Rename an annotated type

    @Test
    void renameTypeOfACast() {
        considerExpression("(@A String) obj");

        classType("String").setName("Renamed");

        assertPrinted("(@A Renamed) obj");
    }

    @Test
    void renameTypeOfAnInstanceOf() {
        considerExpression("obj instanceof @A String");

        classType("String").setName("Renamed");

        assertPrinted("obj instanceof @A Renamed");
    }

    @Test
    void renameTypeOfATypePattern() {
        considerExpression("obj instanceof @A String s");

        classType("String").setName("Renamed");

        assertPrinted("obj instanceof @A Renamed s");
    }

    @Test
    void renameTypeOfARecordPattern() {
        considerExpression("obj instanceof @A Box(String s)");

        classType("Box").setName("Renamed");

        assertPrinted("obj instanceof @A Renamed(String s)");
    }

    @Test
    void renameCreatedType() {
        considerExpression("new @A Foo()");

        classType("Foo").setName("Renamed");

        assertPrinted("new @A Renamed()");
    }

    @Test
    void renameElementTypeOfACreatedArray() {
        considerExpression("new @A Foo[1]");

        classType("Foo").setName("Renamed");

        assertPrinted("new @A Renamed[1]");
    }

    @Test
    void renameTypeOfAMethodReference() {
        considerExpression("@A Foo::new");

        classType("Foo").setName("Renamed");

        assertPrinted("@A Renamed::new");
    }

    @Test
    void renameExtendedType() {
        considerCode("class X extends @A Foo {}");

        classType("Foo").setName("Renamed");

        assertPrinted("class X extends @A Renamed {}");
    }

    @Test
    void renameImplementedType() {
        considerCode("class X implements I, @A Foo {}");

        classType("Foo").setName("Renamed");

        assertPrinted("class X implements I, @A Renamed {}");
    }

    @Test
    void renamePermittedType() {
        considerCode("sealed class X permits @A Foo {}");

        classType("Foo").setName("Renamed");

        assertPrinted("sealed class X permits @A Renamed {}");
    }

    @Test
    void renameThrownType() {
        considerCode("class X { void m() throws @A E {} }");

        classType("E").setName("Renamed");

        assertPrinted("class X { void m() throws @A Renamed {} }");
    }

    @Test
    void renameCaughtType() {
        considerCode("class X { void m() { try { } catch (E | @A F e) { } } }");

        classType("F").setName("Renamed");

        assertPrinted("class X { void m() { try { } catch (E | @A Renamed e) { } } }");
    }

    @Test
    void renameTypeParameter() {
        considerCode("class X<@A T> {}");

        first(TypeParameter.class).setName("U");

        assertPrinted("class X<@A U> {}");
    }

    @Test
    void renameClassWithAnAnnotatedTypeParameter() {
        considerCode("class X<@A T> {}");

        first(ClassOrInterfaceDeclaration.class).setName("Y");

        assertPrinted("class Y<@A T> {}");
    }

    @Test
    void changePrimitiveType() {
        considerExpression("(@A int) 1");

        first(PrimitiveType.class).setType(PrimitiveType.Primitive.LONG);

        assertPrinted("(@A long) 1");
    }

    // ---- Change the annotations of a type

    @Test
    void addAnnotation() {
        considerExpression("(@A String) obj");

        classType("String").addAnnotation(new MarkerAnnotationExpr("B"));

        assertPrinted("(@A @B String) obj");
    }

    @Test
    void renameAnnotation() {
        considerExpression("(@A String) obj");

        classType("String").getAnnotation(0).setName("B");

        assertPrinted("(@B String) obj");
    }

    @Test
    void removeAnnotation() {
        considerExpression("(@A String) obj");

        classType("String").getAnnotations().remove(0);

        assertPrinted("(String) obj");
    }

    // ---- Replace, remove or move an annotated type

    @Test
    void replaceTypeOfACast() {
        considerExpression("(@A String) obj");

        first(CastExpr.class).setType(new ClassOrInterfaceType(null, "Bar"));

        assertPrinted("(Bar) obj");
    }

    @Test
    void replaceTypeOfATypePattern() {
        considerExpression("obj instanceof @A String s");

        first(TypePatternExpr.class).setType(new ClassOrInterfaceType(null, "Integer"));

        assertPrinted("obj instanceof @A Integer s");
    }

    @Test
    void addModifierToATypePattern() {
        considerExpression("obj instanceof @A String s");

        first(TypePatternExpr.class).setModifiers(Modifier.Keyword.FINAL);

        assertPrinted("obj instanceof @A final String s");
    }

    @Test
    void removeExtendedType() {
        considerCode("class X extends @A Foo {}");

        first(ClassOrInterfaceDeclaration.class).getExtendedTypes().remove(0);

        assertPrinted("class X {}");
    }

    @Test
    void removeImplementedType() {
        considerCode("class X implements @A Foo, I {}");

        first(ClassOrInterfaceDeclaration.class).getImplementedTypes().remove(0);

        assertPrinted("class X implements I {}");
    }

    @Test
    void removeThrownType() {
        considerCode("class X { void m() throws @A E {} }");

        first(MethodDeclaration.class).setThrownExceptions(new NodeList<>());

        assertPrinted("class X { void m() {} }");
    }

    @Test
    void moveTypeOfACastToTheExtendedTypes() {
        considerCode("class X { Object o = (@A Foo) obj; }");
        ClassOrInterfaceType type = classType("Foo");

        first(CastExpr.class).setType(new ClassOrInterfaceType(null, "Bar"));
        first(ClassOrInterfaceDeclaration.class).addExtendedType(type);

        assertPrinted("class X extends @A Foo { Object o = (Bar) obj; }");
    }

    // ---- Helpers

    // The code considered by the test, given as a compilation unit or as an expression
    private Node root() {
        return cu != null ? cu : expression;
    }

    private <N extends Node> N first(Class<N> nodeType) {
        return root().findFirst(nodeType).get();
    }

    private ClassOrInterfaceType classType(String name) {
        return root().findFirst(ClassOrInterfaceType.class, type -> type.getNameAsString()
                        .equals(name))
                .get();
    }

    // Checks the source code covered by the range of a node
    private void assertSource(String expected, Node node) {
        assertEquals(expected, node.getTokenRange().get().toString());
    }

    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(root()));
    }
}
