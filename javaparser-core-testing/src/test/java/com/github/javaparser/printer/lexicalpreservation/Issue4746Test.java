/*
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

import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import java.util.ArrayList;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/*
 * The type of the variables of a field or local variable declaration is written once, in front of the variables,
 * but each variable holds its own copy of it, outside its range (a phantom node). The changes made to that type
 * must be printed, whatever the property changed and whatever the changes made before.
 */
class Issue4746Test extends AbstractLexicalPreservingTest {

    @Test
    void removingScopeOfLocalVariableTypes() {
        String code = "package testpackage;\n"
                + "\n"
                + "public class TestClass\n"
                + "{\n"
                + " public void method1()\n"
                + " {\n"
                + "  // Map and Map.Entry\n"
                + "\n"
                + "  java.util.Map<Object, String> m = null;\n"
                + "  java.util.Map.Entry<Long, Integer> m1 = null;\n"
                + " }\n"
                + "}\n";
        considerCode(code);

        removeJavaUtilScopes();

        assertEquals(code.replace("java.util.Map", "Map"), LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "class A { java.util.List<String> f; }",
                "class A { java.util.List<String> f, g; }",
                "class A { java.util.List<String>[] f; }",
                "class A { java.util.List<String> f[]; }",
                "class A { java.util.List<String>[] f, g[]; }",
                "class A { Foo<java.util.List<String>> f; }",
                "class A { void m() { java.util.List<String> l = null; } }",
                "class A { void m() { for (java.util.Iterator<String> i = null; ; ) { } } }",
                "class A { void m() { for (java.util.List<String> l : x) { } } }",
                "class A { void m() { try (java.util.Scanner s = null) { } } }",
                "class A { java.util./* keep */List< String /* key */, Integer > f  =  null; }"
            })
    void removingScopeOfWrittenType(String code) {
        considerCode(code);

        removeJavaUtilScopes();

        assertEquals(code.replace("java.util.", ""), LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "class A { java/* a */./* b */util.List f; }",
                "class A { void m() { java.util./* a */List<String> l = null; } }",
                "class A { java.util.List<String> /* a */ f, /* b */ g; }"
            })
    void printingCommentsWrittenInsideWrittenType(String code) {
        considerCode(code);

        assertEquals(code, LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "class A { java/* a */.util.List f; } | class A { java.util.List f; }",
                "class A { java/* a */./* b */util.List f; } | class A { java.util.List f; }",
                "class A { void m() { java.util./* a */List<String> l = null; } } | class A { void m() { java.util.List<String> l = null; } }"
            })
    void removingCommentsWrittenInsideWrittenType(String code, String expected) {
        considerCode(code);

        new ArrayList<>(cu.getAllContainedComments()).forEach(Comment::remove);

        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void replacingCommentWrittenInsideWrittenType() {
        considerCode("class A { java/* a */.util.List f; }");

        cu.findFirst(VariableDeclarator.class).get().setBlockComment("b");

        assertEquals("class A { java/*b*/.util.List f; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void addingScopeToWrittenType() {
        considerCode("class A { void m() { List<String> l = null; } }");

        listType().setScope(new ClassOrInterfaceType(new ClassOrInterfaceType(null, "java"), "util"));

        assertEquals("class A { void m() { java.util.List<String> l = null; } }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void changingScopeOfScopeOfWrittenType() {
        considerCode("class A { java.util.List<String> f; }");

        cu.findFirst(ClassOrInterfaceType.class, type -> type.getNameAsString().equals("util"))
                .get()
                .setScope(new ClassOrInterfaceType(null, "jdk"));

        assertEquals("class A { jdk.util.List<String> f; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void renamingWrittenType() {
        considerCode("class A { java.util.List<String> f; }");

        listType().setName("Collection");

        assertEquals("class A { java.util.Collection<String> f; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void replacingTypeArgumentOfWrittenType() {
        considerCode("class A { void m() { java.util.List<String> l = null; } }");

        listType().getTypeArguments().get().set(0, new ClassOrInterfaceType(null, "Integer"));

        assertEquals("class A { void m() { java.util.List<Integer> l = null; } }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void renamingWrittenTypeThenRemovingItsScope() {
        considerCode("class A { java.util.List<String> f; }");

        listType().setName("Collection");
        listType().setScope(null);

        assertEquals("class A { Collection<String> f; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingScopeThenReplacingTypeOfField() {
        considerCode("class A { java.util.List<String> f; }");

        removeJavaUtilScopes();
        cu.findFirst(VariableDeclarator.class).get().setType(new ClassOrInterfaceType(null, "Collection"));

        assertEquals("class A { Collection f; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingScopeThenReplacingTypeOfLocalVariable() {
        considerCode("class A { void m() { java.util.List<String> l = null; } }");

        removeJavaUtilScopes();
        listType().replace(new ClassOrInterfaceType(null, "Collection"));

        assertEquals("class A { void m() { Collection l = null; } }", LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "class A { java.util.List<String> f, g; } | class A { Collection f, g; }",
                "class A { int f, g; } | class A { Collection f, g; }"
            })
    void replacingAllTypes(String code, String expected) {
        considerCode(code);

        removeJavaUtilScopes();
        cu.findFirst(FieldDeclaration.class).get().setAllTypes(new ClassOrInterfaceType(null, "Collection"));

        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingScopeThenRemovingFirstVariable() {
        considerCode("class A { java.util.List<String> f, g; }");

        removeJavaUtilScopes();
        cu.findFirst(VariableDeclarator.class).get().remove();

        assertEquals("class A { List<String> g; }", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void removingScopeThenAddingVariable() {
        considerCode("class A { java.util.List<String> f; }");

        removeJavaUtilScopes();
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.addVariable(new VariableDeclarator(field.getVariable(0).getType().clone(), "g"));

        assertEquals("class A { List<String> f, g; }", LexicalPreservingPrinter.print(cu));
    }

    private ClassOrInterfaceType listType() {
        return cu.findFirst(ClassOrInterfaceType.class, type -> type.getNameAsString()
                        .matches("List|Collection"))
                .get();
    }

    private void removeJavaUtilScopes() {
        cu.findAll(ClassOrInterfaceType.class, type -> type.getScope()
                        .map(scope -> scope.asString().equals("java.util"))
                        .orElse(false))
                .forEach(type -> type.setScope(null));
    }
}
