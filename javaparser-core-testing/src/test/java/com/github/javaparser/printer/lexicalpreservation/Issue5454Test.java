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

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.ast.expr.VariableDeclarationExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * The type of a variable is written once, in front of all the variables of the declaration. A comment added to it is
 * written in front of this type.
 */
class Issue5454Test extends AbstractLexicalPreservingTest {

    // ---- Kinds of declaration

    /**
     * The type starts the line: the comment has its own line, and the declaration keeps its indentation.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                "int f = 1;",
                "String f;",
                "java.util.List<String> f;",
                "int[] f;",
                "int f[];",
                "int f, g;",
                "int f, g[];",
                "int f[], g;",
                "int[] f[], g;"
            })
    void blockCommentOfTheTypeOfAField(String field) {
        considerCode("class A {\n    " + field + "\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    /* c */\n    " + field + "\n}\n");
    }

    /**
     * Something is written in front of the type on the line: the comment stays inside the line.
     */
    @Test
    void blockCommentOfTheTypeAfterAModifier() {
        considerCode("class A {\n    private int f;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    private /* c */ int f;\n}\n");
    }

    /**
     * The Javadoc comment and the annotation of the field stay in front of the comment of its type.
     */
    @Test
    void blockCommentOfTheTypeAfterAJavadocCommentAndAnAnnotation() {
        considerCode("class A {\n    /** d */\n    @X\n    int f;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    /** d */\n    @X\n    /* c */\n    int f;\n}\n");
    }

    /**
     * The variables of a method have their type in the text of the expression that declares them.
     */
    @Test
    void blockCommentOfTheTypeOfALocalVariable() {
        considerCode("class A {\n    void m() {\n        int f = 1;\n    }\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    void m() {\n        /* c */\n        int f = 1;\n    }\n}\n");
    }

    /**
     * The comment stays inside the parentheses of the loop.
     */
    @Test
    void blockCommentOfTheTypeOfAForEachVariable() {
        considerCode("class A {\n    void m() {\n        for (int f : l) { }\n    }\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    void m() {\n        for (/* c */ int f : l) { }\n    }\n}\n");
    }

    /**
     * The comment stays inside the parentheses of the try statement.
     */
    @Test
    void blockCommentOfTheTypeOfAResource() {
        considerCode("class A {\n    void m() {\n        try (R f = r()) { }\n    }\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    void m() {\n        try (/* c */ R f = r()) { }\n    }\n}\n");
    }

    // ---- Kinds of comment

    /**
     * The end of line is needed: the line comment would swallow the type.
     */
    @Test
    void lineCommentAfterAModifier() {
        considerCode("class A {\n    private int f;\n}\n");

        typeOfVariable(0).setComment(new LineComment(" c"));

        assertPrinted("class A {\n    private // c\n    int f;\n}\n");
    }

    /**
     * A Markdown comment runs to the end of its line too.
     */
    @Test
    void markdownComment() {
        considerCode("class A {\n    int f;\n}\n");

        typeOfVariable(0).setComment(new MarkdownComment("/// c"));

        assertPrinted("class A {\n    /// c\n    int f;\n}\n");
    }

    /**
     * Every line of the Javadoc comment has the indentation of the field.
     */
    @Test
    void javadocCommentOfSeveralLines() {
        considerCode("class A {\n    int f;\n}\n");

        typeOfVariable(0).setComment(new TraditionalJavadocComment("\n * a\n * b\n "));

        assertPrinted("class A {\n    /**\n     * a\n     * b\n     */\n    int f;\n}\n");
    }

    /**
     * The added end of line is the one of the file, even when the type was created without any.
     */
    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void useTheLineSeparatorOfTheFile(String eol) {
        considerCode("class A {" + eol + "    int f;" + eol + "}" + eol);

        variable(0).setType("String");
        typeOfVariable(0).setComment(new LineComment(" c"));

        assertPrinted("class A {" + eol + "    // c" + eol + "    String f;" + eol + "}" + eol);
    }

    // ---- Several variables

    /**
     * Each variable has its own type in the tree, but a single one is written for all of them.
     */
    @Test
    void commentOfTheTypeOfTheSecondVariable() {
        considerCode("class A {\n    int f, g;\n}\n");

        typeOfVariable(1).setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    /* c */\n    int f, g;\n}\n");
    }

    /**
     * The common type of "int f[], g" is a part of the type of f: "int".
     */
    @ParameterizedTest
    @ValueSource(strings = {"int f, g;", "int f[], g;", "int f, g[];"})
    void commentOfTheMaximumCommonType(String field) {
        considerCode("class A {\n    " + field + "\n}\n");

        field().getMaximumCommonType().get().setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    /* c */\n    " + field + "\n}\n");
    }

    /**
     * The declaration can still be changed once the type of one of its variables has a comment.
     */
    @Test
    void addAModifierAfterTheComment() {
        considerCode("class A {\n    int f, g;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));
        field().addModifier(Modifier.Keyword.FINAL);

        assertPrinted("class A {\n    final /* c */\n    int f, g;\n}\n");
    }

    /**
     * The type is still written when the variable whose type has the comment is removed.
     */
    @Test
    void removeAVariableAfterTheComment() {
        considerCode("class A {\n    private int f, g;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));
        variable(0).remove();

        assertPrinted("class A {\n    private /* c */ int g;\n}\n");
    }

    // ---- Other changes of the comment

    /**
     * The source code is found again when the added comment is removed.
     */
    @ParameterizedTest
    @ValueSource(strings = {"int f;", "private int f;", "int f[], g;"})
    void addThenRemoveTheComment(String field) {
        considerCode("class A {\n    " + field + "\n}\n");

        typeOfVariable(0).setComment(new LineComment(" c"));
        typeOfVariable(0).removeComment();

        assertPrinted("class A {\n    " + field + "\n}\n");
    }

    /**
     * The line comment needs an end of line that the block comment did not have.
     */
    @Test
    void replaceABlockCommentWithALineComment() {
        considerCode("class A {\n    private int f;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));
        typeOfVariable(0).setComment(new LineComment(" d"));

        assertPrinted("class A {\n    private // d\n    int f;\n}\n");
    }

    /**
     * The lines of the new comment have the indentation of the field, which is not in the text of the field.
     */
    @Test
    void replaceTheCommentWithAJavadocCommentOfSeveralLines() {
        considerCode("class A {\n    int f;\n}\n");

        typeOfVariable(0).setComment(new BlockComment(" c "));
        typeOfVariable(0).setComment(new TraditionalJavadocComment("\n * a\n * b\n "));

        assertPrinted("class A {\n    /**\n     * a\n     * b\n     */\n    int f;\n}\n");
    }

    /**
     * The lines of the new content have the indentation of the field too.
     */
    @Test
    void changeTheContentOfTheComment() {
        considerCode("class A {\n    int f;\n}\n");

        typeOfVariable(0).setComment(new TraditionalJavadocComment(" c "));
        typeOfVariable(0).getComment().get().setContent("\n * a\n * b\n ");

        assertPrinted("class A {\n    /**\n     * a\n     * b\n     */\n    int f;\n}\n");
    }

    /**
     * The comment belongs to the type: it is replaced with it.
     */
    @Test
    void replaceTheCommentedType() {
        considerCode("class A {\n    private int f;\n}\n");
        Type newType = PrimitiveType.longType();
        newType.setComment(new BlockComment(" d "));

        typeOfVariable(0).setComment(new BlockComment(" c "));
        variable(0).setType(newType);

        assertPrinted("class A {\n    private /* d */ long f;\n}\n");
    }

    /**
     * The type of an array parameter written after its name is in the text of the parameter, not of a variable.
     */
    @Test
    void commentOfTheTypeOfAnArrayParameter() {
        considerCode("class A {\n    void m(int p[]) { }\n}\n");

        cu.findFirst(PrimitiveType.class).get().setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    void m(/* c */ int p[]) { }\n}\n");
    }

    /**
     * A declaration parsed alone has no parent.
     */
    @Test
    void commentOfTheTypeOfADeclarationWithoutParent() {
        considerVariableDeclaration("final int f = 1");

        ((VariableDeclarationExpr) expression).getVariable(0).getType().setComment(new BlockComment(" c "));

        assertEquals("final /* c */ int f = 1", LexicalPreservingPrinter.print(expression));
    }

    /**
     * The name of the type starts the line too: nothing but the indentation is in front of it.
     */
    @Test
    void commentOfTheNameOfTheType() {
        considerCode("class A {\n    List<B> f;\n}\n");

        ((ClassOrInterfaceType) typeOfVariable(0)).getName().setComment(new BlockComment(" c "));

        assertPrinted("class A {\n    /* c */\n    List<B> f;\n}\n");
    }

    /**
     * Returns the only field of the source code.
     */
    private FieldDeclaration field() {
        return cu.findFirst(FieldDeclaration.class).get();
    }

    /**
     * Returns the variable declared at the given position in the source code.
     */
    private VariableDeclarator variable(int index) {
        return cu.findAll(VariableDeclarator.class).get(index);
    }

    /**
     * Returns the type of the variable declared at the given position in the source code.
     */
    private Type typeOfVariable(int index) {
        return variable(index).getType();
    }

    /**
     * Verifies the printed source code, line separators included.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
