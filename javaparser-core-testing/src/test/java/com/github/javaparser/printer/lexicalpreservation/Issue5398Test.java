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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.ReceiverParameter;
import com.github.javaparser.ast.expr.Name;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import org.junit.jupiter.api.Test;

/**
 * The annotations of a receiver parameter are part of it (JLS 8.4), and a comma follows it only when the method has
 * other parameters.
 */
class Issue5398Test extends AbstractLexicalPreservingTest {

    // ---- Range of the receiver parameter

    /**
     * Without annotation, the receiver parameter begins with its type.
     */
    @Test
    void rangeWithoutAnnotation() {
        considerMethod("void m(X this) {}");

        assertRange("X this");
    }

    /**
     * The annotation is in the range, as for a plain parameter.
     */
    @Test
    void rangeWithAnAnnotation() {
        considerMethod("void m(@A X this) {}");

        assertRange("@A X this");
    }

    /**
     * The range begins with the first annotation.
     */
    @Test
    void rangeWithSeveralAnnotations() {
        considerMethod("void m(@A(v = 1) @B X this) {}");

        assertRange("@A(v = 1) @B X this");
    }

    /**
     * The annotation of an inner class's constructor receiver is in the range too.
     */
    @Test
    void rangeInAConstructor() {
        considerCode("class O { class I { I(@A O O.this) {} } }");

        assertRange("@A O O.this");
    }

    /**
     * Without stored tokens there is no range, and the code is still parsed.
     */
    @Test
    void noRangeWithoutStoredTokens() {
        ParserConfiguration configuration = new ParserConfiguration().setStoreTokens(false);

        ParseResult<CompilationUnit> result = new JavaParser(configuration).parse("class X { void m(@A X this) {} }");

        assertTrue(result.isSuccessful());
        assertFalse(result.getResult()
                .get()
                .findFirst(ReceiverParameter.class)
                .get()
                .getRange()
                .isPresent());
    }

    // ---- Changes to the method of an annotated receiver parameter

    /**
     * The receiver parameter is kept as it is written.
     */
    @Test
    void renameTheMethod() {
        considerMethod("void m(@A X this) {}");

        method().setName("n");

        assertMethod("void n(@A X this) {}");
    }

    /**
     * The first parameter is separated from the receiver parameter by a comma.
     */
    @Test
    void addAParameter() {
        considerMethod("void m(@A X this) {}");

        method().addParameter("int", "i");

        assertMethod("void m(@A X this, int i) {}");
    }

    /**
     * The comma between the receiver parameter and the first parameter is kept.
     */
    @Test
    void addASecondParameter() {
        considerMethod("void m(@A X this, int p) {}");

        method().addParameter("int", "i");

        assertMethod("void m(@A X this, int p, int i) {}");
    }

    /**
     * The comma is removed with the only parameter.
     */
    @Test
    void removeTheOnlyParameter() {
        considerMethod("void m(@A X this, int p) {}");

        method().getParameters().remove(0);

        assertMethod("void m(@A X this) {}");
    }

    /**
     * The annotation is removed with the receiver parameter.
     */
    @Test
    void removeTheReceiver() {
        considerMethod("void m(@A X this) {}");

        method().removeReceiverParameter();

        assertMethod("void m() {}");
    }

    /**
     * The comma is removed with the receiver parameter, and the parameter is kept.
     */
    @Test
    void removeTheReceiverBeforeAParameter() {
        considerMethod("void m(@A X this, int p) {}");

        method().removeReceiverParameter();

        assertMethod("void m(int p) {}");
    }

    /**
     * The annotation is replaced with the receiver parameter.
     */
    @Test
    void replaceTheReceiver() {
        considerMethod("void m(@A X this) {}");

        method().setReceiverParameter(new ReceiverParameter(StaticJavaParser.parseType("X"), new Name("this")));

        assertMethod("void m(X this) {}");
    }

    // ---- Changes to the annotated receiver parameter

    /**
     * Only the name of the annotation changes.
     */
    @Test
    void renameTheAnnotation() {
        considerMethod("void m(@A X this) {}");

        receiver().getAnnotation(0).setName("B");

        assertMethod("void m(@B X this) {}");
    }

    /**
     * The type is kept when the annotation is removed.
     */
    @Test
    void removeTheAnnotation() {
        considerMethod("void m(@A X this) {}");

        receiver().getAnnotations().remove(0);

        assertMethod("void m(X this) {}");
    }

    /**
     * The other annotation is kept.
     */
    @Test
    void removeOneOfTheAnnotations() {
        considerMethod("void m(@A(v = 1) @B X this) {}");

        receiver().getAnnotations().remove(0);

        assertMethod("void m(@B X this) {}");
    }

    /**
     * The new annotation is printed after the existing one.
     */
    @Test
    void addAnAnnotation() {
        considerMethod("void m(@A X this) {}");

        receiver().addMarkerAnnotation("B");

        assertMethod("void m(@A @B X this) {}");
    }

    /**
     * The annotation is kept when the type changes.
     */
    @Test
    void changeTheType() {
        considerMethod("void m(@A X this) {}");

        receiver().setType("Y");

        assertMethod("void m(@A Y this) {}");
    }

    /**
     * The line of the annotation is kept.
     */
    @Test
    void renameTheMethodWithTheAnnotationOnItsOwnLine() {
        considerMethod("void m(\n    @A\n    X this) {}");

        method().setName("n");

        assertMethod("void n(\n    @A\n    X this) {}");
    }

    /**
     * The comment in front of the type is kept.
     */
    @Test
    void renameTheMethodWithACommentAfterTheAnnotation() {
        considerMethod("void m(@A /* c */ X this) {}");

        method().setName("n");

        assertMethod("void n(@A /* c */ X this) {}");
    }

    // ---- Comma after a receiver parameter without annotation

    /**
     * The comma does not depend on the annotations.
     */
    @Test
    void addAParameterWithoutAnnotation() {
        considerMethod("void m(X this) {}");

        method().addParameter("int", "i");

        assertMethod("void m(X this, int i) {}");
    }

    /**
     * No comma is expected after the only receiver parameter.
     */
    @Test
    void removeTheReceiverWithoutAnnotation() {
        considerMethod("void m(X this) {}");

        method().removeReceiverParameter();

        assertMethod("void m() {}");
    }

    /**
     * The concrete syntax model prints no comma either when it prints the whole method.
     */
    @Test
    void printWithTheConcreteSyntaxModel() {
        considerMethod("void m(X this);");

        assertEquals("void m(X this);", ConcreteSyntaxModel.genericPrettyPrint(method()));
    }

    /**
     * Parses a class that only contains the given method.
     */
    private void considerMethod(String method) {
        considerCode("class X { " + method + " }");
    }

    /**
     * Returns the method of the parsed class.
     */
    private MethodDeclaration method() {
        return cu.findFirst(MethodDeclaration.class).get();
    }

    /**
     * Returns the only receiver parameter of the parsed code.
     */
    private ReceiverParameter receiver() {
        return cu.findFirst(ReceiverParameter.class).get();
    }

    /**
     * Checks the source code covered by the range of the receiver parameter.
     */
    private void assertRange(String expected) {
        assertEquals(expected, receiver().getTokenRange().get().toString());
    }

    /**
     * Checks the printed code of the class, which only contains the given method.
     */
    private void assertMethod(String expected) {
        assertEqualsStringIgnoringEol("class X { " + expected + " }", LexicalPreservingPrinter.print(cu));
    }
}
