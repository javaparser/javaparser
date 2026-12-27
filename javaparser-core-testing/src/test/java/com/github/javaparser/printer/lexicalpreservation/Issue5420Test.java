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

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.ReceiverParameter;
import com.github.javaparser.ast.expr.Name;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import org.junit.jupiter.api.Test;

/**
 * The constructor of an inner class may have a receiver parameter (JLS 8.4), which is printed in front of the other
 * parameters.
 */
class Issue5420Test extends AbstractLexicalPreservingTest {

    // ---- Changes to a constructor whose only parameter is the receiver parameter

    /**
     * The receiver parameter is kept as it is written.
     */
    @Test
    void renameTheConstructor() {
        considerConstructor("I(O O.this) {}");

        constructor().setName("N");

        assertConstructor("N(O O.this) {}");
    }

    /**
     * The first parameter is separated from the receiver parameter by a comma.
     */
    @Test
    void addAParameter() {
        considerConstructor("I(O O.this) {}");

        constructor().addParameter("int", "i");

        assertConstructor("I(O O.this, int i) {}");
    }

    /**
     * No comma is left behind.
     */
    @Test
    void removeTheReceiver() {
        considerConstructor("I(O O.this) {}");

        constructor().removeReceiverParameter();

        assertConstructor("I() {}");
    }

    /**
     * Only the new receiver parameter is printed.
     */
    @Test
    void replaceTheReceiver() {
        considerConstructor("I(O O.this) {}");

        constructor().setReceiverParameter(receiver("P"));

        assertConstructor("I(P O.this) {}");
    }

    // ---- Changes to a constructor with a receiver parameter and other parameters

    /**
     * The receiver parameter and the parameters are kept as they are written.
     */
    @Test
    void renameTheConstructorWithParameters() {
        considerConstructor("I( O  O.this ,int p, int q) {}");

        constructor().setName("N");

        assertConstructor("N( O  O.this ,int p, int q) {}");
    }

    /**
     * The new parameter is printed after the existing one.
     */
    @Test
    void addASecondParameter() {
        considerConstructor("I(O O.this, int p) {}");

        constructor().addParameter("int", "i");

        assertConstructor("I(O O.this, int p, int i) {}");
    }

    /**
     * The new parameter is printed between the receiver parameter and the existing one.
     */
    @Test
    void addAParameterBeforeTheOthers() {
        considerConstructor("I(O O.this, int p) {}");

        constructor().getParameters().addFirst(StaticJavaParser.parseParameter("int i"));

        assertConstructor("I(O O.this, int i, int p) {}");
    }

    /**
     * The comma after the receiver parameter is removed with the only parameter.
     */
    @Test
    void removeTheOnlyParameter() {
        considerConstructor("I(O O.this, int p) {}");

        constructor().getParameters().remove(0);

        assertConstructor("I(O O.this) {}");
    }

    /**
     * The comma after the receiver parameter is kept for the remaining parameter.
     */
    @Test
    void removeOneOfTheParameters() {
        considerConstructor("I(O O.this, int p, int q) {}");

        constructor().getParameters().remove(0);

        assertConstructor("I(O O.this, int q) {}");
    }

    /**
     * The comma is removed with the receiver parameter, and the parameters are kept.
     */
    @Test
    void removeTheReceiverBeforeParameters() {
        considerConstructor("I(O O.this, int p, int q) {}");

        constructor().removeReceiverParameter();

        assertConstructor("I(int p, int q) {}");
    }

    /**
     * The parameter is kept when the receiver parameter in front of it is replaced.
     */
    @Test
    void replaceTheReceiverBeforeAParameter() {
        considerConstructor("I(O O.this, int p) {}");

        constructor().setReceiverParameter(receiver("P"));

        assertConstructor("I(P O.this, int p) {}");
    }

    // ---- Receiver parameter set on a constructor without one

    /**
     * No comma follows the new receiver parameter.
     */
    @Test
    void setAReceiver() {
        considerConstructor("I() {}");

        constructor().setReceiverParameter(receiver("O"));

        assertConstructor("I(O O.this) {}");
    }

    /**
     * The new receiver parameter is separated from the existing parameter by a comma.
     */
    @Test
    void setAReceiverBeforeAParameter() {
        considerConstructor("I(int p) {}");

        constructor().setReceiverParameter(receiver("O"));

        assertConstructor("I(O O.this, int p) {}");
    }

    // ---- Annotated receiver parameter

    /**
     * The annotation is kept with the receiver parameter.
     */
    @Test
    void addAParameterAfterAnAnnotatedReceiver() {
        considerConstructor("I(@A O O.this) {}");

        constructor().addParameter("int", "i");

        assertConstructor("I(@A O O.this, int i) {}");
    }

    /**
     * The annotation is removed with the receiver parameter.
     */
    @Test
    void removeAnAnnotatedReceiver() {
        considerConstructor("I(@A O O.this, int p) {}");

        constructor().removeReceiverParameter();

        assertConstructor("I(int p) {}");
    }

    // ---- Other parts of the constructor

    /**
     * The annotation, the modifier, the type parameter and the exception around the receiver parameter are kept.
     */
    @Test
    void renameACompleteConstructor() {
        considerConstructor("@A public <T> I(O O.this, T t) throws E {}");

        constructor().setName("N");

        assertConstructor("@A public <T> N(O O.this, T t) throws E {}");
    }

    /**
     * The new exception is printed after the parenthesis that follows the receiver parameter.
     */
    @Test
    void addAnException() {
        considerConstructor("I(O O.this) {}");

        constructor().addThrownException(StaticJavaParser.parseClassOrInterfaceType("E"));

        assertConstructor("I(O O.this) throws E {}");
    }

    // ---- Constructor without receiver parameter

    /**
     * No comma is printed in front of the first parameter.
     */
    @Test
    void addAParameterWithoutReceiver() {
        considerConstructor("I() {}");

        constructor().addParameter("int", "i");

        assertConstructor("I(int i) {}");
    }

    // ---- Constructor printed as a whole

    /**
     * The receiver parameter of a constructor built in code is printed.
     */
    @Test
    void printAConstructorBuiltInCode() {
        ConstructorDeclaration constructor = new ConstructorDeclaration("I");
        constructor.setReceiverParameter(receiver("O"));
        constructor.addParameter("int", "i");

        LexicalPreservingPrinter.setup(constructor);

        assertEqualsStringIgnoringEol("public I(O O.this, int i) {\n}", LexicalPreservingPrinter.print(constructor));
    }

    /**
     * The concrete syntax model prints the receiver parameter in front of the other parameters.
     */
    @Test
    void printWithTheConcreteSyntaxModel() {
        considerConstructor("I(@A O O.this, int p) {}");

        assertEqualsStringIgnoringEol(
                "I(@A O O.this, int p) {\n}", ConcreteSyntaxModel.genericPrettyPrint(constructor()));
    }

    /**
     * Parses an inner class that only contains the given constructor.
     */
    private void considerConstructor(String constructor) {
        considerCode("class O { class I { " + constructor + " } }");
    }

    /**
     * Returns the constructor of the parsed inner class.
     */
    private ConstructorDeclaration constructor() {
        return cu.findFirst(ConstructorDeclaration.class).get();
    }

    /**
     * Builds the receiver parameter {@code O.this} of the given type.
     */
    private ReceiverParameter receiver(String type) {
        return new ReceiverParameter(StaticJavaParser.parseType(type), new Name(new Name("O"), "this"));
    }

    /**
     * Checks the printed code of the inner class, which only contains the given constructor.
     */
    private void assertConstructor(String expected) {
        assertEqualsStringIgnoringEol("class O { class I { " + expected + " } }", LexicalPreservingPrinter.print(cu));
    }
}
