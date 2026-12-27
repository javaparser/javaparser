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
import static org.junit.jupiter.api.Assertions.assertThrows;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.Parameter;
import org.junit.jupiter.api.Test;

/**
 * The texts of the nodes are read in the source code by the setup, so a node replaced before the setup has no text. The
 * next change of its parent tells it, instead of printing a wrong code.
 */
class ChangeBeforeSetupTest {

    /**
     * The original type is a name with type arguments.
     */
    @Test
    void genericTypeReplacedBeforeTheSetup() {
        Parameter parameter = setupAfterChangingTheType("List<String>", "List<Long>");

        assertRefused(parameter, "\"List<Long>\" is not in the source code, where \"List\" is written");
    }

    /**
     * The original type is a qualified name.
     */
    @Test
    void qualifiedTypeReplacedBeforeTheSetup() {
        Parameter parameter = setupAfterChangingTheType("java.lang.Object", "String");

        assertRefused(parameter, "\"String\" is not in the source code, where \"java\" is written");
    }

    /**
     * The original type is an array of a primitive type.
     */
    @Test
    void arrayTypeReplacedBeforeTheSetup() {
        Parameter parameter = setupAfterChangingTheType("int[]", "long[]");

        assertRefused(parameter, "\"long[]\" is not in the source code, where \"int\" is written");
    }

    /**
     * The boolean type is a primitive type, like the others.
     */
    @Test
    void booleanTypeReplacedBeforeTheSetup() {
        Parameter parameter = setupAfterChangingTheType("boolean", "long");

        assertRefused(parameter, "\"long\" is not in the source code, where \"boolean\" is written");
    }

    /**
     * The same change is printed when it is made after the setup.
     */
    @Test
    void typeReplacedAfterTheSetup() {
        CompilationUnit cu = LexicalPreservingPrinter.setup(StaticJavaParser.parse(code("List<String>")));
        Parameter parameter = cu.findFirst(Parameter.class).get();

        parameter.setType(StaticJavaParser.parseType("List<Long>"));
        parameter.setVarArgs(true);

        assertEquals(code("List<Long>..."), LexicalPreservingPrinter.print(cu));
    }

    /** Returns the parameter whose type has been changed between the parsing and the setup. */
    private static Parameter setupAfterChangingTheType(String originalType, String newType) {
        CompilationUnit cu = StaticJavaParser.parse(code(originalType));
        Parameter parameter = cu.findFirst(Parameter.class).get();
        parameter.setType(StaticJavaParser.parseType(newType));
        LexicalPreservingPrinter.setup(cu);
        return parameter;
    }

    /** Verifies that a change of the parameter is refused, with the reason. */
    private static void assertRefused(Parameter parameter, String reason) {
        IllegalStateException exception = assertThrows(IllegalStateException.class, () -> parameter.setVarArgs(true));

        assertEquals(
                "The tree was changed before the setup of the lexical preservation: " + reason, exception.getMessage());
    }

    /** Returns a class that has a method with one parameter of the given type. */
    private static String code(String type) {
        return "class C { void m(" + type + " p) {} }";
    }
}
