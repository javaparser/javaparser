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

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.nodeTypes.modifiers.NodeWithFinalModifier;
import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * The type of several variables is written once, but it is changed one variable after the other. The new type takes the
 * place of the old one, with the same spaces around it, and the printed code can be parsed after each change.
 */
class Issue5501Test extends AbstractLexicalPreservingTest {

    // ---- All the variables

    /**
     * Only the type changes: what precedes it and the spaces around it are kept.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                "int x, y;",
                "private int x, y;",
                "private static int x, y, z;",
                "@X int x, y;",
                "@X\n    int x, y;",
                "private  int   x, y;",
                "private int\tx, y;",
                "private int\n        x, y;",
                "private\n    int x, y;",
                "private int/* c */ x, y;",
                "private int /* c */ x, y;"
            })
    void changeTheTypeOfAllTheVariablesOfAField(String field) {
        considerCode("class A {\n    " + field + "\n}\n");

        declaration().setAllTypes(type("String"));

        assertPrinted("class A {\n    " + field.replace("int", "String") + "\n}\n");
    }

    /**
     * The type of local variables, in a statement or in a loop, is changed like the one of a field.
     */
    @ParameterizedTest
    @ValueSource(strings = {"final int x = 1, y = 2;", "int x, y;", "for (final int i = 0, j = 0; ; ) {}"})
    void changeTheTypeOfAllTheLocalVariables(String statement) {
        considerCode("class A {\n    void m() {\n        " + statement + "\n    }\n}\n");

        declaration().setAllTypes(type("long"));

        assertPrinted("class A {\n    void m() {\n        " + statement.replace("int", "long") + "\n    }\n}\n");
    }

    /**
     * The type can be changed again, then restored: the source code is then the original one.
     */
    @ParameterizedTest
    @ValueSource(strings = {"int x, y;", "private int x, y;", "private  int\n        x, y;"})
    void changeTheTypeSeveralTimes(String field) {
        considerCode("class A {\n    " + field + "\n}\n");

        declaration().setAllTypes(type("String"));
        declaration().setAllTypes(type("long"));
        assertPrinted("class A {\n    " + field.replace("int", "long") + "\n}\n");

        declaration().setAllTypes(type("int"));
        assertPrinted("class A {\n    " + field + "\n}\n");
    }

    // ---- One variable after the other

    /**
     * The new type is written from the first change, because a declaration has only one type.
     */
    @Test
    void changeTheTypeOfOneVariableAfterTheOther() {
        considerCode("class A {\n    private int x, y;\n}\n");

        variable(0).setType(type("String"));
        assertPrinted("class A {\n    private String x, y;\n}\n");

        variable(1).setType(type("String"));
        assertPrinted("class A {\n    private String x, y;\n}\n");
    }

    /**
     * The declaration can be changed while its variables have different types.
     */
    @Test
    void addAModifierBetweenTwoChanges() {
        considerCode("class A {\n    private int x, y;\n}\n");

        variable(0).setType(type("String"));
        ((NodeWithFinalModifier<?>) declaration()).addModifier(Modifier.Keyword.FINAL);
        assertPrinted("class A {\n    private final String x, y;\n}\n");

        variable(1).setType(type("String"));
        assertPrinted("class A {\n    private final String x, y;\n}\n");
    }

    /**
     * The variable that stays has the new type.
     */
    @Test
    void removeTheVariableWhoseTypeIsNotChanged() {
        considerCode("class A {\n    private int x, y;\n}\n");

        variable(0).setType(type("String"));
        variable(1).remove();

        assertPrinted("class A {\n    private String x;\n}\n");
    }

    /**
     * The variable that stays still has the old type.
     */
    @Test
    void removeTheVariableWhoseTypeIsChanged() {
        considerCode("class A {\n    private int x, y;\n}\n");

        variable(0).setType(type("String"));
        variable(0).remove();

        assertPrinted("class A {\n    private int y;\n}\n");
    }

    // ---- Helpers

    /**
     * Returns the first declaration of variables of the source code.
     */
    private NodeWithVariables<?> declaration() {
        return (NodeWithVariables<?>) cu.findFirst(Node.class, node -> node instanceof NodeWithVariables)
                .get();
    }

    /**
     * Returns the variable declared at the given position.
     */
    private VariableDeclarator variable(int index) {
        return declaration().getVariable(index);
    }

    /**
     * Returns a new type, which is not in the source code.
     */
    private Type type(String type) {
        return StaticJavaParser.parseType(type);
    }

    /**
     * Verifies the printed source code, line separators included, and that it can be parsed.
     */
    private void assertPrinted(String expected) {
        String printed = LexicalPreservingPrinter.print(cu);
        assertEquals(expected, printed);
        StaticJavaParser.parse(printed);
    }
}
