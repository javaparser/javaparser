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

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.Name;
import com.github.javaparser.ast.modules.ModuleRequiresDirective;
import org.junit.jupiter.api.Test;

/*
 * The concrete syntax model of a module directive used to end with a line break that lies outside the range of
 * the directive, and the directives list had no separator, so an added directive was printed at column zero and
 * before the trailing comment of the previous directive. The line break now belongs to the directives list, as
 * it does for the members of a declaration.
 */
class Issue5337Test extends AbstractLexicalPreservingTest {

    private static ModuleRequiresDirective requires(String name) {
        return new ModuleRequiresDirective(new NodeList<>(), new Name(name));
    }

    @Test
    void directiveAddedLast() {
        considerCode("module m {\n    requires a;\n}\n");

        cu.getModule().get().getDirectives().add(requires("z"));

        assertEquals("module m {\n    requires a;\n    requires z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void directiveAddedFirst() {
        considerCode("module m {\n    requires a;\n}\n");

        cu.getModule().get().getDirectives().addFirst(requires("z"));

        assertEquals("module m {\n    requires z;\n    requires a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void directiveAddedAfterTrailingComment() {
        considerCode("module m {\n    requires a; // c\n    requires b;\n}\n");

        cu.getModule().get().getDirectives().add(1, requires("z"));

        assertEquals(
                "module m {\n    requires a; // c\n    requires z;\n    requires b;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void directiveAddedToEmptyModule() {
        considerCode("module m {\n}\n");

        cu.getModule().get().getDirectives().add(requires("z"));

        assertEquals("module m {\n    requires z;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void firstDirectiveRemoved() {
        considerCode("module m {\n    requires a;\n    requires b;\n}\n");

        cu.getModule().get().getDirectives().remove(0);

        assertEquals("module m {\n    requires b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void lastDirectiveRemoved() {
        considerCode("module m {\n    requires a;\n    requires b;\n}\n");

        cu.getModule().get().getDirectives().remove(1);

        assertEquals("module m {\n    requires a;\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
