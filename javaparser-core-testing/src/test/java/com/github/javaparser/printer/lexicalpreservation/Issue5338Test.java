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

package com.github.javaparser.printer.lexicalpreservation;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.api.Test;

public class Issue5338Test extends AbstractLexicalPreservingTest {

    @Test
    void importAddedWhenTypeIsOnPackageLine() {
        considerCode("package foo; class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo;\n\nimport c.D;\n\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedWhenTypeIsOnPackageLineWithoutSpace() {
        considerCode("package foo;class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo;\n\nimport c.D;\n\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void importAddedWhenTypeIsOnPackageLineAfterComment() {
        considerCode("package foo; /* c */ class A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo; /* c */\n\nimport c.D;\n\nclass A {}\n", LexicalPreservingPrinter.print(cu));
    }
}
