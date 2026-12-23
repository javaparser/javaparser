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

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * The lines of a Markdown comment are not separated when members are removed or inserted.
 */
class Issue5349Test extends AbstractLexicalPreservingTest {

    @BeforeEach
    void setUp() {
        considerCode("class A {\n    /// First.\n    /// Second.\n    int a;\n    int b;\n}\n");
    }

    @Test
    void memberWithMarkdownCommentRemoved() {
        cu.getType(0).getMembers().remove(0);

        assertEquals("class A {\n    int b;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    @Test
    void memberInsertedBeforeMemberWithMarkdownComment() {
        cu.getType(0).getMembers().addFirst(parser.parseBodyDeclaration("int z;"));

        assertEquals(
                "class A {\n    int z;\n    \n    /// First.\n    /// Second.\n    int a;\n    int b;\n}\n",
                LexicalPreservingPrinter.print(cu));
    }
}
