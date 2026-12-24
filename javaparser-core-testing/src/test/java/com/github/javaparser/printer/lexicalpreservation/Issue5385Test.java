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
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.stmt.BlockStmt;
import org.junit.jupiter.api.Test;

/**
 * Changing the content of a comment in a tree observed by the LexicalPreservingPrinter updates the printed
 * comment instead of throwing, also for an orphan comment which has no commented node.
 */
class Issue5385Test {

    @Test
    void orphanLineCommentContentChangeIsPrinted() {
        CompilationUnit cu =
                StaticJavaParser.parse("class A {\n    void m() {\n        int a;\n        // a\n    }\n}\n");
        LexicalPreservingPrinter.setup(cu);
        cu.findFirst(BlockStmt.class).get().getOrphanComments().get(0).setContent(" b");
        assertEquals(
                "class A {\n    void m() {\n        int a;\n        // b\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void orphanBlockCommentContentChangeIsPrinted() {
        CompilationUnit cu =
                StaticJavaParser.parse("class A {\n    void m() {\n        int a;\n        /* a */\n    }\n}\n");
        LexicalPreservingPrinter.setup(cu);
        cu.findFirst(BlockStmt.class).get().getOrphanComments().get(0).setContent(" b ");
        assertEquals(
                "class A {\n    void m() {\n        int a;\n        /* b */\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void attachedCommentContentChangeIsPrinted() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    // a\n    void m() {\n    }\n}\n");
        LexicalPreservingPrinter.setup(cu);
        cu.findFirst(com.github.javaparser.ast.body.MethodDeclaration.class)
                .get()
                .getComment()
                .get()
                .setContent(" b");
        assertEquals("class A {\n    // b\n    void m() {\n    }\n}\n", LexicalPreservingPrinter.print(cu));
    }
}
