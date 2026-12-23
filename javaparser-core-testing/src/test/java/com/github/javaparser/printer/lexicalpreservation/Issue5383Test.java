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
 * A block that was parsed separately and then added to a tree observed by the LexicalPreservingPrinter keeps the
 * orphan comments that follow its last statement.
 */
class Issue5383Test {

    private String printWithAddedBlock(String block) {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    void m() {\n        int a;\n    }\n}\n");
        LexicalPreservingPrinter.setup(cu);
        cu.findFirst(BlockStmt.class).get().addStatement(StaticJavaParser.parseStatement(block));
        return LexicalPreservingPrinter.print(cu);
    }

    @Test
    void orphanCommentAfterTheLastStatementOfAnAddedBlockIsPrinted() {
        assertEquals(
                "class A {\n    void m() {\n        int a;\n        {\n            foo();\n            // end\n"
                        + "        }\n    }\n}\n",
                printWithAddedBlock("{\n    foo();\n    // end\n}"));
    }

    @Test
    void orphanCommentsOfAnAddedBlockWithoutStatementsArePrinted() {
        assertEquals(
                "class A {\n    void m() {\n        int a;\n        {\n            // todo\n            /* later */\n"
                        + "        }\n    }\n}\n",
                printWithAddedBlock("{\n    // todo\n    /* later */\n}"));
    }
}
