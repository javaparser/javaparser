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

import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import org.junit.jupiter.api.Test;

/**
 * The line breaks that separate the imports from the types must not be printed when no type
 * (and no module) follows the imports.
 */
class Issue5339Test extends AbstractLexicalPreservingTest {

    private String print() {
        return LexicalPreservingPrinter.print(cu);
    }

    @Test
    void importAddedToPackageOnlyCompilationUnit() {
        considerCode("package foo;\n");

        cu.addImport("c.D");

        assertEquals("package foo;\nimport c.D;\n", print());
    }

    @Test
    void importAddedToEmptyCompilationUnit() {
        considerCode("");

        cu.addImport("c.D");

        assertEquals("import c.D;\n", print().replace("\r\n", "\n"));
    }

    @Test
    void twoImportsAddedToPackageOnlyCompilationUnit() {
        considerCode("package foo;\n");

        cu.addImport("c.D");
        cu.addImport("e.F");

        assertEquals("package foo;\nimport c.D;\nimport e.F;\n", print());
    }

    @Test
    void importAddedBeforeTypeKeepsBlankLine() {
        considerCode("package foo;\nclass A {}\n");

        cu.addImport("c.D");

        assertEquals("package foo;\nimport c.D;\n\nclass A {}\n", print());
    }

    @Test
    void importAddedBeforeModuleKeepsBlankLine() {
        considerCode("package foo;\nmodule m {}\n");

        cu.addImport("c.D");

        assertEquals("package foo;\nimport c.D;\n\nmodule m {}\n", print());
    }

    @Test
    void removingTheOnlyTypeLeavesNoBlankLineAfterImports() {
        considerCode("package foo;\n\nimport a.B;\n\nclass A {}\n");

        cu.findFirst(ClassOrInterfaceDeclaration.class).get().remove();

        assertEquals("package foo;\n\nimport a.B;\n", print());
    }

    @Test
    void importAddedBeforeTrailingComment() {
        considerCode("import a.A;\n// end\n");

        cu.addImport("z.Z");

        assertEquals("import a.A;\nimport z.Z;\n// end\n", print());
    }

    @Test
    void importAddedAndRemovedBeforeTrailingComment() {
        considerCode("import a.A;\n// end\n");

        cu.addImport("z.Z");
        cu.getImports().stream()
                .filter(i -> i.getNameAsString().equals("z.Z"))
                .findFirst()
                .get()
                .remove();

        assertEquals("import a.A;\n// end\n", print());
    }

    @Test
    void classAddedAfterImportsLeavesBlankLine() {
        considerCode("import a.A;\n");

        cu.addClass("B");

        assertEquals("import a.A;\n\npublic class B {\n}\n", print());
    }
}
