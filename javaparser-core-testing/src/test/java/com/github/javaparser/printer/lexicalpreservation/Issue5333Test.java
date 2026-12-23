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

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ast.ImportDeclaration;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/*
 * The line breaks that end a package declaration, and a comment that follows its semicolon on the same line, lie
 * outside the range of the package declaration. A node added right after the package declaration must be printed
 * after them, not between the semicolon and the comment.
 */
class Issue5333Test extends AbstractLexicalPreservingTest {

    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void importAddedFirstAfterPackageWithTrailingComment(String eol) {
        considerCode("package foo; // c" + eol + eol + "import a.B;" + eol + eol + "class X {}" + eol);

        cu.getImports().addFirst(new ImportDeclaration("c.D", false, false));

        assertEquals(
                "package foo; // c" + eol + eol + "import c.D;" + eol + "import a.B;" + eol + eol + "class X {}" + eol,
                LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void importAddedFirstAfterPackageWithTrailingBlockComment(String eol) {
        considerCode("package foo; /* c */" + eol + eol + "import a.B;" + eol + eol + "class X {}" + eol);

        cu.getImports().addFirst(new ImportDeclaration("c.D", false, false));

        assertEquals(
                "package foo; /* c */" + eol + eol + "import c.D;" + eol + "import a.B;" + eol + eol + "class X {}"
                        + eol,
                LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void firstImportAddedAfterPackageWithTrailingComment(String eol) {
        considerCode("package foo; // c" + eol + eol + "class X {}" + eol);

        cu.addImport("c.D");

        assertEquals(
                "package foo; // c" + eol + eol + "import c.D;" + eol + eol + "class X {}" + eol,
                LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void typeAddedFirstAfterPackageWithTrailingComment(String eol) {
        considerCode("package foo; // c" + eol + eol + "class X {}" + eol);

        cu.getTypes().addFirst(new ClassOrInterfaceDeclaration().setName("Y"));

        // The line breaks inside the added class follow the system line separator (#2698), so they are ignored here.
        assertEqualsStringIgnoringEol(
                "package foo; // c" + eol + eol + "class Y {" + eol + "}" + eol + eol + "class X {}" + eol,
                LexicalPreservingPrinter.print(cu));
    }

    @ParameterizedTest
    @ValueSource(strings = {"\n", "\r\n"})
    void removingFirstImportKeepsPackageTrailingComment(String eol) {
        considerCode("package foo; // c" + eol + eol + "import a.B;" + eol + eol + "class X {}" + eol);

        cu.getImports().remove(0);

        assertEquals("package foo; // c" + eol + eol + "class X {}" + eol, LexicalPreservingPrinter.print(cu));
    }
}
