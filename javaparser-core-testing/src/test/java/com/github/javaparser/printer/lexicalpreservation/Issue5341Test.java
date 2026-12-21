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

import com.github.javaparser.ast.body.FieldDeclaration;
import org.junit.jupiter.api.Test;

/**
 * A Javadoc written back into a file must use the line separator of the file, not the system one.
 * The test uses a line separator different from the system one, so that it fails on every platform.
 */
class Issue5341Test extends AbstractLexicalPreservingTest {

    private static final String EOL = "\n".equals(System.lineSeparator()) ? "\r\n" : "\n";

    @Test
    void javadocWrittenBackWithABlockTag() {
        considerCode("class A {" + EOL + "    /**" + EOL + "     * Doc." + EOL + "     */" + EOL + "    int a;" + EOL
                + "}" + EOL);
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();

        field.setJavadocComment("    ", field.getJavadoc().get().addBlockTag("since", "1"));

        assertEquals(
                "class A {" + EOL + "    /**" + EOL + "     * Doc." + EOL + "     * " + EOL + "     * @since 1" + EOL
                        + "     */" + EOL + "    int a;" + EOL + "}" + EOL,
                LexicalPreservingPrinter.print(cu));
    }
}
