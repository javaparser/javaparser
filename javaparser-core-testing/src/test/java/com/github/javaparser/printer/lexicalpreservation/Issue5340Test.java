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

import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.expr.MethodCallExpr;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.PrimitiveType;
import org.junit.jupiter.api.Test;

/**
 * Every line break printed for new content must use the line separator of the source, not the system one.
 * The tests use a line separator different from the system one, so that they fail on every platform.
 */
class Issue5340Test extends AbstractLexicalPreservingTest {

    private static final String EOL = "\n".equals(System.lineSeparator()) ? "\r\n" : "\n";

    @Test
    void methodWithBodyAdded() {
        considerCode("class A {" + EOL + "    int a;" + EOL + "}" + EOL);

        cu.getType(0).addMethod("m", Modifier.Keyword.PUBLIC);

        assertEquals(
                "class A {" + EOL + "    int a;" + EOL + "    " + EOL + "    public void m() {" + EOL + "    }" + EOL
                        + "}" + EOL,
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void statementReplacedByBlock() {
        considerCode("class A {" + EOL + "    void m() {" + EOL + "        foo();" + EOL + "    }" + EOL + "}" + EOL);
        Statement statement = cu.findFirst(ExpressionStmt.class).get();

        statement.replace(new BlockStmt(new NodeList<>(new ExpressionStmt(new MethodCallExpr("bar")))));

        assertEquals(
                "class A {" + EOL + "    void m() {" + EOL + "        {" + EOL + "            bar();" + EOL
                        + "        }" + EOL + "    }" + EOL + "}" + EOL,
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void bodySetOnAbstractMethod() {
        considerCode("abstract class A {" + EOL + "    abstract void m();" + EOL + "}" + EOL);
        MethodDeclaration method = cu.findFirst(MethodDeclaration.class).get();
        method.removeModifier(Modifier.Keyword.ABSTRACT);

        method.setBody(new BlockStmt(new NodeList<>(new ExpressionStmt(new MethodCallExpr("bar")))));

        assertEquals(
                "abstract class A {" + EOL + "    void m() {" + EOL + "        bar();" + EOL + "    }" + EOL + "}"
                        + EOL,
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void fieldAdded() {
        considerCode("class A {" + EOL + "    int a;" + EOL + "}" + EOL);

        cu.getType(0).addField(PrimitiveType.intType(), "b");

        assertEquals(
                "class A {" + EOL + "    int a;" + EOL + "    " + EOL + "    int b;" + EOL + "}" + EOL,
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void fieldAddedBetweenEmptyBraces() {
        considerCode("class A {}" + EOL);

        cu.getType(0).addField(PrimitiveType.intType(), "b");

        assertEquals("class A {" + EOL + "    int b;" + EOL + "}" + EOL, LexicalPreservingPrinter.print(cu));
    }
}
