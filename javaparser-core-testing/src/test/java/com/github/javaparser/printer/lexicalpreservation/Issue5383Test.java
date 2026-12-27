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
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.stmt.BlockStmt;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * The LexicalPreservingPrinter must print the orphan comments of a node that was parsed separately, or created by the
 * user, and then added to the tree.
 */
class Issue5383Test extends AbstractLexicalPreservingTest {

    @BeforeEach
    void setup() {
        considerCode("class A {\n    void m() {\n        int a;\n    }\n}\n");
    }

    /**
     * The comment that follows the last statement is printed with the indentation of the statements.
     */
    @ParameterizedTest
    @ValueSource(strings = {"// end", "/* end */", "/** end */", "/// end"})
    void commentAtTheEndOfABlock(String comment) {
        addStatement("{\n    foo();\n    " + comment + "\n}");

        assertStatement("{", "    foo();", "    " + comment, "}");
    }

    /**
     * The comments of a block without statement are printed, each on its own line.
     */
    @Test
    void blockWithOnlyComments() {
        addStatement("{\n    // todo\n    /* later */\n}");

        assertStatement("{", "    // todo", "    /* later */", "}");
    }

    /**
     * Each comment is printed in its own block.
     */
    @Test
    void nestedBlocks() {
        addStatement("{\n    {\n        foo();\n        // inner\n    }\n    // outer\n}");

        assertStatement("{", "    {", "        foo();", "        // inner", "    }", "    // outer", "}");
    }

    /**
     * The comment is printed in the new body of a method.
     */
    @Test
    void newBodyOfAMethod() {
        cu.findFirst(MethodDeclaration.class)
                .get()
                .setBody(StaticJavaParser.parseBlock("{\n    foo();\n    // end\n}"));

        assertEquals(
                "class A {\n    void m() {\n        foo();\n        // end\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * A comment separated from the first statement by an empty line is printed in front of this statement.
     */
    @Test
    void commentAtTheBeginningOfABlock() {
        addStatement("{\n    // one\n\n    foo();\n}");

        assertStatement("{", "    // one", "    foo();", "}");
    }

    /**
     * The orphan comment is printed between the statements, in front of the comment of the second one.
     */
    @Test
    void commentBetweenTwoStatements() {
        addStatement("{\n    foo();\n    // orphan\n\n    // of bar\n    bar();\n}");

        assertStatement("{", "    foo();", "    // orphan", "    // of bar", "    bar();", "}");
    }

    /**
     * The comment that follows the last statement of an entry is printed in front of the next entry, or of the brace.
     */
    @Test
    void commentsOfASwitch() {
        addStatement(
                "switch (x) {\n    case 1:\n        foo();\n        // one\n    default:\n        bar();\n        // two\n}");

        assertStatement(
                "switch(x) {",
                "    case 1:",
                "        foo();",
                "    // one",
                "    default:",
                "        bar();",
                "    // two",
                "}");
    }

    /**
     * The comment of an array initializer is printed in front of its brace, on the same line.
     */
    @Test
    void commentOfAnArrayInitializer() {
        addStatement("int[] t = {\n    1, 2\n    // last\n};");

        assertStatement("int[] t = { 1, 2 // last", "};");
    }

    /**
     * The comment that follows the last member of a class is printed with the indentation of the members.
     */
    @Test
    void commentAtTheEndOfAClass() {
        addMember("class N {\n    int f;\n    // end\n}");

        assertMember("class N {", "", "    int f;", "    // end", "}");
    }

    /**
     * The comment that follows the last constant of an enum is printed with the indentation of the constants.
     */
    @Test
    void commentAtTheEndOfAnEnum() {
        addMember("enum E {\n    X, Y\n    // end\n}");

        assertMember("enum E {", "    ", "    X,", "    Y", "    // end", "}");
    }

    /**
     * The comment that follows the last member of an annotation is printed with the indentation of the members.
     */
    @Test
    void commentAtTheEndOfAnAnnotation() {
        addMember("@interface N {\n    int f();\n    // end\n}");

        assertMember("@interface N {", "    int f();", "    // end", "}");
    }

    /**
     * An orphan comment created by the user, without position, is printed after the statements.
     */
    @Test
    void commentCreatedByTheUser() {
        BlockStmt block = new BlockStmt();
        block.addStatement("foo();");
        block.addOrphanComment(new LineComment(" made"));

        body().addStatement(block);

        assertStatement("{", "    foo();", "    // made", "}");
    }

    /**
     * A statement added later to the block is printed in front of the comment.
     */
    @Test
    void addAStatementToTheAddedBlock() {
        BlockStmt block = addStatement("{\n    foo();\n    // end\n}");

        block.addStatement("bar();");

        assertStatement("{", "    foo();", "    bar();", "    // end", "}");
    }

    /**
     * The comment of the added block can be removed.
     */
    @Test
    void removeTheComment() {
        BlockStmt block = addStatement("{\n    foo();\n    // end\n}");

        block.getOrphanComments().get(0).remove();

        assertStatement("{", "    foo();", "}");
    }

    /**
     * The new content of the comment is printed, even when the block was already printed.
     */
    @Test
    void changeTheContentOfTheComment() {
        BlockStmt block = addStatement("{\n    foo();\n    // end\n}");
        LexicalPreservingPrinter.print(cu);

        block.getOrphanComments().get(0).setContent(" new");

        assertStatement("{", "    foo();", "    // new", "}");
    }

    /**
     * Returns the body of the method of the parsed class.
     */
    private BlockStmt body() {
        return cu.findFirst(BlockStmt.class).get();
    }

    /**
     * Parses a statement separately, adds it to the method, and returns the block it contains or is.
     */
    private BlockStmt addStatement(String code) {
        body().addStatement(StaticJavaParser.parseStatement(code));
        return body().getStatement(1).findFirst(BlockStmt.class).orElse(null);
    }

    /**
     * Parses a member separately and adds it to the class.
     */
    private void addMember(String code) {
        cu.getType(0).getMembers().add(StaticJavaParser.parseBodyDeclaration(code));
    }

    /**
     * Checks the lines printed after the first statement of the method, given without the indentation of the method.
     */
    private void assertStatement(String... lines) {
        String statement = "        " + String.join("\n        ", lines);
        assertEquals(
                "class A {\n    void m() {\n        int a;\n" + statement + "\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * Checks the lines printed after the method, given without the indentation of the class.
     */
    private void assertMember(String... lines) {
        // The separator in front of an added member has spaces, and an empty line has none
        String member = ("    " + String.join("\n    ", lines)).replace("\n    \n", "\n\n");
        assertEquals(
                "class A {\n    void m() {\n        int a;\n    }\n    \n" + member + "\n}\n",
                LexicalPreservingPrinter.print(cu));
    }
}
