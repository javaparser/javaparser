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
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.BlockComment;
import com.github.javaparser.ast.comments.LineComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.visitor.NoCommentEqualsVisitor;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * When a block comment is replaced with a line comment, the LexicalPreservingPrinter must not let the code written after
 * it on the same line become part of the new comment.
 */
class Issue5437Test extends AbstractLexicalPreservingTest {

    /**
     * The code starts on a new line, for each type of node.
     */
    @ParameterizedTest
    @CsvSource(
            delimiter = '|',
            value = {
                "class A { Object o = /* c */ 1; }          | class A { Object o = // d~1; }",
                "class A { Object o = /* c */ f(); }        | class A { Object o = // d~f(); }",
                "class A { void m(/* c */ int i) { } }      | class A { void m(// d~int i) { } }",
                "class A { void m() { /* c */ f(); } }      | class A { void m() { // d~f(); } }",
                "class A { /* c */ int i; }                 | class A { // d~int i; }",
                "class A { /* c */ void m() { } }           | class A { // d~void m() { } }",
                "/* c */ class A { }                        | // d~class A { }"
            })
    void replaceABlockCommentWithALineComment(String code, String expected) {
        considerCode(code + "\n");

        commentedNode().setLineComment(" d");

        assertPrinted(expected.replace("~", "\n") + "\n");
    }

    /**
     * The code keeps the indentation of its line, whatever the old comment and the spaces after it.
     */
    @ParameterizedTest
    @ValueSource(strings = {"/* c */ ", "/** c */ ", "/* c */", "/* c */ \t ", "/* c\n     */ "})
    void keepTheIndentationOfTheNode(String oldComment) {
        considerCode("class A {\n    " + oldComment + "int a;\n}\n");

        commentedNode().setComment(new LineComment(" d"));

        assertPrinted("class A {\n    // d\n    int a;\n}\n");
    }

    /**
     * A Markdown comment runs to the end of its line too.
     */
    @Test
    void replaceABlockCommentWithAMarkdownComment() {
        considerCode("class A {\n    /* c */ int a;\n}\n");

        commentedNode().setComment(new MarkdownComment("/// d"));

        assertPrinted("class A {\n    /// d\n    int a;\n}\n");
    }

    /**
     * The added end of line is the one of the file.
     */
    @Test
    void useTheLineSeparatorOfTheFile() {
        considerCode("class A {\r\n    /* c */ int a;\r\n}\r\n");

        commentedNode().setLineComment(" d");

        assertPrinted("class A {\r\n    // d\r\n    int a;\r\n}\r\n");
    }

    /**
     * Only the comment next to the node is its own: the one in front of it is kept.
     */
    @Test
    void keepTheCommentInFrontOfTheReplacedOne() {
        considerCode("class A {\n    /* b */ /* c */ int a;\n}\n");

        commentedNode().setLineComment(" d");

        assertPrinted("class A {\n    /* b */ // d\n    int a;\n}\n");
    }

    /**
     * The comment written in front of a separator moves next to its node, so that nothing separates them.
     */
    @Test
    void replaceACommentFollowedByASeparator() {
        considerCode("class A {\n    void m(int a /* c */, int b) { }\n}\n");

        commentedNode().setLineComment(" d");

        assertPrinted("class A {\n    void m(int a , // d\n    int b) { }\n}\n");
    }

    /**
     * The new comment is found again when it is removed, with the end of line added after it.
     */
    @Test
    void replaceThenRemoveTheComment() {
        considerCode("class A {\n    /* c */ int a;\n}\n");
        Node node = commentedNode();

        node.setLineComment(" d");
        node.removeComment();

        assertPrinted("class A {\n    int a;\n}\n");
    }

    /**
     * The end of line is added once, not at each replacement.
     */
    @Test
    void replaceTheCommentTwice() {
        considerCode("class A {\n    /* c */ int a;\n}\n");
        Node node = commentedNode();

        node.setLineComment(" d");
        node.setLineComment(" e");

        assertPrinted("class A {\n    // e\n    int a;\n}\n");
    }

    /**
     * Nothing is added when the old comment already ends its line, in front of its node or after it.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                "class A {\n    @\n    int a;\n}\n",
                "class A {\n    @  \n    int a;\n}\n",
                "class A {\n    int a; @\n    int b;\n}\n"
            })
    void addNothingWhenTheCommentEndsItsLine(String code) {
        considerCode(code.replace("@", "/* c */"));

        commentedNode().setLineComment(" d");

        assertPrinted(code.replace("@", "// d"));
    }

    /**
     * The code can stay on the line of a block comment.
     */
    @Test
    void addNothingAfterABlockComment() {
        considerCode("class A {\n    /* c */ int a;\n}\n");

        commentedNode().setComment(new BlockComment(" d "));

        assertPrinted("class A {\n    /* d */ int a;\n}\n");
    }

    /**
     * Checks the printed code, and that all the nodes are found when it is parsed again. The comments are ignored,
     * because the parser may attach a line comment to the node written before it.
     */
    private void assertPrinted(String expected) {
        String printed = LexicalPreservingPrinter.print(cu);
        assertEquals(expected, printed);
        assertTrue(NoCommentEqualsVisitor.equals(cu, parser.parse(printed)));
    }

    /**
     * Returns the first node of the code that has a comment.
     */
    private Node commentedNode() {
        return cu.findFirst(Node.class, node -> node.getComment().isPresent()).get();
    }
}
