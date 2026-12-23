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

import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.Statement;
import org.junit.jupiter.api.Test;

/**
 * Removing a node removes its comment and the line of that comment, and nothing else. Adding a node writes its comment.
 */
class Issue4376Test extends AbstractLexicalPreservingTest {

    @Test
    void firstStatementWithLineCommentRemoved() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        statements().remove(0);

        assertPrinted(block("        int b;\n"));
    }

    @Test
    void middleStatementWithLineCommentRemoved() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n", "        // c\n        int c;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n", "        // c\n        int c;\n"));
    }

    @Test
    void lastStatementWithLineCommentRemoved() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void statementWithLineCommentRemovedFromCrLfSource() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n").replace("\n", "\r\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n").replace("\n", "\r\n"));
    }

    @Test
    void statementWithBlockCommentOnSeveralLinesRemoved() {
        considerCode(block("        int a;\n", "        /*\n         * b\n         */\n        int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void statementWithBlockCommentOnTheSameLineRemoved() {
        considerCode(block("        int a;\n", "        /* b */ int b;\n", "        int c;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n", "        int c;\n"));
    }

    @Test
    void lastStatementWithBlockCommentOnTheSameLineRemoved() {
        considerCode(block("        int a;\n", "        /* b */ int b;\n"));

        statements().remove(1);

        assertPrinted(block("        int a;\n"));
    }

    @Test
    void trailingCommentOfTheRemovedStatementRemoved() {
        considerCode(block("        int a; // a\n", "        int b; // b\n"));

        statements().remove(0);

        assertPrinted(block("        int b; // b\n"));
    }

    @Test
    void movedStatementKeepsItsComment() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n", "        int c;\n"));

        statements().add(1, statements().remove(0));

        assertPrinted(block("        int b;\n", "        // a\n        int a;\n", "        int c;\n"));
    }

    @Test
    void movedStatementKeepsItsBlockComment() {
        considerCode(block("        /*\n         * a\n         */\n        int a;\n", "        int b;\n"));

        statements().addLast(statements().remove(0));

        assertPrinted(block("        int b;\n", "        /*\n         * a\n         */\n        int a;\n"));
    }

    @Test
    void movedStatementKeepsItsCommentInCrLfSource() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n").replace("\n", "\r\n"));

        statements().addLast(statements().remove(0));

        assertPrinted(
                block("        int b;\n", "        // a\n        int a;\n").replace("\n", "\r\n"));
    }

    @Test
    void movedStatementTakesTheIndentationOfItsNewBlock() {
        considerCode(block("        // a\n        int a;\n", "        if (x) {\n            foo();\n        }\n"));

        Statement moved = statements().remove(0);
        cu.findAll(BlockStmt.class).get(1).addStatement(moved);

        assertPrinted(block("        if (x) {\n            foo();\n            // a\n            int a;\n        }\n"));
    }

    @Test
    void firstMemberRemovedThenAddedAgainKeepsItsComment() {
        considerCode("class A {\n    // a\n    int a;\n\n    int b;\n}\n");
        NodeList<BodyDeclaration<?>> members = cu.getType(0).getMembers();

        members.addLast(members.remove(0));

        assertPrinted("class A {\n    int b;\n    \n    // a\n    int a;\n}\n");
    }

    @Test
    void memberMovedBeforeMemberWithComment() {
        considerCode("class A {\n    // a\n    int a;\n\n    // b\n    int b;\n}\n");
        NodeList<BodyDeclaration<?>> members = cu.getType(0).getMembers();

        members.addFirst(members.remove(1));

        assertPrinted("class A {\n    // b\n    int b;\n    \n    // a\n    int a;\n}\n");
    }

    @Test
    void clonedStatementKeepsItsCommentAndLeavesTheOriginalUnchanged() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        statements().add(statements().get(0).clone());

        assertPrinted(block("        // a\n        int a;\n", "        int b;\n", "        // a\n        int a;\n"));
    }

    @Test
    void statementReplacedByMovedStatementWithComment() {
        considerCode(block("        int a;\n", "        // b\n        int b;\n"));

        Statement moved = statements().remove(1);
        statements().set(0, moved);

        assertPrinted(block("        // b\n        int b;\n"));
    }

    @Test
    void statementParsedSeparatelyKeepsItsComment() {
        considerCode(block("        int a;\n"));

        statements().add(parser.parseStatement("// b\nint b;"));

        assertPrinted(block("        int a;\n", "        // b\n        int b;\n"));
    }

    @Test
    void commentInsideBlockParsedSeparatelyKept() {
        considerCode(block("        int a;\n"));

        statements().add(parser.parseStatement("{\n// b\nint b;\n}"));

        assertPrinted(block("        int a;\n", "        {\n            // b\n            int b;\n        }\n"));
    }

    @Test
    void memberParsedSeparatelyKeepsItsMarkdownComment() {
        considerCode("class A {\n    int a;\n}\n");

        cu.getType(0).addMember(parser.parseBodyDeclaration("/// B\nint b;"));

        assertPrinted("class A {\n    int a;\n    \n    /// B\n    int b;\n}\n");
    }

    @Test
    void commentOfMovedStatementRemoved() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        Statement moved = statements().remove(0);
        statements().addLast(moved);
        moved.removeComment();

        assertPrinted(block("        int b;\n", "        int a;\n"));
    }

    @Test
    void commentOfMovedStatementReplaced() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        Statement moved = statements().remove(0);
        statements().addLast(moved);
        moved.setLineComment(" c");

        assertPrinted(block("        int b;\n", "        // c\n        int a;\n"));
    }

    @Test
    void javadocOfMovedMemberTakesTheIndentationOfItsNewType() {
        considerCode("class A {\n    /**\n     * A.\n     */\n    int a;\n    class B {\n        int b;\n    }\n}\n");

        BodyDeclaration<?> moved = cu.getType(0).getMembers().remove(0);
        cu.getType(0).getMember(0).asClassOrInterfaceDeclaration().addMember(moved);

        assertPrinted("class A {\n    class B {\n        int b;\n        \n"
                + "        /**\n         * A.\n         */\n        int a;\n    }\n}\n");
    }

    @Test
    void parsedCommentSetOnAnotherStatementThenRemoved() {
        considerCode(block("        // a\n        int a;\n", "        int b;\n"));

        Comment comment = statements().get(0).getComment().get();
        statements().get(0).removeComment();
        statements().get(1).setComment(comment);
        statements().get(1).removeComment();

        assertPrinted(block("        int a;\n", "        int b;\n"));
    }

    @Test
    void onlyStatementWithLineCommentRemoved() {
        considerCode(block("        // a\n        int a;\n"));

        statements().remove(0);

        assertPrinted(block());
    }

    @Test
    void onlyStatementRemovedThenAddedAgainKeepsItsComment() {
        considerCode(block("        // a\n        int a;\n"));

        statements().add(statements().remove(0));

        assertPrinted(block("        // a\n        int a;\n"));
    }

    @Test
    void onlyStatementAddedAgainAfterTheCommentLeftInTheBlock() {
        considerCode(block("        // orphan\n        // a\n        int a;\n"));

        statements().add(statements().remove(0));

        assertPrinted(block("        // orphan\n        // a\n        int a;\n"));
    }

    // Returns the source of a class whose method has the given statements
    private static String block(String... statements) {
        return "class A {\n    void m() {\n" + String.join("", statements) + "    }\n}\n";
    }

    // Returns the statements of the method
    private NodeList<Statement> statements() {
        return cu.findFirst(BlockStmt.class).get().getStatements();
    }

    // Verifies the printed source, line separators included
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
