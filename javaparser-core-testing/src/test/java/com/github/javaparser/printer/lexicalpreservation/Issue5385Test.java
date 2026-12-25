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
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.stmt.BlockStmt;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

/**
 * The LexicalPreservingPrinter must print the new content of a comment that is already observed: an orphan comment, or
 * a comment set in code.
 */
class Issue5385Test extends AbstractLexicalPreservingTest {

    /**
     * An orphan comment has a text of its own, for each type of comment.
     */
    @ParameterizedTest
    @CsvSource({"// old, // new", "/* old */, /* new */", "/** old */, /** new */", "/// old, /// new"})
    void changeTheContentOfAnOrphanComment(String oldComment, String newComment) {
        considerCode("class A {\n    void m() {\n        a();\n        " + oldComment + "\n    }\n}\n");
        Comment orphan = orphanComment();

        orphan.setContent(orphan.getContent().replace("old", "new"));

        assertEquals(
                "class A {\n    void m() {\n        a();\n        " + newComment + "\n    }\n}\n",
                LexicalPreservingPrinter.print(cu));
    }

    /**
     * The changed orphan comment is still found.
     */
    @Test
    void changeTheContentOfAnOrphanCommentThenRemoveIt() {
        considerCode("class A {\n    void m() {\n        a();\n        // old\n    }\n}\n");
        Comment orphan = orphanComment();

        orphan.setContent(" new");
        orphan.remove();

        assertEquals("class A {\n    void m() {\n        a();\n    }\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * The indentation of the following lines is in the text of the container of the orphan comment.
     */
    @Test
    void changeAnOrphanJavadocOfSeveralLines() {
        considerCode("class A {\n    int a;\n\n    /**\n     * old\n     */\n}\n");
        Comment orphan = cu.getType(0).getOrphanComments().get(0);

        orphan.setContent(orphan.getContent().replace("old", "new"));

        assertEquals("class A {\n    int a;\n\n    /**\n     * new\n     */\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * A comment set in code is attached to a node, but it is observed like an orphan comment.
     */
    @Test
    void changeTheContentOfACommentSetInCode() {
        considerCode("class A {\n    int a;\n}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        field.setLineComment(" old");

        field.getComment().get().setContent(" new");
        assertEquals("class A {\n    // new\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));

        field.removeComment();
        assertEquals("class A {\n    int a;\n}\n", LexicalPreservingPrinter.print(cu));
    }

    /**
     * Returns the first orphan comment of the first block of the code.
     */
    private Comment orphanComment() {
        return cu.findFirst(BlockStmt.class).get().getOrphanComments().get(0);
    }
}
