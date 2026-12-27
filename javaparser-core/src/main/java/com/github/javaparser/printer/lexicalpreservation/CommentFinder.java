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

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import java.util.Optional;

/**
 * Finds the texts of the {@link LexicalPreservingPrinter} where the comments are written. A comment is not in the text of
 * its node, but in the one of its container, of a node nested in the container, or of an ancestor.
 */
class CommentFinder {

    private CommentFinder() {}

    /*
     * Returns the text where a comment is written, or nothing if it is not written. The given container is the node
     * where the comment is expected: the parent of the commented node, or of the orphan comment.
     */
    static Optional<NodeText> findTextOfComment(Comment comment, Node container) {
        Optional<NodeText> text = findTextInside(container, comment);
        // When a node ends its container, the rest of the line is in the text of an ancestor: for example, the comment
        // written after the last statement of a switch entry is in the text of the switch
        Node ancestor = container.getParentNode().orElse(null);
        while (!text.isPresent() && ancestor != null) {
            text = NodeText.of(ancestor).filter(ancestorText -> holds(ancestorText, comment));
            ancestor = ancestor.getParentNode().orElse(null);
        }
        return text;
    }

    /*
     * Returns the text of the given node if it holds the comment, or else the text of the nested node that holds it: a
     * comment written inside the type in front of the variables of a declaration is in the text of that type.
     */
    private static Optional<NodeText> findTextInside(Node node, Comment comment) {
        NodeText nodeText = NodeTextProvider.getOrCreateNodeText(node);
        if (holds(nodeText, comment)) {
            return Optional.of(nodeText);
        }
        for (TextElement element : nodeText.getElements()) {
            if (element instanceof ChildTextElement && isWrittenAround(element, comment)) {
                Optional<NodeText> text = findTextInside(((ChildTextElement) element).getChild(), comment);
                if (text.isPresent()) {
                    return text;
                }
            }
        }
        return Optional.empty();
    }

    /*
     * Returns true if the comment is an element of the given text.
     */
    private static boolean holds(NodeText nodeText, Comment comment) {
        return nodeText.tryToFindChild(comment) != NodeText.NOT_FOUND;
    }

    /*
     * Returns true if the comment was written inside the given element in the source code.
     */
    private static boolean isWrittenAround(TextElement element, Comment comment) {
        return element.getRange()
                .flatMap(range -> comment.getRange().filter(range::contains))
                .isPresent();
    }
}
