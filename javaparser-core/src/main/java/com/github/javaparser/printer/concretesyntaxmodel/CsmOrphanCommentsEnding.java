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
package com.github.javaparser.printer.concretesyntaxmodel;

import static com.github.javaparser.utils.PositionUtils.sortByBeginPosition;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.printer.SourcePrinter;
import java.util.LinkedList;
import java.util.List;

public class CsmOrphanCommentsEnding implements CsmElement {

    /**
     * The comments that follow the last child node of the given node, in source order.
     */
    public static List<Comment> endingComments(Node node) {
        List<Node> everything = new LinkedList<>();
        everything.addAll(node.getChildNodes());
        sortByBeginPosition(everything);
        List<Comment> comments = new LinkedList<>();
        for (int i = everything.size() - 1; i >= 0 && everything.get(i) instanceof Comment; i--) {
            comments.add(0, (Comment) everything.get(i));
        }
        return comments;
    }

    @Override
    public void prettyPrint(Node node, SourcePrinter printer) {
        for (Comment c : endingComments(node)) {
            CsmComment.process(c, printer);
        }
    }
}
