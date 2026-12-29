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

import com.github.javaparser.Range;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import java.util.Optional;
import java.util.function.UnaryOperator;

/**
 * Represents the position of a comment, orphan or attached to a node, in the NodeText where it is written. The tokens of
 * the comment are in its own NodeText. It is not a child, because the concrete syntax model does not describe the
 * comments.
 */
class CommentTextElement extends TextElement {

    private final Comment comment;

    CommentTextElement(Comment comment) {
        this.comment = comment;
    }

    @Override
    String expand() {
        LexicalPreservingVisitor visitor = new LexicalPreservingVisitor();
        accept(visitor);
        return visitor.toString();
    }

    @Override
    boolean isToken(int tokenKind) {
        return false;
    }

    /**
     * The comment is recognized by identity, because several comments may have the same content.
     */
    @Override
    boolean isNode(Node node) {
        return node == comment;
    }

    @Override
    boolean isCommentWithin(Node node) {
        return comment.getCommentedNode()
                .filter(commented -> commented == node || commented.isDescendantOf(node))
                .isPresent();
    }

    /**
     * Returns the text of the comment, which contains its tokens.
     */
    NodeText getNodeTextForWrappedNode() {
        return NodeTextProvider.getOrCreateNodeText(comment);
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) return true;
        if (o == null || getClass() != o.getClass()) return false;
        CommentTextElement that = (CommentTextElement) o;
        return comment.equals(that.comment);
    }

    @Override
    public int hashCode() {
        return comment.hashCode();
    }

    @Override
    public String toString() {
        return "CommentTextElement{" + comment + '}';
    }

    @Override
    public boolean isWhiteSpace() {
        return false;
    }

    @Override
    public boolean isSpaceOrTab() {
        return false;
    }

    /**
     * Returns false even for a Markdown comment of several lines: its ends of line are part of the comment.
     */
    @Override
    public boolean isNewline() {
        return false;
    }

    @Override
    public boolean isComment() {
        return true;
    }

    @Override
    public boolean isSeparator() {
        return false;
    }

    @Override
    public boolean isIdentifier() {
        return false;
    }

    @Override
    public boolean isKeyword() {
        return false;
    }

    @Override
    public boolean isPrimitive() {
        return false;
    }

    @Override
    public boolean isLiteral() {
        return false;
    }

    /**
     * Returns false for every class, so {@link #isChild()} is false.
     */
    @Override
    public boolean isChildOfClass(Class<? extends Node> nodeClass) {
        return false;
    }

    @Override
    Optional<Range> getRange() {
        return comment.getRange();
    }

    @Override
    CommentTextElement copyForClone(UnaryOperator<Node> clones) {
        return new CommentTextElement((Comment) clones.apply(comment));
    }

    @Override
    public void accept(LexicalPreservingVisitor visitor) {
        getNodeTextForWrappedNode().getElements().forEach(element -> element.accept(visitor));
    }
}
