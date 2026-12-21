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
package com.github.javaparser.ast.nodeTypes;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.comments.JavadocComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.javadoc.Javadoc;
import com.github.javaparser.utils.LineSeparator;
import java.util.Optional;

/**
 * A node that can be documented with a Javadoc comment.
 */
public interface NodeWithJavadoc<N extends Node> {

    Optional<Comment> getComment();

    Node setComment(Comment comment);

    /**
     * Gets the JavadocComment for this node. You can set the JavadocComment by calling setJavadocComment passing a
     * JavadocComment.
     *
     * @return The JavadocComment for this node wrapped in an optional as it may be absent.
     */
    default Optional<JavadocComment> getJavadocComment() {
        return getComment().filter(comment -> comment instanceof JavadocComment).map(comment ->
                (JavadocComment) comment);
    }

    /**
     * Gets the Javadoc for this node. You can set the Javadoc by calling setJavadocComment passing a Javadoc.
     *
     * @return The Javadoc for this node wrapped in an optional as it may be absent.
     */
    default Optional<Javadoc> getJavadoc() {
        return getJavadocComment().map(JavadocComment::parse);
    }

    /**
     * Set a JavadocComment for this node
     */
    @SuppressWarnings("unchecked")
    default N setJavadocComment(String comment, boolean isMarkdownComment) {
        JavadocComment javadocComment =
                isMarkdownComment ? new MarkdownComment(comment) : new TraditionalJavadocComment(comment);
        return setJavadocComment(javadocComment);
    }

    /**
     * Set a JavadocComment for this node
     */
    default N setJavadocComment(String comment) {
        return setJavadocComment(comment, false);
    }

    default N setJavadocComment(JavadocComment comment) {
        setComment(comment);
        return (N) this;
    }

    /**
     * Set a JavadocComment for this node, formatting the Javadoc with the given indentation and the line separator of
     * this node.
     */
    @SuppressWarnings("unchecked")
    default N setJavadocComment(String indentation, Javadoc javadoc) {
        LineSeparator lineSeparator = ((N) this).getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
        return setJavadocComment(javadoc.toComment(indentation, lineSeparator));
    }

    /**
     * Set a JavadocComment for this node, formatting the Javadoc with no indentation and the line separator of this
     * node.
     */
    default N setJavadocComment(Javadoc javadoc) {
        return setJavadocComment("", javadoc);
    }

    default boolean removeJavaDocComment() {
        return hasJavaDocComment() && getComment().get().remove();
    }

    default boolean hasJavaDocComment() {
        return getComment().isPresent() && getComment().get() instanceof JavadocComment;
    }
}
