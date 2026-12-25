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

import static java.util.stream.Collectors.toList;

import com.github.javaparser.ast.comments.Comment;
import java.util.List;
import java.util.function.UnaryOperator;

/**
 * Recognizes a comment written as a single token.
 */
class SingleTokenCommentMatcher implements CommentTokenMatcher {

    private final int tokenKind;

    private final UnaryOperator<String> normalizer;

    /**
     * @param tokenKind the kind of the token of the comment
     * @param normalizer removes from a text the differences to ignore when it is compared
     */
    SingleTokenCommentMatcher(int tokenKind, UnaryOperator<String> normalizer) {
        this.tokenKind = tokenKind;
        this.normalizer = normalizer;
    }

    @Override
    public List<TokenTextElement> findTokens(Comment comment, List<TextElement> elements) {
        String text = normalizer.apply(comment.asString());
        return elements.stream()
                .filter(element -> element.isToken(tokenKind))
                .map(element -> (TokenTextElement) element)
                .filter(token -> normalizer.apply(token.getText()).equals(text))
                .collect(toList());
    }
}
