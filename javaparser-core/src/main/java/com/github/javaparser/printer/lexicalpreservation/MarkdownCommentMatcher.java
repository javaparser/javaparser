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

import static com.github.javaparser.GeneratedJavaParserConstants.SINGLE_LINE_COMMENT;

import com.github.javaparser.ast.comments.Comment;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * Recognizes a Markdown comment. Unlike the other comments, a parsed one is made of several tokens: one for each line,
 * and the white spaces between them. One written by {@link CommentWriter} is a single token.
 */
class MarkdownCommentMatcher implements CommentTokenMatcher {

    @Override
    public List<TokenTextElement> findTokens(Comment comment, List<TextElement> elements) {
        List<TokenTextElement> tokens = new ArrayList<>();
        for (int i = 0; i < elements.size(); i++) {
            // Do not stop on a match, since several Markdown comments may have the same content
            if (elements.get(i).isToken(SINGLE_LINE_COMMENT)) {
                tokens.addAll(findTokensFrom(i, elements, comment.getContent()));
            }
        }
        return tokens;
    }

    /*
     * Returns the tokens that make up the whole content from the given index, or an empty list if another text is
     * written there.
     */
    private List<TokenTextElement> findTokensFrom(int index, List<TextElement> elements, String content) {
        List<TokenTextElement> tokens = new ArrayList<>();
        int length = 0;
        // An empty content is written as an empty token, so at least one token is read
        for (int i = index; i < elements.size() && (tokens.isEmpty() || length < content.length()); i++) {
            TextElement element = elements.get(i);
            // Not this comment: a node is written here, or the text differs from the rest of the content
            if (!(element instanceof TokenTextElement) || !content.startsWith(element.expand(), length)) {
                return Collections.emptyList();
            }
            tokens.add((TokenTextElement) element);
            length += element.expand().length();
        }
        // The elements may end before the content does
        return length == content.length() ? tokens : Collections.emptyList();
    }
}
