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

import static com.github.javaparser.GeneratedJavaParserConstants.*;
import static com.github.javaparser.TokenTypes.eolTokenKind;

import com.github.javaparser.JavaToken;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.utils.LineSeparator;
import java.util.*;

/**
 * Writes the comments in the texts of the {@link LexicalPreservingPrinter}. The concrete syntax model does not describe
 * the comments, so their tokens are inserted, removed and replaced directly. The caller gives the text to change, the
 * position and the indentation; {@link CommentFinder} finds the comments already written.
 */
class CommentWriter {

    private CommentWriter() {}

    /*
     * Inserts a comment at the given index, followed by an end of line and by the given indentation, which is the
     * one of the current line.
     */
    static void insert(
            NodeText nodeText,
            int index,
            Comment comment,
            List<TextElement> existingIndent,
            LineSeparator lineSeparator) {
        // Insert the comment (WITHOUT adding indentation before, we'll add it after the EOL)
        for (TokenTextElement element : createTokens(comment, indentationText(existingIndent))) {
            nodeText.addElement(index++, element);
        }
        // Insert EOL
        nodeText.addToken(index++, eolTokenKind(lineSeparator), lineSeparator.asRawString());
        // Restore the indentation for the node that follows
        for (TextElement indentElement : existingIndent) {
            if (indentElement instanceof TokenTextElement) {
                TokenTextElement tokenElement = (TokenTextElement) indentElement;
                nodeText.addElement(index++, new TokenTextElement(tokenElement.getTokenKind(), tokenElement.getText()));
            }
        }
    }

    /*
     * Replaces the elements of a comment, given by their index and their number, with a new comment on a line that has
     * the given indentation.
     */
    static void replace(NodeText nodeText, int index, int count, Comment newComment, List<TextElement> indentation) {
        // Created before the old elements are removed, to keep the text unchanged when the new content is rejected
        List<TokenTextElement> newTokens = createTokens(newComment, indentationText(indentation));
        removeElements(nodeText, index, count);
        for (TokenTextElement newToken : newTokens) {
            nodeText.addElement(index++, newToken);
        }
    }

    /*
     * Removes the elements of a comment, given by their index and their number, and the line of the comment when nothing
     * else is written on it.
     */
    static void remove(NodeText nodeText, int index, int count) {
        removeElements(nodeText, index, count);
        if (isCompleteLine(nodeText.getElements(), index)) {
            removeAllExtraCharacters(nodeText.getElements(), index);
        } else {
            removeAllExtraCharactersStartingFrom(nodeText.getElements().listIterator(index));
        }
    }

    /*
     * Removes the given number of elements, starting from the given index.
     */
    private static void removeElements(NodeText nodeText, int index, int count) {
        for (int i = 0; i < count; i++) {
            nodeText.removeElement(index);
        }
    }

    /*
     * The text of the given indentation elements.
     */
    private static String indentationText(List<TextElement> indentation) {
        StringBuilder sb = new StringBuilder();
        for (TextElement element : indentation) {
            sb.append(element.expand());
        }
        return sb.toString();
    }

    /*
     * Returns true if the line of the given index contains only spaces and tabs.
     */
    private static boolean isCompleteLine(List<TextElement> elements, int index) {
        if (index <= 0 || index >= elements.size()) return false;
        boolean isCompleteLine = true;
        ListIterator<TextElement> iterator = elements.listIterator(index);
        // verify if elements after the index are only spaces or tabs
        while (iterator.hasNext()) {
            TextElement textElement = iterator.next();
            if (textElement.isNewline()) break;
            if (textElement.isSpaceOrTab()) continue;
            isCompleteLine = false;
            break;
        }
        // verify if elements before the index are only spaces or tabs
        iterator = elements.listIterator(index);
        while (iterator.hasPrevious() && isCompleteLine) {
            TextElement textElement = iterator.previous();
            if (textElement.isNewline()) break;
            if (textElement.isSpaceOrTab()) continue;
            isCompleteLine = false;
        }
        return isCompleteLine;
    }

    /*
     * Removes the spaces and tabs around this position, and the end of line that follows
     */
    private static void removeAllExtraCharacters(List<TextElement> elements, int index) {
        if (index < 0 || index >= elements.size()) return;
        removeAllExtraCharactersStartingFrom(elements.listIterator(index));
        removeAllExtraCharactersBeforePosition(elements.listIterator(index));
    }

    /*
     * Removes all spaces,tabs characters before this position
     */
    private static void removeAllExtraCharactersBeforePosition(ListIterator<TextElement> iterator) {
        while (iterator.hasPrevious()) {
            TextElement textElement = iterator.previous();
            if (textElement.isSpaceOrTab()) {
                iterator.remove();
                continue;
            }
            break;
        }
    }

    /*
     * Removes all spaces,tabs or new line characters starting from this position
     */
    private static void removeAllExtraCharactersStartingFrom(ListIterator<TextElement> iterator) {
        while (iterator.hasNext()) {
            TextElement textElement = iterator.next();
            if (textElement.isSpaceOrTab()) {
                iterator.remove();
                continue;
            }
            if (textElement.isNewline()) {
                iterator.remove();
            }
            break;
        }
    }

    /*
     * Creates the tokens of a comment written on a line that starts with the given indentation.
     */
    private static List<TokenTextElement> createTokens(Comment comment, String indentation) {
        // Not isJavadocComment(): a MarkdownComment is a JavadocComment too, but it is made of line comment tokens
        if (comment.isTraditionalJavadocComment()) {
            String text = indentFollowingJavadocLines(comment.asString(), indentation);
            return Collections.singletonList(createToken(comment, JAVADOC_COMMENT, text));
        }
        if (comment.isLineComment()) {
            return Collections.singletonList(createToken(comment, SINGLE_LINE_COMMENT, comment.asString()));
        }
        if (comment.isBlockComment()) {
            return Collections.singletonList(createToken(comment, MULTI_LINE_COMMENT, comment.asString()));
        }
        if (comment.isMarkdownComment()) {
            return createMarkdownTokens(comment);
        }
        throw new UnsupportedOperationException(
                "Unknown type of comment: " + comment.getClass().getSimpleName());
    }

    /*
     * Creates a token that has the range of its comment, if any, because a comment is searched by its range.
     */
    private static TokenTextElement createToken(Comment comment, int kind, String text) {
        return new TokenTextElement(new JavaToken(comment.getRange().orElse(null), kind, text, null, null));
    }

    /*
     * The following lines of a Javadoc built in code have no indentation, unlike those of a parsed one. Like the
     * pretty printer, give every following line that is not blank the indentation of the commented node, followed
     * by the space that aligns its leading asterisk under the first asterisk of the header.
     */
    private static String indentFollowingJavadocLines(String text, String indentation) {
        return text.replaceAll("(\\r\\n|\\r|\\n)[ \\t]*(?=\\S)", "$1" + indentation + " ");
    }

    /*
     * Creates the tokens of a Markdown comment. Unlike the other comments, it has no token of its own: it is made up of
     * a sequence of whitespace and line comment tokens, which is reconstructed from its content.
     */
    private static List<TokenTextElement> createMarkdownTokens(Comment comment) {
        List<TokenTextElement> tokens = new ArrayList<>();
        String content = comment.getContent();
        for (int i = 0; i < content.length(); i++) {
            if (content.charAt(i) == '/') {
                int commentStart = i;
                while (i < content.length() - 1) {
                    if (content.charAt(i + 1) == '\n' || content.charAt(i + 1) == '\r') {
                        break;
                    }
                    i++;
                }
                tokens.add(createToken(comment, SINGLE_LINE_COMMENT, content.substring(commentStart, i + 1)));
            } else if (content.charAt(i) == '\r') {
                if (i < content.length() - 1 && content.charAt(i + 1) == '\n') {
                    tokens.add(createToken(comment, SPACE, "\r\n"));
                    i++;
                } else {
                    tokens.add(createToken(comment, SPACE, "\r"));
                }
            } else if (Character.isWhitespace(content.charAt(i))) {
                tokens.add(createToken(comment, SPACE, Character.toString(content.charAt(i))));
            } else {
                throw new IllegalArgumentException("Expected Markdown comment content format, but got " + comment);
            }
        }
        return tokens;
    }
}
