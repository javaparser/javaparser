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

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.utils.LineSeparator;
import java.util.*;

/**
 * Writes the comments in the texts of the {@link LexicalPreservingPrinter}. The concrete syntax model does not describe
 * the comments, so they are inserted, removed and replaced directly. The caller gives the text to change, the position
 * and the indentation; {@link CommentFinder} finds the texts where the comments are written.
 */
class CommentWriter {

    private CommentWriter() {}

    /*
     * Writes the text of a comment with the given content, on a line that has the given indentation. The old text, if
     * any, is unchanged when the content is rejected.
     */
    static void write(Comment comment, String content, List<TextElement> indentation) {
        NodeText text = new NodeText();
        text.addElement(createToken(comment.clone().setContent(content), indentation));
        comment.setData(NodeText.DATA_KEY, text);
    }

    /*
     * Writes a comment and inserts it at the given index, on a line that has the given indentation. What follows the
     * comment is described in insertWritten.
     */
    static void insert(
            NodeText nodeText,
            int index,
            Comment comment,
            boolean insideLine,
            List<TextElement> existingIndent,
            LineSeparator lineSeparator) {
        write(comment, comment.getContent(), existingIndent);
        insertWritten(nodeText, index, comment, insideLine, existingIndent, lineSeparator);
    }

    /*
     * Inserts a comment at the given index. Inside a line, it is followed by a space. Otherwise, it is followed by an
     * end of line and by the given indentation, which is the one of the next line. The text of the comment is not
     * written here.
     */
    static void insertWritten(
            NodeText nodeText,
            int index,
            Comment comment,
            boolean insideLine,
            List<TextElement> existingIndent,
            LineSeparator lineSeparator) {
        // Insert the comment (WITHOUT adding indentation before, we'll add it after the EOL)
        nodeText.addElement(index++, new CommentTextElement(comment));
        // The line continues after the comment: foo(1, /* two */ 2)
        if (insideLine) {
            nodeText.addToken(index, SPACE, " ");
            return;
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
     * Replaces the comment at the given index with a new comment, on a line that has the given indentation.
     */
    static void replace(NodeText nodeText, int index, Comment newComment, List<TextElement> indentation) {
        // Written before the old comment is removed, to keep the text unchanged when the new content is rejected
        write(newComment, newComment.getContent(), indentation);
        nodeText.removeElement(index);
        nodeText.addElement(index, new CommentTextElement(newComment));
    }

    /*
     * Removes the comment at the given index, and its line when nothing else is written on it.
     */
    static void remove(NodeText nodeText, int index) {
        nodeText.removeElement(index);
        if (isCompleteLine(nodeText.getElements(), index)) {
            removeAllExtraCharacters(nodeText.getElements(), index);
        } else {
            removeAllExtraCharactersStartingFrom(nodeText.getElements().listIterator(index));
            // The next line now continues the current one: "private // c" and "    int x;" become "private int x;". Its
            // indentation is removed, unless it is what separates two words, as after "else// c"
            if (!isAfterWord(nodeText, index)) {
                while (index < nodeText.numberOfElements()
                        && nodeText.getTextElement(index).isSpaceOrTab()) {
                    nodeText.removeElement(index);
                }
            }
        }
    }

    /*
     * Returns true if the element in front of the given index ends with a letter or a digit, like a keyword or a name.
     */
    private static boolean isAfterWord(NodeText nodeText, int index) {
        String previous = index == 0 ? "" : nodeText.getTextElement(index - 1).expand();
        return !previous.isEmpty() && Character.isJavaIdentifierPart(previous.charAt(previous.length() - 1));
    }

    /*
     * Removes a comment, and the spaces in front of it, when it is written on the rest of the line that starts at the
     * given index of the text of the container: for example after the comma in "B, // b", when B has just been removed.
     * Unlike remove, it keeps the end of line, which still ends the line of the removed node.
     *
     * When this text ends before the line, the line continues in the text of the parent of the container: for example,
     * the comment of the last statement of a switch entry is in the text of the switch.
     */
    static void removeFromRestOfLine(NodeText containerText, int startIndex, Node removed, Node container) {
        List<TextElement> elements = containerText.getElements();
        int index = startIndex;
        while (index < elements.size() && !elements.get(index).isNewline()) {
            if (elements.get(index).isCommentWithin(removed)) {
                containerText.removeElement(index);
                // The spaces before the start index are not the ones of the comment: they may indent the line
                while (index > startIndex && elements.get(index - 1).isSpaceOrTab()) {
                    containerText.removeElement(--index);
                }
                return;
            }
            index++;
        }
        Node parent = container.getParentNode().orElse(null);
        NodeText parentText = container.getParentNode().flatMap(NodeText::of).orElse(null);
        // The end of line is in this text, or there is no other text where the line could continue
        if (index < elements.size() || parentText == null) {
            return;
        }
        int containerIndex = parentText.tryToFindChild(container);
        if (containerIndex != NodeText.NOT_FOUND) {
            removeFromRestOfLine(parentText, containerIndex + 1, removed, parent);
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
     * Creates the token of a comment written on a line that starts with the given indentation.
     */
    static TokenTextElement createToken(Comment comment, List<TextElement> indentation) {
        // Not isJavadocComment(): a MarkdownComment is a JavadocComment too, but it is written as a line comment token
        if (comment.isTraditionalJavadocComment()) {
            // The space aligns the leading asterisk of the following lines under the first asterisk of the header
            String text = indentFollowingLines(comment.asString(), indentationText(indentation) + " ");
            return new TokenTextElement(JAVADOC_COMMENT, text);
        }
        if (comment.isLineComment()) {
            return new TokenTextElement(SINGLE_LINE_COMMENT, comment.asString());
        }
        if (comment.isBlockComment()) {
            return new TokenTextElement(MULTI_LINE_COMMENT, comment.asString());
        }
        if (comment.isMarkdownComment()) {
            return createMarkdownToken(comment, indentationText(indentation));
        }
        throw new UnsupportedOperationException(
                "Unknown type of comment: " + comment.getClass().getSimpleName());
    }

    /*
     * The following lines of a comment built in code have no indentation, unlike those of a parsed one. Like the pretty
     * printer, give every following line that is not blank the given indentation, in place of the one it has.
     */
    private static String indentFollowingLines(String text, String indentation) {
        return text.replaceAll("(\\r\\n|\\r|\\n)[ \\t]*(?=\\S)", "$1" + indentation);
    }

    /*
     * Creates the token of a Markdown comment written on a line that starts with the given indentation. The whole content
     * is a single token.
     */
    private static TokenTextElement createMarkdownToken(Comment comment, String indentation) {
        String content = comment.getContent();
        for (String line : content.split("[\\r\\n]+")) {
            // A line that is neither blank nor a comment would be printed as code
            if (!line.trim().isEmpty() && !line.trim().startsWith("/")) {
                throw new IllegalArgumentException("Expected Markdown comment content format, but got " + comment);
            }
        }
        // The first line is already indented, so the indentation it has in the content is removed
        String text = indentFollowingLines(content.replaceFirst("^[ \\t]+", ""), indentation);
        return new TokenTextElement(SINGLE_LINE_COMMENT, text);
    }
}
