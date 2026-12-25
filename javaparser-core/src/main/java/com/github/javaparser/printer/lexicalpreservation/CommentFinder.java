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
import static java.util.stream.Collectors.toList;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.utils.Pair;
import java.util.*;
import java.util.function.UnaryOperator;

/**
 * Finds the elements of a comment in the texts of the {@link LexicalPreservingPrinter}. The text of a comment is not in
 * the text of its node, but in the one of its container or of an ancestor.
 */
class CommentFinder {

    // The indentation printed in front of the following lines of a Javadoc is not part of its content when the comment
    // was built in code, so it is ignored
    private static final CommentTokenMatcher JAVADOC_MATCHER =
            new SingleTokenCommentMatcher(JAVADOC_COMMENT, text -> text.replaceAll("(\\r\\n|\\r|\\n)[ \\t]+", "$1"));

    private static final CommentTokenMatcher BLOCK_MATCHER =
            new SingleTokenCommentMatcher(MULTI_LINE_COMMENT, UnaryOperator.identity());

    private static final CommentTokenMatcher LINE_MATCHER =
            new SingleTokenCommentMatcher(SINGLE_LINE_COMMENT, String::trim);

    private static final CommentTokenMatcher MARKDOWN_MATCHER = new MarkdownCommentMatcher();

    private CommentFinder() {}

    /*
     * The text that contains the tokens of a comment, the given text being the one of the container of its node.
     */
    static NodeText findTextOfComment(Comment comment, NodeText nodeText) {
        return findTextOfTrailingComment(comment).orElseGet(() -> findTextHolding(comment, nodeText));
    }

    /*
     * The text that contains a comment written after its node on the same line. When the node ends its container,
     * the rest of the line is not in the text of the container but in the text of an ancestor: for example, the
     * comment of the last statement of a switch entry is in the text of the switch.
     */
    private static Optional<NodeText> findTextOfTrailingComment(Comment comment) {
        Node child = comment.getCommentedNode().orElse(null);
        while (child != null) {
            Node container = child.getParentNode().orElse(null);
            if (container == null || !LexicalPreservingPrinter.isAvailableOn(container)) {
                return Optional.empty();
            }
            NodeText containerText = LexicalPreservingPrinter.getOrCreateNodeText(container);
            int childIndex = containerText.tryToFindChild(child);
            if (childIndex == NodeText.NOT_FOUND) {
                return Optional.empty();
            }
            List<TextElement> endOfLine = endOfLineFrom(childIndex, containerText.getElements());
            if (!findTokenTextElementForComment(comment, endOfLine).isEmpty()) {
                return Optional.of(containerText);
            }
            // The end of line is in this text, so the line does not continue in the text of an ancestor
            if (childIndex + endOfLine.size() < containerText.numberOfElements()) {
                return Optional.empty();
            }
            child = container;
        }
        return Optional.empty();
    }

    /*
     * The text that holds a comment, starting from the text where it is expected: the comment is held by a text
     * nested in it when it is written inside the type written in front of the variables of a declaration, whose
     * text belongs to that type.
     */
    private static NodeText findTextHolding(Comment comment, NodeText nodeText) {
        if (holds(nodeText, comment) || !comment.hasRange()) {
            return nodeText;
        }
        for (TextElement element : nodeText.getElements()) {
            if (element instanceof ChildTextElement) {
                Node child = ((ChildTextElement) element).getChild();
                if (child.hasRange()
                        && child.getRange().get().contains(comment.getRange().get())) {
                    NodeText childText = findTextHolding(comment, LexicalPreservingPrinter.getOrCreateNodeText(child));
                    if (holds(childText, comment)) {
                        return childText;
                    }
                }
            }
        }
        return nodeText;
    }

    // A comment is held by a text as a child, or as a token
    private static boolean holds(NodeText nodeText, Comment comment) {
        return nodeText.tryToFindChild(comment) != NodeText.NOT_FOUND
                || nodeText.getElements().stream()
                        .anyMatch(element -> element instanceof TokenTextElement
                                && element.getRange().equals(comment.getRange()));
    }

    /*
     * Returns the index of the first element of a comment in the given text, and the number of its elements.
     */
    static Pair<Integer, Integer> getIndexAndCountOfCommentTokens(Comment oldValue, NodeText nodeText) {
        List<TokenTextElement> matchingTokens = findTokenTextElementForComment(oldValue, nodeText);
        if (!matchingTokens.isEmpty()) {
            TextElement matchingElement = matchingTokens.get(0);
            return new Pair<>(nodeText.findElement(element -> element == matchingElement), matchingTokens.size());
        }
        // If no matching TokenTextElements were found, we try searching through ChildTextElements as well
        List<ChildTextElement> matchingChilds = findChildTextElementForComment(oldValue, nodeText);
        ChildTextElement matchingChild = matchingChilds.get(0);
        return new Pair<>(nodeText.findElement(matchingChild.and(matchingChild.matchByRange())), matchingChilds.size());
    }

    /*
     * Finds the child that is the given comment, or the child that has it. Its range is checked only when several
     * children have the same comment.
     */
    private static List<ChildTextElement> findChildTextElementForComment(Comment oldValue, NodeText nodeText) {
        List<ChildTextElement> matchingChildElements;
        matchingChildElements = selectMatchingChildElements(oldValue, nodeText);
        if (matchingChildElements.size() > 1) {
            // Duplicate child nodes found, refine the result
            matchingChildElements = matchingChildElements.stream()
                    .filter(t -> t.getChild().hasRange() && oldValue.hasRange())
                    .filter(t -> t.getChild()
                                    .getRange()
                                    .get()
                                    .equals(oldValue.getRange().get())
                            || (t.getChild().getComment().isPresent()
                                    && t.getChild().getComment().get().hasRange()
                                    && t.getChild()
                                            .getComment()
                                            .get()
                                            .getRange()
                                            .get()
                                            .equals(oldValue.getRange().get())))
                    .collect(toList());
        }
        if (matchingChildElements.size() != 1) {
            throw new IllegalStateException(
                    "The matching child text element for the comment to be removed could not be found.");
        }
        return matchingChildElements;
    }

    /*
     * Returns the children that are a comment with the same content as the given one, or that have such a comment.
     */
    private static List<ChildTextElement> selectMatchingChildElements(Comment oldValue, NodeText nodeText) {
        List<ChildTextElement> result = new ArrayList<>();
        List<ChildTextElement> childTextElements = nodeText.getElements().stream()
                .filter(e -> e.isChild())
                .map(c -> (ChildTextElement) c)
                .collect(toList());
        ListIterator<ChildTextElement> iterator = childTextElements.listIterator();
        while (iterator.hasNext()) {
            ChildTextElement textElement = iterator.next();
            if (textElement.isComment() && isSameComment(((Comment) textElement.getChild()), oldValue)) {
                result.add(textElement);
                continue;
            }
            Node node = textElement.getChild();
            if (node.getComment().isPresent() && isSameComment(node.getComment().get(), oldValue)) {
                result.add(textElement);
                continue;
            }
        }
        return result;
    }

    /*
     * Comments are the same when they have the same content.
     */
    private static boolean isSameComment(Comment childValue, Comment oldValue) {
        return childValue.getContent().equals(oldValue.getContent());
    }

    /*
     * Finds the tokens of a comment in the text of the container of its node. They are searched next to the node
     * first, because the comments of several nodes of the container may have the same content and the same range. The
     * text may also be the one of an ancestor: the comment is then searched after the child that contains the node.
     */
    static List<TokenTextElement> findTokenTextElementForComment(Comment oldValue, NodeText nodeText) {
        List<TextElement> elements = nodeText.getElements();
        int nodeIndex =
                oldValue.getCommentedNode().map(nodeText::tryToFindChild).orElse(NodeText.NOT_FOUND);
        if (nodeIndex != NodeText.NOT_FOUND) {
            List<TokenTextElement> matchingTokens =
                    findTokenTextElementForComment(oldValue, elementsInFrontOf(nodeIndex, elements));
            if (matchingTokens.isEmpty()) {
                matchingTokens = findTokenTextElementForComment(oldValue, endOfLineFrom(nodeIndex, elements));
            }
            if (!matchingTokens.isEmpty()) {
                return matchingTokens;
            }
        } else {
            // The node ends a child of this text, and its comment is written after that child on the same line
            int ancestorIndex = findAncestorOfCommentedNode(oldValue, nodeText);
            if (ancestorIndex != NodeText.NOT_FOUND) {
                List<TokenTextElement> matchingTokens =
                        findTokenTextElementForComment(oldValue, endOfLineFrom(ancestorIndex, elements));
                if (!matchingTokens.isEmpty()) {
                    return matchingTokens;
                }
            }
        }
        return findTokenTextElementForComment(oldValue, elements);
    }

    /*
     * Returns the index, in the given text, of the closest ancestor of the commented node, or NOT_FOUND.
     */
    private static int findAncestorOfCommentedNode(Comment comment, NodeText nodeText) {
        Node ancestor = comment.getCommentedNode().flatMap(Node::getParentNode).orElse(null);
        while (ancestor != null) {
            int index = nodeText.tryToFindChild(ancestor);
            if (index != NodeText.NOT_FOUND) {
                return index;
            }
            ancestor = ancestor.getParentNode().orElse(null);
        }
        return NodeText.NOT_FOUND;
    }

    /*
     * Returns the elements between the node at the given index and the previous node, comments excluded.
     */
    private static List<TextElement> elementsInFrontOf(int nodeIndex, List<TextElement> elements) {
        int start = nodeIndex;
        while (start > 0
                && (!elements.get(start - 1).isChild()
                        || elements.get(start - 1).isComment())) {
            start--;
        }
        return elements.subList(start, nodeIndex);
    }

    /*
     * Returns the elements from the given index to the end of the line.
     */
    private static List<TextElement> endOfLineFrom(int index, List<TextElement> elements) {
        int end = index;
        while (end < elements.size() && !elements.get(end).isNewline()) {
            end++;
        }
        return elements.subList(index, end);
    }

    /*
     * Finds the tokens of a comment in the given elements.
     */
    private static List<TokenTextElement> findTokenTextElementForComment(Comment oldValue, List<TextElement> elements) {
        // To check that a comment matches in the list of tokens, if exists the range must be always checked,
        // as comments with the same content may exist on different lines.
        return matcherFor(oldValue).findTokens(oldValue, elements).stream()
                .filter(t -> (!t.getToken().hasRange() && !oldValue.hasRange())
                        || (t.getToken().hasRange()
                                && oldValue.hasRange()
                                && oldValue.getRange()
                                        .get()
                                        .contains(t.getToken().getRange().get())))
                .collect(toList());
    }

    /*
     * Returns the way to recognize the tokens of the given comment, which depends on its type.
     */
    private static CommentTokenMatcher matcherFor(Comment comment) {
        // Not isJavadocComment(): a MarkdownComment is a JavadocComment too, but it is made of line comment tokens
        if (comment.isTraditionalJavadocComment()) {
            return JAVADOC_MATCHER;
        }
        if (comment.isBlockComment()) {
            return BLOCK_MATCHER;
        }
        return comment.isMarkdownComment() ? MARKDOWN_MATCHER : LINE_MATCHER;
    }
}
