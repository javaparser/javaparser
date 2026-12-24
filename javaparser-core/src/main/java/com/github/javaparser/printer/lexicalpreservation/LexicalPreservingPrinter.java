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
import static com.github.javaparser.utils.Utils.assertNotNull;
import static com.github.javaparser.utils.Utils.decapitalize;
import static java.util.Comparator.comparing;
import static java.util.stream.Collectors.toList;

import com.github.javaparser.JavaToken;
import com.github.javaparser.Range;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.*;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.observer.AstObserver;
import com.github.javaparser.ast.observer.ObservableProperty;
import com.github.javaparser.ast.observer.PropagatingAstObserver;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.ast.visitor.TreeVisitor;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import com.github.javaparser.printer.Printer;
import com.github.javaparser.printer.concretesyntaxmodel.*;
import com.github.javaparser.printer.lexicalpreservation.LexicalDifferenceCalculator.CsmChild;
import com.github.javaparser.utils.LineSeparator;
import com.github.javaparser.utils.Pair;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.ParameterizedType;
import java.util.*;
import java.util.function.UnaryOperator;

/**
 * The LexicalPreservingPrinter is responsible for maintaining the original formatting
 * and layout of Java source code when the Abstract Syntax Tree (AST) is modified.
 *
 * This printer works by:
 * 1. Storing the original textual representation alongside the AST nodes
 * 2. Tracking changes made to the AST through a sophisticated change tracking system
 * 3. Applying only the necessary modifications while preserving unchanged portions
 * 4. Maintaining original spacing, comments, and formatting wherever possible
 *
 * The lexical preservation is essential for code refactoring tools that need to
 * modify code while maintaining its original style and readability.
 *
 * Usage Pattern:
 * 1. Setup lexical preservation on a CompilationUnit before making changes
 * 2. Modify the AST as needed
 * 3. Use this printer to generate the modified source code with preserved formatting
 */
public class LexicalPreservingPrinter {

    private static String JAVA_UTIL_OPTIONAL = Optional.class.getCanonicalName();

    private static String JAVAPARSER_AST_NODELIST = NodeList.class.getCanonicalName();

    /**
     * Observer tracks changes made to AST nodes.
     * The observer is responsible for detecting modifications to specific types
     * of nodes and updating the lexical preservation data accordingly.
     */
    private static Observer observer;

    /**
     * The nodetext for a node is stored in the node's data field. This is the key to set and retrieve it.
     */
    public static final DataKey<NodeText> NODE_TEXT_DATA = new DataKey<NodeText>() {

        /**
         * Returns a copy of the text, because the text of a node changes with that node only.
         */
        @Override
        public NodeText copyForClone(NodeText value, UnaryOperator<Node> clones) {
            return value.copyForClone(clones);
        }
    };

    private static final LexicalDifferenceCalculator LEXICAL_DIFFERENCE_CALCULATOR = new LexicalDifferenceCalculator();

    //
    // Factory methods
    //
    /**
     * Initializes lexical preservation for the given CompilationUnit.
     * This method must be called before making any modifications to the AST
     * if you want to preserve the original formatting.
     *
     * The setup process involves:
     * 1. Parsing the original source code into tokens
     * 2. Creating NodeText representations for each AST node
     * 3. Establishing relationships between tokens and nodes
     * 4. Setting up change observers to track future modifications
     *
     * @param cu The CompilationUnit to setup for lexical preservation
     * @return The same CompilationUnit with lexical preservation enabled
     */
    public static <N extends Node> N setup(N node) {
        assertNotNull(node);
        AstObserver observer = getOrCreateObserver();
        node.getTokenRange().ifPresent(r -> {
            storeInitialText(node);
            // Setup observer
            if (!node.isRegistered(observer)) {
                node.registerForSubtree(observer);
            }
            // The comment of a node is not a child node, so registerForSubtree does not observe it and a change
            // of its content would go unnoticed. Orphan comments are children and are already observed.
            node.getAllContainedComments().forEach(comment -> {
                if (!comment.isRegistered(observer)) {
                    comment.register(observer);
                }
            });
        });
        return node;
    }

    /*
     * Returns true if the lexical preserving printer is initialized on the node
     */
    public static boolean isAvailableOn(Node node) {
        return node.containsData(NODE_TEXT_DATA);
    }

    //
    // Constructor and setup
    //
    /*
     * Returns the observer shared by all the trees, created the first time it is needed.
     */
    private static Observer getOrCreateObserver() {
        if (observer == null) {
            observer = new Observer();
        }
        return observer;
    }

    private static class Observer extends PropagatingAstObserver {

        @Override
        public void concretePropertyChange(
                Node observedNode, ObservableProperty property, Object oldValue, Object newValue) {
            if (oldValue == newValue) {
                // Not really a change, ignore
                return;
            }
            if (property == ObservableProperty.RANGE || property == ObservableProperty.COMMENTED_NODE) {
                return;
            }
            if (observedNode instanceof Comment && property == ObservableProperty.CONTENT) {
                // There is no concrete syntax model for a comment: its text is the token that holds it, so that
                // token is replaced with one carrying the new content. The content of the comment is still the
                // old one here, which is how its token is found.
                updateCommentContent((Comment) observedNode, (String) newValue);
                return;
            }
            // Handle node replacements with TokenOwnerDetector, when the tokens of the observed node are not in a
            // text of its own
            if (oldValue instanceof Node && newValue instanceof Node && !isAvailableOn(observedNode)) {
                Node oldNode = (Node) oldValue;
                Node newNode = (Node) newValue;
                // Find the actual token owner
                Node tokenOwner = TokenOwnerDetector.findTokenOwner(oldNode);
                // Check if we need to regenerate the token owner instead of just the parent
                if (TokenOwnerDetector.needsRegeneration(observedNode, tokenOwner, oldNode)) {
                    NodeText tokenOwnerText = getOrCreateNodeText(tokenOwner);
                    if (tokenOwnerText != null) {
                        // Regenerate the token owner's NodeText instead of the observed node
                        LEXICAL_DIFFERENCE_CALCULATOR.calculatePropertyChange(
                                tokenOwnerText, tokenOwner, property, oldValue, newValue);
                        // Early exit - we've handled the change
                        return;
                    }
                }
            }
            if (property == ObservableProperty.COMMENT) {
                Optional<Node> parentNode = observedNode.getParentNode();
                NodeText nodeText = parentNode
                        .map(parent -> getOrCreateNodeText(parentNode.get()))
                        .orElseGet(() -> getOrCreateNodeText(observedNode));
                if (oldValue == null) {
                    // this case corresponds to the addition of a comment
                    // Find the position of the comment node and put in front of it the [...]
                    int index = parentNode.isPresent() ? nodeText.findChild(observedNode) : 0;
                    /* Add the same indentation to the comment as the previous node
                     * for example if we want to add a comment on the body of the method declaration :
                     * Actual code
                     * {@code
                     * public class Foo {
                     *   void visit(final UnknownType n, final Void arg)
                     *   {
                     *   }
                     * }
                     * }
                     * Expected result
                     * {@code
                     * public class Foo {
                     *   void visit(final UnknownType n, final Void arg)
                     *   //added comment <-- we should insert indentation before the comment
                     *   {
                     *   }
                     * }
                     * }
                     */
                    insertComment(
                            nodeText,
                            index,
                            (Comment) newValue,
                            IndentationCalculator.computeFromPrecedingElements(
                                    nodeText.getElements().subList(0, index)),
                            observedNode.getLineEndingStyleOrDefault(LineSeparator.SYSTEM));
                } else if (newValue == null) {
                    // this case corresponds to a deletion of a comment
                    if (oldValue instanceof Comment) {
                        if (((Comment) oldValue).isOrphan()) {
                            nodeText = getOrCreateNodeText(observedNode);
                        }
                        nodeText = findTextHolding((Comment) oldValue, nodeText);
                        Pair<Integer, Integer> indexAndCount =
                                getIndexAndCountOfCommentTokens((Comment) oldValue, nodeText);
                        int index = indexAndCount.a;
                        for (int i = 0; i < indexAndCount.b; i++) {
                            nodeText.removeElement(index);
                        }
                        if (isCompleteLine(nodeText.getElements(), index)) {
                            removeAllExtraCharacters(nodeText.getElements(), index);
                        } else {
                            removeAllExtraCharactersStartingFrom(
                                    nodeText.getElements().listIterator(index));
                        }
                    } else {
                        throw new UnsupportedOperationException("Trying to remove something that is not a comment!");
                    }
                } else {
                    // this is a replacement of a comment
                    nodeText = findTextHolding((Comment) oldValue, nodeText);
                    List<TokenTextElement> matchingTokens =
                            findTokenTextElementForComment((Comment) oldValue, nodeText);
                    if ((oldValue instanceof MarkdownComment && matchingTokens.isEmpty())
                            || (!(oldValue instanceof MarkdownComment) && matchingTokens.size() != 1)) {
                        throw new IllegalStateException("The matching comment to be replaced could not be found");
                    }
                    Comment newComment = (Comment) newValue;
                    TokenTextElement firstMatchingElement = matchingTokens.get(0);
                    int index = nodeText.findElement(element -> element == firstMatchingElement);
                    List<TextElement> existingIndent = IndentationCalculator.computeFromPrecedingElements(
                            nodeText.getElements().subList(0, index));
                    // When replacing a MarkdownComment, all matching tokens must be removed before adding new ones
                    for (int i = 0; i < matchingTokens.size(); i++) {
                        nodeText.removeElement(index);
                    }
                    for (TokenTextElement newElement : makeCommentTokens(newComment, indentationText(existingIndent))) {
                        nodeText.addElement(index++, newElement);
                    }
                }
            }
            NodeText nodeText = getOrCreateNodeText(observedNode);
            if (nodeText == null) {
                throw new NullPointerException(observedNode.getClass().getSimpleName());
            }
            LEXICAL_DIFFERENCE_CALCULATOR.calculatePropertyChange(nodeText, observedNode, property, oldValue, newValue);
        }

        /*
         * Replaces the token(s) holding the comment with token(s) carrying its new content. The token is searched
         * in the text of every ancestor, because an orphan comment is held by the text of its container and the
         * comment of a node by the text in which that node is a child. When no ancestor holds it as a token, the
         * comment is a child and its own text holds the token.
         */
        private void updateCommentContent(Comment comment, String newContent) {
            // An attached comment has no parent node, only a commented node, whose ancestors hold its token.
            Set<Node> ancestors = Collections.newSetFromMap(new IdentityHashMap<>());
            comment.getParentNode().ifPresent(node -> addAncestors(node, ancestors));
            comment.getCommentedNode().ifPresent(node -> addAncestors(node, ancestors));
            for (Node ancestor : ancestors) {
                NodeText nodeText = getOrCreateNodeText(ancestor);
                if (nodeText != null) {
                    // The same comment token can be held by the text of several ancestors, and which of them is
                    // printed depends on the node printing starts from, so every holding text is updated.
                    replaceCommentTokens(comment, newContent, findTextHolding(comment, nodeText));
                }
            }
            NodeText ownText = getOrCreateNodeText(comment);
            if (ownText != null) {
                replaceCommentTokens(comment, newContent, ownText);
            }
        }

        private void addAncestors(Node node, Set<Node> ancestors) {
            for (Node ancestor = node;
                    ancestor != null;
                    ancestor = ancestor.getParentNode().orElse(null)) {
                ancestors.add(ancestor);
            }
        }

        private boolean replaceCommentTokens(Comment comment, String newContent, NodeText nodeText) {
            List<TokenTextElement> matchingTokens = findTokenTextElementForComment(comment, nodeText);
            if (matchingTokens.isEmpty()) {
                return false;
            }
            int index = nodeText.findElement(element -> element == matchingTokens.get(0));
            List<TextElement> existingIndent = IndentationCalculator.computeFromPrecedingElements(
                    nodeText.getElements().subList(0, index));
            for (int i = 0; i < matchingTokens.size(); i++) {
                nodeText.removeElement(index);
            }
            for (TokenTextElement newElement :
                    makeCommentTokens(commentWithContent(comment, newContent), indentationText(existingIndent))) {
                nodeText.addElement(index++, newElement);
            }
            return true;
        }

        private Comment commentWithContent(Comment comment, String newContent) {
            Comment copy;
            if (comment.isTraditionalJavadocComment()) {
                copy = new TraditionalJavadocComment(newContent);
            } else if (comment.isMarkdownComment()) {
                copy = new MarkdownComment(newContent);
            } else if (comment.isLineComment()) {
                copy = new LineComment(newContent);
            } else if (comment.isBlockComment()) {
                copy = new BlockComment(newContent);
            } else {
                throw new UnsupportedOperationException(
                        "Unknown type of comment: " + comment.getClass().getSimpleName());
            }
            comment.getRange().ifPresent(copy::setRange);
            return copy;
        }

        /*
         * The text that holds a comment, starting from the text where it is expected: the comment is held by a text
         * nested in it when it is written inside the type written in front of the variables of a declaration, whose
         * text belongs to that type.
         */
        private NodeText findTextHolding(Comment comment, NodeText nodeText) {
            if (holds(nodeText, comment) || !comment.hasRange()) {
                return nodeText;
            }
            for (TextElement element : nodeText.getElements()) {
                if (element instanceof ChildTextElement) {
                    Node child = ((ChildTextElement) element).getChild();
                    if (child.hasRange()
                            && child.getRange()
                                    .get()
                                    .contains(comment.getRange().get())) {
                        NodeText childText = findTextHolding(comment, getOrCreateNodeText(child));
                        if (holds(childText, comment)) {
                            return childText;
                        }
                    }
                }
            }
            return nodeText;
        }

        // A comment is held by a text as a child, or as a token
        private boolean holds(NodeText nodeText, Comment comment) {
            return nodeText.tryToFindChild(comment) != NodeText.NOT_FOUND
                    || nodeText.getElements().stream()
                            .anyMatch(element -> element instanceof TokenTextElement
                                    && element.getRange().equals(comment.getRange()));
        }

        private boolean isCompleteLine(List<TextElement> elements, int index) {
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

        private void removeAllExtraCharacters(List<TextElement> elements, int index) {
            if (index < 0 || index >= elements.size()) return;
            removeAllExtraCharactersStartingFrom(elements.listIterator(index));
            removeAllExtraCharactersBeforePosition(elements.listIterator(index));
        }

        /*
         * Removes all spaces,tabs characters before this position
         */
        private void removeAllExtraCharactersBeforePosition(ListIterator<TextElement> iterator) {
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
        private void removeAllExtraCharactersStartingFrom(ListIterator<TextElement> iterator) {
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

        /**
         * Comments must be converted to TokenTextElements that the LPP can work with. For the other comments this is
         * simple since there is a TokenType corresponding to them. A TokenTextElement can just be created from the
         * header, footer, and content of the comment. This is not the case for MarkdownComments, however, since a
         * MarkdownComment is made up of a sequence of whitespace and line comment tokens. This sequence is therefore
         * manually reconstructed from the comment content.
         */
        private List<TokenTextElement> convertMarkdownCommentContentToTokens(MarkdownComment comment) {
            ArrayList<TokenTextElement> tokens = new ArrayList<>();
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
                    tokens.add(new TokenTextElement(SINGLE_LINE_COMMENT, content.substring(commentStart, i + 1)));
                } else if (content.charAt(i) == '\r') {
                    if (i < content.length() - 1 && content.charAt(i + 1) == '\n') {
                        tokens.add(new TokenTextElement(SPACE, "\r\n"));
                        i++;
                    } else {
                        tokens.add(new TokenTextElement(SPACE, "\r"));
                    }
                } else if (Character.isWhitespace(content.charAt(i))) {
                    tokens.add(new TokenTextElement(SPACE, Character.toString(content.charAt(i))));
                } else {
                    throw new IllegalArgumentException("Expected Markdown comment content format, but got " + comment);
                }
            }
            return tokens;
        }

        /*
         * The text of the given indentation elements.
         */
        private String indentationText(List<TextElement> indentation) {
            StringBuilder sb = new StringBuilder();
            for (TextElement element : indentation) {
                sb.append(element.expand());
            }
            return sb.toString();
        }

        /*
         * The following lines of a Javadoc built in code have no indentation, unlike those of a parsed one. Like the
         * pretty printer, give every following line that is not blank the indentation of the commented node, followed
         * by the space that aligns its leading asterisk under the first asterisk of the header.
         */
        private String indentFollowingJavadocLines(String text, String indentation) {
            return text.replaceAll("(\\r\\n|\\r|\\n)[ \\t]*(?=\\S)", "$1" + indentation + " ");
        }

        /*
         * Inserts a comment at the given index, followed by an end of line and by the given indentation, which is the
         * one of the current line.
         */
        private void insertComment(
                NodeText nodeText,
                int index,
                Comment comment,
                List<TextElement> existingIndent,
                LineSeparator lineSeparator) {
            // Insert the comment (WITHOUT adding indentation before, we'll add it after the EOL)
            for (TokenTextElement element : makeCommentTokens(comment, indentationText(existingIndent))) {
                nodeText.addElement(index++, element);
            }
            // Insert EOL
            nodeText.addToken(index++, eolTokenKind(lineSeparator), lineSeparator.asRawString());
            // Restore the indentation for the node that follows
            for (TextElement indentElement : existingIndent) {
                if (indentElement instanceof TokenTextElement) {
                    TokenTextElement tokenElement = (TokenTextElement) indentElement;
                    nodeText.addElement(
                            index++, new TokenTextElement(tokenElement.getTokenKind(), tokenElement.getText()));
                }
            }
        }

        /*
         * The tokens of a comment set on a node whose line starts with the given indentation.
         */
        private List<TokenTextElement> makeCommentTokens(Comment newComment, String indentation) {
            List<TokenTextElement> tokens = new ArrayList<>();
            // Not isJavadocComment(): a MarkdownComment is a JavadocComment too, but it is made of line comment tokens
            if (newComment.isTraditionalJavadocComment()) {
                TokenTextElement t = new TokenTextElement(
                        JAVADOC_COMMENT,
                        indentFollowingJavadocLines(
                                newComment.getHeader() + newComment.getContent() + newComment.getFooter(),
                                indentation));
                tokens.add(t);
            } else if (newComment.isLineComment()) {
                TokenTextElement t =
                        new TokenTextElement(SINGLE_LINE_COMMENT, newComment.getHeader() + newComment.getContent());
                tokens.add(t);
            } else if (newComment.isBlockComment()) {
                TokenTextElement t = new TokenTextElement(
                        MULTI_LINE_COMMENT, newComment.getHeader() + newComment.getContent() + newComment.getFooter());
                tokens.add(t);
            } else if (newComment.isMarkdownComment()) {
                tokens.addAll(convertMarkdownCommentContentToTokens(newComment.asMarkdownComment()));
            } else {
                throw new UnsupportedOperationException(
                        "Unknown type of comment: " + newComment.getClass().getSimpleName());
            }
            // The tokens have the range of the comment, if any, because a comment is searched by its range
            Range range = newComment.getRange().orElse(null);
            return tokens.stream()
                    .map(t -> new TokenTextElement(new JavaToken(range, t.getTokenKind(), t.getText(), null, null)))
                    .collect(toList());
        }

        private Pair<Integer, Integer> getIndexAndCountOfCommentTokens(Comment oldValue, NodeText nodeText) {
            List<TokenTextElement> matchingTokens = findTokenTextElementForComment(oldValue, nodeText);
            if (!matchingTokens.isEmpty()) {
                TextElement matchingElement = matchingTokens.get(0);
                return new Pair<>(nodeText.findElement(element -> element == matchingElement), matchingTokens.size());
            }
            // If no matching TokenTextElements were found, we try searching through ChildTextElements as well
            List<ChildTextElement> matchingChilds = findChildTextElementForComment(oldValue, nodeText);
            ChildTextElement matchingChild = matchingChilds.get(0);
            return new Pair<>(
                    nodeText.findElement(matchingChild.and(matchingChild.matchByRange())), matchingChilds.size());
        }

        /*
         * Comment
         */
        private List<ChildTextElement> findChildTextElementForComment(Comment oldValue, NodeText nodeText) {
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

        private List<ChildTextElement> selectMatchingChildElements(Comment oldValue, NodeText nodeText) {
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
                if (node.getComment().isPresent()
                        && isSameComment(node.getComment().get(), oldValue)) {
                    result.add(textElement);
                    continue;
                }
            }
            return result;
        }

        private boolean isSameComment(Comment childValue, Comment oldValue) {
            return childValue.getContent().equals(oldValue.getContent());
        }

        // The indentation printed in front of the following lines of a Javadoc is not part of its content when the
        // comment was built in code, so it is ignored when matching its token.
        private String stripIndentationOfFollowingLines(String content) {
            return content.replaceAll("(\\r\\n|\\r|\\n)[ \\t]+", "$1");
        }

        /*
         * Finds the tokens of a comment in the text of the container of its node. They are searched next to the node
         * first, because the comments of several nodes of the container may have the same content and the same range.
         */
        private List<TokenTextElement> findTokenTextElementForComment(Comment oldValue, NodeText nodeText) {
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
            }
            return findTokenTextElementForComment(oldValue, elements);
        }

        /*
         * Returns the elements between the node at the given index and the previous node, comments excluded.
         */
        private List<TextElement> elementsInFrontOf(int nodeIndex, List<TextElement> elements) {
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
        private List<TextElement> endOfLineFrom(int index, List<TextElement> elements) {
            int end = index;
            while (end < elements.size() && !elements.get(end).isNewline()) {
                end++;
            }
            return elements.subList(index, end);
        }

        /*
         * Finds the tokens of a comment in the given elements.
         */
        private List<TokenTextElement> findTokenTextElementForComment(Comment oldValue, List<TextElement> elements) {
            List<TokenTextElement> matchingTokens;
            if (oldValue instanceof TraditionalJavadocComment) {
                matchingTokens = elements.stream()
                        .filter(e -> e.isToken(JAVADOC_COMMENT))
                        .map(e -> (TokenTextElement) e)
                        .filter(t -> stripIndentationOfFollowingLines(t.getText())
                                .equals(stripIndentationOfFollowingLines(oldValue.asString())))
                        .collect(toList());
            } else if (oldValue instanceof BlockComment) {
                matchingTokens = elements.stream()
                        .filter(e -> e.isToken(MULTI_LINE_COMMENT))
                        .map(e -> (TokenTextElement) e)
                        .filter(t -> t.getText().equals(oldValue.asString()))
                        .collect(toList());
            } else if (oldValue instanceof MarkdownComment) {
                // Because a MarkdownComment consists of a sequence of tokens (as opposed to the other comment types
                // which consist of a single token), all the tokens making up the MarkdownComment need to be found to
                // be able to correctly replace or delete it.
                matchingTokens = new ArrayList<>();
                ArrayList<TextElement> maybeMatchingTokens = new ArrayList<>();
                boolean inMatch = false;
                String oldContent = oldValue.asMarkdownComment().getContent();
                for (TextElement textElement : elements) {
                    if (inMatch) {
                        // If a matching start has been found, then add all following tokens to maybeMatchingTokens
                        // until either a matching end is found, at which point the token range is added to
                        // matchingTokens, or a non-whitespace, non-comment token is found at which point we know the
                        // maybeMatchingTokens do not actually match the markdown comment (just some prefix of it), so
                        // maybeMatchingTokens is cleared.
                        maybeMatchingTokens.add(textElement);
                        if (textElement.isToken(SINGLE_LINE_COMMENT) && oldContent.endsWith(textElement.expand())) {
                            // We have a matching start and end, so check that the full text matches.
                            StringBuilder sb = new StringBuilder();
                            for (TextElement elem : maybeMatchingTokens) {
                                sb.append(((TokenTextElement) elem).getText());
                            }
                            if (sb.toString().equals(oldContent)) {
                                matchingTokens.addAll(maybeMatchingTokens.stream()
                                        .map(e -> (TokenTextElement) e)
                                        .collect(toList()));
                                // Clear and continue, since multiple markdown comments may have the same content
                                maybeMatchingTokens.clear();
                                inMatch = false;
                            } else {
                                maybeMatchingTokens.clear();
                                inMatch = false;
                            }
                        }
                    } else if (textElement.isToken(SINGLE_LINE_COMMENT)
                            && oldContent.startsWith(((TokenTextElement) textElement).getText())) {
                        // Found a line comment that matches the first line of the markdown comment.
                        TokenTextElement startToken = (TokenTextElement) textElement;
                        maybeMatchingTokens.add(startToken);
                        // A one-line Markdown comment is a single token. Completing the match only on a later
                        // SINGLE_LINE_COMMENT would leave that case unmatched and later drop the method node.
                        if (oldContent.equals(startToken.getText())) {
                            matchingTokens.add(startToken);
                            maybeMatchingTokens.clear();
                            inMatch = false;
                        } else {
                            inMatch = true;
                        }
                    }
                }
            } else {
                matchingTokens = elements.stream()
                        .filter(e -> e.isToken(SINGLE_LINE_COMMENT))
                        .map(e -> (TokenTextElement) e)
                        .filter(t -> t.getText().trim().equals((oldValue.asString()).trim()))
                        .collect(toList());
            }
            // To check that a comment matches in the list of tokens, if exists the range must be always checked,
            // as comments with the same content may exist on different lines.
            return matchingTokens.stream()
                    .filter(t -> (!t.getToken().hasRange() && !oldValue.hasRange())
                            || (t.getToken().hasRange()
                                    && oldValue.hasRange()
                                    && oldValue.getRange()
                                            .get()
                                            .contains(t.getToken().getRange().get())))
                    .collect(toList());
        }

        /**
         * This method inserts new space tokens at the given {@code index}. If a new
         * comment is added to the token list at the position following {@code index},
         * the new comment and the node will have the same indent.
         *
         * @param nodeText The text of the node
         * @param index    The position at which the analysis should start
         */
        private void fixIndentOfAddedNode(NodeText nodeText, int index) {
            if (index <= 0) {
                return;
            }
            // finds the existing indentation
            List<TextElement> existingIndent = IndentationCalculator.computeFromPrecedingElements(
                    nodeText.getElements().subList(0, index + 1));
            if (existingIndent.isEmpty()) {
                return;
            }
            // Find the last newline before index
            int lastNewlineIndex = -1;
            for (int i = index; i >= 0; i--) {
                if (nodeText.getTextElement(i).isNewline()) {
                    lastNewlineIndex = i;
                    break;
                }
            }
            // If there is no newline or if the newline is just before the index, do nothing.
            if (lastNewlineIndex == -1 || lastNewlineIndex == index - 1) {
                return;
            }
            // Apply the computed indentation
            // The indentation elements are inserted at the given index.
            for (TextElement indentElement : existingIndent) {
                if (indentElement instanceof TokenTextElement) {
                    TokenTextElement tokenElement = (TokenTextElement) indentElement;
                    nodeText.addElement(
                            index, new TokenTextElement(tokenElement.getTokenKind(), tokenElement.getText()));
                }
            }
        }

        @Override
        public void concreteListChange(
                NodeList<?> changedList, ListChangeType type, int index, Node nodeAddedOrRemoved) {
            NodeText nodeText = getOrCreateNodeText(changedList.getParentNodeForChildren());
            final List<DifferenceElement> differenceElements;
            if (type == AstObserver.ListChangeType.REMOVAL) {
                differenceElements = LEXICAL_DIFFERENCE_CALCULATOR.calculateListRemovalDifference(
                        findNodeListName(changedList), changedList, index);
            } else if (type == AstObserver.ListChangeType.ADDITION) {
                differenceElements = LEXICAL_DIFFERENCE_CALCULATOR.calculateListAdditionDifference(
                        findNodeListName(changedList), changedList, index, nodeAddedOrRemoved);
            } else {
                throw new UnsupportedOperationException("Unknown change type: " + type);
            }
            Difference difference =
                    new Difference(differenceElements, nodeText, changedList.getParentNodeForChildren());
            difference.apply();
        }

        @Override
        public void concreteListReplacement(NodeList<?> changedList, int index, Node oldValue, Node newValue) {
            NodeText nodeText = getOrCreateNodeText(changedList.getParentNodeForChildren());
            List<DifferenceElement> differenceElements =
                    LEXICAL_DIFFERENCE_CALCULATOR.calculateListReplacementDifference(
                            findNodeListName(changedList), changedList, index, newValue);
            Difference difference =
                    new Difference(differenceElements, nodeText, changedList.getParentNodeForChildren());
            difference.apply();
        }
    }

    /*
     * Writes the comment of a node, if any, in front of that node in the text of its container, where the setup writes
     * it too. Only the text of a compilation unit contains its own comment, because it has no container.
     */
    static void writeCommentOfChild(Node child, Node container, NodeText containerText) {
        Comment comment = child.getComment().orElse(null);
        int index = containerText.tryToFindChild(child);
        if (comment == null || index == NodeText.NOT_FOUND) {
            return;
        }
        List<TextElement> precedingElements = containerText.getElements().subList(0, index);
        // The line of the node may start before the text of the container
        List<TextElement> indentation = precedingElements.stream().anyMatch(TextElement::isNewline)
                ? IndentationCalculator.computeFromPrecedingElements(precedingElements)
                : findIndentation(container);
        LineSeparator lineSeparator = container.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
        getOrCreateObserver().insertComment(containerText, index, comment, indentation, lineSeparator);
    }

    /**
     * Stores the initial textual representation for all nodes in the AST.
     * This method creates a NodeText object for each node that captures:
     * - The original tokens associated with the node
     * - Whitespace and formatting information
     * - Comment associations
     * - Token positions and relationships
     *
     * This initial storage is crucial for later determining what has changed
     * and what should be preserved during printing.
     *
     * @param cu The root node to process
     */
    private static void storeInitialText(Node root) {
        Map<Node, List<JavaToken>> tokensByNode = new IdentityHashMap<>();
        // We go over tokens and find to which nodes they belong. Note that we do not traverse the tokens as they were
        // on a list but as they were organized in a tree. At each time we select only the branch corresponding to the
        // range of interest and ignore all other branches
        root.getTokenRange().ifPresent(rootTokenRange -> {
            WrittenTypes writtenTypes = new WrittenTypes(root);
            for (JavaToken token : rootTokenRange) {
                Range tokenRange =
                        token.getRange().orElseThrow(() -> new RuntimeException("Token without range: " + token));
                Node owner = writtenTypes.owner(
                        root.findByRange(tokenRange)
                                .orElseThrow(() -> new RuntimeException("Token without node owning it: " + token)),
                        tokenRange);
                if (!tokensByNode.containsKey(owner)) {
                    tokensByNode.put(owner, new LinkedList<>());
                }
                tokensByNode.get(owner).add(token);
            }
            // Now that we know the tokens we use them to create the initial NodeText for each node
            new TreeVisitor() {

                @Override
                public void process(Node node) {
                    if (!node.isPhantom() || writtenTypes.contains(node)) {
                        storeInitialTextForOneNode(node, tokensByNode.get(node), writtenTypes.textChildren(node));
                    }
                }
            }.visitBreadthFirst(root);
        });
    }

    /**
     * The types written in front of the variables of the field and local variable declarations.
     *
     * <p>Such a type is written once, but each variable holds its own copy of it, outside its range: these copies are
     * phantom nodes, so the tokens of the written type would be left to the declaration. The concrete syntax model
     * prints the declaration with its maximum common type as a child: the text of the declaration is built the same
     * way, the written type being the maximum common type, with the tokens and the comments it contains.
     */
    private static class WrittenTypes {

        // The written type of each declaration
        private final Map<Node, Type> typeByDeclaration = new IdentityHashMap<>();

        // The nodes of the written types
        private final Set<Node> nodes = Collections.newSetFromMap(new IdentityHashMap<>());

        // The children of a declaration, such as comments, written inside its written type, by node of that type
        private final Map<Node, List<Node>> childrenInside = new IdentityHashMap<>();

        WrittenTypes(Node root) {
            root.walk(node -> {
                if (node instanceof NodeWithVariables) {
                    ((NodeWithVariables<?>) node)
                            .getMaximumCommonType()
                            .filter(Node::hasRange)
                            .ifPresent(type -> add(node, type));
                }
            });
        }

        private void add(Node declaration, Type type) {
            typeByDeclaration.put(declaration, type);
            type.walk(nodes::add);
            for (Node child : declaration.getChildNodes()) {
                if (child.hasRange()) {
                    findByRange(type, child.getRange().get()).ifPresent(node -> childrenInside
                            .computeIfAbsent(node, k -> new ArrayList<>())
                            .add(child));
                }
            }
        }

        boolean contains(Node node) {
            return nodes.contains(node);
        }

        /**
         * The owner of a token of the given range, the given node being the owner found among the nodes that are not
         * phantom nodes.
         */
        Node owner(Node node, Range range) {
            Type type = typeByDeclaration.get(node);
            return type == null ? node : findByRange(type, range).orElse(node);
        }

        /**
         * The children whose text is part of the text of the given node.
         */
        List<Node> textChildren(Node node) {
            List<Node> children = new ArrayList<>();
            Type type = typeByDeclaration.get(node);
            for (Node child : node.getChildNodes()) {
                boolean inText = nodes.contains(node) ? nodes.contains(child) : !child.isPhantom();
                if (inText && (type == null || !isInside(type, child))) {
                    children.add(child);
                }
            }
            if (type != null) {
                children.add(type);
            }
            children.addAll(childrenInside.getOrDefault(node, Collections.emptyList()));
            return children;
        }

        private static boolean isInside(Type type, Node child) {
            return child.hasRange() && findByRange(type, child.getRange().get()).isPresent();
        }

        /**
         * Same as {@link Node#findByRange(Range)}, which does not search phantom nodes.
         */
        private static Optional<Node> findByRange(Node node, Range range) {
            if (!node.hasRange() || !node.getRange().get().contains(range)) {
                return Optional.empty();
            }
            for (Node child : node.getChildNodes()) {
                Optional<Node> found = findByRange(child, range);
                if (found.isPresent()) {
                    return found;
                }
            }
            return Optional.of(node);
        }
    }

    /**
     * Recursively stores initial text representation for all child nodes
     * of the given parent node.
     *
     * This method ensures that every node in the AST has its original
     * textual representation captured for lexical preservation.
     *
     * @param node The parent node whose children should be processed
     */
    private static void storeInitialTextForOneNode(Node node, List<JavaToken> nodeTokens, List<Node> children) {
        if (nodeTokens == null) {
            nodeTokens = Collections.emptyList();
        }
        List<Pair<Range, TextElement>> elements = new LinkedList<>();
        for (Node child : children) {
            if (!child.hasRange()) {
                throw new RuntimeException("Range not present on node " + child);
            }
            elements.add(new Pair<>(child.getRange().get(), new ChildTextElement(child)));
        }
        for (JavaToken token : nodeTokens) {
            elements.add(new Pair<>(token.getRange().get(), new TokenTextElement(token)));
        }
        elements.sort(comparing(e -> e.a.begin));
        node.setData(
                NODE_TEXT_DATA, new NodeText(elements.stream().map(p -> p.b).collect(toList())));
    }

    //
    // Iterators
    //
    private static Iterator<TokenTextElement> tokensPreceeding(final Node node) {
        if (!node.getParentNode().isPresent()) {
            return new TextElementIteratorsFactory.EmptyIterator<>();
        }
        // There is the awfully painful case of the fake types involved in variable declarators and
        // fields or variable declaration that are, of course, an exception...
        NodeText parentNodeText = getOrCreateNodeText(node.getParentNode().get());
        int index = parentNodeText.tryToFindChild(node);
        if (index == NodeText.NOT_FOUND) {
            if (node.getParentNode().get() instanceof VariableDeclarator) {
                return tokensPreceeding(node.getParentNode().get());
            }
            return new TextElementIteratorsFactory.EmptyIterator<TokenTextElement>();
        }
        return new TextElementIteratorsFactory.CascadingIterator<>(
                TextElementIteratorsFactory.partialReverseIterator(parentNodeText, index - 1),
                () -> tokensPreceeding(node.getParentNode().get()));
    }

    //
    // Printing methods
    //
    /**
     * Prints the given node to a string while preserving the original formatting
     * where possible and applying changes where the AST has been modified.
     *
     * This method analyzes the changes made to the AST since lexical preservation
     * was setup and generates output that:
     * - Preserves original formatting for unchanged portions
     * - Applies appropriate formatting for new or modified content
     * - Maintains consistency with the original code style
     *
     * @param node The node to print (typically a CompilationUnit)
     * @return A string representation of the node with preserved formatting
     */
    public static String print(Node node) {
        Printer printer = new DefaultLexicalPreservingPrinter();
        return printer.print(node);
    }

    //
    // Methods to handle transformations
    //
    // INVARIANT: this method must never call node.toString() on any node that may be LPP-registered.
    // getOrCreateNodeText() pre-stores an empty NodeText before invoking this method. If toString()
    // on an LPP-registered node is called here, LPP re-enters getOrCreateNodeText(), receives the
    // empty NodeText, prints nothing, and the empty string ends up as the token content (issue #4781).
    // Use node.get<Property>().asString() or ConcreteSyntaxModel.forClass() + interpret() instead.
    private static void prettyPrintingTextNode(Node node, NodeText nodeText) {
        if (node instanceof PrimitiveType) {
            // Uses interpret() → ConcreteSyntaxModel → CsmAttribute → Primitive.asString()
            // to avoid calling PrimitiveType.toString() (see invariant above and issue #4781).
            interpret(node, ConcreteSyntaxModel.forClass(node.getClass()), nodeText);
            return;
        }
        if (node instanceof MarkdownComment) {
            nodeText.addToken(SINGLE_LINE_COMMENT, ((MarkdownComment) node).getContent());
            return;
        }
        if (node instanceof TraditionalJavadocComment) {
            Comment comment = (TraditionalJavadocComment) node;
            nodeText.addToken(
                    JAVADOC_COMMENT,
                    comment.getHeader() + ((TraditionalJavadocComment) node).getContent() + comment.getFooter());
            return;
        }
        if (node instanceof BlockComment) {
            Comment comment = (BlockComment) node;
            nodeText.addToken(
                    MULTI_LINE_COMMENT, comment.getHeader() + ((BlockComment) node).getContent() + comment.getFooter());
            return;
        }
        if (node instanceof LineComment) {
            Comment comment = (LineComment) node;
            nodeText.addToken(SINGLE_LINE_COMMENT, comment.getHeader() + comment.getContent());
            return;
        }
        if (node instanceof Modifier) {
            Modifier modifier = (Modifier) node;
            nodeText.addToken(
                    LexicalDifferenceCalculator.toToken(modifier),
                    modifier.getKeyword().asString());
            return;
        }
        interpret(node, ConcreteSyntaxModel.forClass(node.getClass()), nodeText);
    }

    /**
     * TODO: Process CsmIndent and CsmUnindent before reaching this point
     */
    private static NodeText interpret(Node node, CsmElement csm, NodeText nodeText) {
        LexicalDifferenceCalculator.CalculatedSyntaxModel calculatedSyntaxModel =
                new LexicalDifferenceCalculator().calculatedSyntaxModelForNode(csm, node);
        List<TextElement> initialIndentation = findIndentation(node);
        IndentationContext indentationContext = new IndentationContext(initialIndentation);
        boolean pendingIndentation = false;
        // A compilation unit has no container, so its comment is written in its own text
        if (node instanceof CompilationUnit) {
            node.getComment().ifPresent(comment -> {
                LineSeparator lineSeparator = node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
                calculatedSyntaxModel.elements.add(
                        0, new CsmToken(eolTokenKind(lineSeparator), lineSeparator.asRawString()));
                calculatedSyntaxModel.elements.add(0, new CsmChild(comment));
            });
        }
        List<CsmElement> elements = calculatedSyntaxModel.flatten().elements;
        for (int elementIndex = 0; elementIndex < elements.size(); elementIndex++) {
            CsmElement element = elements.get(elementIndex);
            if (element instanceof CsmIndent) {
                if (elements.size() > elementIndex + 1 && !(elements.get(elementIndex + 1) instanceof CsmUnindent)) {
                    indentationContext.increase();
                }
            } else if (element instanceof CsmUnindent) {
                indentationContext.decrease();
            }
            if (pendingIndentation && !(element instanceof CsmToken && ((CsmToken) element).isNewLine())) {
                indentationContext.getCurrent().forEach(nodeText::addElement);
            }
            pendingIndentation = false;
            if (element instanceof LexicalDifferenceCalculator.CsmChild) {
                Node child = ((CsmChild) element).getChild();
                nodeText.addChild(child);
                writeCommentOfChild(child, node, nodeText);
            } else if (element instanceof CsmToken) {
                CsmToken csmToken = (CsmToken) element;
                nodeText.addToken(csmToken.getTokenType(), csmToken.getContent());
                if (csmToken.isNewLine()) {
                    pendingIndentation = true;
                }
            } else {
                // Indentation should probably be dealt with before because an indentation has effects also on the
                // following lines
                if (!(element instanceof CsmIndent) && !(element instanceof CsmUnindent)) {
                    throw new UnsupportedOperationException(
                            "Unknown element type: " + element.getClass().getSimpleName());
                }
            }
        }
        return nodeText;
    }

    // Visible for testing
    static NodeText getOrCreateNodeText(Node node) {
        if (!node.containsData(NODE_TEXT_DATA)) {
            // The NodeText is created empty and stored BEFORE prettyPrintingTextNode() fills it.
            // Reason: interpret() calls findIndentation() → tokensPreceeding() →
            // partialReverseIterator(), which traverses the parent's NodeText backwards and may
            // encounter a ChildTextElement pointing to this very node. At that point,
            // getOrCreateNodeText() is called again for the same node. Because the empty NodeText
            // is already registered, containsData(NODE_TEXT_DATA) is true and this second call
            // returns immediately, breaking the recursion. The empty NodeText acts as a sentinel:
            // the reverse iterator produces no tokens for this node, which is the correct
            // answer ("no preceding content yet") and lets the indentation calculation proceed.
            //
            // IMPORTANT INVARIANT: prettyPrintingTextNode() MUST NOT call node.toString() on
            // any LPP-registered node. When LPP is configured as the default printer
            // (issue #1821), toString() re-invokes LexicalPreservingPrinter.print(), which calls
            // getOrCreateNodeText() again. At that point the pre-stored NodeText is still empty,
            // so toString() returns "", producing incorrect output (issue #4781).
            // Always use node.get<Property>().asString() or ConcreteSyntaxModel-based generation.
            NodeText nodeText = new NodeText();
            node.setData(NODE_TEXT_DATA, nodeText);
            prettyPrintingTextNode(node, nodeText);
        }
        return node.getData(NODE_TEXT_DATA);
    }

    // Visible for testing
    static List<TextElement> findIndentation(Node node) {
        List<TextElement> followingNewlines = new LinkedList<>();
        Iterator<TokenTextElement> it = tokensPreceeding(node);
        while (it.hasNext()) {
            TokenTextElement tte = it.next();
            if (tte.getTokenKind() == SINGLE_LINE_COMMENT || tte.isNewline()) {
                break;
            }
            followingNewlines.add(tte);
        }
        Collections.reverse(followingNewlines);
        for (int i = 0; i < followingNewlines.size(); i++) {
            if (!followingNewlines.get(i).isSpaceOrTab()) {
                return followingNewlines.subList(0, i);
            }
        }
        return followingNewlines;
    }

    //
    // Helper methods
    //
    private static boolean isReturningOptionalNodeList(Method m) {
        if (!m.getReturnType().getCanonicalName().equals(JAVA_UTIL_OPTIONAL)) {
            return false;
        }
        if (!(m.getGenericReturnType() instanceof ParameterizedType)) {
            return false;
        }
        ParameterizedType parameterizedType = (ParameterizedType) m.getGenericReturnType();
        java.lang.reflect.Type optionalArgument = parameterizedType.getActualTypeArguments()[0];
        return (optionalArgument.getTypeName().startsWith(JAVAPARSER_AST_NODELIST));
    }

    private static ObservableProperty findNodeListName(NodeList<?> nodeList) {
        Node parent = nodeList.getParentNodeForChildren();
        for (Method m : parent.getClass().getMethods()) {
            if (m.getParameterCount() == 0
                    && m.getReturnType().getCanonicalName().equals(JAVAPARSER_AST_NODELIST)) {
                try {
                    Object raw = m.invoke(parent);
                    if (!(raw instanceof NodeList)) {
                        throw new IllegalStateException(
                                "Expected NodeList, found " + raw.getClass().getCanonicalName());
                    }
                    NodeList<?> result = (NodeList<?>) raw;
                    if (result == nodeList) {
                        String name = m.getName();
                        if (name.startsWith("get")) {
                            name = name.substring("get".length());
                        }
                        return ObservableProperty.fromCamelCaseName(decapitalize(name));
                    }
                } catch (IllegalAccessException | InvocationTargetException e) {
                    throw new RuntimeException(e);
                }
            } else if (m.getParameterCount() == 0 && isReturningOptionalNodeList(m)) {
                try {
                    Optional<NodeList<?>> raw = (Optional<NodeList<?>>) m.invoke(parent);
                    if (raw.isPresent() && raw.get() == nodeList) {
                        String name = m.getName();
                        if (name.startsWith("get")) {
                            name = name.substring("get".length());
                        }
                        return ObservableProperty.fromCamelCaseName(decapitalize(name));
                    }
                } catch (IllegalAccessException | InvocationTargetException e) {
                    throw new RuntimeException(e);
                }
            }
        }
        throw new IllegalArgumentException("Cannot find list name of NodeList of size " + nodeList.size());
    }
}
