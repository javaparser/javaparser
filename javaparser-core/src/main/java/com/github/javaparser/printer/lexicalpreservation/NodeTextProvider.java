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

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.*;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import com.github.javaparser.printer.concretesyntaxmodel.*;
import com.github.javaparser.printer.lexicalpreservation.LexicalDifferenceCalculator.CsmChild;
import com.github.javaparser.utils.LineSeparator;
import java.util.*;

/**
 * Provides the text of the nodes. The text of a node that was not in the source code when the {@link
 * LexicalPreservingPrinter} was set up is created the first time it is needed, from the concrete syntax model.
 *
 * <p>The indentation is found here too, because each one needs the other: a text is created with the indentation of its
 * node, and that indentation is in the text of the container, which may have to be created.
 */
class NodeTextProvider {

    /*
     * Returns the text of a node: what is written in the source code for this node, with the changes already made. A node
     * created by the user, for example a statement added to a method, was never written: its text is created here, in the
     * default style and with the indentation of the place where the node is inserted.
     */
    static NodeText getOrCreateNodeText(Node node) {
        if (!node.containsData(NodeText.DATA_KEY)) {
            // The empty text is stored before it is filled. Filling it needs the indentation of the node, which is
            // searched in front of the node. This search may come back to the node itself: it then finds an empty
            // text, meaning that nothing is written yet, instead of creating the text again and again.
            NodeText nodeText = new NodeText();
            node.setData(NodeText.DATA_KEY, nodeText);
            prettyPrintingTextNode(node, nodeText);
        }
        return node.getData(NodeText.DATA_KEY);
    }

    /*
     * Returns the indentation of the line where a node starts: the spaces and tabs that follow the last end of line in
     * front of the node.
     */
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
        CommentWriter.insert(containerText, index, comment, indentation, lineSeparator);
    }

    /*
     * Returns the tokens in front of a node, from the nearest to the farthest, including those in the texts of its
     * ancestors.
     */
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

    /*
     * Fills the text of a node that was never written in the source code. A comment or a modifier is a single token. Any
     * other node is written from its concrete syntax model.
     *
     * The text of the node is still empty here, so the node must not be converted with toString(): when this printer is
     * the default one, toString() prints that empty text, and the node would disappear from the code (issue #4781).
     */
    private static void prettyPrintingTextNode(Node node, NodeText nodeText) {
        if (node instanceof PrimitiveType) {
            // Written from its model, because its toString() would print the text that is still empty (issue #4781)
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

    /*
     * Writes a node in its text by following its concrete syntax model, which gives the tokens, the children and the ends
     * of line of the node in the order they are printed. For example, for the new body of a method indented by 4 spaces:
     *     void m() {
     *         foo();
     *     }
     * The text of the body starts at the opening brace, so without indentation. The next lines start with the indentation
     * of the method, plus one level for the statements.
     *
     * A child is only referenced: its own text is created when it is needed. Its comment is written here, in front of it,
     * because the model does not describe the comments.
     *
     * TODO: Process CsmIndent and CsmUnindent before reaching this point
     */
    private static NodeText interpret(Node node, CsmElement csm, NodeText nodeText) {
        LexicalDifferenceCalculator.CalculatedSyntaxModel calculatedSyntaxModel =
                new LexicalDifferenceCalculator().calculatedSyntaxModelForNode(csm, node);
        List<TextElement> initialIndentation = findIndentation(node);
        IndentationContext indentationContext = new IndentationContext(initialIndentation);
        // True after an end of line: the next line is not indented yet
        boolean pendingIndentation = false;
        // The comment of a node is written in the text of its container. A compilation unit has none, so its comment is
        // written at the beginning of its own text, on its own line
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
            // The level changes before the line is written: a closing brace is already back at the previous level
            if (element instanceof CsmIndent) {
                // A level closed as soon as it is opened contains nothing to indent
                if (elements.size() > elementIndex + 1 && !(elements.get(elementIndex + 1) instanceof CsmUnindent)) {
                    indentationContext.increase();
                }
            } else if (element instanceof CsmUnindent) {
                indentationContext.decrease();
            }
            // An empty line stays empty: its indentation would only be trailing spaces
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
}
