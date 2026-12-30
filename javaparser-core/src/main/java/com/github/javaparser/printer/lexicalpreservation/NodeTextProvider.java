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

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.comments.*;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import com.github.javaparser.printer.concretesyntaxmodel.*;
import com.github.javaparser.printer.lexicalpreservation.LexicalDifferenceCalculator.CsmChild;
import com.github.javaparser.utils.LineSeparator;
import com.github.javaparser.utils.PositionUtils;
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
        List<TextElement> indentation = indentationOfLine(index, container, containerText);
        LineSeparator lineSeparator = container.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
        boolean insideLine = isWrittenInsideLine(comment, index, container, containerText);
        CommentWriter.insert(containerText, index, comment, insideLine, indentation, lineSeparator);
    }

    /*
     * Returns true if a comment added at the given index in the text of a node is written inside the line. Only a block
     * comment can be, when something is already written in front of it on the line, for example "foo(1, " when it is
     * added to the second argument. A line comment would swallow the code that follows it, and a Javadoc comment has its
     * own lines.
     */
    static boolean isWrittenInsideLine(Comment comment, int index, Node node, NodeText nodeText) {
        return comment.isBlockComment() && !isStartOfLine(index, node, nodeText);
    }

    /*
     * Returns true if only spaces and tabs are written between the beginning of the line and the given index in the text
     * of a node.
     */
    private static boolean isStartOfLine(int index, Node node, NodeText nodeText) {
        // The line may start before the text of the node, in the one of an ancestor
        Iterator<TokenTextElement> precedingTokens = new TextElementIteratorsFactory.CascadingIterator<>(
                TextElementIteratorsFactory.partialReverseIterator(nodeText, index - 1), () -> tokensPreceeding(node));
        while (precedingTokens.hasNext()) {
            TokenTextElement token = precedingTokens.next();
            if (!token.isSpaceOrTab()) {
                return token.isNewline();
            }
        }
        return true;
    }

    /*
     * Returns the indentation of the line of the given index in the text of a node.
     */
    private static List<TextElement> indentationOfLine(int index, Node node, NodeText nodeText) {
        List<TextElement> precedingElements = nodeText.getElements().subList(0, index);
        // The line may start before the text of the node
        return precedingElements.stream().anyMatch(TextElement::isNewline)
                ? IndentationCalculator.computeFromPrecedingElements(precedingElements)
                : findIndentation(node);
    }

    /*
     * Returns the children of a node in the order of the source code, orphan comments included. The queue is empty when
     * the node has no orphan comment, because there is nothing to write between the children.
     */
    private static Deque<Node> childrenAroundOrphanComments(Node node) {
        List<Node> children = new ArrayList<>(node.getChildNodes());
        // Not getOrphanComments(): it no longer contains a comment being removed, whose text is still searched
        if (children.stream().noneMatch(Comment.class::isInstance)) {
            return new ArrayDeque<>();
        }
        PositionUtils.sortByBeginPosition(children);
        return new ArrayDeque<>(children);
    }

    /*
     * Writes, at the end of the text, the orphan comments that are in front of a child, for example "// one" here:
     *     // one
     *
     *     foo();
     * They are removed from the remaining children, with everything that is in front of the child, and with the child.
     */
    private static void writeOrphanCommentsInFrontOf(
            Node child,
            Node container,
            Deque<Node> remainingChildren,
            NodeText nodeText,
            List<TextElement> indentation,
            LineSeparator lineSeparator) {
        // The child was already passed when the order of the model is not the one of the source code
        if (remainingChildren.stream().noneMatch(remaining -> remaining == child)) {
            return;
        }
        for (Node next = remainingChildren.remove(); next != child; next = remainingChildren.remove()) {
            if (next instanceof Comment) {
                Comment comment = (Comment) next;
                int index = nodeText.numberOfElements();
                boolean insideLine = isWrittenInsideLine(comment, index, container, nodeText);
                CommentWriter.insertWritten(nodeText, index, comment, insideLine, indentation, lineSeparator);
            }
        }
    }

    /*
     * Writes the orphan comments that follow the last child of a node in front of its closing brace, one level deeper
     * than the brace. A node without closing brace, such as a method call, has no line of its own for them.
     */
    private static void writeEndingOrphanComments(
            Node node, Deque<Node> remainingChildren, NodeText nodeText, LineSeparator lineSeparator) {
        int lastIndex = nodeText.numberOfElements() - 1;
        if (lastIndex < 0 || !nodeText.getTextElement(lastIndex).isToken(RBRACE)) {
            return;
        }
        for (Node remaining : remainingChildren) {
            if (remaining instanceof Comment) {
                Comment comment = (Comment) remaining;
                int braceIndex = nodeText.numberOfElements() - 1;
                List<TextElement> indentation = indentationOfLine(braceIndex, node, nodeText);
                int lineStart = braceIndex - indentation.size();
                // The brace is alone on its line, unlike the one of "{ 1, 2 }": indent the comment one level deeper
                if (lineStart > 0 && nodeText.getTextElement(lineStart - 1).isNewline()) {
                    for (TextElement space : IndentationCalculator.createIndentationBlock()) {
                        nodeText.addElement(braceIndex++, space);
                    }
                }
                boolean insideLine = isWrittenInsideLine(comment, braceIndex, node, nodeText);
                CommentWriter.insertWritten(nodeText, braceIndex, comment, insideLine, indentation, lineSeparator);
            }
        }
    }

    /*
     * Returns the node whose text is expected to contain the given node and its comment: its parent, or itself when it
     * has no parent, like a compilation unit. The type of a variable is not in the text of its parent, the variable: it
     * is written once, in front of all the variables, in the text of their declaration.
     */
    static Node containerOf(Node node) {
        Node parent = node.getParentNode().orElse(node);
        Node typeOwner = parent;
        // In "int x[], y", the type written in front of the variables is "int", a component of the type of x
        while (typeOwner instanceof ArrayType && ((ArrayType) typeOwner).getOrigin() == ArrayType.Origin.NAME) {
            typeOwner = typeOwner.getParentNode().orElse(null);
        }
        return node instanceof Type && typeOwner instanceof VariableDeclarator
                ? typeOwner.getParentNode().orElse(parent)
                : parent;
    }

    /*
     * Returns the matcher of the element that stands for a node in the text of its container. Each variable of a
     * declaration has its own type, but only one is written: it stands for the types of all the variables.
     */
    static TextElementMatcher writtenAs(Node node, Node container) {
        return node instanceof Type && container instanceof NodeWithVariables
                ? element -> element.isChildOfClass(Type.class)
                : TextElementMatchers.byNode(node);
    }

    /*
     * Returns the tokens in front of a node, from the nearest to the farthest, including those in the texts of its
     * ancestors.
     */
    private static Iterator<TokenTextElement> tokensPreceeding(final Node node) {
        if (!node.getParentNode().isPresent()) {
            return new TextElementIteratorsFactory.EmptyIterator<>();
        }
        Node container = containerOf(node);
        NodeText containerText = getOrCreateNodeText(container);
        int index = containerText.tryToFindElement(writtenAs(node, container), 0);
        if (index == NodeText.NOT_FOUND) {
            return new TextElementIteratorsFactory.EmptyIterator<>();
        }
        return new TextElementIteratorsFactory.CascadingIterator<>(
                TextElementIteratorsFactory.partialReverseIterator(containerText, index - 1),
                () -> tokensPreceeding(container));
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
        if (node instanceof Comment) {
            nodeText.addElement(CommentWriter.createToken((Comment) node, findIndentation(node)));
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
     * because the model does not describe the comments. The orphan comments of the node are written here too, in
     * front of the child that follows them or at the end of the node.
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
        LineSeparator lineSeparator = node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
        Deque<Node> remainingChildren = childrenAroundOrphanComments(node);
        // The comment of a node is written in the text of its container. A compilation unit has none, so its comment is
        // written at the beginning of its own text, on its own line
        if (node instanceof CompilationUnit) {
            node.getComment()
                    .ifPresent(comment ->
                            CommentWriter.insert(nodeText, 0, comment, false, Collections.emptyList(), lineSeparator));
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
                writeOrphanCommentsInFrontOf(
                        child, node, remainingChildren, nodeText, indentationContext.getCurrent(), lineSeparator);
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
        writeEndingOrphanComments(node, remainingChildren, nodeText, lineSeparator);
        return nodeText;
    }
}
