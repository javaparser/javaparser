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

import static com.github.javaparser.GeneratedJavaParserConstants.LBRACE;
import static com.github.javaparser.GeneratedJavaParserConstants.LPAREN;
import static com.github.javaparser.GeneratedJavaParserConstants.LT;
import static com.github.javaparser.GeneratedJavaParserConstants.RBRACE;
import static com.github.javaparser.GeneratedJavaParserConstants.SPACE;

import com.github.javaparser.TokenTypes;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.utils.LineSeparator;
import java.util.*;

/**
 * A Difference should give me a sequence of elements I should find (to indicate the context) followed by a list of elements
 * to remove or to add and follow by another sequence of elements.
 *
 * I should later be able to apply such difference to a nodeText.
 */
public class Difference {

    private final NodeText nodeText;

    private final Node node;

    private final List<DifferenceElement> diffElements;

    /**
     * Current position in the original text, which is the text being modified.
     */
    private final TextCursor cursor;

    /**
     * Current position in {@code diffElements}.
     *
     * <p>This index advances when a difference element has been processed
     * or intentionally skipped.
     */
    private int diffIndex = 0;

    /**
     * The indentation of the added elements. It starts with the indentation of the line of the node, and changes with the
     * indentations and unindentations added by the difference.
     */
    private final IndentationContext indentation;

    private boolean addedIndentation = false;

    Difference(List<DifferenceElement> diffElements, NodeText nodeText, Node node) {
        if (nodeText == null) {
            throw new NullPointerException("nodeText can not be null");
        }
        this.nodeText = nodeText;
        this.node = node;
        this.diffElements = diffElements;
        this.cursor = new TextCursor(nodeText);
        this.indentation = new IndentationContext(NodeTextProvider.findIndentation(node));
    }

    /*
     * Returns the indentation of the nearest line above the cursor that is not empty, or the current indentation if there
     * is no line break before this line. The cursor must be just after a line break.
     */
    private List<TextElement> indentationOfLineAbove() {
        List<TextElement> prevElements = nodeText.getElements().subList(0, cursor.index() - 1);
        // An empty line has no indentation, for example the one that separates two members
        int end = prevElements.size();
        while (end > 0 && prevElements.get(end - 1).isNewline()) {
            end--;
        }
        TextElementList list = new TextElementList(prevElements.subList(0, end));
        int eolIndex = list.findLast(TextElement::isNewline);
        if (eolIndex < 0) return indentation.getCurrent();
        // Find consecutive space characters after the EOL element
        return TextElementList.of(list.subList(eolIndex + 1, list.size())).takeWhile(TextElement::isWhiteSpace);
    }

    /*
     * Returns true if there are only spaces or tabs between the cursor and a comment.
     */
    private boolean isFollowedByComment() {
        return cursor.findNext(element -> !element.isSpaceOrTab())
                .filter(TextElement::isComment)
                .isPresent();
    }

    /*
     * Returns true if there are only spaces or tabs between a token of one of the given kinds and the cursor.
     */
    private boolean isAfterToken(int... tokenKinds) {
        return cursor.findPrevious(element -> !element.isSpaceOrTab())
                .filter(element -> Arrays.stream(tokenKinds).anyMatch(element::isToken))
                .isPresent();
    }

    /**
     * If we are at the beginning of a line, with just spaces or tabs before/after the position of the deleted element
     * we should force the space to be the same as the current indentation.
     * This method handles the following case if we remove the modifier {@code public} ([ ] is an indent character)
     * {@code
     * [ ][ ]public[ ][ ][ ]void[ ]m{}
     * <-1-->      <---2--->
     * 1/ current indentation
     * 2/ these whitespaces must be removed
     * }
     * should produce
     * {@code
     * [ ][ ]void[ ]m{}
     * }
     */
    private void considerEnforcingIndentation() {
        cursor.moveTo(IndentationCalculator.enforceIndentation(nodeText, cursor.index(), indentation.size()));
    }

    /*
     * Removes the spaces and tabs before/after the position of the deleted element, when only spaces or tabs are written
     * between the start of the line and this position. Otherwise, only those that follow the position are removed.
     */
    private void considerRemovingIndentation() {
        cursor.moveTo(IndentationCalculator.enforceIndentation(nodeText, cursor.index(), 0));
    }

    /*
     * Inserts an element just before the current one, which stays the current one.
     */
    private void insert(TextElement element) {
        nodeText.addElement(cursor.index(), element);
        cursor.moveForward();
    }

    /*
     * Removes the current element. The next one becomes the current one.
     */
    private void remove() {
        nodeText.removeElement(cursor.index());
    }

    /*
     * Removes the element just before the current one, which stays the current one.
     */
    private void removePrevious() {
        cursor.moveBack();
        remove();
    }

    private boolean isEnforcingIndentationActivable(RemovedGroup removedGroup) {
        return (isLastElement(diffElements, diffIndex)
                        || !(nextDiffElement(diffElements, diffIndex).isAdded()
                                || isKeptWhiteSpace(nextDiffElement(diffElements, diffIndex))))
                && !cursor.isAtEnd()
                && !removedGroup.isACompleteLine();
    }

    /*
     * The whitespace that follows a removed element is not removed to enforce the indentation when the difference
     * keeps it: for example the space between the type and the variables of "int a, b;" when the type is removed
     */
    private boolean isKeptWhiteSpace(DifferenceElement element) {
        return element.isKept() && element.isWhiteSpace();
    }

    private boolean isRemovingIndentationActivable(RemovedGroup removedGroup) {
        return (isLastElement(diffElements, diffIndex)
                        || !(nextDiffElement(diffElements, diffIndex).isAdded()))
                && !cursor.isAtEnd()
                && removedGroup.isACompleteLine();
    }

    private boolean isLastElement(List<?> list, int index) {
        return index + 1 >= list.size();
    }

    private DifferenceElement nextDiffElement(List<DifferenceElement> list, int index) {
        return list.get(index + 1);
    }

    /*
     * An element is considered inlined if there is a node between the cursor and the end of the line
     */
    private boolean isInlined() {
        return cursor.findNext(element -> element.isNewline() || element.isChild())
                .filter(TextElement::isChild)
                .isPresent();
    }

    /**
     * Applies the calculated differences to the original NodeText.
     *
     * <p>Before applying the differences, the method passes {@code diffElements}
     * through {@link ReshuffledDiffElementExtractor}, which reorders the
     * difference elements based on the original {@code NodeText}.
     *
     * <p>The method processes two sequences in parallel:
     * <ul>
     *     <li>the elements of {@code nodeText}, which represent the existing text.</li>
     *     <li>{@code diffElements}, which describes the elements to keep,
     *         remove, or add.</li>
     * </ul>
     *
     * <p>{@code cursor} tracks the current position in the original
     * elements, while {@code diffIndex} tracks the current difference.
     * Depending on the operation, either of them or both may advance.
     *
     * <p>Elements remaining in either sequence are handled by the corresponding
     * leftover-element methods.
     */
    void apply() {
        ReshuffledDiffElementExtractor.of(nodeText).extract(diffElements);
        Map<Removed, RemovedGroup> removedGroups = combineRemovedElementsToRemovedGroups();
        do {
            boolean isLeftOverDiffElement = applyLeftOverDiffElements();
            boolean isLeftOverOriginalElement = applyLeftOverOriginalElements();
            if (!isLeftOverDiffElement && !isLeftOverOriginalElement) {
                DifferenceElement diffElement = diffElements.get(diffIndex);
                if (diffElement.isAdded()) {
                    applyAddedDiffElement((Added) diffElement);
                } else {
                    TextElement originalElement = cursor.current();
                    boolean originalElementIsChild = originalElement instanceof ChildTextElement;
                    boolean originalElementIsToken = originalElement instanceof TokenTextElement;
                    if (diffElement.isKept()) {
                        applyKeptDiffElement(
                                (Kept) diffElement, originalElement, originalElementIsChild, originalElementIsToken);
                    } else if (diffElement.isRemoved()) {
                        Removed removed = (Removed) diffElement;
                        applyRemovedDiffElement(
                                removedGroups.get(removed),
                                removed,
                                originalElement,
                                originalElementIsChild,
                                originalElementIsToken);
                    } else {
                        throw new UnsupportedOperationException("Unable to apply operations from "
                                + diffElement.getClass().getSimpleName() + " to "
                                + originalElement.getClass().getSimpleName());
                    }
                }
            }
        } while (diffIndex < diffElements.size() || !cursor.isAtEnd());
        writeCommentsOfAddedNodes();
    }

    /*
     * Writes the comments of the added nodes in the text: the concrete syntax model does not contain them.
     */
    private void writeCommentsOfAddedNodes() {
        for (DifferenceElement diffElement : diffElements) {
            if (diffElement.isAdded() && diffElement.isChild()) {
                Node child = diffElement.getChild();
                NodeTextProvider.writeCommentOfChild(child, node, nodeText);
            }
        }
    }

    /**
     * Handles original elements remaining after all difference elements
     * have been processed.
     *
     * Remaining whitespace and comments can be retained by advancing
     * {@code cursor}. Any other remaining element indicates that
     * the calculated difference could not account for the original text,
     * so an exception is thrown.
     *
     * @return true if a leftover original element was handled;
     *         false if there was no leftover original element
     */
    private boolean applyLeftOverOriginalElements() {
        boolean isLeftOverElement = false;
        if (diffIndex >= diffElements.size() && !cursor.isAtEnd()) {
            TextElement originalElement = cursor.current();
            // The text that follows the last difference is kept as is: for example a comment at the end of a block
            if (originalElement.isWhiteSpaceOrComment()) {
                cursor.moveForward();
            } else {
                throw new UnsupportedOperationException(
                        "NodeText: " + nodeText + ". Difference: " + this + " " + originalElement);
            }
            isLeftOverElement = true;
        }
        return isLeftOverElement;
    }

    /**
     * Handles difference elements when no original elements remain.
     *
     * Kept elements are skipped because there is no corresponding original
     * element left to process. Added elements are applied to the end of the
     * NodeText, while Removed elements are skipped because there are no original
     * elements left for those removal operations to act on.
     *
     * Indentation and unindentation operations update the indentation state
     * instead of inserting ordinary text elements.
     * A node added after an end of line is indented.
     *
     * @return true if a leftover difference element was handled;
     *         false if there was no leftover difference element
     */
    private boolean applyLeftOverDiffElements() {
        boolean isLeftOverElement = false;
        if (diffIndex < diffElements.size() && cursor.isAtEnd()) {
            DifferenceElement diffElement = diffElements.get(diffIndex);
            if (isLineBreak(diffElement) && isAtEndOfSharedLine()) {
                // The line is shared: a line break of the model is not written, an added node is only separated by a
                // space
                if (isFollowedByAddedNode() && !cursor.previousIs(TextElement::isSpaceOrTab)) {
                    insert(new TokenTextElement(SPACE, " "));
                }
                diffIndex++;
            } else if (diffElement.isKept()) {
                diffIndex++;
            } else if (diffElement.isAdded()) {
                Added addedElement = (Added) diffElement;
                if (addedElement.isIndent()) {
                    indentation.increase();
                } else if (addedElement.isUnindent()) {
                    indentation.decrease();
                } else {
                    // A node that starts a line needs an indentation, because no original space is left to give it:
                    // for example "g();" added after "break;" at the end of a switch entry is aligned with "break;".
                    // - only a node: an added end of line or closing brace is written as is;
                    // - only after an end of line: in "case 9 -> g();", the node follows the arrow on the same line.
                    if (addedElement.isChild() && cursor.previousIs(TextElement::isNewline)) {
                        adjustIndentation(false);
                    }
                    insert(addedElement.toTextElement());
                }
                diffIndex++;
            } else {
                // let's forget this element
                diffIndex++;
            }
            isLeftOverElement = true;
        }
        return isLeftOverElement;
    }

    /**
     * Maps all Removed elements as keys to their corresponding RemovedGroup.
     * A RemovedGroup contains all consecutive Removed elements.
     * <br>
     * Example:
     * <pre>
     * Elements: Kept|Removed1|Removed2|Kept|Removed3|Added|Removed4
     * Groups:        <----Group1---->       Group2         Group3
     * Keys:          Removed1+Removed2      Removed3       Removed4
     * </pre>
     *
     * @return Map with all Removed elements as keys to their corresponding RemovedGroup
     */
    private Map<Removed, RemovedGroup> combineRemovedElementsToRemovedGroups() {
        Map<Integer, List<Removed>> removedElementsMap = groupConsecutiveRemovedElements();
        List<RemovedGroup> removedGroups = new ArrayList<>();
        for (Map.Entry<Integer, List<Removed>> entry : removedElementsMap.entrySet()) {
            removedGroups.add(RemovedGroup.of(entry.getKey(), entry.getValue()));
        }
        Map<Removed, RemovedGroup> map = new HashMap<>();
        for (RemovedGroup removedGroup : removedGroups) {
            for (Removed index : removedGroup) {
                map.put(index, removedGroup);
            }
        }
        return map;
    }

    private Map<Integer, List<Removed>> groupConsecutiveRemovedElements() {
        Map<Integer, List<Removed>> removedElementsMap = new HashMap<>();
        Integer firstElement = null;
        for (int i = 0; i < diffElements.size(); i++) {
            DifferenceElement diffElement = diffElements.get(i);
            if (diffElement.isRemoved()) {
                if (firstElement == null) {
                    firstElement = i;
                }
                removedElementsMap
                        .computeIfAbsent(firstElement, key -> new ArrayList<>())
                        .add((Removed) diffElement);
            } else {
                firstElement = null;
            }
        }
        return removedElementsMap;
    }

    /**
     * Applies a removal operation to the current original element.
     *
     * <p>The method compares the current {@code Removed} difference element
     * with the current element in the original {@code NodeText}. Depending
     * on their types, it may remove an original element, preserve it while
     * advancing {@code cursor}, or consume the removal by advancing
     * {@code diffIndex}.
     *
     * <p>Examples of input and removal behavior:
     *
     * <ul>
     *     <li><b>Matching child elements:</b> When removing a child from
     *         an existing source such as {@code class Example { int oldValue; }},
     *         if the current removed element and original element both
     *         represent the corresponding child node, the original child
     *         is removed and {@code diffIndex} advances.</li>
     *
     *     <li><b>Associated comments:</b> When removing a child that has
     *         an associated comment, the comment can also be removed.
     *         Removing that comment does not consume the current removal.
     *         Processing continues at the same position of {@code cursor}
     *         and with the same {@code diffIndex}.</li>
     *
     *     <li><b>Other comments:</b> A comment that is not the one of the
     *         removed child is preserved. {@code diffIndex} advances if the
     *         removal represents a whitespace, an indentation or an
     *         unindentation, {@code cursor} advances otherwise.</li>
     *
     *     <li><b>Matching tokens:</b> When a removed token matches the
     *         original token kind, the original token is removed and
     *         {@code diffIndex} advances. End-of-line tokens are also
     *         matched using the end-of-line category.</li>
     *
     *     <li><b>Removing multiple spaces:</b> For an original source such as
     *         {@code int  count;}, a whitespace removal can remove an
     *         original space or tab without advancing either position.
     *         The same removal operation can therefore remove consecutive
     *         whitespace elements at the current position.</li>
     *
     *     <li><b>Consuming a whitespace removal:</b> When the current
     *         original element is not a space or tab, a whitespace,
     *         indentation, or unindentation removal can advance
     *         {@code diffIndex} without removing that original element.</li>
     *
     *     <li><b>Preserving original whitespace:</b> When the original
     *         element is whitespace, {@code cursor} advances to
     *         preserve it. If the removal represents a newline,
     *         {@code diffIndex} can also advance.</li>
     * </ul>
     *
     * <p>Advancement depends on the branch being executed. Removing
     * an original element generally leaves {@code cursor} at the same
     * position because the next element shifts into it. Some indentation
     * adjustments can move it backwards. Preserving an original element
     * advances {@code cursor}, while consuming a removal operation advances
     * {@code diffIndex}. These actions are not interchangeable: some
     * branches remove an element without consuming the removal, and others
     * consume a removal without removing an original element.
     *
     * <p>Consecutive removals are represented by a {@link RemovedGroup}.
     * The group provides context for indentation handling and determines
     * whether the removal represents a complete line or part of a replacement.
     *
     * @param removedGroup the group containing consecutive removal operations
     * @param removed the removal operation currently being applied
     * @param originalElement the current element in the original text
     * @param originalElementIsChild whether the original element is a child
     * @param originalElementIsToken whether the original element is a token
     */
    private void applyRemovedDiffElement(
            RemovedGroup removedGroup,
            Removed removed,
            TextElement originalElement,
            boolean originalElementIsChild,
            boolean originalElementIsToken) {
        if (removed.isChild() && originalElementIsChild) {
            // If we delete the first element, it is possible that there is an indentation to be deleted which is
            // stored in the parent node.
            NodeText parentNodeText = new NodeText();
            List<TextElement> indentationTokens = new ArrayList<>();
            if (cursor.isAtStart() && removed.getChild().getParentNode().isPresent()) {
                Node startingNodeForFindingIndentation = removed.getChild();
                Node parentNode = removed.getChild().getParentNode().get();
                parentNodeText = NodeTextProvider.getOrCreateNodeText(parentNode);
                // If we are trying to delete the first element of a node and that node is also the first element of
                // the parent node, we need to look for the grandfather node which logically contains the
                // indentation characters.
                // This is the case, for example, when trying to delete an annotation positioned on a method
                // declaration.
                // The token corresponding to the annotation is the first element of the annotation node
                // and it is also the first element of the parent node (MethodDeclaration),
                // so the previous indentation is defined in the parent node of the method declaration.
                if (!parentNodeText.getElements().isEmpty()
                        && parentNode.getParentNode().isPresent()
                        && parentNodeText.getTextElement(0).equals(cursor.current())) {
                    startingNodeForFindingIndentation = parentNode;
                    parentNodeText = NodeTextProvider.getOrCreateNodeText(
                            parentNode.getParentNode().get());
                }
                indentationTokens = NodeTextProvider.findIndentation(startingNodeForFindingIndentation);
            }
            remove();
            removeCommentAtTheEndOfTheLine(removed.getChild());
            // When we don't try to remove a complete line
            // and removing the element is not the first action of a replacement (removal followed by addition)
            // (in the latter case we keep the indentation)
            // then we want to enforce the indentation.
            if (isEnforcingIndentationActivable(removedGroup)) {
                // Since the element has been deleted we try to start the analysis from the element following the
                // one that was deleted
                considerEnforcingIndentation();
            }
            // If in front we have one space and before also we had space let's drop one space
            if (cursor.currentIs(TextElement::isWhiteSpace) && cursor.previousIs(TextElement::isWhiteSpace)) {
                // However we do not want to do that when we are about to adding or removing elements
                // The intention is not very clear maybe it should clarify this with examples!
                // Are we to understand that we can only do this if there is a single modification to process
                // OR or if the next change is to keep the element
                if ((diffIndex + 1) == diffElements.size()
                        || (diffElements.get(diffIndex + 1).isKept())) {
                    remove();
                    cursor.moveBack();
                }
            }
            // We need to know if, in the original list of elements, the deleted child node is immediately followed
            // by the same comment.
            // If so, it should also be deleted.
            if (isFollowedByComment()) {
                // The spaces between the node and its comment are removed too
                while (cursor.current().isSpaceOrTab()) {
                    remove();
                }
                remove();
            }
            if (isRemovingIndentationActivable(removedGroup)) {
                // Since the element has been deleted we try to start the analysis from the previous element
                considerRemovingIndentation();
                // If we delete the first element, it is possible that there is an indentation
                // to be deleted which is stored in the parent node.
                // We don't want to remove indentation when the node to remove is not the only
                // node in the line (if there are other nodes before the next character
                // indicating the end of line).
                // This is for example the case when we want to delete an annotation declared on
                // the same line as a method declaration.
                if (cursor.isAtStart() && !indentationTokens.isEmpty() && !isInlined()) {
                    for (TextElement indentationToken : indentationTokens) {
                        parentNodeText.removeElement(
                                parentNodeText.findElement(indentationToken.and(indentationToken.matchByRange())));
                    }
                }
            }
            diffIndex++;
        } else if (removed.isChild() && isCommentOf(removed.getChild(), originalElement)) {
            // The comment is written before its node: it is removed first, and the node is removed at the next step
            remove();
            removeEndOfCommentLine();
            if (isRemovingIndentationActivable(removedGroup)) {
                considerRemovingIndentation();
            }
        } else if (removed.isToken()
                && originalElementIsToken
                && ( // handle EOLs separately as their token kind might not be equal. This is because the
                // 'removed'
                // element always has the current operating system's EOL as type
                removed.getTokenType() == ((TokenTextElement) originalElement).getTokenKind()
                        || (((TokenTextElement) originalElement)
                                        .getToken()
                                        .getCategory()
                                        .isEndOfLine()
                                && removed.isNewLine()))) {
            remove();
            diffIndex++;
        } else if ((removed.isWhiteSpaceNotEol() || removed.isIndent() || removed.isUnindent())
                && originalElement.isSpaceOrTab()) {
            // remove the current space
            remove();
        } else if (originalElement.isComment()) {
            // The comment is not the one of a removed node, or its node is removed later: it is not removed here. The
            // model does not describe it, so a white space of the model is not searched after it
            if (removed.isWhiteSpace() || removed.isIndent() || removed.isUnindent()) {
                diffIndex++;
            } else {
                cursor.moveForward();
            }
        } else if (originalElementIsToken && originalElement.isWhiteSpace()) {
            cursor.moveForward();
            // skip the newline token which may be generated unnecessarily by the concrete syntax pattern
            if (removed.isNewLine()) {
                diffIndex++;
            }
        } else if (originalElement.isLiteral()) {
            remove();
            diffIndex++;
        } else if (removed.isPrimitiveType()) {
            if (originalElement.isPrimitive()) {
                remove();
                diffIndex++;
            } else {
                throw new UnsupportedOperationException("removed " + removed.getElement() + " vs " + originalElement);
            }
        } else if (removed.isWhiteSpace() || removed.isIndent() || removed.isUnindent()) {
            diffIndex++;
        } else if (originalElement.isWhiteSpace()) {
            cursor.moveForward();
        } else if (removed.isChild()) {
            // see issue #3721 this case is linked for example to a change of type of variable declarator
            remove();
            diffIndex++;
        } else if (originalElement.isChild() && removed.isToken()) {
            // see issue #4747 this case is linked for example to a change of the annotation name
            // This happens because changing a name results in the creation of a token when the syntax of the modified
            // node is evaluated, whereas parsing an annotation results in a representation containing a child node
            // (representing the annotation name). When the annotation name is modified, the element to be deleted (the
            // child node) is compared with the token containing the character string representing the new annotation
            // name.
            remove();
            diffIndex++;
        } else {
            throw new UnsupportedOperationException("removed " + removed.getElement() + " vs " + originalElement);
        }
        cleanTheLineOfLeftOverSpace(removedGroup, removed);
    }

    /*
     * Removes the comment of a node that has just been removed, and the spaces in front of it, when the comment is written
     * further on the same line: for example after the comma in "B, // b".
     */
    private void removeCommentAtTheEndOfTheLine(Node removedNode) {
        removeCommentAtTheEndOfTheLine(removedNode, node, nodeText, cursor.index());
    }

    /*
     * Removes the comment of the removed node from the rest of the line that starts at the given index of the text of the
     * container. When this text ends before the line, the line continues in the text of the parent of the container: for
     * example, the comment of the last statement of a switch entry is in the text of the switch.
     */
    private void removeCommentAtTheEndOfTheLine(
            Node removedNode, Node container, NodeText containerText, int startIndex) {
        List<TextElement> elements = containerText.getElements();
        int index = startIndex;
        while (index < elements.size() && !elements.get(index).isNewline()) {
            TextElement element = elements.get(index);
            if (isCommentOf(removedNode, element)) {
                containerText.removeElement(index);
                // The spaces between the node and its comment are removed too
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
            removeCommentAtTheEndOfTheLine(removedNode, parent, parentText, containerIndex + 1);
        }
    }

    /*
     * Removes the end of line that follows a comment that has just been removed, otherwise an empty line is left. When
     * another element replaces the commented one, the spaces in front of the commented one are removed too, because the
     * spaces in front of the comment are kept for the new element. It is the same for the first element of a list, because
     * the spaces after the opening bracket are kept.
     */
    private void removeEndOfCommentLine() {
        // The comment ended its line, so this end of line is removed with it
        if (cursor.currentIs(TextElement::isNewline)) {
            remove();
        }
        // The space that separated the comment from its node: "(/* c */ a, b)" becomes "(b)", and not "( b)"
        while ((isReplaced(diffIndex) || isAfterToken(LPAREN, LT)) && cursor.currentIs(TextElement::isSpaceOrTab)) {
            remove();
        }
    }

    /**
     * Cleans the line of left over space if there is unnecessary indentation and the element will not be replaced
     */
    private void cleanTheLineOfLeftOverSpace(RemovedGroup removedGroup, Removed removed) {
        if (cursor.isAtEnd()) {
            // if all elements were already processed there is nothing to do
            return;
        }
        // we dont want to remove the indentation if the last removed element is a newline
        // because in this case we are trying to remove the indentation of the next child element
        if (!removedGroup.isProcessed()
                && removedGroup.isLastElement(removed)
                && removedGroup.isACompleteLine()
                && !removed.isNewLine()) {
            Integer lastElementIndex = removedGroup.getLastElementIndex();
            Optional<Integer> indentation = removedGroup.getIndentation();
            if (indentation.isPresent() && !isReplaced(lastElementIndex)) {
                for (int i = 0; i < indentation.get(); i++) {
                    if (cursor.current().isSpaceOrTab()) {
                        // If the current element is a space, remove it
                        remove();
                    } else if (cursor.previousIs(TextElement::isSpaceOrTab)) {
                        // If the current element is not a space itself we remove the space in front of (before) it
                        removePrevious();
                    }
                    // Remove remaining newline character if needed
                    if (cursor.current().isNewline()) {
                        remove();
                    }
                }
            }
            // Mark RemovedGroup as processed
            removedGroup.processed();
        }
    }

    /**
     * Processes a difference element that should be kept in the resulting text.
     *
     * <p>The method compares the current {@code Kept} difference element with
     * the current original element. Depending on their types, it advances
     * {@code cursor}, {@code diffIndex}, or both to keep the original
     * text and difference sequence synchronized.
     *
     * <p>Examples of input and matching behavior:
     *
     * <ul>
     *     <li><b>Child matched with child:</b> For an existing source such as
     *         {@code class Example { void run() {} }}, when both the kept
     *         difference element and the original element represent the
     *         corresponding child node, both {@code diffIndex} and
     *         {@code cursor} advance.</li>
     *
     *     <li><b>Matching tokens:</b> For {@code int count;}, when the kept
     *         token and original token have the same token kind, both
     *         positions advance.</li>
     *
     *     <li><b>Newline and whitespace:</b> When the kept element represents
     *         a newline and the original element is a space or tab,
     *         {@code cursor} advances while {@code diffIndex}
     *         remains unchanged. This preserves the original whitespace
     *         while continuing to search for the matching newline.</li>
     *
     *     <li><b>Whitespace-only difference:</b> When the kept element is
     *         whitespace or indentation, {@code diffIndex} advances without
     *         consuming an original element.</li>
     * </ul>
     *
     * @param kept the difference element that should be retained
     * @param originalElement the current element in the original text
     * @param originalElementIsChild whether the original element is a child
     * @param originalElementIsToken whether the original element is a token
     */
    private void applyKeptDiffElement(
            Kept kept, TextElement originalElement, boolean originalElementIsChild, boolean originalElementIsToken) {
        if ((kept.isNewLine() || kept.isIndent()) && isFollowedByAddedNode() && isCommentOfNextNodeOfTheLine()) {
            // The comment stays with its node, so the added node is written before it: "{ /* c */ a(); }" becomes
            // "{ added(); /* c */ a(); }"
            diffIndex++;
        } else if (kept.isNewLine() && originalElement.isComment() && startsLine()) {
            // The end of line of the model is not in the source code: it must not be searched after the comment
            diffIndex++;
        } else if (originalElement.isComment()) {
            // The model does not describe the comments: this one is kept, and the kept element is searched after it
            cursor.moveForward();
        } else if (kept.isChild() && kept.getChild() instanceof Comment) {
            diffIndex++;
        } else if (kept.isChild() && originalElementIsChild) {
            diffIndex++;
            cursor.moveForward();
        } else if (kept.isChild() && originalElementIsToken) {
            // An identifier or a primitive type is always in the text of a child. When it is not, this child is not the
            // one of the source code: it has replaced it before the setup, which has left the tokens to the parent
            if (originalElement.isIdentifier() || originalElement.isPrimitive()) {
                throw new IllegalStateException("The tree was changed before the setup of the lexical preservation: \""
                        + kept.getChild() + "\" is not in the source code, where \"" + originalElement.expand()
                        + "\" is written");
            }
            // The other tokens are kept: for example a space or an unexpected semicolon
            cursor.moveForward();
        } else if (kept.isToken() && originalElementIsToken) {
            TokenTextElement originalTextToken = (TokenTextElement) originalElement;
            if (kept.getTokenType() == originalTextToken.getTokenKind()) {
                cursor.moveForward();
                diffIndex++;
            } else if (kept.isNewLine() && originalTextToken.isNewline()) {
                cursor.moveForward();
                diffIndex++;
            } else if (kept.isNewLine() && originalTextToken.isSpaceOrTab()) {
                cursor.moveForward();
            } else if (kept.isWhiteSpaceOrComment()) {
                diffIndex++;
            } else if (originalTextToken.isWhiteSpaceOrComment()) {
                cursor.moveForward();
            } else if (!kept.isNewLine() && originalTextToken.isSeparator()) {
                // case where originalTextToken is a separator like ";" and
                // kept is not a new line or whitespace for example "}"
                // see issue 2351
                cursor.moveForward();
            } else {
                throw new UnsupportedOperationException(
                        "Csm token " + kept.getElement() + " NodeText TOKEN " + originalTextToken);
            }
        } else if (kept.isToken() && originalElementIsChild) {
            diffIndex++;
        } else if (kept.isWhiteSpace()) {
            diffIndex++;
        } else if (kept.isIndent()) {
            diffIndex++;
        } else if (kept.isUnindent()) {
            // Nothing to do
            diffIndex++;
        } else {
            throw new UnsupportedOperationException("kept " + kept.getElement() + " vs " + originalElement);
        }
    }

    /*
     * Returns true if the cursor is on a line that the source code shares between several elements: after a node of this
     * line, or between a left brace and a node. A node added there stays on this line, because the lexical preservation
     * keeps the layout of the source code:
     *   { a(); b(); }   becomes   { added(); a(); b(); }   or   { a(); added(); b(); }   or   { a(); b(); added(); }
     * The nodes and the braces added by this difference are not in the source code, so they are ignored. An empty block
     * "{ }" has no node to share its line with: it is opened on several lines.
     */
    private boolean isOnSharedLine() {
        return cursor.findPrevious(element ->
                        element.isNewline() || ((element.isChild() || element.isToken(LBRACE)) && !isAdded(element)))
                .filter(element -> element.isChild() || (element.isToken(LBRACE) && isInlined()))
                .isPresent();
    }

    /*
     * Same as isOnSharedLine(), when the cursor is at the end of the text of the node: the line continues in the text of the
     * ancestors. For example the entry "case 1: a();" shares its line in "switch (x) { case 1: a(); case 2: b(); }".
     *
     * At the end of the file nothing follows, so the line is shared when the source code writes several nodes on it.
     */
    private boolean isAtEndOfSharedLine() {
        if (!isOnSharedLine()) {
            return false;
        }
        return findNextElementAfter(node).map(next -> !next.isNewline()).orElseGet(this::hasSeveralNodesOnLastLine);
    }

    /*
     * Returns the first element written after the node in the text of its ancestors, except the spaces and the comments.
     */
    private Optional<TextElement> findNextElementAfter(Node child) {
        NodeText parentText = child.getParentNode().flatMap(NodeText::of).orElse(null);
        int childIndex = parentText == null ? NodeText.NOT_FOUND : parentText.tryToFindChild(child);
        if (childIndex == NodeText.NOT_FOUND) {
            return Optional.empty();
        }
        List<TextElement> elements = parentText.getElements();
        for (int i = childIndex + 1; i < elements.size(); i++) {
            if (!elements.get(i).isSpaceOrTab() && !elements.get(i).isComment()) {
                return Optional.of(elements.get(i));
            }
        }
        return child.getParentNode().flatMap(this::findNextElementAfter);
    }

    /*
     * Returns true if the source code writes at least two nodes on the last line of the text.
     */
    private boolean hasSeveralNodesOnLastLine() {
        List<TextElement> elements = nodeText.getElements();
        int nodes = 0;
        for (int i = elements.size() - 1; i >= 0 && !elements.get(i).isNewline(); i--) {
            if (elements.get(i).isChild() && !isAdded(elements.get(i))) {
                nodes++;
            }
        }
        return nodes > 1;
    }

    /*
     * Returns true if the element is a line break of the text to print.
     */
    private boolean isLineBreak(DifferenceElement element) {
        return !element.isRemoved() && element.isNewLine();
    }

    /*
     * Returns true if a node is added after the current difference element, with only line breaks and indentations of the
     * model between them.
     */
    private boolean isFollowedByAddedNode() {
        return diffElements.stream()
                .skip(diffIndex + 1L)
                .filter(element -> !isLineBreak(element) && !element.isIndent())
                .findFirst()
                .filter(element -> element.isAdded() && element.isChild())
                .isPresent();
    }

    /*
     * Returns true if the current element is the comment of the next node and if this node is on the same line.
     */
    private boolean isCommentOfNextNodeOfTheLine() {
        return cursor.findNext(element -> element.isNewline() || element.isChild())
                .filter(TextElement::isChild)
                .filter(element -> isCommentOf(((ChildTextElement) element).getChild(), cursor.current()))
                .isPresent();
    }

    /*
     * Returns true if the element is a node or a token added by this difference.
     */
    private boolean isAdded(TextElement element) {
        return diffElements.stream()
                .anyMatch(diffElement ->
                        diffElement.isAdded() && diffElement.getElement().isCorrespondingElement(element));
    }

    /*
     * Returns true if the given element is the comment of the given node.
     */
    private boolean isCommentOf(Node node, TextElement element) {
        return node.getComment().filter(element::isNode).isPresent();
    }

    /*
     * Returns true if there are only white spaces or comments between the cursor and a node.
     */
    private boolean isFollowedByNode() {
        return cursor.findNext(element -> !element.isWhiteSpaceOrComment())
                .filter(TextElement::isChild)
                .isPresent();
    }

    /*
     * Returns true if there are only spaces or tabs between the start of the line and the cursor.
     */
    private boolean startsLine() {
        return cursor.findPrevious(element -> !element.isSpaceOrTab())
                .map(TextElement::isNewline)
                .orElse(true);
    }

    /*
     * Returns true if there are only spaces or tabs between the cursor and a right brace.
     */
    private boolean nextIsRightBrace() {
        return cursor.findNext(element -> !element.isSpaceOrTab())
                .filter(element -> element.isToken(RBRACE))
                .isPresent();
    }

    /**
     * Applies an addition operation by inserting the corresponding text
     * element into the original NodeText.
     *
     * Indentation and unindentation operations update the current indentation
     * state instead of inserting ordinary text elements.
     *
     * For other additions, the insertion position depends on the surrounding
     * original elements. The method handles several formatting situations:
     * <ul>
     *     <li>Restoring indentation when inserting after a line break.</li>
     *     <li>Adding a line break and indentation after an opening brace.</li>
     *     <li>Placing new elements correctly around trailing comments.</li>
     *     <li>Adjusting indentation when inserting elements after existing
     *         line breaks.</li>
     *     <li>Keeping on their line the nodes that the source code writes on the same
     *         line: no line break is added around the added node.</li>
     * </ul>
     *
     * {@code cursor} advances as elements are inserted or existing elements
     * are passed. {@code diffIndex} advances after the addition has been
     * processed.
     *
     * @param added the difference element describing the text to add
     */
    private void applyAddedDiffElement(Added added) {
        if (added.isIndent()) {
            indentation.increase();
            addedIndentation = true;
            diffIndex++;
            return;
        }
        if (added.isUnindent()) {
            indentation.decrease();
            addedIndentation = false;
            diffIndex++;
            return;
        }
        TextElement addedTextElement = added.toTextElement();
        // The first element of a list whose brackets are in the source code. An element that replaces a removed one is
        // not concerned: it takes the place of the removed one, with its spaces
        boolean followsKeptElement =
                diffIndex > 0 && diffElements.get(diffIndex - 1).isKept();
        if (added.isChild() && followsKeptElement && isAfterToken(LPAREN, LT) && !isFollowedByNode()) {
            addSpaceInEmptyList();
        }
        if (addedTextElement.isNewline() && isOnSharedLine()) {
            // The layout of the source code wins over the one of the model: "package foo; class A {}" becomes
            // "package foo; import a.B; class A {}", without the line breaks that the model writes after an import
            if (!cursor.previousIs(TextElement::isSpaceOrTab)) {
                insert(new TokenTextElement(SPACE, " "));
            }
            diffIndex++;
            return;
        }
        boolean used = false;
        boolean isPreviousElementNewline = cursor.previousIs(TextElement::isNewline);
        if (isPreviousElementNewline) {
            // An end of line added after another one makes an empty line, which is not indented
            List<TextElement> elements =
                    addedTextElement.isNewline() ? Collections.emptyList() : indentationOfAddedLine();
            boolean nextIsRightBrace = nextIsRightBrace();
            for (TextElement e : elements) {
                if (!nextIsRightBrace
                        && e instanceof TokenTextElement
                        && cursor.current().isToken(((TokenTextElement) e).getTokenKind())) {
                    cursor.moveForward();
                } else {
                    insert(e);
                }
            }
        } else if (isAfterToken(LBRACE) && !isOnSharedLine() && !isAReplacement(diffIndex)) {
            // The block is empty, or its brace is added by this difference: it is opened on several lines
            if (addedTextElement.isNewline()) {
                used = true;
            }
            // This remove the space in "{ }" when adding a new line
            while (cursor.previousIs(TextElement::isSpaceOrTab)) {
                removePrevious();
            }
            LineSeparator lineSeparator = node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
            insert(new TokenTextElement(TokenTypes.eolTokenKind(lineSeparator), lineSeparator.asRawString()));
            for (TextElement e : indentationOfLineAbove()) {
                insert(e);
            }
            // Indentation is painful...
            // Sometimes we want to force indentation: this is the case when indentation was expected but
            // was actually not there. For example if we have "{ }" we would expect indentation but it is
            // not there, so when adding new elements we force it. However if the indentation has been
            // inserted by us in this transformation we do not want to insert it again
            if (!addedIndentation) {
                for (TextElement e : IndentationCalculator.createIndentationBlock()) {
                    insert(e);
                }
            }
        }
        if (!used) {
            // Handling trailing comments
            boolean sufficientTokensRemainToSkip = nodeText.numberOfElements() > cursor.index() + 2;
            boolean currentIsAComment = cursor.current().isComment();
            boolean previousIsAComment = cursor.previousIs(TextElement::isComment);
            boolean currentIsNewline = cursor.current().isNewline();
            boolean isFirstElement = cursor.isAtStart();
            boolean previousIsWhiteSpace = cursor.previousIs(TextElement::isWhiteSpace);
            // A comment that starts its line, or that is the one of the next node, belongs to this next node
            boolean commentIsBeforeAddedElement = currentIsAComment
                    && !(startsLine() && isFollowedByNode())
                    && !isCommentOfNextNodeOfTheLine()
                    && addedTextElement.getRange().isPresent()
                    && cursor.current()
                            .getRange()
                            .map(range ->
                                    range.isBefore(addedTextElement.getRange().get()))
                            .orElse(false);
            if (sufficientTokensRemainToSkip && currentIsAComment && commentIsBeforeAddedElement) {
                // Need to get behind the comment:
                // FIXME: Why 2? This comment and the next newline?
                cursor.moveForward();
                cursor.moveForward();
                insert(addedTextElement);
                // We want to adjust the indentation while considering the new element that we added
                cursor.moveBack();
                adjustIndentation(false);
                cursor.moveForward();
            } else if (currentIsNewline && previousIsAComment) {
                /*
                 * Manage the case where we want to add an element, after an expression which is followed by a comment on the same line.
                 * This is not the same case as the one who handles the trailing comments, because in this case the node text element is a new line (not a comment)
                 * For example : {@code private String a; // this is a }
                 */
                // Insert after the new line which follows this comment.
                cursor.moveForward();
                adjustIndentation(false);
                insert(addedTextElement);
            } else if (currentIsNewline && addedTextElement.isChild()) {
                // here we want to place the new child element after the current new line character.
                // Except if indentation has been inserted just before this step (in the case where
                // isPreviousElementNewline is true)
                // or if the previous character is a space (it could be the case if we want to replace a statement)
                // Example 1 : if we insert a statement (a duplicated method call expression ) after this one <code>
                // value();\n\n</code>
                // we want to have this result <code>  value();\n  value();\n</code> not <code>  value();\n
                // \nvalue();</code>
                // Example 2 : if we want to insert a statement after this one <code>  \n</code> we want to have <code>
                // value();\n</code>
                // not <code>  \nvalue();</code> --> this case appears on member replacement for example
                if (!isPreviousElementNewline && !isFirstElement && !previousIsWhiteSpace) {
                    // Insert after the new line
                    cursor.moveForward();
                    adjustIndentation(false);
                }
                insert(addedTextElement);
            } else {
                insert(addedTextElement);
            }
        }
        if (addedTextElement.isNewline()) {
            boolean followedByUnindent = isFollowedByUnindent(diffElements, diffIndex);
            boolean nextIsRightBrace = nextIsRightBrace();
            boolean nextIsNewLine = cursor.current().isNewline();
            // An element added after this end of line writes its own indentation
            boolean nextIsAdded = !isLastElement(diffElements, diffIndex)
                    && nextDiffElement(diffElements, diffIndex).isAdded();
            if ((!nextIsNewLine && !nextIsRightBrace && !nextIsAdded) || followedByUnindent) {
                adjustIndentation(followedByUnindent);
            }
        }
        diffIndex++;
    }

    /*
     * Writes the space needed next to the first element of an empty list. The cursor is then where the element is written.
     *   "( )" becomes "( x )": the space of the source code is written on both sides
     *   "(// c" becomes "(x // c": the comment is separated from the element
     */
    private void addSpaceInEmptyList() {
        if (cursor.currentIs(TextElement::isComment)) {
            // The element is written before the comment and this space
            insert(new TokenTextElement(SPACE, " "));
            cursor.moveBack();
        } else if (cursor.currentIs(TextElement::isSpaceOrTab) && !isFollowedByComment()) {
            // The element is written between this space and the one of the source code. No space is added in front of a
            // comment, as in "( /* c */)": the space of the source code already separates it from the element
            insert(new TokenTextElement(SPACE, " "));
        }
    }

    /*
     * Returns the indentation of an element added at the start of the line of the cursor: the one of the node that
     * follows, or the one of the line above when there is none. The line above is not enough, because the one of the
     * first member of a type opens this type:
     *   class A {
     *
     *       int a; // added
     *
     *       int b;
     *   }
     */
    private List<TextElement> indentationOfAddedLine() {
        if (isFollowedByNode()) {
            int nodeIndex = nodeText.findElement(TextElement::isChild, cursor.index());
            return IndentationCalculator.computeFromPrecedingElements(
                    nodeText.getElements().subList(0, nodeIndex));
        }
        return indentationOfLineAbove();
    }

    /*
     * Returns true if the next element in the list is an added element of type CsmUnindent
     */
    private boolean isFollowedByUnindent(List<DifferenceElement> diffElements, int diffIndex) {
        int nextIndexValue = diffIndex + 1;
        return (nextIndexValue) < diffElements.size()
                && diffElements.get(nextIndexValue).isAdded()
                && diffElements.get(nextIndexValue).isUnindent();
    }

    /*
     * Writes the missing indentation of the line that starts at the cursor, one level less before a right brace or
     * an unindentation. The cursor is then just after this indentation.
     */
    private void adjustIndentation(boolean followedByUnindent) {
        List<TextElement> indentationAdj = indentationOfLineAbove();
        if (cursor.currentIs(element -> element.isToken(RBRACE))) {
            indentationAdj = indentationAdj.subList(
                    0,
                    indentationAdj.size()
                            - Math.min(IndentationConstants.STANDARD_INDENTATION_SIZE, indentationAdj.size()));
        } else if (followedByUnindent) {
            indentationAdj = indentationAdj.subList(
                    0, Math.max(0, indentationAdj.size() - IndentationConstants.STANDARD_INDENTATION_SIZE));
        }
        for (TextElement e : indentationAdj) {
            if (cursor.currentIs(TextElement::isSpaceOrTab)) {
                cursor.moveForward();
            } else {
                insert(e);
            }
        }
    }

    /*
     * Returns true if the current <code>Added</code> element is preceded by a <code>Removed</code> element.
     */
    private boolean isAReplacement(int diffIndex) {
        return (diffIndex > 0)
                && diffElements.get(diffIndex).isAdded()
                && diffElements.get(diffIndex - 1).isRemoved();
    }

    /*
     * Returns true if the current <code>Removed</code> element is followed by a <code>Added</code> element.
     */
    private boolean isReplaced(int diffIndex) {
        return (diffIndex < diffElements.size() - 1)
                && diffElements.get(diffIndex + 1).isAdded()
                && diffElements.get(diffIndex).isRemoved();
    }

    @Override
    public String toString() {
        return "Difference{" + diffElements + '}';
    }
}
