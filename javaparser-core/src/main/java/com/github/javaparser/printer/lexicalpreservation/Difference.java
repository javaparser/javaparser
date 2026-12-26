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
import static com.github.javaparser.GeneratedJavaParserConstants.RBRACE;

import com.github.javaparser.GeneratedJavaParserConstants;
import com.github.javaparser.JavaToken;
import com.github.javaparser.JavaToken.Kind;
import com.github.javaparser.TokenTypes;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.ImportDeclaration;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.comments.Comment;
import com.github.javaparser.ast.nodeTypes.NodeWithTypeArguments;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.printer.concretesyntaxmodel.CsmElement;
import com.github.javaparser.printer.concretesyntaxmodel.CsmIndent;
import com.github.javaparser.printer.concretesyntaxmodel.CsmUnindent;
import com.github.javaparser.printer.lexicalpreservation.LexicalDifferenceCalculator.CsmChild;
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
     * The original elements of the NodeText being modified.
     *
     * <p>This is the live list returned by {@code nodeText.getElements()},
     * not a copy. Changes made through {@code nodeText} or this list
     * therefore immediately affect the positions of its elements.
     */
    private final List<TextElement> originalElements;

    /**
     * Current position in {@code originalElements}.
     *
     * <p>Because {@code originalElements} is a live, mutable list, changes to
     * the list can shift elements relative to this index. Consequently,
     * {@code originalIndex} may:
     * <ul>
     *     <li>Increase when an original element is retained or skipped.</li>
     *     <li>Remain unchanged when an element is removed and the next
     *         element shifts into its position.</li>
     *     <li>Decrease when a removal or indentation adjustment requires
     *         moving back to an earlier position in the list.</li>
     * </ul>
     */
    private int originalIndex = 0;

    /**
     * Current position in {@code diffElements}.
     *
     * <p>This index advances when a difference element has been processed
     * or intentionally skipped.
     */
    private int diffIndex = 0;

    private final List<TextElement> indentation;

    private boolean addedIndentation = false;

    Difference(List<DifferenceElement> diffElements, NodeText nodeText, Node node) {
        if (nodeText == null) {
            throw new NullPointerException("nodeText can not be null");
        }
        this.nodeText = nodeText;
        this.node = node;
        this.diffElements = diffElements;
        this.originalElements = nodeText.getElements();
        this.indentation = LexicalPreservingPrinter.findIndentation(node);
    }

    /*
     * Returns the indentation used after the last line break
     */
    List<TextElement> processIndentation(List<TextElement> indentation, List<TextElement> prevElements) {
        TextElementList list = new TextElementList(prevElements);
        int eolIndex = list.findLast(TextElement::isNewline);
        // Return "indentation" as is if no EOL element was found
        if (eolIndex < 0) return indentation;
        // Find consecutive space characters after the EOL element
        indentation =
                TextElementList.of(list.subList(eolIndex + 1, list.size())).takeWhile(TextElement::isWhiteSpace);
        return indentation;
    }

    /*
     * Returns the position of the next element in the list starting from @{code fromIndex} which is a comment (Ignoring spaces)
     * or -1 if it's not a comment.
     */
    private int posOfNextComment(int fromIndex, List<TextElement> elements) {
        TextElementList list = new TextElementList(elements);
        if (!list.isValidIndex(fromIndex)) return -1;
        TextElementIterator iterator = list.iterator(fromIndex);
        while (iterator.hasNext()) {
            TextElement element = iterator.next();
            if (element.isSpaceOrTab()) {
                continue;
            }
            if (element.isComment()) {
                return iterator.currentIndex();
            }
            break;
        }
        return -1;
    }

    /*
     * Returns true if the next element in the list (starting from @{code fromIndex}) is a comment
     */
    private boolean isFollowedByComment(int fromIndex, List<TextElement> elements) {
        return posOfNextComment(fromIndex, elements) != -1;
    }

    /*
     * Removes all elements in the list starting from @{code fromIndex}) ending to @{code toIndex})
     */
    private void removeElements(int fromIndex, int toIndex, List<TextElement> elements) {
        TextElementList list = new TextElementList(elements);
        TextElementIterator iterator = list.iterator(fromIndex);
        for (int i = fromIndex; i <= toIndex && iterator.hasNext(); i++) {
            iterator.next();
            iterator.remove();
        }
    }

    private List<TextElement> indentationBlock() {
        return IndentationCalculator.createIndentationBlock();
    }

    private boolean isAfterLBrace(NodeText nodeText, int nodeTextIndex) {
        if (nodeTextIndex > 0 && nodeText.getTextElement(nodeTextIndex - 1).isToken(LBRACE)) {
            return true;
        }
        if (nodeTextIndex > 0 && nodeText.getTextElement(nodeTextIndex - 1).isSpaceOrTab()) {
            return isAfterLBrace(nodeText, nodeTextIndex - 1);
        }
        return false;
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
    int considerEnforcingIndentation(NodeText nodeText, int nodeTextIndex) {
        return considerIndentation(nodeText, nodeTextIndex, indentation.size());
    }

    private int considerRemovingIndentation(NodeText nodeText, int nodeTextIndex) {
        return considerIndentation(nodeText, nodeTextIndex, 0);
    }

    private int considerIndentation(NodeText nodeText, int nodeTextIndex, int numberOfCharactersToPreserve) {
        EnforcingIndentationContext enforcingIndentationContext =
                defineEnforcingIndentationContext(nodeText, nodeTextIndex);
        // the next position in the list (by default the current position)
        int res = nodeTextIndex;
        if (enforcingIndentationContext.extraCharacters > 0) {
            int extraCharacters = enforcingIndentationContext.extraCharacters > numberOfCharactersToPreserve
                    ? enforcingIndentationContext.extraCharacters - numberOfCharactersToPreserve
                    : 0;
            res = removeExtraCharacters(nodeText, enforcingIndentationContext.start, extraCharacters);
            // The next position must take into account the indentation
            res = extraCharacters > 0 ? res + numberOfCharactersToPreserve : res;
        }
        if (res < 0) {
            throw new IllegalStateException();
        }
        return res;
    }

    private boolean isEnforcingIndentationActivable(RemovedGroup removedGroup) {
        return (isLastElement(diffElements, diffIndex)
                        || !(nextDiffElement(diffElements, diffIndex).isAdded()
                                || isKeptWhiteSpace(nextDiffElement(diffElements, diffIndex))))
                && originalIndex < originalElements.size()
                && !removedGroup.isACompleteLine();
    }

    /*
     * The whitespace that follows a removed element is not removed to enforce the indentation when the difference
     * keeps it: for example the space between the type and the variables of "int a, b;" when the type is removed
     */
    private boolean isKeptWhiteSpace(DifferenceElement element) {
        return element instanceof Kept && ((Kept) element).isWhiteSpace();
    }

    private boolean isRemovingIndentationActivable(RemovedGroup removedGroup) {
        return (isLastElement(diffElements, diffIndex)
                        || !(nextDiffElement(diffElements, diffIndex).isAdded()))
                && originalIndex < originalElements.size()
                && removedGroup.isACompleteLine();
    }

    private boolean isLastElement(List<?> list, int index) {
        return index + 1 >= list.size();
    }

    private DifferenceElement nextDiffElement(List<DifferenceElement> list, int index) {
        return list.get(index + 1);
    }

    /*
     * This data structure class hold the starting position of the first whitespace char
     * and the number of consecutive whitespace (or tab) characters
     */
    private class EnforcingIndentationContext {

        int start;

        int extraCharacters;

        public EnforcingIndentationContext(int start) {
            this(start, 0);
        }

        public EnforcingIndentationContext(int start, int extraCharacters) {
            this.start = start;
            this.extraCharacters = extraCharacters;
        }
    }

    /**
     * Remove excess white space after deleting element.
     * @param nodeText Contains a list of elements to analyze
     * @param nodeTextIndex Starting position in the input list
     * @return The current position in the list of the elements
     */
    private int removeExtraCharacters(NodeText nodeText, int nodeTextIndex, int extraCharacters) {
        int count = 0;
        while (nodeTextIndex >= 0 && nodeTextIndex < nodeText.numberOfElements() && count < extraCharacters) {
            nodeText.removeElement(nodeTextIndex);
            count++;
        }
        return nodeTextIndex;
    }

    /**
     * Starting at {@code nodeTextIndex} this method tries to determine how many contiguous spaces there are between
     * the previous end of line and the next non whitespace (or tab) character
     * @param nodeText List of elements to analyze
     * @param nodeTextIndex Starting position in the input list
     * @return EnforcingIndentationContext Data structure that hold the starting position of the first whitespace char and
     * The number of consecutive whitespace (or tab) characters
     */
    private EnforcingIndentationContext defineEnforcingIndentationContext(NodeText nodeText, int startIndex) {
        IndentationCalculator.EnforcingContext ctx =
                IndentationCalculator.analyzeEnforcingContext(nodeText, startIndex);
        return new EnforcingIndentationContext(ctx.getStartIndex(), ctx.getExtraCharacters());
    }

    /*
     * An element is considered inlined if, before the line break, there are nodes in the list of elements
     */
    private boolean isInlined(NodeText nodeText, int startIndex) {
        boolean inlined = false;
        if (startIndex < nodeText.numberOfElements() && startIndex >= 0) {
            // at this stage startIndex points to the first element before the deleted one
            for (int i = startIndex; i < nodeText.numberOfElements(); i++) {
                if (nodeText.getTextElement(i).isNewline()) {
                    break;
                }
                if (nodeText.getTextElement(i).isChild()) {
                    inlined = true;
                    break;
                }
            }
        }
        return inlined;
    }

    /*
     * Returns true if the indexed element is a space or a tab
     */
    private boolean isSpaceOrTabElement(NodeText nodeText, int i) {
        return nodeText.getTextElement(i).isSpaceOrTab();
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
     *     <li>{@code originalElements}, which represents the existing text.</li>
     *     <li>{@code diffElements}, which describes the elements to keep,
     *         remove, or add.</li>
     * </ul>
     *
     * <p>{@code originalIndex} tracks the current position in the original
     * elements, while {@code diffIndex} tracks the current difference.
     * Depending on the operation, either cursor or both cursors may advance.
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
                    TextElement originalElement = originalElements.get(originalIndex);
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
        } while (diffIndex < diffElements.size() || originalIndex < originalElements.size());
        writeCommentsOfAddedNodes();
    }

    /*
     * Writes the comments of the added nodes in the text: the concrete syntax model does not contain them.
     */
    private void writeCommentsOfAddedNodes() {
        for (DifferenceElement diffElement : diffElements) {
            if (diffElement.isAdded() && diffElement.isChild()) {
                Node child = ((CsmChild) diffElement.getElement()).getChild();
                LexicalPreservingPrinter.writeCommentOfChild(child, node, nodeText);
            }
        }
    }

    /**
     * Handles original elements remaining after all difference elements
     * have been processed.
     *
     * Remaining whitespace and comments can be retained by advancing
     * {@code originalIndex}. Any other remaining element indicates that
     * the calculated difference could not account for the original text,
     * so an exception is thrown.
     *
     * @return true if a leftover original element was handled;
     *         false if there was no leftover original element
     */
    private boolean applyLeftOverOriginalElements() {
        boolean isLeftOverElement = false;
        if (diffIndex >= diffElements.size() && originalIndex < originalElements.size()) {
            TextElement originalElement = originalElements.get(originalIndex);
            if (originalElement.isWhiteSpaceOrComment()) {
                originalIndex++;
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
        if (diffIndex < diffElements.size() && originalIndex >= originalElements.size()) {
            DifferenceElement diffElement = diffElements.get(diffIndex);
            if (diffElement.isKept()) {
                diffIndex++;
            } else if (diffElement.isAdded()) {
                Added addedElement = (Added) diffElement;
                if (addedElement.isIndent()) {
                    addIndent();
                } else if (addedElement.isUnindent()) {
                    removeIndent();
                } else {
                    // A node that starts a line needs an indentation, because no original space is left to give it:
                    // for example "g();" added after "break;" at the end of a switch entry is aligned with "break;".
                    // - only a node: an added end of line or closing brace is written as is;
                    // - only after an end of line: in "case 9 -> g();", the node follows the arrow on the same line.
                    if (addedElement.isChild()
                            && originalIndex > 0
                            && originalElements.get(originalIndex - 1).isNewline()) {
                        originalIndex = adjustIndentation(indentation, nodeText, originalIndex, false);
                    }
                    nodeText.addElement(originalIndex, addedElement.toTextElement());
                    originalIndex++;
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
     * advancing {@code originalIndex}, or consume the removal by advancing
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
     *         Processing continues at the same {@code originalIndex} and
     *         with the same {@code diffIndex}.</li>
     *
     *     <li><b>Comments:</b> A comment represented as a child element
     *         can be preserved by the child-removal logic. A comment
     *         represented as a token is removed only if it is the comment
     *         of the removed child.</li>
     *
     *     <li><b>Matching tokens:</b> When a removed token matches the
     *         original token kind, the original token is removed and
     *         {@code diffIndex} advances. End-of-line tokens are also
     *         matched using the end-of-line category.</li>
     *
     *     <li><b>Removing multiple spaces:</b> For an original source such as
     *         {@code int  count;}, a whitespace removal can remove an
     *         original space or tab without advancing either cursor.
     *         The same removal operation can therefore remove consecutive
     *         whitespace elements at the current position.</li>
     *
     *     <li><b>Consuming a whitespace removal:</b> When the current
     *         original element is not a space or tab, a whitespace,
     *         indentation, or unindentation removal can advance
     *         {@code diffIndex} without removing that original element.</li>
     *
     *     <li><b>Preserving original whitespace:</b> When the original
     *         element is whitespace or a comment represented by a token,
     *         {@code originalIndex} advances to preserve it. If the removal
     *         represents a newline, {@code diffIndex} can also advance.</li>
     * </ul>
     *
     * <p>Cursor advancement depends on the branch being executed. Removing
     * an element from the live {@code originalElements} list generally leaves
     * {@code originalIndex} at the same position because the next element
     * shifts into it. Some indentation adjustments can move the index
     * backwards. Preserving an original element advances
     * {@code originalIndex}, while consuming a removal operation advances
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
            ChildTextElement originalElementChild = (ChildTextElement) originalElement;
            if (originalElementChild.isComment()) {
                // We expected to remove a proper node but we found a comment in between.
                // If the comment is associated to the node we want to remove we remove it as well, otherwise we keep it
                Comment comment = (Comment) originalElementChild.getChild();
                if (!comment.isOrphan()
                        && comment.getCommentedNode().isPresent()
                        && comment.getCommentedNode().get().equals(removed.getChild())) {
                    nodeText.removeElement(originalIndex);
                } else {
                    originalIndex++;
                }
            } else {
                // If we delete the first element, it is possible that there is an indentation to be deleted which is
                // stored in the parent node.
                NodeText parentNodeText = new NodeText();
                List<TextElement> indentationTokens = new ArrayList<>();
                if (originalIndex == 0 && removed.getChild().getParentNode().isPresent()) {
                    Node startingNodeForFindingIndentation = removed.getChild();
                    Node parentNode = removed.getChild().getParentNode().get();
                    parentNodeText = LexicalPreservingPrinter.getOrCreateNodeText(parentNode);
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
                            && parentNodeText.getTextElement(0).equals(nodeText.getTextElement(originalIndex))) {
                        startingNodeForFindingIndentation = parentNode;
                        parentNodeText = LexicalPreservingPrinter.getOrCreateNodeText(
                                parentNode.getParentNode().get());
                    }
                    indentationTokens = LexicalPreservingPrinter.findIndentation(startingNodeForFindingIndentation);
                }
                nodeText.removeElement(originalIndex);
                removeCommentAtTheEndOfTheLine(removed.getChild());
                // When we don't try to remove a complete line
                // and removing the element is not the first action of a replacement (removal followed by addition)
                // (in the latter case we keep the indentation)
                // then we want to enforce the indentation.
                if (isEnforcingIndentationActivable(removedGroup)) {
                    // Since the element has been deleted we try to start the analysis from the element following the
                    // one that was deleted
                    originalIndex = considerEnforcingIndentation(nodeText, originalIndex);
                }
                // If in front we have one space and before also we had space let's drop one space
                if (originalElements.size() > originalIndex && originalIndex > 0) {
                    if (originalElements.get(originalIndex).isWhiteSpace()
                            && originalElements.get(originalIndex - 1).isWhiteSpace()) {
                        // However we do not want to do that when we are about to adding or removing elements
                        // The intention is not very clear maybe it should clarify this with examples!
                        // Are we to understand that we can only do this if there is a single modification to process
                        // OR or if the next change is to keep the element
                        if ((diffIndex + 1) == diffElements.size()
                                || (diffElements.get(diffIndex + 1).isKept())) {
                            originalElements.remove(originalIndex--);
                        }
                    }
                }
                // We need to know if, in the original list of elements, the deleted child node is immediately followed
                // by the same comment.
                // If so, it should also be deleted.
                if (isFollowedByComment(originalIndex, originalElements)) {
                    int indexOfNextComment = posOfNextComment(originalIndex, originalElements);
                    removeElements(originalIndex, indexOfNextComment, originalElements);
                }
                if (isRemovingIndentationActivable(removedGroup)) {
                    // Since the element has been deleted we try to start the analysis from the previous element
                    originalIndex = considerRemovingIndentation(nodeText, originalIndex);
                    // If we delete the first element, it is possible that there is an indentation
                    // to be deleted which is stored in the parent node.
                    // We don't want to remove indentation when the node to remove is not the only
                    // node in the line (if there are other nodes before the next character
                    // indicating the end of line).
                    // This is for example the case when we want to delete an annotation declared on
                    // the same line as a method declaration.
                    if (originalIndex == 0 && !indentationTokens.isEmpty() && !isInlined(nodeText, originalIndex)) {
                        for (TextElement indentationToken : indentationTokens) {
                            parentNodeText.removeElement(
                                    parentNodeText.findElement(indentationToken.and(indentationToken.matchByRange())));
                        }
                    }
                }
                diffIndex++;
            }
        } else if (removed.isChild() && isCommentOf(removed.getChild(), originalElement)) {
            // removing the comment first
            nodeText.removeElement(originalIndex);
            removeEndOfCommentLine();
            if (isRemovingIndentationActivable(removedGroup)) {
                originalIndex = considerRemovingIndentation(nodeText, originalIndex);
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
            nodeText.removeElement(originalIndex);
            diffIndex++;
        } else if ((removed.isWhiteSpaceNotEol()
                        || removed.getElement() instanceof CsmIndent
                        || removed.getElement() instanceof CsmUnindent)
                && originalElement.isSpaceOrTab()) {
            // remove the current space
            nodeText.removeElement(originalIndex);
        } else if (removed.getElement() instanceof CsmIndent && isCommentOfNextRemovedNode(originalElement)) {
            // The comment is removed with its node
            diffIndex++;
        } else if (originalElementIsToken && originalElement.isWhiteSpaceOrComment()) {
            originalIndex++;
            // skip the newline token which may be generated unnecessarily by the concrete syntax pattern
            if (removed.isNewLine()) {
                diffIndex++;
            }
        } else if (originalElement.isLiteral()) {
            nodeText.removeElement(originalIndex);
            diffIndex++;
        } else if (removed.isPrimitiveType()) {
            if (originalElement.isPrimitive()) {
                nodeText.removeElement(originalIndex);
                diffIndex++;
            } else {
                throw new UnsupportedOperationException("removed " + removed.getElement() + " vs " + originalElement);
            }
        } else if (removed.isWhiteSpace()
                || removed.getElement() instanceof CsmIndent
                || removed.getElement() instanceof CsmUnindent) {
            diffIndex++;
        } else if (originalElement.isWhiteSpace()) {
            originalIndex++;
        } else if (removed.isChild()) {
            // see issue #3721 this case is linked for example to a change of type of variable declarator
            nodeText.removeElement(originalIndex);
            diffIndex++;
        } else if (originalElement.isChild() && removed.isToken()) {
            // see issue #4747 this case is linked for example to a change of the annotation name
            // This happens because changing a name results in the creation of a token when the syntax of the modified
            // node is evaluated, whereas parsing an annotation results in a representation containing a child node
            // (representing the annotation name). When the annotation name is modified, the element to be deleted (the
            // child node) is compared with the token containing the character string representing the new annotation
            // name.
            nodeText.removeElement(originalIndex);
            diffIndex++;
        } else {
            throw new UnsupportedOperationException("removed " + removed.getElement() + " vs " + originalElement);
        }
        cleanTheLineOfLeftOverSpace(removedGroup, removed);
    }

    /*
     * Removes the comment of a node that has just been removed, and the spaces in front of it, when the comment is written
     * further on the same line: for example after the comma in "B, // b". A comment without range is ignored, because it
     * cannot be distinguished from the comment of another node.
     */
    private void removeCommentAtTheEndOfTheLine(Node removedNode) {
        removeCommentAtTheEndOfTheLine(removedNode, node, nodeText, originalIndex);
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
            if (element.getRange().isPresent() && isCommentOf(removedNode, element)) {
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
        // The end of line is in this text, or there is no other text where the line could continue
        if (index < elements.size() || parent == null || !LexicalPreservingPrinter.isAvailableOn(parent)) {
            return;
        }
        NodeText parentText = LexicalPreservingPrinter.getOrCreateNodeText(parent);
        int containerIndex = parentText.tryToFindChild(container);
        if (containerIndex != NodeText.NOT_FOUND) {
            removeCommentAtTheEndOfTheLine(removedNode, parent, parentText, containerIndex + 1);
        }
    }

    /*
     * Removes the end of line that follows a comment that has just been removed, otherwise an empty line is left. When
     * another element replaces the commented one, the spaces in front of the commented one are removed too, because the
     * spaces in front of the comment are kept for the new element.
     */
    private void removeEndOfCommentLine() {
        if (originalIndex < originalElements.size()
                && originalElements.get(originalIndex).isNewline()) {
            nodeText.removeElement(originalIndex);
        }
        while (isReplaced(diffIndex)
                && originalIndex < originalElements.size()
                && originalElements.get(originalIndex).isSpaceOrTab()) {
            nodeText.removeElement(originalIndex);
        }
    }

    /**
     * Cleans the line of left over space if there is unnecessary indentation and the element will not be replaced
     */
    private void cleanTheLineOfLeftOverSpace(RemovedGroup removedGroup, Removed removed) {
        if (originalIndex >= originalElements.size()) {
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
                    if (originalElements.get(originalIndex).isSpaceOrTab()) {
                        // If the current element is a space, remove it
                        nodeText.removeElement(originalIndex);
                    } else if (originalIndex >= 1
                            && originalElements.get(originalIndex - 1).isSpaceOrTab()) {
                        // If the current element is not a space itself we remove the space in front of (before) it
                        nodeText.removeElement(originalIndex - 1);
                        originalIndex--;
                    }
                    // Remove remaining newline character if needed
                    if (nodeText.getTextElement(originalIndex).isNewline()) {
                        nodeText.removeElement(originalIndex);
                        originalIndex = originalIndex > 0 ? originalIndex-- : 0;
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
     * {@code originalIndex}, {@code diffIndex}, or both to keep the original
     * text and difference sequence synchronized.
     *
     * <p>Examples of input and matching behavior:
     *
     * <ul>
     *     <li><b>Child matched with child:</b> For an existing source such as
     *         {@code class Example { void run() {} }}, when both the kept
     *         difference element and the original element represent the
     *         corresponding child node, both {@code diffIndex} and
     *         {@code originalIndex} advance.</li>
     *
     *     <li><b>Unqualified generic type:</b> For
     *         {@code List<String> names;}, the kept type can be represented
     *         as one child while the original text contains separate tokens.
     *         When the original element is the {@code List} identifier and
     *         the kept child has type arguments, the generic-type branch
     *         advances {@code diffIndex}, skips the three subsequent tokens
     *         {@code <}, {@code String}, and {@code >}, and advances
     *         {@code originalIndex} past the complete type. This description
     *         applies to unqualified generic types, not fully qualified
     *         generic types.</li>
     *
     *     <li><b>Generic type without following arguments:</b> For
     *         {@code List names;}, the original {@code List} identifier is
     *         followed by whitespace rather than {@code <}. The generic-type
     *         token-counting helper must only be used when type arguments
     *         actually follow the identifier, because otherwise it could
     *         count whitespace and the next identifier as tokens to skip.</li>
     *
     *     <li><b>Fully qualified type:</b> For
     *         {@code java.lang.Object value;}, the original text represents
     *         the type using five tokens: {@code java}, {@code .},
     *         {@code lang}, {@code .}, and {@code Object}. When the kept
     *         difference element represents the fully qualified type as
     *         one child, the corresponding branch advances
     *         {@code diffIndex}, skips the four tokens following
     *         {@code java}, and advances {@code originalIndex} past the
     *         complete type.</li>
     *
     *     <li><b>Array type:</b> For {@code String[] values;}, when the
     *         kept child represents an array type and the original element
     *         is the {@code String} identifier, the array-specific helper
     *         determines how many array-related tokens must be skipped.
     *         The method then advances {@code diffIndex} and positions
     *         {@code originalIndex} after the array type.</li>
     *
     *     <li><b>Matching tokens:</b> For {@code int count;}, when the kept
     *         token and original token have the same token kind, both
     *         cursors advance.</li>
     *
     *     <li><b>Newline and whitespace:</b> When the kept element represents
     *         a newline and the original element is a space or tab,
     *         {@code originalIndex} advances while {@code diffIndex}
     *         remains unchanged. This preserves the original whitespace
     *         while continuing to search for the matching newline.</li>
     *
     *     <li><b>Whitespace-only difference:</b> When the kept element is
     *         whitespace or indentation, {@code diffIndex} advances without
     *         consuming an original element.</li>
     * </ul>
     *
     * <p>Generic types, fully qualified types, and array types require special
     * handling because one child in the difference sequence can correspond
     * to multiple tokens in the original text. The corresponding helper
     * methods calculate how many original tokens must be skipped.
     *
     * @param kept the difference element that should be retained
     * @param originalElement the current element in the original text
     * @param originalElementIsChild whether the original element is a child
     * @param originalElementIsToken whether the original element is a token
     */
    private void applyKeptDiffElement(
            Kept kept, TextElement originalElement, boolean originalElementIsChild, boolean originalElementIsToken) {
        if (kept.isNewLine() && originalElement.isComment() && startsLine(originalIndex)) {
            // The end of line of the model is not in the source code: it must not be searched after the comment
            diffIndex++;
        } else if (originalElement.isComment()) {
            originalIndex++;
        } else if (kept.isChild() && ((CsmChild) kept.getElement()).getChild() instanceof Comment) {
            diffIndex++;
        } else if (kept.isChild() && originalElementIsChild) {
            diffIndex++;
            originalIndex++;
        } else if (kept.isChild() && originalElementIsToken) {
            if (originalElement.isWhiteSpaceOrComment()) {
                originalIndex++;
            } else if (originalElement.isIdentifier() && isNodeWithTypeArguments(kept)) {
                diffIndex++;
                // skip all token related to node with type argument declaration
                // for example:
                // List i : in this case originalElement is "List" and the next token is space. There is nothing to
                // skip. in the originalElements list.
                // List<String> i : in this case originalElement is "List" and the next token is
                // "<" so we have to skip all the tokens which are used in the typed argument declaration
                // [<][String][>](3 tokens) in the originalElements list.
                // List<List<String>> i : in this case originalElement is "List" and the next
                // token is "<" so we have to skip all the tokens which are used in the typed arguments declaration
                // [<][List][<][String][>][>](6 tokens) in the originalElements list.
                int step = getIndexToNextTokenElement((TokenTextElement) originalElement, 0);
                originalIndex += step;
                originalIndex++;
            } else if (originalElement.isIdentifier() && isTypeWithFullyQualifiedName(kept)) {
                diffIndex++;
                // skip all token related to node with the fully qualified name
                // for example:
                // java.lang.Object is represented in originalElement as a list of tokens "java", ".", "lang", ".",
                // "Object".
                // So we have to skip 5 tokens.
                int step = getIndexToNextTokenElement((TokenTextElement) originalElement, kept);
                originalIndex += step;
                // positioning on the next token
                originalIndex++;
            } else if ((originalElement.isIdentifier() || originalElement.isKeyword()) && isArrayType(kept)) {
                int tokenToSkip =
                        getIndexToNextTokenElementInArrayType((TokenTextElement) originalElement, getArrayLevel(kept));
                diffIndex++;
                originalIndex += tokenToSkip;
                originalIndex++;
            } else if (originalElement.isIdentifier()) {
                originalIndex++;
                diffIndex++;
            } else if (kept.isPrimitiveType()) {
                originalIndex++;
                diffIndex++;
            } else {
                // original is a token so we keep it (for example an unexpected semicolon)
                originalIndex++;
            }
        } else if (kept.isToken() && originalElementIsToken) {
            TokenTextElement originalTextToken = (TokenTextElement) originalElement;
            if (kept.getTokenType() == originalTextToken.getTokenKind()) {
                originalIndex++;
                diffIndex++;
            } else if (kept.isNewLine() && originalTextToken.isNewline()) {
                originalIndex++;
                diffIndex++;
            } else if (kept.isNewLine() && originalTextToken.isSpaceOrTab()) {
                originalIndex++;
            } else if (kept.isWhiteSpaceOrComment()) {
                diffIndex++;
            } else if (originalTextToken.isWhiteSpaceOrComment()) {
                originalIndex++;
            } else if (!kept.isNewLine() && originalTextToken.isSeparator()) {
                // case where originalTextToken is a separator like ";" and
                // kept is not a new line or whitespace for example "}"
                // see issue 2351
                originalIndex++;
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
     * Returns true if the given element is the comment, or a line of the comment, of the next node to remove.
     */
    private boolean isCommentOfNextRemovedNode(TextElement element) {
        return diffElements.subList(diffIndex, diffElements.size()).stream()
                .filter(diffElement -> diffElement.isRemoved() && diffElement.isChild())
                .findFirst()
                .filter(diffElement -> isCommentOf(((Removed) diffElement).getChild(), element))
                .isPresent();
    }

    /*
     * Returns true if the given element is the comment, or a line of the comment, of the given node.
     */
    private boolean isCommentOf(Node node, TextElement element) {
        return element.isComment()
                && node.getComment()
                        .filter(comment -> element.getRange()
                                .map(range -> comment.getRange()
                                        .filter(commentRange -> commentRange.contains(range))
                                        .isPresent())
                                .orElse(!comment.hasRange()))
                        .isPresent();
    }

    /*
     * Returns true if the first element after the given index that is neither a white space nor a comment is a node.
     */
    private boolean isFollowedByNode(int index) {
        int next = index + 1;
        while (next < originalElements.size() && originalElements.get(next).isWhiteSpaceOrComment()) {
            next++;
        }
        return next < originalElements.size() && originalElements.get(next).isChild();
    }

    /*
     * Returns true if there are only spaces or tabs between the start of the line and the element at the given index.
     */
    private boolean startsLine(int index) {
        int previous = index - 1;
        while (previous >= 0 && originalElements.get(previous).isSpaceOrTab()) {
            previous--;
        }
        return previous < 0 || originalElements.get(previous).isNewline();
    }

    /*
     * Returns the array level if the DifferenceElement is a CsmChild representing an ArrayType else 0
     */
    private int getArrayLevel(DifferenceElement element) {
        CsmElement csmElem = element.getElement();
        if (isArrayType(element)) {
            Node child = ((LexicalDifferenceCalculator.CsmChild) csmElem).getChild();
            return ((ArrayType) child).getArrayLevel();
        }
        return 0;
    }

    /*
     * Returns true if the DifferenceElement is a CsmChild representing an ArrayType
     */
    private boolean isArrayType(DifferenceElement element) {
        CsmElement csmElem = element.getElement();
        return csmElem instanceof LexicalDifferenceCalculator.CsmChild
                && ((LexicalDifferenceCalculator.CsmChild) csmElem).getChild() instanceof ArrayType;
    }

    /*
     * Returns true if the DifferenceElement is a CsmChild which represents a type with fully qualified name
     */
    private boolean isTypeWithFullyQualifiedName(DifferenceElement element) {
        if (!element.isChild()) return false;
        CsmChild child = (CsmChild) element.getElement();
        if (!ClassOrInterfaceType.class.isAssignableFrom(child.getChild().getClass())) return false;
        return ((ClassOrInterfaceType) child.getChild()).getScope().isPresent();
    }

    /*
     * Returns true if the DifferenceElement is a CsmChild with type arguments
     */
    private boolean isNodeWithTypeArguments(DifferenceElement element) {
        if (!element.isChild()) return false;
        CsmChild child = (CsmChild) element.getElement();
        if (!NodeWithTypeArguments.class.isAssignableFrom(child.getChild().getClass())) return false;
        Optional<NodeList<Type>> typeArgs = ((NodeWithTypeArguments) child.getChild()).getTypeArguments();
        return typeArgs.isPresent() && typeArgs.get().size() > 0;
    }

    /**
     * Determines how many subsequent tokens in {@code originalElements}
     * must be skipped to synchronize a fully qualified type represented
     * by a single child in {@code diffElements}.
     *
     * <p>A fully qualified type is represented by multiple tokens in the
     * original text, separated by dots, but as a single child in the
     * difference sequence.
     *
     * <p>For example, {@code java.lang.Object} consists of five tokens:
     * {@code java}, {@code .}, {@code lang}, {@code .}, and {@code Object}.
     * When starting at {@code java}, this method returns 4 because the
     * remaining four tokens must be skipped.
     *
     * <p>The method compares the original tokens with the name components
     * of the fully qualified type. If the tokens do not match the expected
     * sequence, it returns 0.
     *
     * @param element the current token in the original elements
     * @param kept the difference element representing the fully qualified type
     * @return the number of subsequent tokens to skip
     */
    private int getIndexToNextTokenElement(TokenTextElement element, DifferenceElement kept) {
        // number of token to skip
        int step = 0;
        // verify if the DifferenceElement is a ClassOrInterfaceType with a fully qualified name
        if (!isTypeWithFullyQualifiedName(kept)) return 0;
        CsmChild child = (CsmChild) kept.getElement();
        // split the type fully qualified node name to an array of tokens
        String[] parts =
                ((ClassOrInterfaceType) child.getChild()).getNameWithScope().split("\\.");
        JavaToken token = element.getToken();
        for (String part : parts) {
            if (part.equals(token.asString())) {
                // get 'dot' token
                token = token.getNextToken().get();
                if (!".".equals(token.asString())) break;
                // get the next part
                token = token.getNextToken().get();
                step += 2;
                continue;
            }
            // there is no match so we don't have token to skip
            step = 0;
            break;
        }
        return step;
    }

    /**
     * Returns the number of subsequent tokens to skip in {@code originalElements}
     * to synchronize it with {@code diffElements}.
     *
     * <p>Types represented as a single child in {@code diffElements} can consist
     * of multiple tokens in {@code originalElements}. This method counts the
     * tokens belonging to the generic type argument declaration, including
     * whitespace encountered while traversing it.
     *
     * <p>The method tracks nested angle brackets: {@code <} increases the nesting
     * level and {@code >} decreases it. Traversal ends when the nesting level
     * returns to zero and the next token is not whitespace.
     *
     * <p>This method must only be called when a generic type argument declaration
     * follows the current type identifier. For example, starting at {@code List}
     * in {@code List<String>}, it returns 3 to skip {@code <}, {@code String},
     * and {@code >}. It must not be used for {@code List i}: starting at
     * {@code List} in that input would return 2, incorrectly skipping the
     * whitespace and the identifier {@code i}.
     *
     * <p>For {@code List<List<String>>}, starting at the first {@code List},
     * it returns 6 to skip {@code <}, {@code List}, {@code <}, {@code String},
     * {@code >}, and {@code >}.
     *
     * @param element the current token in the original elements
     * @param nestedDiamondOperator the current angle-bracket nesting level
     * @return the number of subsequent tokens to skip
     */
    private int getIndexToNextTokenElement(TokenTextElement element, int nestedDiamondOperator) {
        // number of token to skip
        int step = 0;
        Optional<JavaToken> next = element.getToken().getNextToken();
        if (!next.isPresent()) return step;
        // because there is a token, first we need to increment the number of token to skip
        step++;
        // manage nested diamond operators by incrementing the level on LT token and decrementing on GT
        JavaToken nextToken = next.get();
        Kind kind = Kind.valueOf(nextToken.getKind());
        if (isDiamondOperator(kind)) {
            if (Kind.GT.equals(kind)) nestedDiamondOperator--;
            else nestedDiamondOperator++;
        }
        // manage the fact where the first token is not a diamond operator but a whitespace
        // and the end of the token sequence to skip
        // for example in this declaration List <String> a;
        if (nestedDiamondOperator == 0 && !nextToken.getCategory().isWhitespace()) return step;
        // recursively analyze token to skip
        return step += getIndexToNextTokenElement(new TokenTextElement(nextToken), nestedDiamondOperator);
    }

    /**
     * Determines how many subsequent tokens in the original elements must
     * be skipped to move past an array type declaration.
     *
     * The original NodeText represents array dimensions using individual
     * bracket tokens, while the corresponding difference element can
     * represent the entire array type as a single child.
     *
     * The method tracks the remaining array dimensions by decrementing
     * {@code arrayLevel} whenever a closing square bracket ({@code ]})
     * is encountered. It continues counting tokens until all dimensions
     * have been traversed.
     *
     * Whitespace between the type and its array brackets is also counted.
     *
     * For example, when processing {@code int[]}, starting at {@code int},
     * the method counts the opening and closing bracket tokens and returns 2.
     * For {@code int[][]}, it continues until both dimensions have been
     * traversed.
     *
     * @param element the current token in the original elements
     * @param arrayLevel the number of array dimensions to traverse
     * @return the number of subsequent tokens to skip
     */
    private int getIndexToNextTokenElementInArrayType(TokenTextElement element, int arrayLevel) {
        // number of token to skip
        int step = 0;
        Optional<JavaToken> next = element.getToken().getNextToken();
        if (!next.isPresent()) return step;
        // because there is a token, first we need to increment the number of token to skip
        step++;
        // manage array Level by decrementing the level on right bracket token
        JavaToken nextToken = next.get();
        Kind kind = Kind.valueOf(nextToken.getKind());
        if (isBracket(kind)) {
            if (Kind.RBRACKET.equals(kind)) arrayLevel--;
        }
        // manage the fact where the first token is not a diamond operator but a whitespace
        // and the end of the token sequence to skip
        // for example in this declaration int [] a;
        if (arrayLevel == 0 && !nextToken.getCategory().isWhitespace()) return step;
        // recursively analyze token to skip
        return step += getIndexToNextTokenElementInArrayType(new TokenTextElement(nextToken), arrayLevel);
    }

    /*
     * Returns true if the token is possibly a diamond operator
     */
    private boolean isDiamondOperator(Kind kind) {
        return Kind.GT.equals(kind) || Kind.LT.equals(kind);
    }

    /*
     * Returns true if the token is a bracket
     */
    private boolean isBracket(Kind kind) {
        return Kind.LBRACKET.equals(kind) || Kind.RBRACKET.equals(kind);
    }

    private boolean nextIsRightBrace(int index) {
        List<TextElement> elements = originalElements.subList(index, originalElements.size());
        for (TextElement element : elements) {
            if (!element.isSpaceOrTab()) {
                return element.isToken(RBRACE);
            }
        }
        return false;
    }

    private void addIndent() {
        for (int i = 0; i < IndentationConstants.STANDARD_INDENTATION_SIZE; i++) {
            indentation.add(new TokenTextElement(GeneratedJavaParserConstants.SPACE));
        }
    }

    private void removeIndent() {
        for (int i = 0; i < IndentationConstants.STANDARD_INDENTATION_SIZE && !indentation.isEmpty(); i++) {
            indentation.remove(indentation.size() - 1);
        }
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
     * </ul>
     *
     * The original cursor is advanced as elements are inserted or existing
     * elements are passed. The difference cursor advances after the addition
     * has been processed.
     *
     * @param added the difference element describing the text to add
     */
    private void applyAddedDiffElement(Added added) {
        if (added.isIndent()) {
            addIndent();
            addedIndentation = true;
            diffIndex++;
            return;
        }
        if (added.isUnindent()) {
            removeIndent();
            addedIndentation = false;
            diffIndex++;
            return;
        }
        TextElement addedTextElement = added.toTextElement();
        boolean used = false;
        boolean isPreviousElementNewline =
                (originalIndex > 0) && originalElements.get(originalIndex - 1).isNewline();
        if (isPreviousElementNewline) {
            List<TextElement> elements =
                    processIndentation(indentation, originalElements.subList(0, originalIndex - 1));
            boolean nextIsRightBrace = nextIsRightBrace(originalIndex);
            for (TextElement e : elements) {
                if (!nextIsRightBrace
                        && e instanceof TokenTextElement
                        && originalElements.get(originalIndex).isToken(((TokenTextElement) e).getTokenKind())) {
                    originalIndex++;
                } else {
                    nodeText.addElement(originalIndex++, e);
                }
            }
        } else if (isAfterLBrace(nodeText, originalIndex) && !isAReplacement(diffIndex)) {
            if (addedTextElement.isNewline()) {
                used = true;
            }
            LineSeparator lineSeparator = node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
            nodeText.addElement(
                    originalIndex++,
                    new TokenTextElement(TokenTypes.eolTokenKind(lineSeparator), lineSeparator.asRawString()));
            // This remove the space in "{ }" when adding a new line
            while (originalIndex >= 2 && originalElements.get(originalIndex - 2).isSpaceOrTab()) {
                originalElements.remove(originalIndex - 2);
                originalIndex--;
            }
            for (TextElement e : processIndentation(indentation, originalElements.subList(0, originalIndex - 1))) {
                nodeText.addElement(originalIndex++, e);
            }
            // Indentation is painful...
            // Sometimes we want to force indentation: this is the case when indentation was expected but
            // was actually not there. For example if we have "{ }" we would expect indentation but it is
            // not there, so when adding new elements we force it. However if the indentation has been
            // inserted by us in this transformation we do not want to insert it again
            if (!addedIndentation) {
                for (TextElement e : indentationBlock()) {
                    nodeText.addElement(originalIndex++, e);
                }
            }
        }
        if (!used) {
            // Handling trailing comments
            boolean sufficientTokensRemainToSkip = nodeText.numberOfElements() > originalIndex + 2;
            boolean currentIsAComment = nodeText.getTextElement(originalIndex).isComment();
            boolean previousIsAComment = originalIndex > 0
                    && nodeText.getTextElement(originalIndex - 1).isComment();
            boolean currentIsNewline = nodeText.getTextElement(originalIndex).isNewline();
            boolean isFirstElement = originalIndex == 0;
            boolean previousIsWhiteSpace = originalIndex > 0
                    && nodeText.getTextElement(originalIndex - 1).isWhiteSpace();
            // A comment that starts its line belongs to the next node, if any
            boolean commentIsBeforeAddedElement = currentIsAComment
                    && !(startsLine(originalIndex) && isFollowedByNode(originalIndex))
                    && addedTextElement.getRange().isPresent()
                    && nodeText.getTextElement(originalIndex)
                            .getRange()
                            .map(range ->
                                    range.isBefore(addedTextElement.getRange().get()))
                            .orElse(false);
            int nextChildOnSameLineIndex = indexOfNextChildOnSameLine(addedTextElement);
            if (nextChildOnSameLineIndex >= 0) {
                /*
                 * An import is being added right after another child element (for example the
                 * package declaration) while the following child element (for example the first
                 * type) is on the same line, as in {@code package foo; class A {}}. The added
                 * elements only carry the line breaks that follow the import, so without this
                 * the import would be printed on the package line and the space that separated
                 * the package declaration from the type would end up before the type. Drop the
                 * spaces or tabs between the two child elements (keeping a comment with the
                 * preceding element) and put a blank line before the import instead.
                 */
                List<TextElement> kept = new ArrayList<>();
                for (int i = originalIndex; i < nextChildOnSameLineIndex; i++) {
                    TextElement element = originalElements.get(i);
                    if (element.isComment()) {
                        if (i > originalIndex && originalElements.get(i - 1).isSpaceOrTab()) {
                            kept.add(new TokenTextElement(GeneratedJavaParserConstants.SPACE, " "));
                        }
                        kept.add(element);
                    }
                }
                originalElements
                        .subList(originalIndex, nextChildOnSameLineIndex)
                        .clear();
                for (TextElement element : kept) {
                    nodeText.addElement(originalIndex++, element);
                }
                LineSeparator lineSeparator = node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM);
                nodeText.addElement(
                        originalIndex++,
                        new TokenTextElement(TokenTypes.eolTokenKind(lineSeparator), lineSeparator.asRawString()));
                nodeText.addElement(
                        originalIndex++,
                        new TokenTextElement(TokenTypes.eolTokenKind(lineSeparator), lineSeparator.asRawString()));
                nodeText.addElement(originalIndex++, addedTextElement);
            } else if (sufficientTokensRemainToSkip && currentIsAComment && commentIsBeforeAddedElement) {
                // Need to get behind the comment:
                // FIXME: Why 2? This comment and the next newline?
                originalIndex += 2;
                // Defer originalIndex increment
                nodeText.addElement(originalIndex, addedTextElement);
                // We want to adjust the indentation while considering the new element that we added
                originalIndex = adjustIndentation(indentation, nodeText, originalIndex, false);
                // Now we can increment
                originalIndex++;
            } else if (currentIsNewline && previousIsAComment) {
                /*
                 * Manage the case where we want to add an element, after an expression which is followed by a comment on the same line.
                 * This is not the same case as the one who handles the trailing comments, because in this case the node text element is a new line (not a comment)
                 * For example : {@code private String a; // this is a }
                 */
                // Insert after the new line which follows this comment.
                originalIndex++;
                // We want to adjust the indentation while considering the new element that we added
                originalIndex = adjustIndentation(indentation, nodeText, originalIndex, false);
                // Defer originalIndex increment
                nodeText.addElement(originalIndex, addedTextElement);
                // Now we can increment.
                originalIndex++;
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
                    originalIndex++;
                    // We want to adjust the indentation while considering the new element that we
                    // added
                    originalIndex = adjustIndentation(indentation, nodeText, originalIndex, false);
                }
                nodeText.addElement(originalIndex, addedTextElement);
                originalIndex++;
            } else {
                nodeText.addElement(originalIndex, addedTextElement);
                originalIndex++;
            }
        }
        if (addedTextElement.isNewline()) {
            boolean followedByUnindent = isFollowedByUnindent(diffElements, diffIndex);
            boolean nextIsRightBrace = nextIsRightBrace(originalIndex);
            boolean nextIsNewLine = originalElements.get(originalIndex).isNewline();
            if ((!nextIsNewLine && !nextIsRightBrace) || followedByUnindent) {
                originalIndex = adjustIndentation(indentation, nodeText, originalIndex, followedByUnindent);
            }
        }
        diffIndex++;
    }

    /*
     * If an import declaration is being added to a compilation unit right after a child element
     * and the next child element follows on the same line (only spaces, tabs and at most one
     * comment in between), returns the index of that next child element. Otherwise returns -1.
     */
    private int indexOfNextChildOnSameLine(TextElement addedTextElement) {
        if (!(node instanceof CompilationUnit)
                || !addedTextElement.isChild()
                || !(((ChildTextElement) addedTextElement).getChild() instanceof ImportDeclaration)
                || originalIndex == 0
                || !originalElements.get(originalIndex - 1).isChild()) {
            return -1;
        }
        int index = originalIndex;
        while (index < originalElements.size() && originalElements.get(index).isSpaceOrTab()) {
            index++;
        }
        if (index < originalElements.size() && originalElements.get(index).isComment()) {
            index++;
            while (index < originalElements.size()
                    && originalElements.get(index).isSpaceOrTab()) {
                index++;
            }
        }
        if (index < originalElements.size() && originalElements.get(index).isChild()) {
            return index;
        }
        return -1;
    }

    /*
     * Returns true if the next element in the list is an added element of type CsmUnindent
     */
    private boolean isFollowedByUnindent(List<DifferenceElement> diffElements, int diffIndex) {
        int nextIndexValue = diffIndex + 1;
        return (nextIndexValue) < diffElements.size()
                && diffElements.get(nextIndexValue).isAdded()
                && diffElements.get(nextIndexValue).getElement() instanceof CsmUnindent;
    }

    private int adjustIndentation(
            List<TextElement> indentation, NodeText nodeText, int nodeTextIndex, boolean followedByUnindent) {
        List<TextElement> indentationAdj =
                processIndentation(indentation, nodeText.getElements().subList(0, nodeTextIndex - 1));
        if (nodeTextIndex < nodeText.numberOfElements()
                && nodeText.getTextElement(nodeTextIndex).isToken(RBRACE)) {
            indentationAdj = indentationAdj.subList(
                    0,
                    indentationAdj.size()
                            - Math.min(IndentationConstants.STANDARD_INDENTATION_SIZE, indentationAdj.size()));
        } else if (followedByUnindent) {
            indentationAdj = indentationAdj.subList(
                    0, Math.max(0, indentationAdj.size() - IndentationConstants.STANDARD_INDENTATION_SIZE));
        }
        for (TextElement e : indentationAdj) {
            if ((nodeTextIndex < nodeText.numberOfElements())
                    && nodeText.getTextElement(nodeTextIndex).isSpaceOrTab()) {
                nodeTextIndex++;
            } else {
                nodeText.getElements().add(nodeTextIndex++, e);
            }
        }
        if (nodeTextIndex < 0) {
            throw new IllegalStateException();
        }
        return nodeTextIndex;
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
