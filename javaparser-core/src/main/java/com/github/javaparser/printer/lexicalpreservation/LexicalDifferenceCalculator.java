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

import com.github.javaparser.GeneratedJavaParserConstants;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.LambdaExpr;
import com.github.javaparser.ast.expr.TextBlockLiteralExpr;
import com.github.javaparser.ast.nodeTypes.NodeWithVariables;
import com.github.javaparser.ast.observer.ObservableProperty;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import com.github.javaparser.printer.SourcePrinter;
import com.github.javaparser.printer.Stringable;
import com.github.javaparser.printer.concretesyntaxmodel.*;
import com.github.javaparser.printer.lexicalpreservation.changes.*;
import com.github.javaparser.utils.LineSeparator;
import com.github.javaparser.utils.Utils;
import java.util.*;
import java.util.stream.Collectors;

class LexicalDifferenceCalculator {

    /**
     * The ConcreteSyntaxModel represents the general format. This model is a calculated version of the ConcreteSyntaxModel,
     * with no condition, no lists, just tokens and node children.
     */
    static class CalculatedSyntaxModel {

        final List<CsmElement> elements;

        CalculatedSyntaxModel(List<CsmElement> elements) {
            this.elements = elements;
        }

        public CalculatedSyntaxModel from(int index) {
            return new CalculatedSyntaxModel(new ArrayList<>(elements.subList(index, elements.size())));
        }

        @Override
        public String toString() {
            return "CalculatedSyntaxModel{" + "elements=" + elements + '}';
        }

        CalculatedSyntaxModel sub(int start, int end) {
            return new CalculatedSyntaxModel(elements.subList(start, end));
        }

        void removeIndentationElements() {
            elements.removeIf(el -> el instanceof CsmIndent || el instanceof CsmUnindent);
        }

        /**
         * Returns a copy of this model in which the elements of every {@link CsmMix} are expanded in place.
         * <p>
         * A mix only matters when two models are compared, to detect reshuffled annotations and modifiers
         * (see {@link DifferenceElementCalculator}). Printing a new node does not need it.
         */
        CalculatedSyntaxModel flatten() {
            List<CsmElement> flattened = new ArrayList<>(elements.size());
            flattenInto(elements, flattened);
            return new CalculatedSyntaxModel(flattened);
        }

        private static void flattenInto(List<CsmElement> source, List<CsmElement> target) {
            for (CsmElement element : source) {
                if (element instanceof CsmMix) {
                    flattenInto(((CsmMix) element).getElements(), target);
                } else {
                    target.add(element);
                }
            }
        }

        public int hashCode() {
            return elements.hashCode();
        }

        public boolean equals(Object other) {
            if (other == null) return false;
            if (!(other instanceof CalculatedSyntaxModel)) return false;
            return elements.equals(other);
        }
    }

    public static class CsmChild implements CsmElement {

        private final Node child;

        public Node getChild() {
            return child;
        }

        CsmChild(Node child) {
            this.child = child;
        }

        @Override
        public void prettyPrint(Node node, SourcePrinter printer) {
            throw new UnsupportedOperationException("The prettyPrint method is not supported or implemented");
        }

        /*
         * Verifies if the content of the {@code CsmElement} is the same as the provided {@code TextElement}
         */
        @Override
        public boolean isCorrespondingElement(TextElement textElement) {
            return (textElement instanceof ChildTextElement)
                    && ((ChildTextElement) textElement).getChild() == getChild();
        }

        @Override
        public String toString() {
            return "child(" + child.getClass().getSimpleName() + ")";
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (o == null || getClass() != o.getClass()) return false;
            CsmChild csmChild = (CsmChild) o;
            return child.equals(csmChild.child);
        }

        @Override
        public int hashCode() {
            return child.hashCode();
        }
    }

    /*
     * Returns the difference made by the removal of the element at the given index of the list.
     */
    List<DifferenceElement> calculateListRemovalDifference(
            ObservableProperty observableProperty, NodeList<?> nodeList, int index) {
        return calculateDifference(
                nodeList.getParentNodeForChildren(), new ListRemovalChange(observableProperty, index));
    }

    /*
     * Returns the difference made by the addition of a node at the given index of the list.
     */
    List<DifferenceElement> calculateListAdditionDifference(
            ObservableProperty observableProperty, NodeList<?> nodeList, int index, Node nodeAdded) {
        return calculateDifference(
                nodeList.getParentNodeForChildren(), new ListAdditionChange(observableProperty, index, nodeAdded));
    }

    /*
     * Returns the difference made by the replacement of the element at the given index of the list.
     */
    List<DifferenceElement> calculateListReplacementDifference(
            ObservableProperty observableProperty, NodeList<?> nodeList, int index, Node newValue) {
        return calculateDifference(
                nodeList.getParentNodeForChildren(), new ListReplacementChange(observableProperty, index, newValue));
    }

    /*
     * Returns the difference made by the new value of a property of the node.
     */
    List<DifferenceElement> calculatePropertyDifference(
            Node observedNode, ObservableProperty property, Object oldValue, Object newValue) {
        return calculateDifference(observedNode, new PropertyChange(property, oldValue, newValue));
    }

    /*
     * Returns the difference between the syntax models of the node before and after the change.
     */
    private List<DifferenceElement> calculateDifference(Node node, Change change) {
        CsmElement csm = ConcreteSyntaxModel.forClass(node.getClass());
        CalculatedSyntaxModel original = calculatedSyntaxModelForNode(csm, node);
        CalculatedSyntaxModel after = calculatedSyntaxModelAfterChange(csm, node, change);
        return new DifferenceElementCalculator().calculate(original, after);
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelForNode(CsmElement csm, Node node) {
        return calculatedSyntaxModelAfterChange(csm, node, new NoChange());
    }

    CalculatedSyntaxModel calculatedSyntaxModelForNode(Node node) {
        return calculatedSyntaxModelForNode(ConcreteSyntaxModel.forClass(node.getClass()), node);
    }

    /*
     * Returns the syntax model that the node will have once the change is applied.
     */
    private CalculatedSyntaxModel calculatedSyntaxModelAfterChange(CsmElement csm, Node node, Change change) {
        List<CsmElement> elements = new LinkedList<>();
        calculateElement(csm, node, elements, change);
        return new CalculatedSyntaxModel(elements);
    }

    /*
     * Adds to the elements what the given element of the concrete syntax model prints for the node.
     *
     * The change is not applied to the node yet, so a value must always be read through the change: it returns the new
     * value of the changed property, and the current value of the other properties.
     */
    private void calculateElement(CsmElement csm, Node node, List<CsmElement> elements, Change change) {
        if (csm instanceof CsmSequence) {
            ((CsmSequence) csm).getElements().forEach(e -> calculateElement(e, node, elements, change));
        } else if (csm instanceof CsmMix) {
            List<CsmElement> mixElements = new LinkedList<>();
            ((CsmMix) csm).getElements().forEach(e -> calculateElement(e, node, mixElements, change));
            elements.add(new CsmMix(mixElements));
        } else if (csm instanceof CsmConditional) {
            CsmConditional csmConditional = (CsmConditional) csm;
            boolean satisfied = change.evaluate(csmConditional, node);
            calculateElement(
                    satisfied ? csmConditional.getThenElement() : csmConditional.getElseElement(),
                    node,
                    elements,
                    change);
        } else if (csm instanceof CsmSingleReference) {
            calculateSingleReference((CsmSingleReference) csm, node, elements, change);
        } else if (csm instanceof CsmList) {
            calculateList((CsmList) csm, node, elements, change);
        } else if (csm instanceof CsmArrayBrackets) {
            calculateArrayBrackets((CsmArrayBrackets) csm, node, elements, change);
        } else if (csm instanceof CsmAttribute) {
            elements.add(attributeToken((CsmAttribute) csm, node, change));
        } else if (csm instanceof CsmString) {
            elements.add(stringToken((CsmString) csm, node, change));
        } else if (csm instanceof CsmChar) {
            Object value = change.getValue(((CsmChar) csm).getProperty(), node);
            elements.add(new CsmToken(GeneratedJavaParserConstants.CHARACTER_LITERAL, "'" + value + "'"));
        } else if (csm instanceof CsmToken) {
            elements.add(withLineSeparatorOf(node, (CsmToken) csm));
        } else if (csm instanceof CsmIndent || csm instanceof CsmUnindent || csm instanceof CsmChild) {
            elements.add(csm);
        } else if (csm instanceof CsmNone || csm instanceof CsmComment || csm instanceof CsmOrphanCommentsEnding) {
            // Nothing to do: the comments are not part of the calculated model
        } else {
            throw new UnsupportedOperationException(
                    "Not supported element type: " + csm.getClass().getSimpleName() + " " + csm);
        }
    }

    /*
     * Adds the node referenced by a property, if any.
     */
    private void calculateSingleReference(
            CsmSingleReference csmSingleReference, Node node, List<CsmElement> elements, Change change) {
        Node child = (Node) getValueOrNull(csmSingleReference.getProperty(), node, change);
        if (node instanceof LambdaExpr && child instanceof ExpressionStmt) {
            // Same edge-case as in DefaultPrettyPrinterVisitor.visit(LambdaExpr, Void)
            child = ((ExpressionStmt) child).getExpression();
        }
        if (child != null) {
            elements.add(new CsmChild(child));
        }
    }

    /*
     * Adds the nodes of a list, with their separators, between the delimiters of the list.
     */
    private void calculateList(CsmList csmList, Node node, List<CsmElement> elements, Change change) {
        NodeList<?> nodeList = (NodeList<?>) getValueOrNull(csmList.getProperty(), node, change);
        // A list can be missing, like the type arguments of a raw type
        int size = nodeList == null ? 0 : nodeList.size();
        // An empty list has no delimiters, except those already written in the source code, as in "@X()"
        if (size == 0 && !isWrittenWithoutElement(csmList, node)) {
            return;
        }
        calculateElement(csmList.getPreceeding(), node, elements, change);
        for (int i = 0; i < size; i++) {
            if (i != 0) {
                calculateElement(csmList.getSeparatorPre(), node, elements, change);
            }
            elements.add(new CsmChild(nodeList.get(i)));
            if (i != (size - 1)) {
                calculateElement(csmList.getSeparatorPost(), node, elements, change);
            }
        }
        calculateElement(csmList.getFollowing(), node, elements, change);
    }

    /*
     * Returns true if the list was already empty before the change, but its delimiters are written in the source code
     * of the node: for example the parentheses of "@X()". A line break or a space is not a delimiter to look for.
     */
    private boolean isWrittenWithoutElement(CsmList list, Node node) {
        CsmElement opening = list.getPreceeding();
        return opening instanceof CsmToken
                && !((CsmToken) opening).isWhiteSpace()
                && Utils.valueIsNullOrEmpty(list.getProperty().getRawValue(node))
                && NodeText.of(node)
                        .filter(text -> text.getElements().stream().anyMatch(opening::isCorrespondingElement))
                        .isPresent();
    }

    /*
     * Adds the brackets of an array, on the side of the name or of the type. They are derived from the type (or the
     * origin) the node has once the change is applied.
     */
    private void calculateArrayBrackets(
            CsmArrayBrackets csmArrayBrackets, Node node, List<CsmElement> elements, Change change) {
        if (csmArrayBrackets.isNameSide()) {
            int levels = CsmArrayBrackets.nameSideLevels(node, change.getValue(ObservableProperty.TYPE, node));
            for (int i = 0; i < levels; i++) {
                elements.add(new CsmToken(GeneratedJavaParserConstants.LBRACKET));
                elements.add(new CsmToken(GeneratedJavaParserConstants.RBRACKET));
            }
        } else if (CsmArrayBrackets.isTypeSide(change.getValue(ObservableProperty.ORIGIN, node))) {
            calculateElement(csmArrayBrackets.getTypeSideBrackets(), node, elements, change);
        }
    }

    /*
     * Returns the token of an attribute, such as an identifier, an operator or a number.
     */
    private CsmToken attributeToken(CsmAttribute csmAttribute, Node node, Change change) {
        Object value = change.getValue(csmAttribute.getProperty(), node);
        String text = value.toString();
        if (value instanceof Stringable) {
            text = ((Stringable) value).asString();
        }
        return new CsmToken(csmAttribute.getTokenType(node, value.toString(), text), text);
    }

    /*
     * Returns the token of a string literal or of a text block, with its quotes.
     */
    private CsmToken stringToken(CsmString csmString, Node node, Change change) {
        Object value = change.getValue(csmString.getProperty(), node);
        // FIXME: csm should be CsmTextBlock -- See also #2677
        if (node instanceof TextBlockLiteralExpr) {
            // Per https://openjdk.java.net/jeps/378#1--Line-terminators, any 'CRLF' and 'CR' are turned into 'LF'
            // before interpreting the text
            String eol = node.getLineEndingStyle().toString();
            return new CsmToken(GeneratedJavaParserConstants.TEXT_BLOCK_LITERAL, "\"\"\"" + eol + value + "\"\"\"");
        }
        return new CsmToken(GeneratedJavaParserConstants.STRING_LITERAL, "\"" + value + "\"");
    }

    /*
     * Returns the token to print for the specified node: an end of line token of the concrete syntax model uses the
     * system line separator, so it is replaced by the line separator of the source code of the node.
     */
    private CsmElement withLineSeparatorOf(Node node, CsmToken token) {
        if (!token.isNewLine()) {
            return token;
        }
        return CsmElement.newline(node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM));
    }

    /*
     * Returns the value of the property once the change is applied, or null if the node has no value.
     */
    private Object getValueOrNull(ObservableProperty property, Node node, Change change) {
        Object value = change.getValue(property, node);
        if (value instanceof Optional) {
            value = ((Optional<?>) value).orElse(null);
        }
        return value == null && property == ObservableProperty.MAXIMUM_COMMON_TYPE
                ? typeOfDifferentVariables(node, change)
                : value;
    }

    /*
     * Returns the type to write in front of the variables of a declaration when they have no common type before the
     * change. This is the case while their types are changed one after the other: between "int x, y;" and
     * "String x, y;", x is a String and y is still an int, which cannot be written in Java. A type always stays in the
     * text, so the next one takes its place, with the same spaces around it.
     */
    private Type typeOfDifferentVariables(Node declaration, Change change) {
        // The variables may have a common type again when one of them is removed or replaced
        List<Type> types = ((NodeList<?>) change.getValue(ObservableProperty.VARIABLES, declaration))
                .stream()
                        .map(variable -> ((VariableDeclarator) variable).getType())
                        .collect(Collectors.toList());
        Optional<Type> commonType =
                types.isEmpty() ? Optional.empty() : NodeWithVariables.calculateMaximumCommonType(types);
        return commonType.orElseGet(() -> writtenType(declaration));
    }

    /*
     * Returns the type written in the text of a declaration, or null when there is none: for example a declaration built
     * in code with variables of different types.
     */
    private Type writtenType(Node declaration) {
        return NodeText.of(declaration)
                .flatMap(text -> text.getElements().stream()
                        .filter(element -> element.isChildOfClass(Type.class))
                        .findFirst())
                .map(element -> (Type) ((ChildTextElement) element).getChild())
                .orElse(null);
    }

    /**
     * The token that spells out the given modifier.
     * <p>
     * The mapping is derived from {@link Modifier.Keyword#asString()} rather than hand-written, so a
     * keyword added to the language cannot be forgotten here. It was: {@code default}, {@code sealed}
     * and {@code non-sealed} all threw {@link UnsupportedOperationException}.
     */
    public static int toToken(Modifier modifier) {
        String expectedImage = "\"" + modifier.getKeyword().asString() + "\"";
        for (int i = 0; i < GeneratedJavaParserConstants.tokenImage.length; i++) {
            if (GeneratedJavaParserConstants.tokenImage[i].equals(expectedImage)) {
                return i;
            }
        }
        throw new UnsupportedOperationException(
                "Not supported keyword " + modifier.getKeyword().name());
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelAfterPropertyChange(
            Node node, ObservableProperty property, Object oldValue, Object newValue) {
        return calculatedSyntaxModelAfterPropertyChange(
                ConcreteSyntaxModel.forClass(node.getClass()), node, property, oldValue, newValue);
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelAfterPropertyChange(
            CsmElement csm, Node node, ObservableProperty property, Object oldValue, Object newValue) {
        return calculatedSyntaxModelAfterChange(csm, node, new PropertyChange(property, oldValue, newValue));
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelAfterListAddition(
            CsmElement csm, ObservableProperty observableProperty, NodeList<?> nodeList, int index, Node nodeAdded) {
        return calculatedSyntaxModelAfterChange(
                csm, nodeList.getParentNodeForChildren(), new ListAdditionChange(observableProperty, index, nodeAdded));
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelAfterListAddition(
            Node container, ObservableProperty observableProperty, int index, Node nodeAdded) {
        return calculatedSyntaxModelAfterChange(
                ConcreteSyntaxModel.forClass(container.getClass()),
                container,
                new ListAdditionChange(observableProperty, index, nodeAdded));
    }

    // Visible for testing
    CalculatedSyntaxModel calculatedSyntaxModelAfterListRemoval(
            Node container, ObservableProperty observableProperty, int index) {
        return calculatedSyntaxModelAfterChange(
                ConcreteSyntaxModel.forClass(container.getClass()),
                container,
                new ListRemovalChange(observableProperty, index));
    }
}
