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
            // The concrete syntax model does not describe the comments, so their tokens are replaced directly
            if (observedNode instanceof Comment && property == ObservableProperty.CONTENT) {
                changeContent((Comment) observedNode, (String) newValue);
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
                changeComment(observedNode, (Comment) oldValue, (Comment) newValue);
            }
            NodeText nodeText = getOrCreateNodeText(observedNode);
            if (nodeText == null) {
                throw new NullPointerException(observedNode.getClass().getSimpleName());
            }
            LEXICAL_DIFFERENCE_CALCULATOR.calculatePropertyChange(nodeText, observedNode, property, oldValue, newValue);
        }

        /*
         * Writes the change of the comment of a node: an addition when there is no old comment, a removal when there is
         * no new one, a replacement otherwise.
         */
        private void changeComment(Node node, Comment oldComment, Comment newComment) {
            if (oldComment == null) {
                addComment(node, newComment);
            } else if (newComment == null) {
                removeComment(node, oldComment);
            } else {
                replaceComment(node, oldComment, newComment);
            }
        }

        /*
         * Writes a comment on its own line in front of the node, with the indentation of the node. For example, a
         * comment added to the body of a method:
         *   void visit(final UnknownType n, final Void arg)
         *   //added comment
         *   {
         *   }
         */
        private void addComment(Node node, Comment comment) {
            NodeText nodeText = textAround(node);
            // A node without container has its comment at the beginning of its own text
            int index = node.getParentNode().isPresent() ? nodeText.findChild(node) : 0;
            CommentWriter.insert(
                    nodeText,
                    index,
                    comment,
                    indentationInFrontOf(index, nodeText),
                    node.getLineEndingStyleOrDefault(LineSeparator.SYSTEM));
        }

        /*
         * Removes a comment of a node, or an orphan comment that the node contains.
         */
        private void removeComment(Node node, Comment comment) {
            NodeText nodeText = textAround(node);
            // An orphan comment is in the text of the node that contains it
            if (comment.isOrphan()) {
                nodeText = getOrCreateNodeText(node);
            }
            nodeText = CommentFinder.findTextOfComment(comment, nodeText);
            Pair<Integer, Integer> indexAndCount = CommentFinder.getIndexAndCountOfCommentTokens(comment, nodeText);
            CommentWriter.remove(nodeText, indexAndCount.a, indexAndCount.b);
        }

        /*
         * Writes a comment in place of the old one.
         */
        private void replaceComment(Node node, Comment oldComment, Comment newComment) {
            NodeText nodeText = CommentFinder.findTextOfComment(oldComment, textAround(node));
            List<TokenTextElement> oldTokens = CommentFinder.findTokenTextElementForComment(oldComment, nodeText);
            // Only a Markdown comment may have several tokens
            if (oldTokens.isEmpty() || (oldTokens.size() > 1 && !oldComment.isMarkdownComment())) {
                throw new IllegalStateException("The matching comment to be replaced could not be found");
            }
            int index = indexOfFirst(oldTokens, nodeText);
            // A line comment would swallow the code that follows on the line, so it is written like an added one: in
            // front of the node, with an end of line
            if ((newComment.isLineComment() || newComment.isMarkdownComment())
                    && isFollowedByCode(index + oldTokens.size(), nodeText)) {
                removeComment(node, oldComment);
                addComment(node, newComment);
                return;
            }
            CommentWriter.replace(nodeText, index, oldTokens.size(), newComment, indentationInFrontOf(index, nodeText));
        }

        /*
         * Writes the new content of a comment in place of the old one, which the comment still has at this point: its
         * tokens are searched by their content.
         */
        private void changeContent(Comment comment, String newContent) {
            Node commentedNode = comment.getCommentedNode().orElse(null);
            // An orphan comment has a text of its own. Another comment is in the text of the container of its node.
            // A node without container, like a compilation unit, has its comment in its own text
            Node textOwner = commentedNode == null
                    ? comment
                    : commentedNode.getParentNode().orElse(commentedNode);
            // Without text yet, there is nothing to change: the comment will be written with its new content
            if (!isAvailableOn(textOwner)) {
                return;
            }
            NodeText nodeText = getOrCreateNodeText(textOwner);
            if (commentedNode != null) {
                nodeText = CommentFinder.findTextOfComment(comment, nodeText);
            }
            List<TokenTextElement> tokens = CommentFinder.findTokenTextElementForComment(comment, nodeText);
            if (tokens.isEmpty()) {
                return;
            }
            int index = indexOfFirst(tokens, nodeText);
            // The text of an orphan comment starts with the comment, so its indentation is in the text of its container
            List<TextElement> indentation =
                    commentedNode == null ? findIndentation(comment) : indentationInFrontOf(index, nodeText);
            // The copy has the range of the comment, so its tokens can be found again
            Comment newComment = comment.clone().setContent(newContent);
            CommentWriter.replace(nodeText, index, tokens.size(), newComment, indentation);
        }

        /*
         * Returns the text where the comment of a node is expected: the one of its container, or its own text when it
         * has no container.
         */
        private NodeText textAround(Node node) {
            return getOrCreateNodeText(node.getParentNode().orElse(node));
        }

        /*
         * Returns the index of the first of the given tokens. It is searched by identity, because other comments may
         * have equal tokens.
         */
        private int indexOfFirst(List<TokenTextElement> tokens, NodeText nodeText) {
            TokenTextElement firstToken = tokens.get(0);
            return nodeText.findElement(element -> element == firstToken);
        }

        /*
         * Returns the indentation of the line of the given index.
         */
        private List<TextElement> indentationInFrontOf(int index, NodeText nodeText) {
            return IndentationCalculator.computeFromPrecedingElements(
                    nodeText.getElements().subList(0, index));
        }

        /*
         * Returns true if the line continues from the given index with something other than spaces or tabs.
         */
        private boolean isFollowedByCode(int index, NodeText nodeText) {
            return nodeText.getElements().stream()
                    .skip(index)
                    .filter(element -> !element.isSpaceOrTab())
                    .findFirst()
                    .filter(element -> !element.isNewline())
                    .isPresent();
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
        CommentWriter.insert(containerText, index, comment, indentation, lineSeparator);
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
