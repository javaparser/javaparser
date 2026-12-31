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
package com.github.javaparser.symbolsolver.javaccomparison;

import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.sun.source.tree.Tree;
import java.io.BufferedReader;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

/**
 * Pairs the facts of JavaParser with the facts of javac and classifies every JavaParser answer.
 * Wrong answers and failures are never merged.
 */
final class Comparison {

    enum Category {
        /** Same normalised answer as javac. */
        OK("ok"),
        /** A different answer. */
        WRONG("wrong"),
        /** UnsolvedSymbolException. */
        UNSOLVED("unsolved"),
        /** Any other exception or error. */
        EXCEPTION("exception"),
        /** Not comparable. */
        NOT_COMPARABLE("n/a");

        final String label;

        Category(String label) {
            this.label = label;
        }
    }

    /** What was asked: the type of a node, the declaration behind a name, the target of a call. */
    enum Fact {
        TYPE,
        NAME,
        CALL
    }

    static final class Difference {
        final String project;
        final Fact fact;
        final Category category;
        final NodeFact node;
        final String javaParser;
        final String javac;
        /** How the answer differs, in a few words: "different overload", "raw type instead of parameterized type". */
        final String symptom;

        Difference(String project, Fact fact, Category category, NodeFact node, String javaParser, String javac) {
            this.project = project;
            this.fact = fact;
            this.category = category;
            this.node = node;
            this.javaParser = javaParser;
            this.javac = javac;
            this.symptom = symptom(fact, category, javaParser, javac);
        }

        /** Differences with the same key are the same kind of problem. */
        String clusterKey() {
            return fact + "\t" + category.label + "\t" + node.kind + "\t" + symptom;
        }
    }

    /** project -> fact -> kind of node -> counts indexed by Category.ordinal(). */
    final Map<String, Map<Fact, Map<String, int[]>>> counts = new LinkedHashMap<>();

    final List<Difference> differences = new ArrayList<>();
    /** Paired on the start position and the kind only: the two tools disagree on where the node ends. */
    final Map<String, Integer> pairedByStart = new TreeMap<>();
    /** More nodes than trees that can stand for them: the pairing of these is a guess. */
    final Map<String, Integer> pairedByGuess = new TreeMap<>();
    /** Nodes for which no kind of tree is expected, at a position where javac has several trees. */
    final Map<String, Integer> pairedWithOutermostOfSeveral = new TreeMap<>();
    /** Paired with a tree at the same position that is not of a kind expected for the node. */
    final Map<String, Integer> pairedWithAnotherKind = new TreeMap<>();
    /** Compared with the javac tree that contains them: javac has no tree of its own for these nodes. */
    final Map<String, Integer> pairedWithEnclosingTree = new TreeMap<>();

    /** The javac trees that can stand for a JavaParser node, in order of preference. */
    private static final Map<String, List<String>> PARTNERS = new HashMap<>();

    private static void partners(Class<?> node, Tree.Kind... kinds) {
        List<String> names = new ArrayList<>();
        for (Tree.Kind kind : kinds) {
            names.add(kind.name());
        }
        PARTNERS.put(node.getSimpleName(), names);
    }

    static {
        partners(MethodCallExpr.class, Tree.Kind.METHOD_INVOCATION);
        partners(ExplicitConstructorInvocationStmt.class, Tree.Kind.METHOD_INVOCATION);
        partners(ObjectCreationExpr.class, Tree.Kind.NEW_CLASS);
        partners(NameExpr.class, Tree.Kind.IDENTIFIER);
        partners(FieldAccessExpr.class, Tree.Kind.MEMBER_SELECT);
        partners(MethodReferenceExpr.class, Tree.Kind.MEMBER_REFERENCE);
        partners(LambdaExpr.class, Tree.Kind.LAMBDA_EXPRESSION);
        partners(
                ClassOrInterfaceType.class,
                Tree.Kind.PARAMETERIZED_TYPE,
                Tree.Kind.ANNOTATED_TYPE,
                Tree.Kind.IDENTIFIER,
                Tree.Kind.MEMBER_SELECT);
        partners(ArrayType.class, Tree.Kind.ARRAY_TYPE, Tree.Kind.ANNOTATED_TYPE);
        partners(PrimitiveType.class, Tree.Kind.PRIMITIVE_TYPE, Tree.Kind.ANNOTATED_TYPE);
        partners(CastExpr.class, Tree.Kind.TYPE_CAST);
        partners(ConditionalExpr.class, Tree.Kind.CONDITIONAL_EXPRESSION);
        partners(EnclosedExpr.class, Tree.Kind.PARENTHESIZED);
        partners(ArrayAccessExpr.class, Tree.Kind.ARRAY_ACCESS);
        partners(ArrayCreationExpr.class, Tree.Kind.NEW_ARRAY);
        partners(InstanceOfExpr.class, Tree.Kind.INSTANCE_OF);
    }

    private static final String NAME_EXPR = NameExpr.class.getSimpleName();
    private static final String FIELD_ACCESS_EXPR = FieldAccessExpr.class.getSimpleName();
    private static final String BINARY_EXPR = BinaryExpr.class.getSimpleName();
    private static final String STRING_LITERAL_EXPR = StringLiteralExpr.class.getSimpleName();
    private static final String ARRAY_INITIALIZER_EXPR = ArrayInitializerExpr.class.getSimpleName();
    /** Suffix of the names of the JavaParser classes for literals and of the javac kinds for literals. */
    private static final String JAVAPARSER_LITERAL = "LiteralExpr";

    private static final String JAVAC_LITERAL = "_LITERAL";

    void add(String project, Path javacFacts, Path javaParserFacts) throws IOException {
        Map<String, List<NodeFact>> javacByPosition = new HashMap<>();
        Map<String, List<NodeFact>> javacByFile = new HashMap<>();
        try (BufferedReader r = Files.newBufferedReader(javacFacts, StandardCharsets.UTF_8)) {
            for (String line = r.readLine(); line != null; line = r.readLine()) {
                NodeFact fact = NodeFact.parse(line);
                javacByPosition
                        .computeIfAbsent(fact.position(), k -> new ArrayList<>(1))
                        .add(fact);
                javacByFile.computeIfAbsent(fact.file, k -> new ArrayList<>()).add(fact);
            }
        }
        List<NodeFact> nodes = new ArrayList<>();
        try (BufferedReader r = Files.newBufferedReader(javaParserFacts, StandardCharsets.UTF_8)) {
            for (String line = r.readLine(); line != null; line = r.readLine()) {
                nodes.add(NodeFact.parse(line));
            }
        }
        // The nodes are in pre-order: going backwards, the nodes of the same kind already seen at the
        // same position are the ones nested in the node, as String[] in String[][].
        Map<String, Integer> seenAtPositionWithKind = new HashMap<>();
        int[] nestedTwins = new int[nodes.size()];
        for (int i = nodes.size() - 1; i >= 0; i--) {
            String positionAndKind = nodes.get(i).position() + nodes.get(i).kind;
            nestedTwins[i] = seenAtPositionWithKind.merge(positionAndKind, 1, Integer::sum) - 1;
        }
        for (int i = 0; i < nodes.size(); i++) {
            NodeFact fact = nodes.get(i);
            compare(
                    project,
                    fact,
                    nestedTwins[i],
                    javacByPosition.get(fact.position()),
                    javacByFile.getOrDefault(fact.file, Collections.emptyList()));
        }
    }

    /**
     * @param nestedTwins how many nodes of the same kind and at the same position are nested in the node
     */
    private void compare(
            String project, NodeFact node, int nestedTwins, List<NodeFact> samePosition, List<NodeFact> javacInFile) {
        List<NodeFact> exact = samePosition == null ? Collections.emptyList() : partners(node, samePosition);
        NodeFact javac;
        if (nestedTwins < exact.size()) {
            // with the same position, the nodes and the trees are paired from the innermost outwards
            javac = exact.get(exact.size() - 1 - nestedTwins);
        } else {
            // No tree of the expected kind has the same range, or not enough of them, but one may start there:
            // in "byte b[]" the array type of JavaParser is only "byte", as the primitive type, and the one of
            // javac is all of it.
            List<NodeFact> larger = partnersWithSameStart(node, javacInFile);
            int index = nestedTwins - exact.size();
            if (index < larger.size()) {
                javac = larger.get(index);
                pairedByStart.merge(node.kind, 1, Integer::sum);
            } else if (!exact.isEmpty() || !larger.isEmpty()) {
                // more nodes than trees: which tree stands for this node is a guess
                javac = larger.isEmpty() ? exact.get(0) : larger.get(larger.size() - 1);
                pairedByGuess.merge(node.kind, 1, Integer::sum);
            } else if (samePosition != null) {
                // javac trees at the same position and none of the expected kind: the outermost
                javac = samePosition.get(0);
                if (PARTNERS.containsKey(node.kind)) {
                    pairedWithAnotherKind.merge(node.kind + " with " + javac.kind, 1, Integer::sum);
                } else if (samePosition.size() > 1) {
                    pairedWithOutermostOfSeveral.merge(node.kind, 1, Integer::sum);
                }
            } else {
                String type = typeOfEnclosingTree(node, javacInFile);
                if (type == null) {
                    throw new IllegalStateException("No javac tree for the " + node.kind + " at " + node.location());
                }
                pairedWithEnclosingTree.merge(node.kind, 1, Integer::sum);
                if (!node.type.equals(Answer.NOT_ASKED)) {
                    record(project, Fact.TYPE, classify(node.type, type), node, node.type, type);
                }
                return;
            }
        }
        boolean isName = node.kind.equals(NAME_EXPR) || node.kind.equals(FIELD_ACCESS_EXPR);
        if (!node.type.equals(Answer.NOT_ASKED)) {
            Category c = classify(node.type, javac.type);
            // The name of a type in expression position (System in System.out) is not an expression:
            // javac gives the erased class, JavaParser the generic one. Only the class is compared.
            if (isName
                    && javac.declaration.startsWith(Answer.TYPE)
                    && stripTypeArguments(node.type).equals(stripTypeArguments(javac.type))) {
                c = Category.OK;
            }
            // the name of a package has no type
            if (isName && javac.declaration.equals(Answer.PACKAGE)) {
                c = Category.NOT_COMPARABLE;
            }
            record(project, Fact.TYPE, c, node, node.type, javac.type);
        }
        if (!node.declaration.equals(Answer.NOT_ASKED)) {
            Category c = classify(node.declaration, javac.declaration);
            record(project, isName ? Fact.NAME : Fact.CALL, c, node, node.declaration, javac.declaration);
        }
    }

    /**
     * Among the javac trees at the same position, those of the kind expected for this node, from the
     * outermost to the innermost.
     */
    private static List<NodeFact> partners(NodeFact node, List<NodeFact> samePosition) {
        for (String kind : PARTNERS.getOrDefault(node.kind, Collections.emptyList())) {
            // javac writes its trees in pre-order: with the same position, the last one is the innermost
            List<NodeFact> candidates = new ArrayList<>();
            for (NodeFact candidate : samePosition) {
                if (candidate.kind.equals(kind)) {
                    candidates.add(candidate);
                }
            }
            if (!candidates.isEmpty()) {
                return candidates;
            }
        }
        return Collections.emptyList();
    }

    /**
     * The javac trees of a kind expected for this node that start where the node starts and end after it,
     * from the smallest to the largest. Three known cases: the array type of a varargs parameter (javac
     * includes the dots), a cast applied to a method reference (JavaParser ends the cast before the "::")
     * and the array type of a variable with brackets after its name (javac includes the name and the
     * brackets: in "int a[][]" the two array types of JavaParser are both "int").
     */
    private static List<NodeFact> partnersWithSameStart(NodeFact node, List<NodeFact> javacInFile) {
        List<String> kinds = PARTNERS.getOrDefault(node.kind, Collections.emptyList());
        List<NodeFact> result = new ArrayList<>();
        for (NodeFact candidate : javacInFile) {
            if (candidate.range.begin.equals(node.range.begin)
                    && candidate.range.end.isAfter(node.range.end)
                    && kinds.contains(candidate.kind)) {
                result.add(candidate);
            }
        }
        // pre-order: with the same range, the innermost comes later, and it is the smaller one
        Collections.reverse(result);
        result.sort((a, b) -> a.range.end.compareTo(b.range.end));
        return result;
    }

    /**
     * javac has no tree of its own for some nodes. Their type is taken from the smallest javac tree
     * that contains them, in three cases where that type is certainly theirs too:
     * a literal folded into a larger literal ("-1", or "a" + "b"); a part of a string concatenation
     * that javac folded; the initializer of an array creation expression.
     *
     * @return the type, or null if none of the three cases applies
     */
    private static String typeOfEnclosingTree(NodeFact node, List<NodeFact> javacInFile) {
        NodeFact enclosing = null;
        for (NodeFact candidate : javacInFile) {
            if (candidate.range.contains(node.range)
                    && (enclosing == null || enclosing.range.contains(candidate.range))) {
                enclosing = candidate;
            }
        }
        if (enclosing == null || !Answer.isAnswer(enclosing.type)) {
            return null;
        }
        boolean literal = node.kind.endsWith(JAVAPARSER_LITERAL);
        if (enclosing.kind.endsWith(JAVAC_LITERAL) && (literal || node.kind.equals(BINARY_EXPR))) {
            return enclosing.type;
        }
        boolean partOfConcatenation = node.kind.equals(STRING_LITERAL_EXPR) || node.has(NodeFact.STRING_CONCATENATION);
        if (enclosing.kind.equals(Tree.Kind.PLUS.name())
                && enclosing.type.equals(Answer.STRING)
                && partOfConcatenation) {
            return Answer.STRING;
        }
        if (enclosing.kind.equals(Tree.Kind.NEW_ARRAY.name()) && node.kind.equals(ARRAY_INITIALIZER_EXPR)) {
            return enclosing.type;
        }
        return null;
    }

    private void record(String project, Fact fact, Category c, NodeFact node, String javaParser, String javac) {
        count(project, fact, node.kind, c);
        if (c == Category.OK || c == Category.NOT_COMPARABLE) {
            return;
        }
        differences.add(new Difference(project, fact, c, node, javaParser, javac));
    }

    private void count(String project, Fact fact, String kind, Category c) {
        counts.computeIfAbsent(project, k -> new EnumMap<>(Fact.class))
                .computeIfAbsent(fact, k -> new TreeMap<>())
                .computeIfAbsent(kind, k -> new int[Category.values().length])[c.ordinal()]++;
    }

    static Category classify(String javaParser, String javac) {
        if (!Answer.isAnswer(javac)) {
            return Category.NOT_COMPARABLE;
        }
        if (javaParser.equals(Answer.UNSOLVED)) {
            return Category.UNSOLVED;
        }
        if (javaParser.startsWith(Answer.EXCEPTION)) {
            return Category.EXCEPTION;
        }
        if (javaParser.equals(javac)) {
            return Category.OK;
        }
        return Category.WRONG;
    }

    /** "F owner#name" or "M owner#name(...)": what follows the owner. */
    private static String member(String declaration) {
        return declaration.substring(declaration.indexOf(Answer.MEMBER) + 1);
    }

    /** A short description of how an answer differs: differences with the same symptom form a cluster. */
    static String symptom(Fact fact, Category c, String javaParser, String javac) {
        switch (c) {
            case EXCEPTION:
                return javaParser.substring(Answer.EXCEPTION.length());
            case UNSOLVED:
                return "UnsolvedSymbolException";
            case WRONG:
                break;
            default:
                return "";
        }
        if (fact == Fact.TYPE) {
            if (javaParser.contains(Answer.INFERENCE_VARIABLE)) {
                return "inference variable in the result";
            }
            if (javac.replace(Answer.CAPTURE, "").equals(javaParser)) {
                return "type not captured";
            }
            if (stripTypeArguments(javaParser).equals(stripTypeArguments(javac))) {
                boolean raw = !javaParser.contains("<") && javac.contains("<");
                return raw ? "raw type instead of parameterized type" : "type arguments differ";
            }
            // JavaParser has no capture conversion: where javac has a captured type or a type derived
            // from one, it gives the wildcard, or the bound of the wildcard
            String notCaptured = javac.replace(Answer.CAPTURE, "");
            if (stripTypeArguments(upperBound(javaParser)).equals(stripTypeArguments(upperBound(notCaptured)))) {
                boolean bound = !javaParser.startsWith(Answer.UNBOUNDED_WILDCARD)
                        && notCaptured.startsWith(Answer.UNBOUNDED_WILDCARD);
                return bound ? "bound instead of the captured type" : "wildcard instead of its bound";
            }
            if (javaParser.matches("[A-Z][A-Za-z0-9_]*(\\[\\])*")) {
                return "type variable not substituted";
            }
            if (javaParser.replace(Answer.ARRAY, "").equals(javac.replace(Answer.ARRAY, ""))) {
                return "array dimensions differ";
            }
            if (isPrimitive(javaParser) != isPrimitive(javac)) {
                return "primitive versus reference type";
            }
            if (javaParser.contains(Answer.ANONYMOUS_CLASS)) {
                return "anonymous class type";
            }
            return "different type";
        }
        if (fact == Fact.CALL && javaParser.startsWith(Answer.METHOD) && javac.startsWith(Answer.METHOD)) {
            String signature1 = member(javaParser), signature2 = member(javac);
            if (signature1.equals(signature2)) {
                return "same signature, different declaring type";
            }
            String name1 = signature1.substring(0, signature1.indexOf('(')),
                    name2 = signature2.substring(0, signature2.indexOf('('));
            return name1.equals(name2) ? "different overload" : "different method";
        }
        if (javaParser.startsWith(Answer.FIELD)
                && javac.startsWith(Answer.FIELD)
                && member(javaParser).equals(member(javac))) {
            return "same field, different declaring type";
        }
        return "different declaration";
    }

    private static final Set<String> PRIMITIVES =
            new HashSet<>(Arrays.asList("boolean", "byte", "short", "int", "long", "char", "float", "double"));

    private static boolean isPrimitive(String type) {
        return PRIMITIVES.contains(type);
    }

    static String upperBound(String type) {
        if (type.equals(Answer.UNBOUNDED_WILDCARD) || type.startsWith(Answer.SUPER_WILDCARD)) {
            return Answer.OBJECT;
        }
        if (type.startsWith(Answer.EXTENDS_WILDCARD)) {
            return type.substring(Answer.EXTENDS_WILDCARD.length());
        }
        return type;
    }

    static String stripTypeArguments(String type) {
        StringBuilder sb = new StringBuilder();
        int depth = 0;
        for (int i = 0; i < type.length(); i++) {
            char ch = type.charAt(i);
            if (ch == '<') {
                depth++;
            } else if (ch == '>') {
                depth--;
            } else if (depth == 0) {
                sb.append(ch);
            }
        }
        return sb.toString();
    }
}
