/*
 * Copyright (C) 2013-2026 The JavaParser Team.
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

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Category;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Difference;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Fact;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Tag;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Tests of the comparison itself, on small sources for which the answers are known: that it pairs the right
 * node with the right tree, and that it notices an answer that is made wrong on purpose.
 */
@Tag("JavacComparison")
class ComparatorTest {

    private static final String PROJECT = "sample";
    private static final String NAME_EXPR = "NameExpr";
    private static final String METHOD_CALL_EXPR = "MethodCallExpr";
    private static final String ARRAY_TYPE = "ArrayType";

    @TempDir
    Path directory;

    @Test
    void theSolverAndJavacAgreeOnASimpleClass() throws Exception {
        Comparison comparison = compare("class A {", "    int twice(int n) {", "        return n + n;", "    }", "}");

        assertEquals(0, comparison.differences.size(), describe(comparison));
        assertEquals(2, count(comparison, Fact.NAME, Category.OK));
        // int, int, n, n, n + n
        assertEquals(5, count(comparison, Fact.TYPE, Category.OK));
    }

    @Test
    void arrayTypesWithTheBracketsAfterTheNameArePairedEachWithItsOwnTree() throws Exception {
        Comparison comparison = compare("class A {", "    int a[][];", "    int[] b[];", "    int c[];", "}");

        assertEquals(0, comparison.differences.size(), describe(comparison));
        assertEquals(5, count(comparison, Fact.TYPE, ARRAY_TYPE, Category.OK));
    }

    @Test
    void chainedCallsArePairedEachWithItsOwnInvocation() throws Exception {
        Comparison comparison = compare(
                "class A {",
                "    String m(StringBuilder b) {",
                "        return b.append(1).reverse().toString();",
                "    }",
                "}");

        assertEquals(0, comparison.differences.size(), describe(comparison));
        assertEquals(3, count(comparison, Fact.CALL, METHOD_CALL_EXPR, Category.OK));
        List<String> calls = facts(javaParserFacts(), fact -> fact.kind.equals(METHOD_CALL_EXPR)).stream()
                .map(fact -> fact.declaration)
                .collect(Collectors.toList());
        assertEquals(3, calls.stream().distinct().count(), calls.toString());
    }

    @Test
    void variablesWithTheSameNameOnOneLineAreDifferentDeclarations() throws Exception {
        Comparison comparison = compare(
                "import java.util.function.IntUnaryOperator;",
                "class A {",
                "    IntUnaryOperator a = x -> x, b = x -> x;",
                "}");

        assertEquals(0, comparison.differences.size(), describe(comparison));
        List<NodeFact> uses = facts(javaParserFacts(), fact -> fact.kind.equals(NAME_EXPR));
        assertEquals(2, uses.size());
        assertNotEquals(uses.get(0).declaration, uses.get(1).declaration);
    }

    @Test
    void aNameResolvedToAVariableWithTheSameNameInAnotherBlockIsWrong() throws Exception {
        write(
                "class A {",
                "    void m() {",
                "        {",
                "            int number = 1;",
                "            consume(number);",
                "        }",
                "        {",
                "            int number = 2;",
                "            consume(number);",
                "        }",
                "    }",
                "    void consume(int n) {}",
                "}");
        extract();
        List<NodeFact> uses = facts(javaParserFacts(), fact -> fact.kind.equals(NAME_EXPR));
        assertEquals(2, uses.size());
        String first = uses.get(0).declaration;

        // the second use now refers to the first variable
        mutate(fact -> fact.kind.equals(NAME_EXPR) && fact.range.equals(uses.get(1).range), fact -> withDeclaration(fact, first));
        Comparison comparison = comparison();

        assertEquals(1, comparison.differences.size(), describe(comparison));
        Difference difference = comparison.differences.get(0);
        assertEquals(Fact.NAME, difference.fact);
        assertEquals(Category.WRONG, difference.category);
    }

    @Test
    void aCallResolvedToAnotherOverloadIsWrong() throws Exception {
        write(
                "class A {",
                "    void m() {",
                "        consume(1);",
                "    }",
                "    void consume(int n) {}",
                "    void consume(long n) {}",
                "}");
        extract();
        assertEquals(0, comparison().differences.size());

        mutate(
                fact -> fact.kind.equals(METHOD_CALL_EXPR),
                fact -> withDeclaration(fact, fact.declaration.replace("(int)", "(long)")));
        Comparison comparison = comparison();

        assertEquals(1, comparison.differences.size(), describe(comparison));
        assertEquals(Fact.CALL, comparison.differences.get(0).fact);
        assertEquals("different overload", comparison.differences.get(0).symptom);
    }

    @Test
    void aTypeThatDiffersOnlyInATypeArgumentIsWrong() throws Exception {
        write("import java.util.List;", "class A {", "    Object m(List<String> list) {", "        return list;", "    }", "}");
        extract();
        assertEquals(0, comparison().differences.size());

        mutate(
                fact -> fact.kind.equals(NAME_EXPR),
                fact -> new NodeFact(
                        fact.file,
                        fact.range,
                        fact.kind,
                        fact.type.replace("java.lang.String", "java.lang.Integer"),
                        fact.declaration,
                        fact.flags));
        Comparison comparison = comparison();

        assertEquals(1, comparison.differences.size(), describe(comparison));
        assertEquals(Fact.TYPE, comparison.differences.get(0).fact);
        assertEquals("type arguments differ", comparison.differences.get(0).symptom);
    }

    @Test
    void aWildcardWhereJavacHasACapturedTypeHasItsOwnSymptom() {
        assertEquals(
                "type not captured",
                Comparison.symptom(
                        Fact.TYPE,
                        Category.WRONG,
                        "? extends java.lang.Number",
                        Answer.CAPTURE + "? extends java.lang.Number"));
    }

    @Test
    void theBoundWhereJavacHasACapturedTypeHasItsOwnSymptom() {
        assertEquals(
                "bound instead of the captured type",
                Comparison.symptom(Fact.TYPE, Category.WRONG, "T1", "? extends T1"));
        assertEquals(
                "wildcard instead of its bound",
                Comparison.symptom(Fact.TYPE, Category.WRONG, "? extends java.lang.Number", "java.lang.Number"));
    }

    @Test
    void theNameOfALocalClassIsWrittenInTheSameWayOnTheTwoSides() throws Exception {
        Comparison comparison = compare(
                "class A {",
                "    int m() {",
                "        class L {",
                "            static final int F = 1;",
                "        }",
                "        return L.F;",
                "    }",
                "}");

        assertEquals(0, comparison.differences.size(), describe(comparison));
        // L, in L.F
        assertEquals(1, count(comparison, Fact.NAME, "NameExpr", Category.OK));
    }

    @Test
    void anErrorOfJavacStopsTheComparison() throws Exception {
        write("class A {", "    int m() {", "        return missing;", "    }", "}");

        IllegalStateException e = assertThrows(IllegalStateException.class, this::extract);
        assertTrue(e.getMessage().contains("javac reports 1 errors"), e.getMessage());
    }

    @Test
    void aFileThatJavaParserCannotParseStopsTheComparison() throws Exception {
        write("class A {", "    int m() {", "        return 1 +;", "    }", "}");

        assertThrows(
                IllegalStateException.class,
                () -> JavaParserExtract.run(javaParserFacts(), project()));
    }

    private Comparison compare(String... lines) throws Exception {
        write(lines);
        extract();
        return comparison();
    }

    private void write(String... lines) throws IOException {
        Files.createDirectories(directory.resolve("src"));
        Files.write(directory.resolve("src/A.java"), String.join("\n", lines).getBytes(StandardCharsets.UTF_8));
        Files.write(directory.resolve("classpath"), new byte[0]);
    }

    private Corpus.Project project() {
        return new Corpus.Project(PROJECT, directory.resolve("src"), directory.resolve("classpath"));
    }

    private Path javacFacts() {
        return directory.resolve("javac.tsv");
    }

    private Path javaParserFacts() {
        return directory.resolve("javaparser.tsv");
    }

    private void extract() throws Exception {
        JavacExtract.run(javacFacts(), project());
        JavaParserExtract.run(javaParserFacts(), project());
    }

    private Comparison comparison() throws IOException {
        Comparison comparison = new Comparison();
        comparison.add(PROJECT, javacFacts(), javaParserFacts());
        return comparison;
    }

    private static List<NodeFact> facts(Path file, Predicate<NodeFact> filter) throws IOException {
        List<NodeFact> facts = new ArrayList<>();
        for (String line : Files.readAllLines(file, StandardCharsets.UTF_8)) {
            NodeFact fact = NodeFact.parse(line);
            if (filter.test(fact)) {
                facts.add(fact);
            }
        }
        return facts;
    }

    /** Rewrites the answers of JavaParser, changing those that the filter accepts. */
    private void mutate(Predicate<NodeFact> filter, Function<NodeFact, NodeFact> change) throws IOException {
        List<String> lines = new ArrayList<>();
        for (NodeFact fact : facts(javaParserFacts(), fact -> true)) {
            lines.add((filter.test(fact) ? change.apply(fact) : fact).toLine());
        }
        Files.write(javaParserFacts(), lines, StandardCharsets.UTF_8);
    }

    private static NodeFact withDeclaration(NodeFact fact, String declaration) {
        return new NodeFact(fact.file, fact.range, fact.kind, fact.type, declaration, fact.flags);
    }

    private static int count(Comparison comparison, Fact fact, Category category) {
        return count(comparison, fact, null, category);
    }

    private static int count(Comparison comparison, Fact fact, String kind, Category category) {
        int total = 0;
        Map<String, int[]> byKind = comparison.counts.get(PROJECT).get(fact);
        for (Map.Entry<String, int[]> entry : byKind.entrySet()) {
            if (kind == null || kind.equals(entry.getKey())) {
                total += entry.getValue()[category.ordinal()];
            }
        }
        return total;
    }

    private static String describe(Comparison comparison) {
        return comparison.differences.stream()
                .map(d -> d.fact + " " + d.node.kind + " at " + d.node.range + ": JavaParser " + d.javaParser
                        + ", javac " + d.javac)
                .collect(Collectors.joining("\n"));
    }
}
