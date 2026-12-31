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

import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Category;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Fact;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.*;
import org.junit.jupiter.api.Tag;
import org.junit.jupiter.api.Test;

/**
 * Compares the symbol solver with javac on the projects of the corpus, writes the report and fails
 * if the solver agrees with javac less than in the baseline.
 *
 * <p>This test is not part of the normal build: its sources are compiled only with the Maven profile
 * {@code JavacComparison}. See the README in {@code src/javac-comparison}.
 *
 * <p>System properties: {@code comparison.only} (project names, comma separated),
 * {@code comparison.reuse} (do not compute again the facts already in the output directory).
 */
@Tag("JavacComparison")
class JavacComparisonTest {

    /**
     * A known defect of the solver, to be brought to zero when it is fixed: a few answers, on jool
     * and on guava, depend on the identity hash codes of the objects involved, which change from
     * one run to the next, so the counts of a project move by a few units between two runs of the
     * same code. For example, the same expression of guava ({@code CollectCollectors.java:55}) has
     * the type {@code ImmutableSet<E>} in one run and {@code ImmutableCollection<E>} in another.
     */
    private static final int UNSTABLE_ANSWERS = 5;

    private static final Path ROOT = Paths.get("src/javac-comparison").toAbsolutePath();
    private static final Path WORK = ROOT.resolve("corpus/work");
    private static final Path BASELINE = ROOT.resolve("baseline.tsv");
    private static final Path OUT = Paths.get("target/javac-comparison").toAbsolutePath();

    @Test
    void solverAgreesWithJavacAtLeastAsMuchAsInTheBaseline() throws Exception {
        String onlyProperty = System.getProperty("comparison.only", "");
        Set<String> only = onlyProperty.isEmpty() ? null : new HashSet<>(Arrays.asList(onlyProperty.split(",")));
        boolean reuse = Boolean.getBoolean("comparison.reuse");
        Files.createDirectories(OUT);

        Comparison comparison = new Comparison();
        List<String> header = new ArrayList<>();
        header.add("JDK used for javac and to run JavaParser: " + System.getProperty("java.vendor") + " "
                + System.getProperty("java.version"));
        for (Corpus.Project project : Corpus.read(ROOT.resolve("corpus/projects.tsv"), WORK)) {
            if (only != null && !only.contains(project.name)) {
                continue;
            }
            project.prepare();
            Path javacFacts = OUT.resolve(project.name + ".javac.tsv");
            Path javaParserFacts = OUT.resolve(project.name + ".javaparser.tsv");
            if (!reuse || !Files.exists(javacFacts) || !Files.exists(javaParserFacts)) {
                System.err.println("== " + project.name);
                JavacExtract.run(javacFacts, project);
                JavaParserExtract.run(javaParserFacts, project);
            }
            comparison.add(project.name, javacFacts, javaParserFacts);
            header.add("`" + project.name + "` at `" + project.commit + "`, sources `"
                    + String.join(",", project.sourceRoots) + "`"
                    + (project.release.isEmpty() ? "" : ", javac with `--release " + project.release + "`"));
        }
        new Report(comparison, WORK).write(OUT, header, BASELINE);
        System.err.println("Report: " + OUT.resolve("REPORT.md"));

        // the baseline is the one of the default comparison
        if (Answer.CAPTURES_DISTINGUISHED) {
            return;
        }
        List<String> regressions = regressions(comparison);
        assertTrue(
                regressions.isEmpty(),
                "The solver agrees with javac less than in the baseline:\n" + String.join("\n", regressions) + "\nSee "
                        + OUT.resolve("REPORT.md"));
    }

    /** Per project and fact: fewer ok answers or more wrong answers than in the baseline. */
    private static List<String> regressions(Comparison comparison) throws Exception {
        Map<String, Integer> before = new HashMap<>();
        List<String> lines = Files.readAllLines(BASELINE, StandardCharsets.UTF_8);
        for (String line : lines.subList(1, lines.size())) {
            String[] p = line.split("\t");
            before.merge(p[0] + " " + p[1] + " " + p[3], Integer.parseInt(p[4]), Integer::sum);
        }
        List<String> result = new ArrayList<>();
        comparison.counts.forEach((project, byFact) -> {
            for (Fact fact : Fact.values()) {
                int ok = 0, wrong = 0;
                for (int[] c : byFact.getOrDefault(fact, Collections.emptyMap()).values()) {
                    ok += c[Category.OK.ordinal()];
                    wrong += c[Category.WRONG.ordinal()];
                }
                int okBefore = before.getOrDefault(project + " " + fact + " " + Category.OK.label, 0);
                int wrongBefore = before.getOrDefault(project + " " + fact + " " + Category.WRONG.label, 0);
                if (ok < okBefore - UNSTABLE_ANSWERS) {
                    result.add(project + " " + fact + ": ok was " + okBefore + ", is " + ok);
                }
                if (wrong > wrongBefore + UNSTABLE_ANSWERS) {
                    result.add(project + " " + fact + ": wrong was " + wrongBefore + ", is " + wrong);
                }
            }
        });
        return result;
    }
}
