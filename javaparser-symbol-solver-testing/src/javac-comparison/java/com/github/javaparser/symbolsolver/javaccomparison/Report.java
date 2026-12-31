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

import com.github.javaparser.Position;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Category;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Difference;
import com.github.javaparser.symbolsolver.javaccomparison.Comparison.Fact;
import java.io.IOException;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

/**
 * Writes REPORT.md (summary and worklist), differences.tsv (every difference), summary.tsv (all
 * counts).
 */
final class Report {

    private static final int EXAMPLES_PER_CLUSTER = 3;
    private static final int SNIPPET_LENGTH = 140;

    private final Comparison comparison;
    private final Path corpusWork;
    private final Map<String, List<String>> sources = new HashMap<>();

    Report(Comparison comparison, Path corpusWork) {
        this.comparison = comparison;
        this.corpusWork = corpusWork;
    }

    static final class Cluster {
        String id;
        Fact fact;
        Category category;
        String node;
        String symptom;
        int count;
        int inLambda;
        final Map<String, Integer> perProject = new TreeMap<>();
        final List<Difference> examples = new ArrayList<>();
    }

    List<Cluster> clusters() {
        Map<String, Cluster> byKey = new LinkedHashMap<>();
        List<Difference> sorted = new ArrayList<>(comparison.differences);
        sorted.sort(Comparator.comparing((Difference d) -> d.node.file).thenComparing(d -> d.node.range.begin));
        for (Difference d : sorted) {
            Cluster c = byKey.computeIfAbsent(d.clusterKey(), k -> new Cluster());
            c.fact = d.fact;
            c.category = d.category;
            c.node = d.node.kind;
            c.symptom = d.symptom;
            c.count++;
            if (d.node.has(NodeFact.IN_LAMBDA)) {
                c.inLambda++;
            }
            c.perProject.merge(d.project, 1, Integer::sum);
            // examples: at most one per file, so that they are not all the same line repeated
            boolean sameFile = c.examples.stream().anyMatch(e -> e.node.file.equals(d.node.file));
            if (c.examples.size() < EXAMPLES_PER_CLUSTER && !sameFile) {
                c.examples.add(d);
            }
        }
        List<Cluster> result = new ArrayList<>(byKey.values());
        // wrong answers first, then failures; larger clusters first
        result.sort(Comparator.comparingInt((Cluster c) -> severity(c.category))
                .thenComparingInt(c -> -c.count)
                .thenComparing(c -> c.node)
                .thenComparing(c -> c.symptom));
        Map<String, Integer> sequence = new HashMap<>();
        for (Cluster c : result) {
            String prefix = c.fact.name().charAt(0) + "-"
                    + c.category.label.substring(0, 2).toUpperCase(Locale.ROOT);
            c.id = prefix + "-" + String.format("%03d", sequence.merge(prefix, 1, Integer::sum));
        }
        return result;
    }

    private static int severity(Category c) {
        switch (c) {
            case WRONG:
                return 0;
            case EXCEPTION:
                return 1;
            case UNSOLVED:
                return 2;
            default:
                return 3;
        }
    }

    void write(Path outDir, List<String> header, Path baseline) throws IOException {
        List<Cluster> clusters = clusters();
        Map<String, String> clusterIds = new HashMap<>();
        for (Cluster c : clusters) {
            clusterIds.put(c.fact + "\t" + c.category.label + "\t" + c.node + "\t" + c.symptom, c.id);
        }

        try (PrintWriter w =
                new PrintWriter(Files.newBufferedWriter(outDir.resolve("differences.tsv"), StandardCharsets.UTF_8))) {
            w.println("cluster\tproject\tfact\tcategory\tnode\tin_lambda\tlocation\tjavaparser\tjavac");
            for (Difference d : comparison.differences) {
                w.println(clusterIds.get(d.clusterKey()) + "\t" + d.project + "\t" + d.fact + "\t" + d.category.label
                        + "\t"
                        + d.node.kind + "\t" + (d.node.has(NodeFact.IN_LAMBDA) ? "yes" : "no") + "\t" + location(d.node)
                        + "\t"
                        + d.javaParser + "\t" + d.javac);
            }
        }

        Map<String, Integer> summary = summary();
        try (PrintWriter w =
                new PrintWriter(Files.newBufferedWriter(outDir.resolve("summary.tsv"), StandardCharsets.UTF_8))) {
            w.println("project\tfact\tnode\tcategory\tcount");
            for (Map.Entry<String, Integer> e : summary.entrySet()) {
                w.println(e.getKey() + "\t" + e.getValue());
            }
        }

        try (PrintWriter w =
                new PrintWriter(Files.newBufferedWriter(outDir.resolve("REPORT.md"), StandardCharsets.UTF_8))) {
            w.println("# Symbol solver compared with javac");
            w.println();
            for (String h : header) {
                w.println("- " + h);
            }
            w.println();
            w.println("Categories: **ok** same answer as javac; **wrong** a different answer; **unsolved** "
                    + "`UnsolvedSymbolException`; **exception** any other exception or error; **n/a** not comparable. "
                    + "**errors** is wrong + unsolved + exception. Percentages exclude n/a.");
            w.println();
            w.println("## Summary by project");
            w.println();
            tableHeader(w, "project | fact");
            for (String project : comparison.counts.keySet()) {
                for (Fact fact : Fact.values()) {
                    tableRow(w, project + " | " + fact.name().toLowerCase(Locale.ROOT), total(project, fact, null));
                }
            }
            w.println();
            w.println(
                    "How the nodes of JavaParser were paired with the trees of javac, when no tree has the same position:");
            w.println();
            w.println("- same start and kind, different end: " + comparison.pairedByStart);
            w.println("- more nodes than trees that can stand for them, paired by guess: " + comparison.pairedByGuess);
            w.println("- same position, a tree of a kind that is not expected for the node: "
                    + comparison.pairedWithAnotherKind);
            w.println("- same position as several trees, no kind expected for the node, paired with the outermost: "
                    + comparison.pairedWithOutermostOfSeveral);
            w.println("- no javac tree of their own, compared with the tree that contains them: "
                    + comparison.pairedWithEnclosingTree);
            for (Fact fact : Fact.values()) {
                w.println();
                w.println("## " + title(fact) + ", by construct (all projects)");
                w.println();
                tableHeader(w, "construct");
                Set<String> nodes = new TreeSet<>();
                comparison
                        .counts
                        .values()
                        .forEach(m -> nodes.addAll(
                                m.getOrDefault(fact, Collections.emptyMap()).keySet()));
                List<String> ordered = new ArrayList<>(nodes);
                ordered.sort(Comparator.comparingInt((String n) -> -comparable(total(null, fact, n))));
                for (String node : ordered) {
                    tableRow(w, "`" + node + "`", total(null, fact, node));
                }
            }
            if (baseline != null) {
                writeDelta(w, summary, baseline);
            }
            w.println();
            w.println("## Worklist");
            w.println();
            w.println(
                    "Every difference belongs to one cluster: same fact, category, construct and symptom. Wrong answers come "
                            + "first, then exceptions, then unsolved symbols. `differences.tsv` lists every case "
                            + "with its cluster id.");
            w.println();
            w.println("| id | fact | category | construct | symptom | cases | nested in a lambda | per project |");
            w.println("|---|---|---|---|---|---:|---:|---|");
            for (Cluster c : clusters) {
                w.println("| " + c.id + " | " + c.fact.name().toLowerCase(Locale.ROOT) + " | " + c.category.label
                        + " | `" + c.node + "` | " + escape(c.symptom) + " | " + c.count + " | " + c.inLambda + " | "
                        + c.perProject + " |");
            }
            w.println();
            w.println("## Examples");
            for (Cluster c : clusters) {
                w.println();
                w.println("### " + c.id + ": " + c.fact.name().toLowerCase(Locale.ROOT) + ", " + c.category.label
                        + ", `" + c.node + "`, " + escape(c.symptom) + " (" + c.count + ")");
                w.println();
                for (Difference d : c.examples) {
                    w.println("- `" + location(d.node) + "`");
                    w.println("  - source: `" + escapeCode(snippet(d.node)) + "`");
                    w.println("  - JavaParser: `" + escapeCode(d.javaParser) + "`");
                    w.println("  - javac: `" + escapeCode(d.javac) + "`");
                }
            }
        }
    }

    private Map<String, Integer> summary() {
        Map<String, Integer> result = new TreeMap<>();
        comparison.counts.forEach((project, byFact) -> byFact.forEach((fact, byNode) -> byNode.forEach((node, c) -> {
            for (Category cat : Category.values()) {
                if (c[cat.ordinal()] > 0) {
                    result.put(project + "\t" + fact + "\t" + node + "\t" + cat.label, c[cat.ordinal()]);
                }
            }
        })));
        return result;
    }

    /** Changes against a summary.tsv written by an earlier run: this is how a fix shows its effect. */
    private void writeDelta(PrintWriter w, Map<String, Integer> now, Path baseline) throws IOException {
        Map<String, Integer> before = new TreeMap<>();
        List<String> lines = Files.readAllLines(baseline, StandardCharsets.UTF_8);
        for (String line : lines.subList(1, lines.size())) {
            int i = line.lastIndexOf('\t');
            before.put(line.substring(0, i), Integer.parseInt(line.substring(i + 1)));
        }
        Set<String> keys = new TreeSet<>(before.keySet());
        keys.addAll(now.keySet());
        w.println();
        w.println("## Changes against the baseline");
        w.println();
        w.println("Baseline: `" + baseline + "`.");
        w.println();
        int changed = 0;
        StringBuilder rows = new StringBuilder();
        for (String key : keys) {
            int a = before.getOrDefault(key, 0), b = now.getOrDefault(key, 0);
            if (a == b) {
                continue;
            }
            changed++;
            rows.append("| ")
                    .append(key.replace("\t", " | "))
                    .append(" | ")
                    .append(a)
                    .append(" | ")
                    .append(b)
                    .append(" | ")
                    .append(b - a > 0 ? "+" : "")
                    .append(b - a)
                    .append(" |\n");
        }
        if (changed == 0) {
            w.println("No change.");
            return;
        }
        w.println("| project | fact | construct | category | before | now | change |");
        w.println("|---|---|---|---|---:|---:|---:|");
        w.print(rows);
    }

    private int[] total(String project, Fact fact, String node) {
        int[] sum = new int[Category.values().length];
        comparison.counts.forEach((p, byFact) -> {
            if (project != null && !project.equals(p)) {
                return;
            }
            byFact.getOrDefault(fact, Collections.emptyMap()).forEach((n, c) -> {
                if (node != null && !node.equals(n)) {
                    return;
                }
                for (int i = 0; i < sum.length; i++) {
                    sum[i] += c[i];
                }
            });
        });
        return sum;
    }

    private static int comparable(int[] c) {
        int sum = 0;
        for (Category cat : Category.values()) {
            if (cat != Category.NOT_COMPARABLE) {
                sum += c[cat.ordinal()];
            }
        }
        return sum;
    }

    private static void tableHeader(PrintWriter w, String first) {
        StringBuilder sb = new StringBuilder("| " + first + " |");
        StringBuilder sep = new StringBuilder("|---|" + (first.contains("|") ? "---|" : ""));
        for (Category c : Category.values()) {
            sb.append(' ').append(c.label).append(" |");
            sep.append("---:|");
        }
        w.println(sb + " errors | comparable | % ok | % errors |");
        w.println(sep + "---:|---:|---:|---:|");
    }

    private static void tableRow(PrintWriter w, String first, int[] c) {
        int comparable = comparable(c);
        StringBuilder sb = new StringBuilder("| " + first + " |");
        for (Category cat : Category.values()) {
            sb.append(' ').append(c[cat.ordinal()]).append(" |");
        }
        int errors = c[Category.WRONG.ordinal()] + c[Category.UNSOLVED.ordinal()] + c[Category.EXCEPTION.ordinal()];
        sb.append(' ')
                .append(errors)
                .append(" | ")
                .append(comparable)
                .append(" | ")
                .append(percent(c[Category.OK.ordinal()], comparable))
                .append(" | ")
                .append(percent(errors, comparable))
                .append(" |");
        w.println(sb);
    }

    private static String percent(int value, int total) {
        return total == 0 ? "-" : String.format(Locale.ROOT, "%.1f", 100.0 * value / total);
    }

    private static String title(Fact fact) {
        switch (fact) {
            case TYPE:
                return "Type of the expression or type node";
            case NAME:
                return "Declaration behind a name";
            default:
                return "Method or constructor of a call";
        }
    }

    /** Relative to the corpus and with '/' on every platform, so that reports can be compared. */
    private String location(NodeFact d) {
        Path file = java.nio.file.Paths.get(d.file);
        String shown = file.startsWith(corpusWork)
                ? corpusWork.relativize(file).toString().replace('\\', '/')
                : d.file;
        return shown + ":" + d.range.begin.line + ":" + d.range.begin.column;
    }

    private String snippet(NodeFact d) {
        List<String> lines = sources.computeIfAbsent(d.file, f -> {
            try {
                return Files.readAllLines(java.nio.file.Paths.get(f), StandardCharsets.UTF_8);
            } catch (IOException | RuntimeException e) {
                return Collections.emptyList();
            }
        });
        Position begin = d.range.begin, end = d.range.end;
        if (begin.line > lines.size()) {
            return "?";
        }
        String line = lines.get(begin.line - 1);
        String text;
        if (begin.line == end.line && end.column <= line.length()) {
            text = line.substring(begin.column - 1, end.column);
        } else {
            text = line.substring(Math.min(begin.column - 1, line.length())).trim() + " ...";
        }
        return text.length() > SNIPPET_LENGTH ? text.substring(0, SNIPPET_LENGTH) + " ..." : text;
    }

    private static String escape(String s) {
        return s.replace("|", "\\|").replace("<", "&lt;");
    }

    private static String escapeCode(String s) {
        return s.replace("`", "'").replace("|", "\\|");
    }
}
