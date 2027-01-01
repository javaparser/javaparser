/*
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

package com.github.javaparser.symbolsolver.resolution;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.Expression;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import org.junit.jupiter.api.Test;

/**
 * The answer to a question must not depend on identity hash codes, which change from one object to the next and from
 * one run to the next. The test asks the type of the same expressions many times, each time on new objects, and
 * expects one answer for each expression.
 */
class DeterministicResolutionTest {

    private static final int REPETITIONS = 50;

    /**
     * {@code Sub} hides the static method {@code builder} of {@code Base}, and its builder overrides the methods of the
     * builder of {@code Base}: each method reference has two candidates, and the one that was chosen depended on the
     * order in which they were found.
     */
    private static final String METHOD_REFERENCES_WITH_TWO_CANDIDATES = "import java.util.function.*;\n"
            + "class Base<K> {\n"
            + "    static <K> Base.Builder<K> builder() { return null; }\n"
            + "    static class Builder<K> {\n"
            + "        Builder<K> combine(Builder<K> other) { return this; }\n"
            + "        Base<K> build() { return null; }\n"
            + "    }\n"
            + "}\n"
            + "class Sub<K> extends Base<K> {\n"
            + "    static <K> Sub.Builder<K> builder() { return null; }\n"
            + "    static class Builder<K> extends Base.Builder<K> {\n"
            + "        Builder<K> combine(Base.Builder<K> other) { return this; }\n"
            + "        Sub<K> build() { return null; }\n"
            + "    }\n"
            + "}\n"
            + "class Col<T, A, R> {\n"
            + "    static <T, A, R> Col<T, A, R> of(\n"
            + "            Supplier<A> supplier, BiConsumer<A, T> accumulator, BinaryOperator<A> combiner,\n"
            + "            Function<A, R> finisher) {\n"
            + "        return null;\n"
            + "    }\n"
            + "}\n"
            + "class Use {\n"
            + "    <T, K> Col<T, ?, Sub<K>> collector() {\n"
            + "        return Col.of(\n"
            + "                Sub::<K>builder,\n"
            + "                (builder, t) -> builder.toString(),\n"
            + "                Sub.Builder::combine,\n"
            + "                Sub.Builder::build);\n"
            + "    }\n"
            + "}\n";

    @Test
    void theTypeOfAnExpressionIsTheSameEachTimeItIsComputed() {
        Map<String, Set<String>> answers = new TreeMap<>();
        for (int i = 0; i < REPETITIONS; i++) {
            ParserConfiguration configuration =
                    new ParserConfiguration().setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
            CompilationUnit cu = new JavaParser(configuration)
                    .parse(METHOD_REFERENCES_WITH_TWO_CANDIDATES)
                    .getResult()
                    .get();
            for (Expression expression : cu.getClassByName("Use").get().findAll(Expression.class)) {
                answers.computeIfAbsent(expression.getRange().get() + " " + expression, k -> new TreeSet<>())
                        .add(typeOf(expression));
            }
        }

        String unstable = answers.entrySet().stream()
                .filter(entry -> entry.getValue().size() > 1)
                .map(entry -> entry.getKey() + ": " + entry.getValue())
                .collect(Collectors.joining("\n"));
        assertEquals("", unstable);
    }

    private static String typeOf(Expression expression) {
        try {
            return expression.calculateResolvedType().describe();
        } catch (RuntimeException e) {
            return e.getClass().getSimpleName();
        }
    }
}
