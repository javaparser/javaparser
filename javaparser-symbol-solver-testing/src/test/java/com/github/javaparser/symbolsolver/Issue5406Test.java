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

package com.github.javaparser.symbolsolver;

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import java.util.List;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * Issue #5406: a pattern variable used directly as an operand of a conditional expression, of a
 * conditional and, or of a conditional or has to resolve like any other use of the same variable.
 */
class Issue5406Test {

    private JavaParser javaParser;

    @BeforeEach
    void setup() {
        JavaParserFacade.clearInstances();
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        javaParser = new JavaParser(configuration);
    }

    /** Returns the type of the pattern variable use that follows its declaration in the given body. */
    private String typeOfPatternVariableUse(String body) {
        CompilationUnit cu = javaParser
                .parse("class Point { int x; }\nclass X {\n"
                        + "  Object f;\n"
                        + "  void m(Object o) {\n"
                        + body
                        + "  }\n"
                        + "}\n")
                .getResult()
                .get();
        List<NameExpr> uses =
                cu.findAll(NameExpr.class, n -> n.getNameAsString().equals("s"));
        return uses.get(uses.size() - 1).calculateResolvedType().describe();
    }

    @Test
    void patternVariableAsConditionalThen() {
        assertEquals("java.lang.String", typeOfPatternVariableUse("f = o instanceof String s ? s : null;"));
    }

    @Test
    void patternVariableAsConditionalThenInsideExpression() {
        assertEquals(
                "java.lang.String",
                typeOfPatternVariableUse("f = o instanceof String s ? new StringBuilder(s) : null;"));
    }

    @Test
    void patternVariableAsConditionalAndOperand() {
        assertEquals("java.lang.Boolean", typeOfPatternVariableUse("boolean b = o instanceof Boolean s && s;"));
    }
}
