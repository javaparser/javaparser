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

package com.github.javaparser.printer.lexicalpreservation;

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ParserConfiguration.LanguageLevel;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.InstanceOfExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.PatternExpr;
import com.github.javaparser.ast.expr.SimpleName;
import com.github.javaparser.ast.expr.TypePatternExpr;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.ReferenceType;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

/**
 * Changes to the right operand of an instanceof expression with the lexical preservation: the operand is either a type
 * or a pattern (JLS 15.20.2).
 */
class Issue4830Test extends AbstractLexicalPreservingTest {

    @BeforeEach
    void setLanguageLevel() {
        parser.getParserConfiguration().setLanguageLevel(LanguageLevel.JAVA_21);
    }

    /**
     * Replaces the pattern of the parsed instanceof expression with the type written in that pattern.
     */
    private InstanceOfExpr replacePatternWithItsType() {
        InstanceOfExpr instanceOf = (InstanceOfExpr) expression;
        PatternExpr pattern = instanceOf.getPattern().get();
        instanceOf.removePattern();
        instanceOf.setType((ReferenceType) pattern.getType());
        return instanceOf;
    }

    /**
     * The parsed instanceof expression with a type pattern.
     */
    private TypePatternExpr typePattern() {
        return ((InstanceOfExpr) expression).getPattern().get().asTypePatternExpr();
    }

    @Test
    void replacingPatternWithItsType() {
        considerCode("public class PatternMatching {\n"
                + "    public void processObject(Object obj) {\n"
                + "        if (obj instanceof String s) {\n"
                + "            System.out.println(s);\n"
                + "        }\n"
                + "    }\n"
                + "}\n");
        expression = cu.findFirst(InstanceOfExpr.class).get();

        replacePatternWithItsType();

        assertEqualsStringIgnoringEol(
                "public class PatternMatching {\n"
                        + "    public void processObject(Object obj) {\n"
                        + "        if (obj instanceof String) {\n"
                        + "            System.out.println(s);\n"
                        + "        }\n"
                        + "    }\n"
                        + "}\n",
                LexicalPreservingPrinter.print(cu));
    }

    @Test
    void replacingFinalPatternWithItsType() {
        considerExpression("obj instanceof final String s");

        replacePatternWithItsType();

        assertEquals("obj instanceof String", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingRecordPatternWithItsType() {
        considerExpression("obj instanceof Point(int x, int y)");

        replacePatternWithItsType();

        assertEquals("obj instanceof Point", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingTypeWithPattern() {
        considerExpression("obj instanceof String");
        InstanceOfExpr instanceOf = (InstanceOfExpr) expression;
        ReferenceType type = instanceOf.getType().get();

        instanceOf.removeType();
        instanceOf.setPattern(new TypePatternExpr(new NodeList<>(), type, new SimpleName("s")));

        assertEquals("obj instanceof String s", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingTypeWithPatternSetFirst() {
        considerExpression("obj instanceof String");
        InstanceOfExpr instanceOf = (InstanceOfExpr) expression;
        ReferenceType type = instanceOf.getType().get();

        instanceOf.setPattern(new TypePatternExpr(new NodeList<>(), type.clone(), new SimpleName("s")));
        instanceOf.removeType();

        assertEquals("obj instanceof String s", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingPatternWithTypeSetFirst() {
        considerExpression("obj instanceof String s");
        InstanceOfExpr instanceOf = (InstanceOfExpr) expression;

        instanceOf.setType(new ClassOrInterfaceType(null, "String"));
        instanceOf.removePattern();

        assertEquals("obj instanceof String", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void removingPatternWithRemoveThenSettingType() {
        considerExpression("obj instanceof String s");
        InstanceOfExpr instanceOf = (InstanceOfExpr) expression;

        instanceOf.getPattern().get().remove();
        instanceOf.setType(new ClassOrInterfaceType(null, "String"));

        assertEquals("obj instanceof String", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingType() {
        considerExpression("obj instanceof String");

        ((InstanceOfExpr) expression).setType(new ClassOrInterfaceType(null, "Integer"));

        assertEquals("obj instanceof Integer", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingTypeWithReplace() {
        considerExpression("obj instanceof String");

        ((InstanceOfExpr) expression).getType().get().replace(new ClassOrInterfaceType(null, "Integer"));

        assertEquals("obj instanceof Integer", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingPattern() {
        considerExpression("obj instanceof String s");

        ((InstanceOfExpr) expression)
                .setPattern(new TypePatternExpr(
                        new NodeList<>(), new ClassOrInterfaceType(null, "Integer"), new SimpleName("i")));

        assertEquals("obj instanceof Integer i", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void replacingPatternWithReplace() {
        considerExpression("obj instanceof String s");

        ((InstanceOfExpr) expression)
                .getPattern()
                .get()
                .replace(new TypePatternExpr(
                        new NodeList<>(), new ClassOrInterfaceType(null, "Integer"), new SimpleName("i")));

        assertEquals("obj instanceof Integer i", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void renamingPatternVariable() {
        considerExpression("obj instanceof String s");

        typePattern().setName("text");

        assertEquals("obj instanceof String text", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void changingPatternType() {
        considerExpression("obj instanceof String s");

        typePattern().setType(new ClassOrInterfaceType(null, "Integer"));

        assertEquals("obj instanceof Integer s", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void addingFinalToPattern() {
        considerExpression("obj instanceof String s");

        typePattern().addModifier(Modifier.Keyword.FINAL);

        assertEquals("obj instanceof final String s", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void removingFinalFromPattern() {
        considerExpression("obj instanceof final String s");

        typePattern().getModifiers().clear();

        assertEquals("obj instanceof String s", LexicalPreservingPrinter.print(expression));
    }

    @Test
    void changingExpressionOfPatternMatch() {
        considerExpression("obj instanceof String s");

        ((InstanceOfExpr) expression).setExpression(new NameExpr("other"));

        assertEquals("other instanceof String s", LexicalPreservingPrinter.print(expression));
    }
}
