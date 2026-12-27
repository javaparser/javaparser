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

import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.IntegerLiteralExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.nodeTypes.SwitchNode;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.BreakStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.stmt.SwitchEntry;
import com.github.javaparser.ast.stmt.SwitchStmt;
import com.github.javaparser.printer.ConcreteSyntaxModel;
import org.junit.jupiter.api.Test;

/**
 * The end of line that follows an entry belongs to the switch: it is added, moved and removed with the entry, so that
 * the closing brace keeps its own line and its indentation.
 */
class Issue5366Test extends AbstractLexicalPreservingTest {

    private static final String CASE_1 = "            case 1:\n                f(1);\n                break;\n";

    private static final String CASE_2 = "            case 2:\n                f(2);\n                break;\n";

    private static final String CASE_3 = "            case 3:\n                f(3);\n                break;\n";

    private static final String CASE_9 = "            case 9:\n                break;\n";

    // ---- Entries of a switch statement

    @Test
    void addEntryInTheMiddle() {
        considerSwitch(CASE_1 + CASE_2);

        entries().add(1, newEntry());

        assertPrintedSwitch(CASE_1 + CASE_9 + CASE_2);
    }

    @Test
    void addEntryAtTheEnd() {
        considerSwitch(CASE_1 + CASE_2);

        entries().addLast(newEntry());

        assertPrintedSwitch(CASE_1 + CASE_2 + CASE_9);
    }

    @Test
    void addEntryToAnEmptySwitch() {
        considerSwitch("");

        entries().add(newEntry());

        assertPrintedSwitch(CASE_9);
    }

    @Test
    void addEntryWithoutStatements() {
        considerSwitch(CASE_1);

        entries().addLast(newEntry(new NodeList<>()));

        assertPrintedSwitch(CASE_1 + "            case 9:\n");
    }

    @Test
    void addEntryAfterAnEntryWithoutStatements() {
        considerSwitch("            case 1:\n");

        entries().addLast(newEntry());

        assertPrintedSwitch("            case 1:\n" + CASE_9);
    }

    @Test
    void addEntryAfterATrailingComment() {
        considerSwitch("            case 1:\n                break; // one\n");

        entries().addLast(newEntry());

        assertPrintedSwitch("            case 1:\n                break; // one\n" + CASE_9);
    }

    @Test
    void removeFirstEntry() {
        considerSwitch(CASE_1 + CASE_2 + CASE_3);

        entries().removeFirst();

        assertPrintedSwitch(CASE_2 + CASE_3);
    }

    @Test
    void removeMiddleEntry() {
        considerSwitch(CASE_1 + CASE_2 + CASE_3);

        entries().remove(1);

        assertPrintedSwitch(CASE_1 + CASE_3);
    }

    @Test
    void removeLastEntry() {
        considerSwitch(CASE_1 + CASE_2);

        entries().removeLast();

        assertPrintedSwitch(CASE_1);
    }

    @Test
    void removeLastEntryWithTrailingComments() {
        considerSwitch("            case 1:\n                break; // one\n"
                + "            case 2:\n                break; // two\n");

        entries().removeLast();

        assertPrintedSwitch("            case 1:\n                break; // one\n");
    }

    @Test
    void removeEntryWithoutStatements() {
        considerSwitch("            case 1:\n" + CASE_2);

        entries().removeFirst();

        assertPrintedSwitch(CASE_2);
    }

    @Test
    void removeEntryBuiltInCode() {
        considerSwitch(CASE_1);

        SwitchEntry entry = newEntry();
        entries().addLast(entry);
        entries().remove(entry);

        assertPrintedSwitch(CASE_1);
    }

    @Test
    void moveFirstEntryToTheEnd() {
        considerSwitch(CASE_1 + CASE_2);

        entries().addLast(entries().removeFirst());

        assertPrintedSwitch(CASE_2 + CASE_1);
    }

    @Test
    void replaceLastEntry() {
        considerSwitch(CASE_1 + CASE_2);

        entries().set(1, newEntry());

        assertPrintedSwitch(CASE_1 + CASE_9);
    }

    @Test
    void addEntryToANestedSwitch() {
        String nested = "            case 1:\n                switch (y) {\n                    case 7:\n"
                + "                        break;\n%s                }\n                break;\n";
        considerSwitch(String.format(nested, ""));

        cu.findAll(SwitchStmt.class).get(1).getEntries().addLast(newEntry());

        assertPrintedSwitch(String.format(nested, "                    case 9:\n                        break;\n"));
    }

    @Test
    void lineSeparatorOfTheSourceIsUsed() {
        considerCode(switchStatement(CASE_1).replace("\n", "\r\n"));

        entries().addLast(newEntry());

        assertEquals(switchStatement(CASE_1 + CASE_9).replace("\n", "\r\n"), LexicalPreservingPrinter.print(cu));
    }

    // ---- Statements of an entry

    @Test
    void addStatementAtTheEndOfAnEntry() {
        considerSwitch(CASE_1 + CASE_2);

        entries().get(0).getStatements().addLast(newStatement());

        assertPrintedSwitch(CASE_1 + "                g();\n" + CASE_2);
    }

    @Test
    void addStatementAtTheEndOfTheLastEntry() {
        considerSwitch(CASE_1);

        entries().get(0).getStatements().addLast(newStatement());

        assertPrintedSwitch(CASE_1 + "                g();\n");
    }

    @Test
    void addStatementToAnEntryWithoutStatements() {
        considerSwitch("            case 1:\n" + CASE_2);

        entries().get(0).getStatements().add(newStatement());

        assertPrintedSwitch("            case 1:\n                g();\n" + CASE_2);
    }

    @Test
    void addStatementToAnAddedEntry() {
        considerSwitch(CASE_1);

        SwitchEntry entry = newEntry();
        entries().addLast(entry);
        LexicalPreservingPrinter.print(cu);
        entry.getStatements().addLast(newStatement());

        assertPrintedSwitch(CASE_1 + CASE_9 + "                g();\n");
    }

    @Test
    void removeLastStatementOfAnEntry() {
        considerSwitch(CASE_1 + CASE_2);

        entries().get(0).getStatements().removeLast();

        assertPrintedSwitch("            case 1:\n                f(1);\n" + CASE_2);
    }

    @Test
    void removeAllTheStatementsOfAnEntry() {
        considerSwitch(CASE_1 + CASE_2);

        entries().get(0).getStatements().removeLast();
        entries().get(0).getStatements().removeLast();

        assertPrintedSwitch("            case 1:\n" + CASE_2);
    }

    // ---- Entries with an arrow

    @Test
    void addArrowEntryAtTheEnd() {
        considerSwitch("            case 1 -> f(1);\n");

        entries().addLast(newArrowEntry());

        assertPrintedSwitch("            case 1 -> f(1);\n            case 9 -> g();\n");
    }

    @Test
    void removeArrowEntryWithABlock() {
        considerSwitch("            case 1 -> f(1);\n            case 2 -> {\n                f(2);\n            }\n");

        entries().removeLast();

        assertPrintedSwitch("            case 1 -> f(1);\n");
    }

    @Test
    void moveArrowEntryWithAThrow() {
        considerSwitch("            case 1 -> throw new Error();\n            case 2 -> f(2);\n");

        entries().addLast(entries().removeFirst());

        assertPrintedSwitch("            case 2 -> f(2);\n            case 1 -> throw new Error();\n");
    }

    // ---- Switch expressions

    @Test
    void addArrowEntryToASwitchExpression() {
        considerSwitchExpression("            case 1 -> 10;\n            default -> 20;\n");

        entries().add(1, newArrowEntry());

        assertPrintedSwitchExpression(
                "            case 1 -> 10;\n            case 9 -> g();\n            default -> 20;\n");
    }

    @Test
    void moveEntryOfASwitchExpression() {
        String one = "            case 1:\n                yield 10;\n";
        String two = "            case 2:\n                yield 20;\n";
        considerSwitchExpression(one + two);

        entries().addLast(entries().removeFirst());

        assertPrintedSwitchExpression(two + one);
    }

    // ---- Nodes built in code

    @Test
    void addSwitchBuiltInCode() {
        considerCode("class A {\n    void m() {\n        a();\n    }\n}\n");

        SwitchStmt switchStmt = new SwitchStmt();
        switchStmt.setSelector(new NameExpr("x"));
        switchStmt.getEntries().add(newEntry());
        cu.findFirst(BlockStmt.class).get().addStatement(switchStmt);

        assertPrinted("class A {\n    void m() {\n        a();\n        switch(x) {\n            case 9:\n"
                + "                break;\n        }\n    }\n}\n");
    }

    @Test
    void removeStatementBuiltInCodeFromABlock() {
        String code = "class A {\n    void m() {\n        a();\n    }\n}\n";
        considerCode(code);

        Statement statement = new BreakStmt();
        cu.findFirst(BlockStmt.class).get().addStatement(statement);
        statement.remove();

        assertPrinted(code);
    }

    // ---- Concrete syntax model without lexical preservation

    @Test
    void blockOfAnArrowEntryIsIndentedOnce() {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17);
        Statement statement = parser.parseStatement("switch (x) { case 1 -> { f(1); } case 2 -> f(2); }");

        assertEquals(
                "switch(x) {\n    case 1 -> {\n        f(1);\n    }\n    case 2 -> f(2);\n}",
                ConcreteSyntaxModel.genericPrettyPrint(statement).replace("\r\n", "\n"));
    }

    /*
     * Parses a method that contains a switch statement with the given entries.
     */
    private void considerSwitch(String entries) {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17);
        considerCode(switchStatement(entries));
    }

    /*
     * Parses a method that contains a switch expression with the given entries.
     */
    private void considerSwitchExpression(String entries) {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_17);
        considerCode(switchExpression(entries));
    }

    /*
     * The source code of a class with a switch statement that has the given entries.
     */
    private String switchStatement(String entries) {
        return "class A {\n    void m(int x) {\n        switch (x) {\n" + entries + "        }\n    }\n}\n";
    }

    /*
     * The source code of a class with a switch expression that has the given entries.
     */
    private String switchExpression(String entries) {
        return "class A {\n    void m(int x) {\n        int y = switch (x) {\n" + entries + "        };\n    }\n}\n";
    }

    /*
     * The entries of the first switch, statement or expression.
     */
    private NodeList<SwitchEntry> entries() {
        return ((SwitchNode)
                        cu.findFirst(Node.class, SwitchNode.class::isInstance).get())
                .getEntries();
    }

    /*
     * Creates the entry "case 9:" with a break statement.
     */
    private SwitchEntry newEntry() {
        return newEntry(NodeList.nodeList(new BreakStmt()));
    }

    /*
     * Creates the entry "case 9:" with the given statements.
     */
    private SwitchEntry newEntry(NodeList<Statement> statements) {
        return new SwitchEntry(
                NodeList.nodeList(new IntegerLiteralExpr("9")), SwitchEntry.Type.STATEMENT_GROUP, statements);
    }

    /*
     * Creates the entry "case 9 -> g();".
     */
    private SwitchEntry newArrowEntry() {
        return new SwitchEntry(
                NodeList.nodeList(new IntegerLiteralExpr("9")),
                SwitchEntry.Type.EXPRESSION,
                NodeList.nodeList(newStatement()));
    }

    /*
     * Creates the statement "g();".
     */
    private Statement newStatement() {
        return parser.parseStatement("g();");
    }

    /*
     * Checks the printed source code of the switch statement.
     */
    private void assertPrintedSwitch(String expectedEntries) {
        assertPrinted(switchStatement(expectedEntries));
    }

    /*
     * Checks the printed source code of the switch expression.
     */
    private void assertPrintedSwitchExpression(String expectedEntries) {
        assertPrinted(switchExpression(expectedEntries));
    }

    /*
     * Checks the whole printed source code.
     */
    private void assertPrinted(String expected) {
        assertEquals(expected, LexicalPreservingPrinter.print(cu));
    }
}
