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

package com.github.javaparser.printer.lexicalpreservation.transformations.ast.body;

import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.assertEquals;

import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.Range;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.ExpressionStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.stmt.SwitchEntry;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.printer.lexicalpreservation.AbstractLexicalPreservingTest;
import com.github.javaparser.printer.lexicalpreservation.LexicalPreservingPrinter;
import org.junit.jupiter.api.*;

/**
 * Transforming Statement and verifying the LexicalPreservation works as expected.
 */
class StatementTransformationsTest extends AbstractLexicalPreservingTest {

    // Most tests in this class parse recent-language constructs (arrow switches since Java 14, and type/record/unnamed
    // patterns in switch since Java 21+), which the default level (JAVA_11) cannot parse. Configuring the parser
    // class-wide via @BeforeEach is therefore the right choice here. Had only a few tests needed it, we would instead
    // set the level inline in those specific tests (as AnnotationMemberDeclarationTransformationsTest does) rather than
    // raise the level for the whole class.
    @BeforeEach
    public void setLanguageLevel() {
        parser.getParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.BLEEDING_EDGE);
    }

    Statement consider(String code) {
        Statement statement = parser.parseStatement(code);
        LexicalPreservingPrinter.setup(statement);
        return statement;
    }

    @Test
    void ifStmtTransformation() {
        Statement stmt = consider("if (a) {} else {}");
        stmt.asIfStmt().setCondition(new NameExpr("b"));
        assertTransformedToString("if (b) {} else {}", stmt);
    }

    @Test
    void switchEntryCsmHasTrailingUnindent() {
        Statement stmt = consider("switch (a) { case 1: a; a; }");
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(1, statements.get(1).clone()); // clone() to force replacement
        assertTransformedToString("switch (a) { case 1: a; a; }", stmt);
    }

    @Test
    void newSwitchEntryPreserved() {
        String code = "switch (a) { case 2 -> System.out.println(-1); }";
        Statement stmt = consider(code);
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code, stmt);
    }

    @Test
    void newDefaultSwitchEntryPreserved() {
        String code = "switch (a) { default -> System.out.println(-1); }";
        Statement stmt = consider(code);
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code, stmt);
    }

    @Test
    void nullDefaultSwitchEntryPreserved() {
        String code = "switch (a) { case null, default -> System.out.println(-1); }";
        Statement stmt = consider(code);
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code, stmt);
    }

    @Test
    void switchPatternPreserved() {
        String code = "switch (a) { case String s -> System.out.println(s); }";
        Statement stmt = consider(code);
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code, stmt);
    }

    @Test
    void switchPatternWithGuardPreserved() {
        String code = "switch (a) { case String s when s.length() > 5 -> System.out.println(s); }";
        Statement stmt = consider(code);
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code, stmt);
    }

    @Test
    void switchWithRecordPatternPreserved() {
        String code = "switch (a) { case OldBox (TwoBox(String s, Box (Integer i))) -> System.out.println(i); }";
        Statement stmt = consider(code);
        NodeList<SwitchEntry> entries = stmt.asSwitchStmt().getEntries();
        entries.get(0).getLabels().get(0).asRecordPatternExpr().setType("NewBox");
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code.replaceAll("OldBox", "NewBox"), stmt);
    }

    @Test
    void addedRecordPatternHasNoSpaceBeforeParenthesis() {
        String code = "switch (o) { case Box(Object b) -> {} default -> {} }";
        Statement stmt = consider(code);
        RecordPatternExpr box = stmt.findFirst(RecordPatternExpr.class).get();
        box.getPatternList()
                .set(
                        0,
                        new RecordPatternExpr(
                                new NodeList<>(),
                                new ClassOrInterfaceType(null, "Point"),
                                new NodeList<>(new TypePatternExpr(
                                        new NodeList<>(), PrimitiveType.intType(), new SimpleName("x")))));
        assertTransformedToString("switch (o) { case Box(Point(int x)) -> {} default -> {} }", stmt);
    }

    @Test
    void switchWithMatchAllPatternPreserved() {
        String code = "switch (a) { case OldBox (TwoBox(String s, Box (_))) -> System.out.println(i); }";
        Statement stmt = consider(code);
        NodeList<SwitchEntry> entries = stmt.asSwitchStmt().getEntries();
        entries.get(0).getLabels().get(0).asRecordPatternExpr().setType("NewBox");
        NodeList<Statement> statements = stmt.asSwitchStmt().getEntry(0).getStatements();
        statements.set(0, statements.get(0).clone());
        assertTransformedToString(code.replaceAll("OldBox", "NewBox"), stmt);
    }

    @Test
    void matchAllPatternAdded() {
        String originalCode = "class A {\n"
                + "		void m(int year) { \n"
                + "			return switch (year) {\n"
                + "				case Box(String s) -> new Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			};\n"
                + "		}\n"
                + "	}";
        String expectedCode = "switch (year) {\n"
                + "				case Box(_) -> new Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			}";
        CompilationUnit cu = LexicalPreservingPrinter.setup(parser.parse(originalCode));
        SwitchExpr switchExpr = cu.findFirst(SwitchExpr.class).get();
        NodeList<SwitchEntry> entries = switchExpr.getEntries();

        RecordPatternExpr label = entries.get(0).getLabels().get(0).asRecordPatternExpr();
        NodeList<ComponentPatternExpr> newPatternList = NodeList.nodeList(new MatchAllPatternExpr(new NodeList<>()));
        label.setPatternList(newPatternList);

        String output = LexicalPreservingPrinter.print(switchExpr);

        assertEqualsStringIgnoringEol(expectedCode, output);
    }

    @Test
    void unnamedTypePatternAdded() {
        String originalCode = "class A {\n"
                + "		void m(int year) { \n"
                + "			return switch (year) {\n"
                + "				case Box(String s) -> new Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			};\n"
                + "		}\n"
                + "	}";
        String expectedCode = "switch (year) {\n"
                + "				case Box(String _) -> new Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			}";
        CompilationUnit cu = LexicalPreservingPrinter.setup(parser.parse(originalCode));
        SwitchExpr switchExpr = cu.findFirst(SwitchExpr.class).get();
        NodeList<SwitchEntry> entries = switchExpr.getEntries();

        RecordPatternExpr label = entries.get(0).getLabels().get(0).asRecordPatternExpr();
        TypePatternExpr typePatternExpr = label.getPatternList().get(0).asTypePatternExpr();
        typePatternExpr.setName("_");

        String output = LexicalPreservingPrinter.print(switchExpr);

        assertEqualsStringIgnoringEol(expectedCode, output);
    }

    @Test
    void issue4646() {
        String originalCode = "class A {\n"
                + "		void m(int year) { \n"
                + "			return switch (year) {\n"
                + "				case 2023 -> new Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			};\n"
                + "		}\n"
                + "	}";
        String expectedCode = "switch (year) {\n"
                + "				case 2023 -> new Object();\n"
                + "				case 2024 -> new java.lang.Object();\n"
                + "				default -> throw new IllegalStateException(\"Cant create for year\");\n"
                + "			}";
        CompilationUnit cu = LexicalPreservingPrinter.setup(parser.parse(originalCode));
        SwitchExpr switchExpr = cu.findFirst(SwitchExpr.class).get();
        NodeList<SwitchEntry> entries = switchExpr.getEntries();
        NodeList<Expression> labels = NodeList.nodeList(new IntegerLiteralExpr("2024"));

        Range entryRange = entries.get(0).getRange().get();
        assertEquals(4, entryRange.begin.line);
        assertEquals(4, entryRange.end.line);
        assertEquals(5, entryRange.begin.column);
        assertEquals(30, entryRange.end.column);

        Statement stmt = new ExpressionStmt(new ObjectCreationExpr(
                null,
                new ClassOrInterfaceType("java.lang.Object"),
                entries.get(entries.size() - 2)
                        .getStatements()
                        .get(0)
                        .asExpressionStmt()
                        .getExpression()
                        .asObjectCreationExpr()
                        .getArguments()));

        NodeList<Statement> expressions = NodeList.nodeList(stmt);

        SwitchEntry newEntry = new SwitchEntry(labels, SwitchEntry.Type.EXPRESSION, expressions);

        entries.add(entries.size() - 1, newEntry);

        String output = LexicalPreservingPrinter.print(switchExpr);

        assertEqualsStringIgnoringEol(expectedCode, output);
    }
}
