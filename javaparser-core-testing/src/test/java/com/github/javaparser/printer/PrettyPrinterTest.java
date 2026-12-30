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

package com.github.javaparser.printer;

import static com.github.javaparser.ParseStart.COMPILATION_UNIT;
import static com.github.javaparser.ParserConfiguration.LanguageLevel.JAVA_9;
import static com.github.javaparser.Providers.provider;
import static com.github.javaparser.printer.configuration.Indentation.IndentType.TABS;
import static com.github.javaparser.printer.configuration.Indentation.IndentType.TABS_WITH_SPACE_ALIGN;
import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.*;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.expr.VariableDeclarationExpr;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.visitor.VoidVisitor;
import com.github.javaparser.printer.configuration.*;
import com.github.javaparser.printer.configuration.DefaultPrinterConfiguration.ConfigOption;
import com.github.javaparser.printer.configuration.Indentation.IndentType;
import java.util.Optional;
import java.util.function.Function;
import org.junit.jupiter.api.Test;

class PrettyPrinterTest {

    private String prettyPrintField(String code) {
        CompilationUnit cu = parser.parse(code);
        return new DefaultPrettyPrinter()
                .print(cu.findFirst(FieldDeclaration.class).get());
    }

    private String prettyPrintVar(String code) {
        CompilationUnit cu = parser.parse(code);
        return new DefaultPrettyPrinter()
                .print(cu.findAll(VariableDeclarationExpr.class).get(0));
    }

    private Optional<ConfigurationOption> getOption(PrinterConfiguration config, ConfigOption cOption) {
        return config.get(new DefaultConfigurationOption(cOption));
    }

    // Several tests exercise printing of recent syntax (switch patterns, guards, record and unnamed patterns since
    // Java 21+, and module imports since Java 25), so the parser is configured class-wide at JAVA_25. The remaining
    // tests parse basic code and behave identically at this higher level.
    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter(
            new ParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_25));

    @Test
    void printingArrayFields() {
        String code;
        code = "class A { int a, b[]; }";
        assertEquals("int a, b[];", prettyPrintField(code));

        // C-style array brackets (ArrayType.Origin.NAME) are kept after the variable name (issue #3444)
        code = "class A { int[] a[], b[]; }";
        assertEquals("int[] a[], b[];", prettyPrintField(code));

        code = "class A { int[] a[][], b; }";
        assertEquals("int[] a[][], b;", prettyPrintField(code));

        code = "class A { int[] a, b; }";
        assertEquals("int[] a, b;", prettyPrintField(code));

        code = "class A { int a[], b[]; }";
        assertEquals("int a[], b[];", prettyPrintField(code));
    }

    @Test
    void printingArrayVariables() {
        String code;
        code = "class A { void foo(){ int a, b[]; }}";
        assertEquals("int a, b[]", prettyPrintVar(code));

        // C-style array brackets (ArrayType.Origin.NAME) are kept after the variable name (issue #3444)
        code = "class A { void foo(){ int[] a[], b[]; }}";
        assertEquals("int[] a[], b[]", prettyPrintVar(code));

        code = "class A { void foo(){ int[] a[][], b; }}";
        assertEquals("int[] a[][], b", prettyPrintVar(code));

        code = "class A { void foo(){ int[] a, b; }}";
        assertEquals("int[] a, b", prettyPrintVar(code));

        code = "class A { void foo(){ int a[], b[]; }}";
        assertEquals("int a[], b[]", prettyPrintVar(code));
    }

    private String prettyPrintConfigurable(String code) {
        CompilationUnit cu = parser.parse(code);
        PrinterConfiguration configuration = new DefaultPrinterConfiguration();
        Function<PrinterConfiguration, VoidVisitor<Void>> visitorFactory =
                (config) -> new TestVisitor(config, new SourcePrinter(config));
        Printer printer = new DefaultPrettyPrinter(visitorFactory, configuration);
        return printer.print(cu.findFirst(ClassOrInterfaceDeclaration.class).get());
    }

    @Test
    void printUseTestVisitor() {
        String code;
        code = "class A { void foo(){ int a, b[]; }}";
        assertEquals("test", prettyPrintConfigurable(code));
    }

    @Test
    void prettyColumnAlignParameters_enabled() {
        PrinterConfiguration config = new DefaultPrinterConfiguration()
                .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_PARAMETERS));
        final String EOL =
                getOption(config, ConfigOption.END_OF_LINE_CHARACTER).get().asValue();

        String code = "class Example { void foo(Object arg0,Object arg1){ myMethod(1, 2, 3, 5, Object.class); } }";
        String expected = "class Example {" + EOL + ""
                + EOL + "    void foo(Object arg0, Object arg1) {"
                + EOL + "        myMethod(1,"
                + EOL + "                 2,"
                + EOL + "                 3,"
                + EOL + "                 5,"
                + EOL + "                 Object.class);"
                + EOL + "    }"
                + EOL + "}"
                + EOL + "";

        assertEquals(expected, new DefaultPrettyPrinter(config).print(parser.parse(code)));
    }

    @Test
    void prettyColumnAlignParameters_disabled() {

        PrinterConfiguration config = new DefaultPrinterConfiguration();
        final String EOL =
                getOption(config, ConfigOption.END_OF_LINE_CHARACTER).get().asValue();

        String code = "class Example { void foo(Object arg0,Object arg1){ myMethod(1, 2, 3, 5, Object.class); } }";
        String expected = "class Example {" + EOL + ""
                + EOL + "    void foo(Object arg0, Object arg1) {"
                + EOL + "        myMethod(1, 2, 3, 5, Object.class);"
                + EOL + "    }"
                + EOL + "}"
                + EOL + "";

        assertEquals(expected, new DefaultPrettyPrinter(config).print(parser.parse(code)));
    }

    @Test
    void prettyAlignMethodCallChains_enabled() {

        PrinterConfiguration config = new DefaultPrinterConfiguration()
                .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN));
        final String EOL =
                getOption(config, ConfigOption.END_OF_LINE_CHARACTER).get().asValue();

        String code =
                "class Example { void foo() { IntStream.range(0, 10).filter(x -> x % 2 == 0).map(x -> x * IntStream.of(1,3,5,1).sum()).forEach(System.out::println); } }";
        String expected = "class Example {" + EOL + ""
                + EOL + "    void foo() {"
                + EOL + "        IntStream.range(0, 10)"
                + EOL + "                 .filter(x -> x % 2 == 0)"
                + EOL + "                 .map(x -> x * IntStream.of(1, 3, 5, 1)"
                + EOL + "                                        .sum())"
                + EOL + "                 .forEach(System.out::println);"
                + EOL + "    }"
                + EOL + "}"
                + EOL + "";

        assertEquals(expected, new DefaultPrettyPrinter(config).print(parser.parse(code)));
    }

    @Test
    void prettyAlignMethodCallChains_disabled() {

        PrinterConfiguration config = new DefaultPrinterConfiguration();
        final String EOL =
                getOption(config, ConfigOption.END_OF_LINE_CHARACTER).get().asValue();

        String code =
                "class Example { void foo() { IntStream.range(0, 10).filter(x -> x % 2 == 0).map(x -> x * IntStream.of(1,3,5,1).sum()).forEach(System.out::println); } }";
        String expected = "class Example {" + EOL + ""
                + EOL + "    void foo() {"
                + EOL
                + "        IntStream.range(0, 10).filter(x -> x % 2 == 0).map(x -> x * IntStream.of(1, 3, 5, 1).sum()).forEach(System.out::println);"
                + EOL + "    }"
                + EOL + "}"
                + EOL + "";

        String printed = new DefaultPrettyPrinter(config).print(parser.parse(code));

        assertEquals(expected, printed);
    }

    @Test
    void enumConstantsHorizontally() {
        CompilationUnit cu = parser.parse("enum X{A, B, C, D, E}");
        assertEqualsStringIgnoringEol("enum X {\n\n    A, B, C, D, E\n}\n", new DefaultPrettyPrinter().print(cu));
    }

    @Test
    void enumConstantsVertically() {
        CompilationUnit cu = parser.parse("enum X{A, B, C, D, E, F}");
        assertEqualsStringIgnoringEol(
                "enum X {\n\n    A,\n    B,\n    C,\n    D,\n    E,\n    F\n}\n", new DefaultPrettyPrinter().print(cu));
    }

    @Test
    void printingInconsistentVariables() {
        FieldDeclaration fieldDeclaration =
                parser.parseBodyDeclaration("int a, b;").asFieldDeclaration();

        assertEquals("int a, b;", fieldDeclaration.toString());

        fieldDeclaration.getVariable(0).setType(PrimitiveType.doubleType());

        assertEquals("??? a, b;", fieldDeclaration.toString());

        fieldDeclaration.getVariable(1).setType(PrimitiveType.doubleType());

        assertEquals("double a, b;", fieldDeclaration.toString());
    }

    @Test
    void prettyAlignMethodCallChainsIndentsArgumentsWithBlocksCorrectly() {

        CompilationUnit cu = parser.parse(
                "class Foo { void bar() { a.b.c.d.e; a.b.c().d().e(); a.b.c().d.e(); foo().bar().baz(boo().baa().bee()).bam(); foo().bar().baz(boo().baa().bee()).bam; foo().bar(Long.foo().b.bar(), bam).baz(); foo().bar().baz(foo, () -> { boo().baa().bee(); }).baz(() -> { boo().baa().bee(); }).bam(() -> { boo().baa().bee(); }); } }");
        Indentation indentation = new Indentation(TABS_WITH_SPACE_ALIGN, 1);

        PrinterConfiguration config = new DefaultPrinterConfiguration()
                .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN))
                .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_PARAMETERS))
                .addOption(new DefaultConfigurationOption(ConfigOption.INDENTATION, indentation));

        String printed = new DefaultPrettyPrinter(config).print(cu);

        assertEqualsStringIgnoringEol(
                "class Foo {\n" + "\n"
                        + "\tvoid bar() {\n"
                        + "\t\ta.b.c.d.e;\n"
                        + "\t\ta.b.c()\n"
                        + "\t\t   .d()\n"
                        + "\t\t   .e();\n"
                        + "\t\ta.b.c().d\n"
                        + "\t\t   .e();\n"
                        + "\t\tfoo().bar()\n"
                        + "\t\t     .baz(boo().baa().bee())\n"
                        + "\t\t     .bam();\n"
                        + "\t\tfoo().bar()\n"
                        + "\t\t     .baz(boo().baa().bee()).bam;\n"
                        + "\t\tfoo().bar(Long.foo().b.bar(),\n"
                        + "\t\t          bam)\n"
                        + "\t\t     .baz();\n"
                        + "\t\tfoo().bar()\n"
                        + "\t\t     .baz(foo,\n"
                        + "\t\t          () -> {\n"
                        + "\t\t          \tboo().baa()\n"
                        + "\t\t          \t     .bee();\n"
                        + "\t\t          })\n"
                        + "\t\t     .baz(() -> {\n"
                        + "\t\t     \tboo().baa()\n"
                        + "\t\t     \t     .bee();\n"
                        + "\t\t     })\n"
                        + "\t\t     .bam(() -> {\n"
                        + "\t\t     \tboo().baa()\n"
                        + "\t\t     \t     .bee();\n"
                        + "\t\t     });\n"
                        + "\t}\n"
                        + "}\n",
                printed);
    }

    @Test
    void noChainsIndentsInIf() {
        Statement cu = parser.parseStatement("if (x.y().z()) { boo().baa().bee(); }");

        String printed = new DefaultPrettyPrinter(new DefaultPrinterConfiguration()
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN)))
                .print(cu);

        assertEqualsStringIgnoringEol("if (x.y().z()) {\n" + "    boo().baa()\n" + "         .bee();\n" + "}", printed);
    }

    @Test
    void noChainsIndentsInFor() {
        Statement cu = parser.parseStatement("for(int x=1; x.y().z(); x.z().z()) { boo().baa().bee(); }");

        String printed = new DefaultPrettyPrinter(new DefaultPrinterConfiguration()
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN)))
                .print(cu);

        assertEqualsStringIgnoringEol(
                "for (int x = 1; x.y().z(); x.z().z()) {\n" + "    boo().baa()\n" + "         .bee();\n" + "}",
                printed);
    }

    @Test
    void noChainsIndentsInWhile() {
        Statement cu = parser.parseStatement("while(x.y().z()) { boo().baa().bee(); }");

        String printed = new DefaultPrettyPrinter(new DefaultPrinterConfiguration()
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN)))
                .print(cu);

        assertEqualsStringIgnoringEol(
                "while (x.y().z()) {\n" + "    boo().baa()\n" + "         .bee();\n" + "}", printed);
    }

    @Test
    void indentWithTabsAsFarAsPossible() {

        CompilationUnit cu = parser.parse(
                "class Foo { void bar() { foo().bar().baz(() -> { boo().baa().bee(a, b, c); }).bam(); } }");
        Indentation indentation = new Indentation(TABS, 1);
        String printed = new DefaultPrettyPrinter(new DefaultPrinterConfiguration()
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN))
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_PARAMETERS))
                        .addOption(new DefaultConfigurationOption(ConfigOption.INDENTATION, indentation)))
                .print(cu);

        assertEqualsStringIgnoringEol(
                "class Foo {\n" + "\n"
                        + "\tvoid bar() {\n"
                        + "\t\tfoo().bar()\n"
                        + "\t\t\t .baz(() -> {\n"
                        + "\t\t\t\t boo().baa()\n"
                        + "\t\t\t\t\t  .bee(a,\n"
                        + "\t\t\t\t\t\t   b,\n"
                        + "\t\t\t\t\t\t   c);\n"
                        + "\t\t\t })\n"
                        + "\t\t\t .bam();\n"
                        + "\t}\n"
                        + "}\n",
                printed);
    }

    @Test
    void initializeWithSpecificConfiguration() {
        CompilationUnit cu = parser.parse("class Foo { // this is a comment \n" + "}");
        PrinterConfiguration config = new DefaultPrinterConfiguration()
                .removeOption(new DefaultConfigurationOption(ConfigOption.PRINT_COMMENTS));

        ConfigurablePrinter printer = new DefaultPrettyPrinter(config);
        assertFalse(printer.getConfiguration()
                .get(new DefaultConfigurationOption(ConfigOption.PRINT_COMMENTS))
                .isPresent());
        String printed = printer.print(cu);
        assertEqualsStringIgnoringEol("class Foo {\n" + "}\n", printed);
    }

    @Test
    void indentWithTabsAlignWithSpaces() {

        CompilationUnit cu = parser.parse(
                "class Foo { void bar() { foo().bar().baz(() -> { boo().baa().bee(a, b, c); }).baz(() -> { return boo().baa(); }).bam(); } }");
        Indentation indentation = new Indentation(TABS_WITH_SPACE_ALIGN, 1);
        String printed = new DefaultPrettyPrinter(new DefaultPrinterConfiguration()
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_FIRST_METHOD_CHAIN))
                        .addOption(new DefaultConfigurationOption(ConfigOption.COLUMN_ALIGN_PARAMETERS))
                        .addOption(new DefaultConfigurationOption(ConfigOption.INDENTATION, indentation)))
                .print(cu);

        assertEqualsStringIgnoringEol(
                "class Foo {\n" + "\n"
                        + "\tvoid bar() {\n"
                        + "\t\tfoo().bar()\n"
                        + "\t\t     .baz(() -> {\n"
                        + "\t\t     \tboo().baa()\n"
                        + "\t\t     \t     .bee(a,\n"
                        + "\t\t     \t          b,\n"
                        + "\t\t     \t          c);\n"
                        + "\t\t     })\n"
                        + "\t\t     .baz(() -> {\n"
                        + "\t\t     \treturn boo().baa();\n"
                        + "\t\t     })\n"
                        + "\t\t     .bam();\n"
                        + "\t}\n"
                        + "}\n",
                printed);
    }

    @Test
    void printAnnotationsAtPrettyPlaces() {

        JavaParser javaParser = new JavaParser(new ParserConfiguration().setLanguageLevel(JAVA_9));
        ParseResult<CompilationUnit> parseResult = javaParser.parse(
                COMPILATION_UNIT,
                provider("@Documented\n" + "@Repeatable\n"
                        + "package com.github.javaparser;\n"
                        + "\n"
                        + "import java.lang.annotation.Documented;\n"
                        + "import java.lang.annotation.Repeatable;\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "@interface Annotation {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    String value();\n"
                        + "}\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "class Class<@Documented @Repeatable T> {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    byte b;\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    Class(@Documented @Repeatable int i) {\n"
                        + "        @Documented\n"
                        + "        @Repeatable\n"
                        + "        short s;\n"
                        + "    }\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    void method(@Documented @Repeatable Class this) {\n"
                        + "        for (@Deprecated int i : arr4[0]) {\n"
                        + "            x--;\n"
                        + "        }\n"
                        + "    }\n"
                        + "\n"
                        + "    void method(@Documented @Repeatable Class this, int i) {\n"
                        + "    }\n"
                        + "}\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "enum Foo {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    BAR\n"
                        + "}\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "module foo.bar {\n"
                        + "}\n"));
        if (!parseResult.isSuccessful()) {
            throw new ParseProblemException(parseResult.getProblems());
        }
        CompilationUnit cu = parseResult.getResult().orElseThrow(AssertionError::new);
        String printed = new DefaultPrettyPrinter().print(cu);

        assertEqualsStringIgnoringEol(
                "@Documented\n" + "@Repeatable\n"
                        + "package com.github.javaparser;\n"
                        + "\n"
                        + "import java.lang.annotation.Documented;\n"
                        + "import java.lang.annotation.Repeatable;\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "@interface Annotation {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    String value();\n"
                        + "}\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "class Class<@Documented @Repeatable T> {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    byte b;\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    Class(@Documented @Repeatable int i) {\n"
                        + "        @Documented\n"
                        + "        @Repeatable\n"
                        + "        short s;\n"
                        + "    }\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    void method(@Documented @Repeatable Class this) {\n"
                        + "        for (@Deprecated int i : arr4[0]) {\n"
                        + "            x--;\n"
                        + "        }\n"
                        + "    }\n"
                        + "\n"
                        + "    void method(@Documented @Repeatable Class this, int i) {\n"
                        + "    }\n"
                        + "}\n"
                        + "\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "enum Foo {\n"
                        + "\n"
                        + "    @Documented\n"
                        + "    @Repeatable\n"
                        + "    BAR\n"
                        + "}\n"
                        + "@Documented\n"
                        + "@Repeatable\n"
                        + "module foo.bar {\n"
                        + "}\n",
                printed);
    }

    @Test
    public void testIssue2578() {
        String code = "class C{\n" + "  //orphan\n" + "  /*orphan*/\n" + "}";
        CompilationUnit cu = parser.parse(code);
        TypeDeclaration td = cu.findFirst(TypeDeclaration.class).get();
        assertEquals(2, td.getAllContainedComments().size());
        td.setPublic(true); // --- simple AST change -----
        assertEquals(2, td.getAllContainedComments().size()); // the orphaned comments exist
    }

    @Test
    public void testIssue2535() {

        String code = "public class A {\n" + " public static A m() {\n"
                + "  System.out.println(\"\");\n"
                + "  // TODO\n"
                + "  /* TODO */\n"
                + "  /** TODO */\n"
                + " }\n"
                + "}";

        JavaParserAdapter defaultParser = StaticJavaParser.newParserAdapter();

        CompilationUnit cu = defaultParser.parse(code);

        // default indent is 4 spaces
        assertTrue(cu.toString().contains("        // TODO"));
        assertTrue(cu.toString().contains("        /* TODO */"));
    }

    @Test
    public void testIndentationWithDefaultSize() {
        Indentation indentation = new Indentation(IndentType.SPACES);
        assertTrue(indentation.getSize() == 4);
        assertEquals("    ", indentation.getIndent());
        // on-the-fly modification
        indentation.setSize(2);
        assertTrue(indentation.getSize() == 2);
        assertEquals("  ", indentation.getIndent());
    }

    @Test
    public void testIndentationWithCustomSize() {
        Indentation indentation = new Indentation(IndentType.TABS, 2);
        assertTrue(indentation.getSize() == 2);
        assertEquals("\t\t", indentation.getIndent());
    }

    @Test
    public void testIndentationWithOnTheFlyModifcation() {
        Indentation indentation = new Indentation(IndentType.SPACES);
        // on-the-fly modification
        indentation.setSize(2);
        assertTrue(indentation.getSize() == 2);
        assertEquals("  ", indentation.getIndent());
        indentation.setType(IndentType.TABS);
        assertTrue(indentation.getType() == IndentType.TABS);
        assertEquals("\t\t", indentation.getIndent());
    }

    @Test
    public void testSwitchDefault() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            default ->\n"
                + "                System.out.println(-1);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testSwitchNullDefault() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case null, default ->\n"
                + "                System.out.println(-1);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testSwitchPattern() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case String s ->\n"
                + "                System.out.println(s);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testSwitchUnnamedPattern() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case String _ ->\n"
                + "                System.out.println(42);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testSwitchPatternWithGuard() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case String s when s.length() > 5 ->\n"
                + "                System.out.println(s);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testNestedRecordPattern() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case TwoBox(String s, Box(Integer i)) ->\n"
                + "                System.out.println(s);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testUnnamedPattern() {
        String code = "class Foo {\n" + "\n"
                + "    void foo(Integer arg) {\n"
                + "        switch(foo) {\n"
                + "            case TwoBox(String s, Box(_)) ->\n"
                + "                System.out.println(s);\n"
                + "        }\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testMarkdownComment() {
        String code = "class Foo {\n" + "\n"
                + "    /// This is a markdown comment\n"
                + "    /// for the foo method\n"
                + "    void foo(Integer arg) {\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void markdownCommentBuiltInCodeIsIndented() {
        assertMarkdownComment("/// Doc.\n/// Two.", "    /// Doc.\n    /// Two.\n");
    }

    @Test
    public void markdownCommentIndentationOfTheContentIsReplaced() {
        assertMarkdownComment("  /// Doc.\n  /// Two.", "    /// Doc.\n    /// Two.\n");
    }

    @Test
    public void markdownCommentBlankLineIsNotIndented() {
        assertMarkdownComment("/// Doc.\n\n/// Two.", "    /// Doc.\n\n    /// Two.\n");
    }

    @Test
    public void markdownCommentWhitespaceOfTheTextIsKept() {
        assertMarkdownComment("/// Doc.\n///     code  \n///", "    /// Doc.\n    ///     code  \n    ///\n");
    }

    // issue 5448
    @Test
    public void markdownCommentMadeOnlyOfLineBreaksIsNotPrinted() {
        assertMarkdownComment("\n", "");
    }

    /*
     * Sets a comment with the given content on a field, and checks the lines that both pretty printers print in front of
     * the field.
     */
    private void assertMarkdownComment(String content, String expectedLines) {
        CompilationUnit cu = parser.parse("class A {\n    int a;\n}\n");
        cu.findFirst(FieldDeclaration.class).get().setComment(new MarkdownComment(content));
        String expected = "class A {\n\n" + expectedLines + "    int a;\n}\n";

        assertEqualsStringIgnoringEol(expected, new DefaultPrettyPrinter().print(cu));
        assertEqualsStringIgnoringEol(expected, new PrettyPrinter().print(cu));
    }

    @Test
    public void testSingleLineComment() {
        String code = "class Foo {\n" + "\n"
                + "    // This is a single line comment for the foo method\n"
                + "    void foo(Integer arg) {\n"
                + "    }\n"
                + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }

    @Test
    public void testModuleImport() {
        String code = "import module java.base;\n\n" + "class Foo {\n" + "}\n";

        CompilationUnit cu = parser.parse(code);
        assertEqualsStringIgnoringEol(code, new DefaultPrettyPrinter().print(cu));
    }
}
