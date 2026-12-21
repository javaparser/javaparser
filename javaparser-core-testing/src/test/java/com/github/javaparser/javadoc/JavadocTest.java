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

package com.github.javaparser.javadoc;

import static com.github.javaparser.javadoc.description.JavadocInlineTag.Type.*;
import static com.github.javaparser.utils.TestUtils.assertEqualsStringIgnoringEol;
import static java.util.stream.Collectors.toList;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParserAdapter;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.javadoc.description.JavadocDescription;
import com.github.javaparser.javadoc.description.JavadocDescriptionElement;
import com.github.javaparser.javadoc.description.JavadocInlineTag;
import com.github.javaparser.javadoc.description.JavadocSnippet;
import com.github.javaparser.utils.LineSeparator;
import java.util.List;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;

class JavadocTest {

    /** A line separator different from the system one, so that the tests using it fail on every platform. */
    private static final String OTHER_EOL = "\n".equals(System.lineSeparator()) ? "\r\n" : "\n";

    private final JavaParserAdapter parser = StaticJavaParser.newParserAdapter();

    @Test
    void toTextForEmptyJavadoc() {
        Javadoc javadoc = new Javadoc(new JavadocDescription());
        assertEquals("", javadoc.toText());
    }

    @Test
    void toTextForJavadocWithTwoLinesOfJustDescription() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"));
        assertEquals("first line" + LineSeparator.SYSTEM + "second line" + LineSeparator.SYSTEM, javadoc.toText());
    }

    @Test
    void toTextForJavadocWithTwoLinesOfJustDescriptionAndOneBlockTag() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"));
        javadoc.addBlockTag("foo", "something useful");
        assertEquals(
                "first line" + LineSeparator.SYSTEM + "second line" + LineSeparator.SYSTEM + LineSeparator.SYSTEM
                        + "@foo something useful" + LineSeparator.SYSTEM,
                javadoc.toText());
    }

    @Test
    void toCommentForEmptyJavadoc() {
        Javadoc javadoc = new Javadoc(new JavadocDescription());
        assertEquals(new TraditionalJavadocComment("" + LineSeparator.SYSTEM + "\t\t "), javadoc.toComment("\t\t"));
    }

    @Test
    void toCommentorJavadocWithTwoLinesOfJustDescription() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"));
        assertEquals(
                new TraditionalJavadocComment("" + LineSeparator.SYSTEM + "\t\t * first line" + LineSeparator.SYSTEM
                        + "\t\t * second line" + LineSeparator.SYSTEM + "\t\t "),
                javadoc.toComment("\t\t"));
    }

    @Test
    void toCommentForJavadocWithDescriptionLinesSeparatedByAnotherLineSeparator() {
        Javadoc javadoc = new Javadoc(JavadocDescription.parseText("first line" + OTHER_EOL + "second line"));
        assertEquals(
                new TraditionalJavadocComment("" + LineSeparator.SYSTEM + " * first line" + LineSeparator.SYSTEM
                        + " * second line" + LineSeparator.SYSTEM + " "),
                javadoc.toComment());
    }

    @Test
    void toCommentWithLineSeparator() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"));
        javadoc.addBlockTag("foo", "something useful");
        assertEquals(
                new TraditionalJavadocComment("" + OTHER_EOL + "\t * first line" + OTHER_EOL + "\t * second line"
                        + OTHER_EOL + "\t * " + OTHER_EOL + "\t * @foo something useful" + OTHER_EOL + "\t "),
                javadoc.toComment("\t", LineSeparator.lookup(OTHER_EOL).get()));
    }

    @Test
    void toCommentForJavadocWithTwoLinesOfJustDescriptionAndOneBlockTag() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"));
        javadoc.addBlockTag("foo", "something useful");
        assertEquals(
                new TraditionalJavadocComment("" + LineSeparator.SYSTEM + "\t\t * first line" + LineSeparator.SYSTEM
                        + "\t\t * second line" + LineSeparator.SYSTEM + "\t\t * " + LineSeparator.SYSTEM
                        + "\t\t * @foo something useful" + LineSeparator.SYSTEM + "\t\t "),
                javadoc.toComment("\t\t"));
    }

    @Test
    void toCommentForMarkdownJavadocWithTwoLinesOfJustDescription() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"), true);
        assertEquals(
                new MarkdownComment("/// first line" + LineSeparator.SYSTEM + "\t\t/// second line"),
                javadoc.toComment("\t\t"));
        assertEquals(
                new MarkdownComment("/// first line" + LineSeparator.SYSTEM + "/// second line"), javadoc.toComment());
    }

    @Test
    void toCommentForMarkdownJavadocWithOneBlockTag() {
        Javadoc javadoc = new Javadoc(JavadocDescription.parseText("first line"), true);
        javadoc.addBlockTag("foo", "something useful");
        assertEquals(
                new MarkdownComment("/// first line" + LineSeparator.SYSTEM + "\t\t///" + LineSeparator.SYSTEM
                        + "\t\t/// @foo something useful"),
                javadoc.toComment("\t\t"));
    }

    @Test
    void toCommentForEmptyMarkdownJavadoc() {
        Javadoc javadoc = new Javadoc(new JavadocDescription(), true);
        assertEquals(new MarkdownComment("///"), javadoc.toComment("\t\t"));
    }

    /** The given line separator goes between the lines, whatever line separator the text uses. */
    @Test
    void toCommentForMarkdownJavadocWithLineSeparator() {
        Javadoc javadoc =
                new Javadoc(JavadocDescription.parseText("first line" + LineSeparator.SYSTEM + "second line"), true);
        assertEquals(
                new MarkdownComment("/// first line" + OTHER_EOL + "\t/// second line"),
                javadoc.toComment("\t", LineSeparator.lookup(OTHER_EOL).get()));
    }

    /** Writing back a parsed Markdown Javadoc with the source indentation and line separator gives the same comment. */
    @Test
    void toCommentForParsedMarkdownJavadocGivesTheParsedComment() {
        CompilationUnit cu = parser.parse(
                "class A {\n" + "    /// Doc.\n" + "    ///\n" + "    /// @since 1\n" + "    int x;\n" + "}\n");
        FieldDeclaration field = cu.findFirst(FieldDeclaration.class).get();
        assertEquals(field.getComment().get(), field.getJavadoc().get().toComment("    ", LineSeparator.LF));
    }

    @Test
    void descriptionAndBlockTagsAreRetrievable() {
        Javadoc javadoc = parser.parseJavadoc(
                "first line" + LineSeparator.SYSTEM + "second line" + LineSeparator.SYSTEM + LineSeparator.SYSTEM
                        + "@param node a node" + LineSeparator.SYSTEM + "@return result the result",
                false);
        assertEquals(
                "first line" + LineSeparator.SYSTEM + "second line",
                javadoc.getDescription().toText());
        assertEquals(2, javadoc.getBlockTags().size());
    }

    @Test
    void inlineTagsAreParsable() {
        String docText = "Returns the {@link TOFilename}s of all files that existed during the requested"
                + LineSeparator.SYSTEM + "{@link TOVersion}. Set {@systemProperty JAVA_HOME} correctly."
                + LineSeparator.SYSTEM + ""
                + LineSeparator.SYSTEM + "@param versionID the id of the {@link TOVersion}."
                + LineSeparator.SYSTEM + "@return the filenames"
                + LineSeparator.SYSTEM
                + "@throws InvalidIDException if the {@link IPersistence} doesn't recognize the given versionID."
                + LineSeparator.SYSTEM;
        Javadoc javadoc = parser.parseJavadoc(docText, false);

        List<JavadocInlineTag> inlineTags = javadoc.getDescription().getElements().stream()
                .filter(element -> element instanceof JavadocInlineTag)
                .map(element -> (JavadocInlineTag) element)
                .collect(toList());

        assertEquals("link", inlineTags.get(0).getName());
        assertEquals(" TOFilename", inlineTags.get(0).getContent());
        assertEquals(LINK, inlineTags.get(0).getType());
        assertEquals("link", inlineTags.get(1).getName());
        assertEquals(" TOVersion", inlineTags.get(1).getContent());
        assertEquals(LINK, inlineTags.get(1).getType());
        assertEquals("systemProperty", inlineTags.get(2).getName());
        assertEquals(" JAVA_HOME", inlineTags.get(2).getContent());
        assertEquals(SYSTEM_PROPERTY, inlineTags.get(2).getType());

        String javadocText = javadoc.toText();
        assertTrue(javadocText.contains("{@link TOVersion}"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"{x}", "{{x}}", "x{y}", "{x}\n{y}", "{@literal x}"})
    void inlineCodeRetainsBalancedBraces(String code) {
        String text = "Before {@code " + code + "} after.";
        JavadocDescription description = parser.parseJavadoc(text, false).getDescription();
        List<JavadocDescriptionElement> elements = description.getElements();

        assertEquals(3, elements.size());
        assertEquals(new JavadocSnippet("Before "), elements.get(0));
        JavadocInlineTag inlineTag = (JavadocInlineTag) elements.get(1);
        assertEquals("code", inlineTag.getName());
        assertEquals(CODE, inlineTag.getType());
        assertEqualsStringIgnoringEol(" " + code, inlineTag.getContent());
        assertEquals(new JavadocSnippet(" after."), elements.get(2));
        assertEqualsStringIgnoringEol(text, description.toText());
    }

    @ParameterizedTest
    @CsvSource({"literal, LITERAL", "link, LINK", "custom, UNKNOWN"})
    void otherInlineTagsRetainBalancedBraces(String name, JavadocInlineTag.Type type) {
        String text = "{@" + name + " {x}}";
        JavadocDescription description = JavadocDescription.parseText(text);

        assertEquals(1, description.getElements().size());
        assertEquals(
                new JavadocInlineTag(name, type, " {x}"),
                description.getElements().get(0));
        assertEquals(text, description.toText());
    }

    @Test
    void adjacentInlineTagsRetainBalancedBraces() {
        String text = "Before {@code {a}}{@literal {b}} after.";
        JavadocDescription description = JavadocDescription.parseText(text);
        List<JavadocDescriptionElement> elements = description.getElements();

        assertEquals(4, elements.size());
        assertEquals(new JavadocSnippet("Before "), elements.get(0));
        assertEquals(new JavadocInlineTag("code", CODE, " {a}"), elements.get(1));
        assertEquals(new JavadocInlineTag("literal", LITERAL, " {b}"), elements.get(2));
        assertEquals(new JavadocSnippet(" after."), elements.get(3));
        assertEquals(text, description.toText());
    }

    @ParameterizedTest
    @ValueSource(
            strings = {
                "Plain {x} text",
                "Before {@code x",
                "Before {@code {x}",
                "Use {@code if (x) {} then {@link Foo}."
            })
    void incompleteInlineTagsRemainText(String text) {
        JavadocDescription description = JavadocDescription.parseText(text);

        assertEquals(1, description.getElements().size());
        assertEquals(new JavadocSnippet(text), description.getElements().get(0));
        assertEquals(text, description.toText());
    }

    @Test
    void emptyLinesBetweenBlockTagsGetsFiltered() {
        String comment = " * The type of the Object to be mapped." + LineSeparator.SYSTEM
                + " * This interface maps the given Objects to existing ones in the database and"
                + LineSeparator.SYSTEM + " * saves them."
                + LineSeparator.SYSTEM + " * "
                + LineSeparator.SYSTEM + " * @author censored"
                + LineSeparator.SYSTEM + " * "
                + LineSeparator.SYSTEM + " * @param <T>"
                + LineSeparator.SYSTEM;
        Javadoc javadoc = parser.parseJavadoc(comment, false);
        assertEquals(2, javadoc.getBlockTags().size());
    }

    @Test
    void markdownJavadocParsed() {
        String comment = "/// The type of the Object to be mapped." + LineSeparator.SYSTEM
                + "    /// This interface maps the given Objects to existing ones in the database and"
                + LineSeparator.SYSTEM + "    /// saves them."
                + LineSeparator.SYSTEM + "    /// "
                + LineSeparator.SYSTEM + "    /// @author censored"
                + LineSeparator.SYSTEM + "    /// "
                + LineSeparator.SYSTEM + "    /// @param <T>"
                + LineSeparator.SYSTEM;
        Javadoc javadoc = parser.parseJavadoc(comment, true);
        assertEqualsStringIgnoringEol(
                "The type of the Object to be mapped.\n"
                        + "This interface maps the given Objects to existing ones in the database and\n"
                        + "saves them.",
                javadoc.getDescription().toText());
        assertEquals(2, javadoc.getBlockTags().size());
        assertEquals("@author censored", javadoc.getBlockTags().get(0).toText());
        assertEquals("@param <T>", javadoc.getBlockTags().get(1).toText());
    }

    @Test
    void blockTagModificationWorks() {
        Javadoc javadoc = new Javadoc(new JavadocDescription());

        assertEquals(0, javadoc.getBlockTags().size());
        JavadocBlockTag blockTag = new JavadocBlockTag(JavadocBlockTag.Type.RETURN, "a value");
        javadoc.addBlockTag(blockTag);

        assertEquals(1, javadoc.getBlockTags().size());
        assertEquals(blockTag, javadoc.getBlockTags().get(0));

        assertEquals(blockTag, javadoc.getBlockTags().remove(0));
        assertEquals(0, javadoc.getBlockTags().size());
    }

    @Test
    void descriptionModificationWorks() {
        JavadocDescription description = new JavadocDescription();

        assertEquals(0, description.getElements().size());

        JavadocDescriptionElement inlineTag = new JavadocInlineTag("inheritDoc", INHERIT_DOC, "");
        assertTrue(description.addElement(inlineTag));

        assertEquals(1, description.getElements().size());
        assertEquals(inlineTag, description.getElements().get(0));

        assertEquals(inlineTag, description.getElements().remove(0));
        assertEquals(0, description.getElements().size());
    }

    @Test
    void issue1533() {
        CompilationUnit compilationUnit =
                parser.parse("/** hallo {@link Foo} welt */ public interface Foo extends Comparable { }");
        List<JavadocDescriptionElement> elements =
                compilationUnit.getType(0).getJavadoc().get().getDescription().getElements();
        assertEquals(3, elements.size());
        assertEquals(new JavadocSnippet("hallo "), elements.get(0));
        assertEquals(new JavadocInlineTag("link", LINK, " Foo"), elements.get(1));
        assertEquals(new JavadocSnippet(" welt"), elements.get(2));
    }
}
