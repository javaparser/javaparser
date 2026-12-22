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

import com.github.javaparser.ast.comments.JavadocComment;
import com.github.javaparser.ast.comments.MarkdownComment;
import com.github.javaparser.ast.comments.TraditionalJavadocComment;
import com.github.javaparser.javadoc.description.JavadocDescription;
import com.github.javaparser.utils.LineSeparator;
import java.util.LinkedList;
import java.util.List;

/**
 * The structured content of a single Javadoc comment.
 * <p>
 * It is composed by a description and a list of block tags.
 * <p>
 * An example would be the text contained in this very Javadoc comment. At the moment
 * of this writing this comment does not contain any block tags (such as {@code @see AnotherClass})
 */
public class Javadoc {

    private JavadocDescription description;

    private List<JavadocBlockTag> blockTags;

    private boolean isMarkdownComment;

    public Javadoc(JavadocDescription description) {
        this.description = description;
        this.blockTags = new LinkedList<>();
    }

    public Javadoc(JavadocDescription description, boolean isMarkdownComment) {
        this(description);
        this.isMarkdownComment = isMarkdownComment;
    }

    public Javadoc addBlockTag(JavadocBlockTag blockTag) {
        this.blockTags.add(blockTag);
        return this;
    }

    /**
     * For tags like "@return good things" where
     * tagName is "return",
     * and the rest is content.
     */
    public Javadoc addBlockTag(String tagName, String content) {
        return addBlockTag(new JavadocBlockTag(tagName, content));
    }

    /**
     * For tags like "@param abc this is a parameter" where
     * tagName is "param",
     * parameter is "abc"
     * and the rest is content.
     */
    public Javadoc addBlockTag(String tagName, String parameter, String content) {
        return addBlockTag(tagName, parameter + " " + content);
    }

    public Javadoc addBlockTag(String tagName) {
        return addBlockTag(tagName, "");
    }

    /**
     * Return the text content of the document. It does not containing trailing spaces and asterisks
     * at the start of the line.
     */
    public String toText() {
        StringBuilder sb = new StringBuilder();
        if (!description.isEmpty()) {
            sb.append(description.toText());
            sb.append(LineSeparator.SYSTEM);
        }
        if (!blockTags.isEmpty()) {
            sb.append(LineSeparator.SYSTEM);
        }
        blockTags.forEach(bt -> {
            sb.append(bt.toText());
            sb.append(LineSeparator.SYSTEM);
        });
        return sb.toString();
    }

    /**
     * Create a JavadocComment, by formatting the text of the Javadoc using no indentation (expecting the pretty printer to do the formatting.)
     */
    public JavadocComment toComment() {
        return toComment("");
    }

    /**
     * Create a JavadocComment, by formatting the text of the Javadoc using the given indentation.
     */
    public JavadocComment toComment(String indentation) {
        return toComment(indentation, LineSeparator.SYSTEM);
    }

    /**
     * Create a JavadocComment, by formatting the text of the Javadoc using the given indentation and line separator.
     * Each line of the text gets the comment prefix, whatever line separator the text uses.
     * For a Markdown comment, the indentation applies to the following lines only: the first line is printed at the
     * position of the comment.
     */
    public JavadocComment toComment(String indentation, LineSeparator lineSeparator) {
        for (char c : indentation.toCharArray()) {
            if (!Character.isWhitespace(c)) {
                throw new IllegalArgumentException(
                        "The indentation string should be composed only by whitespace characters");
            }
        }
        final String text = toText();
        if (isMarkdownComment) {
            // The content of a Markdown comment starts with the first "///" and ends with the
            // last line: unlike a traditional comment, there is no line break before the first
            // line or after the last one. The first line also carries no indentation, as the
            // printer writes it at the position of the comment; the following lines do.
            // An empty line is written as "///" alone, as the parser gives it.
            StringBuilder sb = new StringBuilder();
            String[] lines = text.split("\\R");
            for (int i = 0; i < lines.length; i++) {
                if (i > 0) {
                    sb.append(lineSeparator);
                    sb.append(indentation);
                }
                sb.append("///");
                if (!lines[i].isEmpty()) {
                    sb.append(" ");
                    sb.append(lines[i]);
                }
            }
            return new MarkdownComment(sb.toString());
        }
        StringBuilder sb = new StringBuilder();
        sb.append(lineSeparator);
        if (!text.isEmpty()) {
            for (String line : text.split("\\R")) {
                sb.append(indentation);
                sb.append(" * ");
                sb.append(line);
                sb.append(lineSeparator);
            }
        }
        sb.append(indentation);
        sb.append(" ");
        return new TraditionalJavadocComment(sb.toString());
    }

    public JavadocDescription getDescription() {
        return description;
    }

    /**
     * @return the current List of associated JavadocBlockTags
     */
    public List<JavadocBlockTag> getBlockTags() {
        return this.blockTags;
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) return true;
        if (o == null || getClass() != o.getClass()) return false;
        Javadoc document = (Javadoc) o;
        return description.equals(document.description) && blockTags.equals(document.blockTags);
    }

    @Override
    public int hashCode() {
        int result = description.hashCode();
        result = 31 * result + blockTags.hashCode();
        return result;
    }

    @Override
    public String toString() {
        return "Javadoc{" + "description=" + description + ", blockTags=" + blockTags + '}';
    }
}
