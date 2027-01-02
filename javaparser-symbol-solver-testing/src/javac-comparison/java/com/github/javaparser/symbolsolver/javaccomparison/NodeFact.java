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
import com.github.javaparser.Range;

/**
 * What one tool says about one node: where the node is, what kind of node it is, its type and the
 * declaration it refers to. One fact is one line of a facts file.
 */
final class NodeFact {

    /** Flag: the node is nested in a lambda. */
    static final char IN_LAMBDA = 'L';

    /** Flag: the node is a string concatenation whose right operand is a string literal. */
    static final char STRING_CONCATENATION = 'S';

    private static final String SEPARATOR = "\t";
    private static final int FIELDS_WITHOUT_FLAGS = 8;

    final String file;
    final Range range;
    /** javac: the name of a Tree.Kind. JavaParser: the simple name of the class of the node. */
    final String kind;
    /** A normalised type, or one of the values of {@link Answer}. */
    final String type;
    /** A normalised declaration, or one of the values of {@link Answer}. */
    final String declaration;

    final String flags;

    NodeFact(String file, Range range, String kind, String type, String declaration, String flags) {
        this.file = file;
        this.range = range;
        this.kind = kind;
        this.type = type;
        this.declaration = declaration;
        this.flags = flags;
    }

    static NodeFact parse(String text) {
        String[] fields = text.split(SEPARATOR, -1);
        if (fields.length < FIELDS_WITHOUT_FLAGS) {
            throw new IllegalArgumentException("Not a fact: " + text);
        }
        Position begin = new Position(Integer.parseInt(fields[1]), Integer.parseInt(fields[2]));
        Position end = new Position(Integer.parseInt(fields[3]), Integer.parseInt(fields[4]));
        String flags = fields.length > FIELDS_WITHOUT_FLAGS ? fields[FIELDS_WITHOUT_FLAGS] : "";
        return new NodeFact(fields[0], new Range(begin, end), fields[5], fields[6], fields[7], flags);
    }

    String toLine() {
        return String.join(SEPARATOR, position(), kind, type, declaration, flags);
    }

    boolean has(char flag) {
        return flags.indexOf(flag) >= 0;
    }

    /** File and range: two facts with the same position are about the same piece of source. */
    String position() {
        return String.join(
                SEPARATOR,
                file,
                String.valueOf(range.begin.line),
                String.valueOf(range.begin.column),
                String.valueOf(range.end.line),
                String.valueOf(range.end.column));
    }

    String location() {
        return file + ":" + range.begin.line + ":" + range.begin.column;
    }
}
