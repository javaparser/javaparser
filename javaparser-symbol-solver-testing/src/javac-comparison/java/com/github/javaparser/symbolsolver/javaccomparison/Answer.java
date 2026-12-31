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

/**
 * The vocabulary shared by the two sides of the comparison: how an answer that is not a type or a
 * declaration is written, and how declarations are written.
 */
final class Answer {

    /** The tool has no answer here, optionally followed by ':' and the reason. */
    static final String NOT_AVAILABLE = "!NA";

    /** javac: the tree is the name of a package, which has no type and no declaration to compare. */
    static final String PACKAGE = NOT_AVAILABLE + ":PACKAGE";

    /** javac: the tree is a type variable used as a name. */
    static final String TYPE_VARIABLE = NOT_AVAILABLE + ":TYPE_PARAMETER";

    /** javac: the constructor of an anonymous class, which has no counterpart in JavaParser. */
    static final String ANONYMOUS_CLASS_CONSTRUCTOR = NOT_AVAILABLE + ":ANONYMOUS_CLASS_CONSTRUCTOR";
    static final String ARRAY_CONSTRUCTOR = NOT_AVAILABLE + ":ARRAY_CONSTRUCTOR";

    /** The question was not asked for this node. */
    static final String NOT_ASKED = "!SKIP";

    /** JavaParser threw UnsolvedSymbolException. */
    static final String UNSOLVED = "!UNSOLVED";

    /** JavaParser threw something else; followed by the exception and the method that threw it. */
    static final String EXCEPTION = "!EXC:";

    /** Prefix of a local variable or parameter: "L name@line". */
    static final String LOCAL = "L ";

    /** Prefix of a field or enum constant: "F owner#name". */
    static final String FIELD = "F ";

    /** Prefix of a method or constructor: "M owner#name(erased parameter types)". */
    static final String METHOD = "M ";

    /** Prefix of a type: "T qualified.Name". */
    static final String TYPE = "T ";

    /** The name of every constructor. */
    static final String CONSTRUCTOR = "<init>";

    /** The length of an array. */
    static final String ARRAY_LENGTH = "F <array>#length";

    /** JavaParser returned null. */
    static final String NULL_RESULT = "!EXC:NullResult";

    /** JavaParser left an inference variable in a type. */
    static final String INFERENCE_VARIABLE = "<inference-variable>";

    /** Between the owner of a member and its name. */
    static final char MEMBER = '#';

    /** Between the name of a local variable and the line of its declaration. */
    static final char LINE = '@';

    /** The line of a declaration is not known. */
    static final String UNKNOWN_LINE = "?";

    /** Between the line and the column of the name of a local variable. */
    static final String COLUMN = ":";

    /** Owner of the members of an anonymous class. */
    static final String ANONYMOUS_CLASS = "<anonymous>";

    /** Prefix of the name of a local class, and of a class that is a member of a local or anonymous class. */
    static final String LOCAL_CLASS = "<local>.";

    static final String OBJECT = Object.class.getCanonicalName();
    static final String STRING = String.class.getCanonicalName();
    static final String VOID = "void";
    static final String NULL = "null";

    /** Suffix of an array type. */
    static final String ARRAY = "[]";

    static final String UNBOUNDED_WILDCARD = "?";
    static final String SUPER_WILDCARD = "? super ";
    static final String EXTENDS_WILDCARD = "? extends ";

    /** Between the components of an intersection type and of a union type. */
    static final String INTERSECTION = "&";

    static final String UNION = "|";

    /** In place of a type nested too deep to be printed. */
    static final String TRUNCATED = "...";

    /**
     * Whether a captured type is told apart from the wildcard it captures (system property
     * {@code comparison.captures}). By default it is not: the solver has no capture conversion.
     */
    static final boolean CAPTURES_DISTINGUISHED = Boolean.getBoolean("comparison.captures");

    static final String CAPTURE = "capture of ";

    static String notAvailable(Object reason) {
        return NOT_AVAILABLE + ":" + reason;
    }

    static boolean isAnswer(String value) {
        return !value.startsWith("!");
    }

    private Answer() {}
}
