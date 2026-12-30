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
package com.github.javaparser.ast.visitor;

import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.type.ArrayType;

/**
 * A visitor that compares types whatever the place of their brackets, and without their comments: "int[] x" and
 * "int y[]" declare two variables of the same type.
 */
public class TypeEqualsVisitor extends NoCommentEqualsVisitor {

    private static final TypeEqualsVisitor SINGLETON = new TypeEqualsVisitor();

    /**
     * Returns true if the two nodes are the same type.
     */
    public static boolean equals(final Node n, final Node n2) {
        return SINGLETON.nodeEquals(n, n2);
    }

    /**
     * Compares two arrays without their origin, which only says where the brackets are written.
     */
    @Override
    public Boolean visit(final ArrayType n, final Visitable arg) {
        final ArrayType n2 = (ArrayType) arg;
        return nodeEquals(n.getComponentType(), n2.getComponentType())
                && nodesEquals(n.getAnnotations(), n2.getAnnotations());
    }
}
