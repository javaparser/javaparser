/*
 * Copyright (C) 2015-2016 Federico Tomassetti
 * Copyright (C) 2017-2026 The JavaParser Team.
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

package com.github.javaparser.symbolsolver.resolution.typesolvers;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.symbolsolver.cache.NoCache;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collections;
import java.util.HashSet;
import java.util.Optional;
import java.util.Set;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/** The files of a directory are not parsed if they cannot declare the type. */
class JavaParserTypeSolverLookupTest {

    @TempDir
    Path dir;

    private void write(String file, String code) throws IOException {
        Files.write(dir.resolve(file), code.getBytes(StandardCharsets.UTF_8));
    }

    /** Records which files are parsed. */
    private final Set<String> parsed = new HashSet<>();

    private JavaParserTypeSolver solver() {
        NoCache<Path, Optional<CompilationUnit>> files = new NoCache<Path, Optional<CompilationUnit>>() {
            @Override
            public void put(Path key, Optional<CompilationUnit> value) {
                if (value.isPresent()) {
                    parsed.add(key.getFileName().toString());
                }
            }
        };
        return new JavaParserTypeSolver(dir, new JavaParser(), files, NoCache.create(), NoCache.create());
    }

    @Test
    void onlyTheFilesThatCouldDeclareTheTypeAreParsed() throws IOException {
        write("A.java", "class A {} class Other { static class Nested {} }");
        write("B.java", "class B { Other other; } // Missing");
        write("C.java", "class C { String s = \"class Other\"; }");
        JavaParserTypeSolver solver = solver();
        assertFalse(solver.tryToSolveType("String").isSolved());
        assertFalse(solver.tryToSolveType("Missing").isSolved());
        assertEquals(Collections.emptySet(), parsed);
        assertTrue(solver.tryToSolveType("Other").isSolved());
        assertTrue(solver.tryToSolveType("Other.Nested").isSolved());
        assertFalse(parsed.contains("B.java"));
    }

    @Test
    void unusualDeclarationsAreFound() throws IOException {
        write(
                "A.java",
                "class\n\n  /* a comment */ // another one\n  First {} @interface Second {} enum Third {}"
                        + " final class $Fourth {} class \u00c9t\u00e9<T> {} interface Sixth<T> {}");
        write("B.java", "class \\u0053eventh {} cl\\u0061ss Eighth {}");
        JavaParserTypeSolver solver = solver();
        for (String name :
                new String[] {"First", "Second", "Third", "$Fourth", "\u00c9t\u00e9", "Sixth", "Seventh", "Eighth"}) {
            if (name.equals("Seventh")) {
                // the parser does not translate the escapes by default, the file has to be parsed anyway
                solver.tryToSolveType(name);
                assertTrue(parsed.contains("B.java"));
                break;
            }
            assertTrue(solver.tryToSolveType(name).isSolved(), name);
        }
    }
}
