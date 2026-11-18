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

package com.github.javaparser.utils;

import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.ParseResult;
import com.github.javaparser.ast.CompilationUnit;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class SourceZipTest {

    @TempDir
    Path tempDir;

    private final Path testDir = CodeGenerationUtils.mavenModuleRoot(SourceZipTest.class)
            .resolve(Paths.get(
                    "..",
                    "javaparser-core-testing",
                    "src",
                    "test",
                    "resources",
                    "com",
                    "github",
                    "javaparser",
                    "source_zip"))
            .normalize();

    @Test
    void parseTestDirectory() throws IOException {
        SourceZip sourceZip = new SourceZip(testDir.resolve("test.zip"));
        List<Pair<Path, ParseResult<CompilationUnit>>> results = sourceZip.parse();
        assertEquals(3, results.size());
        List<CompilationUnit> units = new ArrayList<>();
        for (Pair<Path, ParseResult<CompilationUnit>> pr : results) {
            units.add(pr.b.getResult().get());
        }
        assertTrue(units.stream().noneMatch(unit -> unit.getTypes().isEmpty()));
    }

    @Test
    void parseTestDirectoryWithCallback() throws IOException {
        SourceZip sourceZip = new SourceZip(testDir.resolve("test.zip"));
        List<Pair<Path, ParseResult<CompilationUnit>>> results = new ArrayList<>();

        sourceZip.parse((path, result) -> results.add(new Pair<>(path, result)));

        assertEquals(3, results.size());
        List<CompilationUnit> units = new ArrayList<>();
        for (Pair<Path, ParseResult<CompilationUnit>> pr : results) {
            units.add(pr.b.getResult().get());
        }
        assertTrue(units.stream().noneMatch(unit -> unit.getTypes().isEmpty()));
    }

    @Test
    void dirAsZipIsNotAllowed() {
        assertThrows(IOException.class, () -> new SourceZip(testDir.resolve("test")).parse());
    }

    @Test
    void fileAsZipIsNotAllowed() {
        assertThrows(IOException.class, () -> new SourceZip(testDir.resolve("test.txt")).parse());
    }

    @ParameterizedTest
    @ValueSource(strings = {"../../Evil.java", "a/../../Evil.java", "/tmp/Evil.java"})
    void entryThatIsNotARelativePathInsideTheZipIsNotAllowed(String entryName) throws IOException {
        Path zip = zipWithEntries(entryName);
        List<Path> paths = new ArrayList<>();

        assertThrows(IOException.class, () -> new SourceZip(zip).parse((path, result) -> paths.add(path)));
        assertTrue(paths.isEmpty());
    }

    @ParameterizedTest
    @ValueSource(strings = {"..foo/X.java", "a/../b/X.java", "a/b/X.java"})
    void entryThatIsARelativePathInsideTheZipIsStillParsed(String entryName) throws IOException {
        Path zip = zipWithEntries(entryName);
        List<Path> paths = new ArrayList<>();

        new SourceZip(zip).parse((path, result) -> {
            assertTrue(result.isSuccessful());
            paths.add(path);
        });

        assertEquals(Collections.singletonList(Paths.get(entryName)), paths);
    }

    @Test
    void aBadEntryIsRejectedBeforeAnyEntryIsPassedToTheCallback() throws IOException {
        Path zip = zipWithEntries("good/A.java", "good/B.java", "../Evil.java", "good/C.java");
        List<Path> paths = new ArrayList<>();

        assertThrows(IOException.class, () -> new SourceZip(zip).parse((path, result) -> paths.add(path)));
        assertTrue(paths.isEmpty());
    }

    private Path zipWithEntries(String... entryNames) throws IOException {
        Path zip = tempDir.resolve("entries.zip");
        try (ZipOutputStream out = new ZipOutputStream(Files.newOutputStream(zip))) {
            for (String entryName : entryNames) {
                out.putNextEntry(new ZipEntry(entryName));
                out.write("class X {}".getBytes(StandardCharsets.UTF_8));
                out.closeEntry();
            }
        }
        return zip;
    }
}
