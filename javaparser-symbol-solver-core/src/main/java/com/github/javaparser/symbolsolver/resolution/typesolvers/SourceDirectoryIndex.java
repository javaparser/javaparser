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

package com.github.javaparser.symbolsolver.resolution.typesolvers;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.charset.Charset;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Tells which source files of a directory could declare a type, without parsing them.
 * <p>
 * The text of the files is searched for the keywords preceding the name of a type. The result can include files that do
 * not declare the type, e.g. because it is a nested type or because the text is in a comment, but it always includes the
 * ones that do.
 */
final class SourceDirectoryIndex {

    private static final Pattern TYPE_DECLARATION = Pattern.compile(
            "\\b(?:class|interface|enum|record)(?:\\s++|/\\*.*?\\*/|//[^\\r\\n]*+)++"
                    + "(\\p{javaJavaIdentifierStart}\\p{javaJavaIdentifierPart}*)",
            Pattern.DOTALL);

    private final Map<String, List<Path>> filesByTypeName = new HashMap<>();

    // The files having Unicode escapes, that could be a part of a keyword or of a name
    private final List<Path> filesWithEscapes = new ArrayList<>();

    SourceDirectoryIndex(Path directory, Charset encoding) {
        if (!Files.isDirectory(directory)) {
            return;
        }
        try (DirectoryStream<Path> files = Files.newDirectoryStream(directory)) {
            for (Path file : files) {
                if (file.getFileName().toString().toLowerCase(Locale.ROOT).endsWith(".java")
                        && Files.isRegularFile(file)) {
                    String text = new String(Files.readAllBytes(file), encoding);
                    if (text.contains("\\u")) {
                        filesWithEscapes.add(file);
                    }
                    for (String name : typeNames(text)) {
                        filesByTypeName
                                .computeIfAbsent(name, key -> new ArrayList<>(1))
                                .add(file);
                    }
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Unable to read the source files in " + directory, e);
        }
    }

    private static Set<String> typeNames(String text) {
        Set<String> names = new LinkedHashSet<>();
        Matcher matcher = TYPE_DECLARATION.matcher(text);
        while (matcher.find()) {
            names.add(matcher.group(1));
        }
        return names;
    }

    List<Path> filesDeclaring(String simpleName) {
        List<Path> files = filesByTypeName.getOrDefault(simpleName, Collections.emptyList());
        if (filesWithEscapes.isEmpty()) {
            return files;
        }
        Set<Path> allFiles = new LinkedHashSet<>(files);
        allFiles.addAll(filesWithEscapes);
        return new ArrayList<>(allFiles);
    }
}
