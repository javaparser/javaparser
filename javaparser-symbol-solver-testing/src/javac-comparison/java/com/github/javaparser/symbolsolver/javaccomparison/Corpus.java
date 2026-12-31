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

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.stream.Stream;

/**
 * The projects the solver is compared on. They are listed in {@code corpus/projects.tsv} and
 * fetched, at a pinned commit, into {@code corpus/work}, which git ignores.
 *
 * <p>Fetching needs git, Maven and the network. It is done with the two commands only, without a
 * shell script, so that it works on every platform where they are on the path.
 */
final class Corpus {

    static final class Project {
        final String name;
        final String repository;
        final String commit;
        /** Directory of the Maven module whose compile classpath is used, relative to the checkout. */
        final String classpathModule;
        /** Source directories, relative to the checkout. */
        final List<String> sourceRoots;
        /** The value of the option --release of javac, or an empty string for the release of the JDK in use. */
        final String release;

        final Path checkout;
        private final Path classpathFile;

        private Project(String line, Path work) {
            String[] fields = line.split("\t");
            if (fields.length != COLUMNS) {
                throw new IllegalArgumentException("Expected " + COLUMNS + " columns: " + line);
            }
            name = fields[0];
            repository = fields[1];
            commit = fields[2];
            classpathModule = fields[3];
            sourceRoots = Arrays.asList(fields[4].split(","));
            release = fields[5].equals(RELEASE_OF_THE_JDK) ? "" : fields[5];
            checkout = work.resolve(name);
            classpathFile = work.resolve(name + ".classpath");
        }

        /** A project that is already on disk and has no dependencies: every source file under a directory. */
        Project(String name, Path directory, Path emptyClasspathFile) {
            this.name = name;
            repository = "";
            commit = "";
            classpathModule = ".";
            sourceRoots = Arrays.asList(".");
            release = "";
            checkout = directory;
            classpathFile = emptyClasspathFile;
        }

        List<Path> sourceRootPaths() {
            List<Path> result = new ArrayList<>();
            for (String root : sourceRoots) {
                result.add(checkout.resolve(root).normalize());
            }
            return result;
        }

        /** Every source file, except module-info.java and package-info.java, which have nothing to resolve. */
        List<Path> javaFiles() throws IOException {
            List<Path> files = new ArrayList<>();
            for (Path root : sourceRootPaths()) {
                try (Stream<Path> all = Files.walk(root)) {
                    all.filter(p -> p.toString().endsWith(".java")
                                    && !p.getFileName().toString().endsWith("-info.java"))
                            .sorted()
                            .forEach(files::add);
                }
            }
            return files;
        }

        /** The jars the project is compiled against, as Maven lists them. */
        List<Path> classpath() throws IOException {
            String text = new String(Files.readAllBytes(classpathFile), StandardCharsets.UTF_8).trim();
            List<Path> result = new ArrayList<>();
            for (String entry : text.split(File.pathSeparator)) {
                if (!entry.isEmpty()) {
                    result.add(new File(entry).toPath());
                }
            }
            return result;
        }

        boolean isPrepared() {
            return Files.isDirectory(checkout.resolve(".git")) && Files.exists(classpathFile);
        }

        /** Fetches the pinned commit and asks Maven for the classpath. Does nothing if already done. */
        void prepare() throws IOException, InterruptedException {
            if (!Files.isDirectory(checkout.resolve(".git"))) {
                Files.createDirectories(checkout);
                run(checkout, "git", "init", "--quiet");
                run(checkout, "git", "remote", "add", "origin", repository);
            }
            if (!commit.equals(head())) {
                run(checkout, "git", "fetch", "--quiet", "--depth", "1", "origin", commit);
                run(checkout, "git", "checkout", "--quiet", "--detach", "FETCH_HEAD");
            }
            if (!Files.exists(classpathFile)) {
                run(
                        checkout.resolve(classpathModule),
                        maven(),
                        "--quiet",
                        "--batch-mode",
                        "dependency:build-classpath",
                        "-Dmdep.includeScope=compile",
                        "-Dmdep.outputFile=" + classpathFile);
                // a project without dependencies: Maven writes nothing
                if (!Files.exists(classpathFile)) {
                    Files.write(classpathFile, new byte[0]);
                }
            }
        }

        private String head() throws IOException, InterruptedException {
            Process process = new ProcessBuilder("git", "rev-parse", "--quiet", "--verify", "HEAD")
                    .directory(checkout.toFile())
                    .redirectError(ProcessBuilder.Redirect.INHERIT)
                    .start();
            String output = new String(readAll(process), StandardCharsets.UTF_8).trim();
            return process.waitFor() == 0 ? output : "";
        }
    }

    private static final int COLUMNS = 6;
    private static final String RELEASE_OF_THE_JDK = "-";
    private static final String COMMENT = "#";

    static List<Project> read(Path projectsFile, Path work) throws IOException {
        List<Project> projects = new ArrayList<>();
        for (String line : Files.readAllLines(projectsFile, StandardCharsets.UTF_8)) {
            if (line.trim().isEmpty() || line.startsWith(COMMENT)) {
                continue;
            }
            projects.add(new Project(line, work));
        }
        return projects;
    }

    /** On Windows the launcher of Maven is a script, which a process cannot start by its bare name. */
    private static String maven() {
        boolean windows = System.getProperty("os.name").toLowerCase(Locale.ROOT).contains("windows");
        return windows ? "mvn.cmd" : "mvn";
    }

    private static void run(Path directory, String... command) throws IOException, InterruptedException {
        Process process = new ProcessBuilder(command)
                .directory(directory.toFile())
                .inheritIO()
                .start();
        int exit = process.waitFor();
        if (exit != 0) {
            throw new IOException(String.join(" ", command) + " failed with exit code " + exit + " in " + directory);
        }
    }

    private static byte[] readAll(Process process) throws IOException {
        java.io.ByteArrayOutputStream bytes = new java.io.ByteArrayOutputStream();
        byte[] buffer = new byte[1024];
        try (java.io.InputStream in = process.getInputStream()) {
            for (int n = in.read(buffer); n >= 0; n = in.read(buffer)) {
                bytes.write(buffer, 0, n);
            }
        }
        return bytes.toByteArray();
    }

    private Corpus() {}
}
