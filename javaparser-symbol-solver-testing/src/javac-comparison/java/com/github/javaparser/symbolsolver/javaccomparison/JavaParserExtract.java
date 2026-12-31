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

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.Range;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.ExplicitConstructorInvocationStmt;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import com.github.javaparser.resolution.declarations.*;
import com.github.javaparser.resolution.types.*;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ClassLoaderTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JarTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.JavaParserTypeSolver;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.function.Supplier;

/**
 * JavaParser side of the comparison: parses every file, asks the symbol solver for the type of
 * every expression and type node and for the declaration behind names and calls.
 *
 */
public class JavaParserExtract {

    /** The identifier of a method reference that denotes a constructor. */
    private static final String CONSTRUCTOR_REFERENCE = "new";

    /** Files that take longer than this to resolve are reported on the console. */
    private static final long SLOW_FILE_MILLISECONDS = 10_000;

    static ParserConfiguration configure(List<Path> classpath, List<Path> roots) throws Exception {
        JavaParserFacade.clearInstances();
        ParserConfiguration cfg = new ParserConfiguration().setLanguageLevel(ParserConfiguration.LanguageLevel.JAVA_21);
        CombinedTypeSolver ts = new CombinedTypeSolver();
        // every class of the JDK, as for javac: ReflectionTypeSolver gives only the packages java and javax, and
        // not, for instance, sun.misc.Unsafe
        ts.add(new ClassLoaderTypeSolver(ClassLoader.getPlatformClassLoader()));
        for (Path root : roots) {
            ts.add(new JavaParserTypeSolver(root, cfg));
        }
        for (Path jar : classpath) {
            if (jar.toString().endsWith(".jar")) {
                ts.add(new JarTypeSolver(jar));
            }
        }
        cfg.setSymbolResolver(new JavaSymbolSolver(ts));
        return cfg;
    }

    static List<CompilationUnit> parseAll(ParserConfiguration cfg, List<Path> files) throws Exception {
        JavaParser parser = new JavaParser(cfg);
        List<CompilationUnit> cus = new ArrayList<>();
        for (Path f : files) {
            ParseResult<CompilationUnit> r = parser.parse(f);
            if (r.getResult().isPresent() && r.isSuccessful()) {
                cus.add(r.getResult().get());
            } else {
                // the answers for this file would be missing from the comparison, unnoticed
                throw new IllegalStateException("JavaParser cannot parse " + f + ": "
                        + r.getProblems().stream().findFirst().orElse(null));
            }
        }
        return cus;
    }

    static void run(Path out, Corpus.Project project) throws Exception {
        List<Path> files = project.javaFiles();
        ParserConfiguration cfg = configure(project.classpath(), project.sourceRootPaths());
        List<CompilationUnit> cus = parseAll(cfg, files);
        System.err.println("JavaParser: files=" + files.size());
        try (PrintWriter w = new PrintWriter(Files.newBufferedWriter(out, StandardCharsets.UTF_8))) {
            for (CompilationUnit cu : cus) {
                String file = cu.getStorage().get().getPath().toString();
                long t0 = System.nanoTime();
                // snapshot first: resolution must not be affected by the walk
                List<Node> nodes = new ArrayList<>();
                cu.walk(nodes::add);
                for (Node n : nodes) {
                    NodeFact fact = fact(file, n);
                    if (fact != null) {
                        w.println(fact.toLine());
                    }
                }
                long ms = (System.nanoTime() - t0) / 1_000_000;
                if (ms > SLOW_FILE_MILLISECONDS) {
                    System.err.println("  slow file: " + ms + " ms " + file);
                }
            }
        }
    }

    /** What the solver says about a node, or null if nothing is asked about this kind of node. */
    private static NodeFact fact(String file, Node n) {
        if (!n.getRange().isPresent()) {
            return null;
        }
        Range r = n.getRange().get();
        String type = Answer.NOT_ASKED, declaration = Answer.NOT_ASKED;
        if (n instanceof ExplicitConstructorInvocationStmt) {
            declaration = answer(() -> JavaParserNames.method(((ExplicitConstructorInvocationStmt) n).resolve()));
            // the javac tree for this(...) / super(...) does not include the ';'
            r = new Range(r.begin, r.end.withColumn(r.end.column - 1));
        } else if (n instanceof Expression) {
            if (n instanceof VariableDeclarationExpr || n instanceof AnnotationExpr) {
                return null;
            }
            Expression e = (Expression) n;
            type = answer(() -> JavaParserNames.type(e.calculateResolvedType()));
            if (e instanceof NameExpr) {
                declaration = answer(() -> JavaParserNames.value(((NameExpr) e).resolve()));
            } else if (e instanceof FieldAccessExpr) {
                declaration = answer(() -> JavaParserNames.value(((FieldAccessExpr) e).resolve()));
            } else if (e instanceof MethodCallExpr) {
                declaration = answer(() -> JavaParserNames.method(((MethodCallExpr) e).resolve()));
            } else if (e instanceof ObjectCreationExpr) {
                declaration = answer(() -> JavaParserNames.method(((ObjectCreationExpr) e).resolve()));
            } else if (e instanceof MethodReferenceExpr) {
                MethodReferenceExpr reference = (MethodReferenceExpr) e;
                // resolve() answers only with a method
                declaration = answer(() -> JavaParserNames.method(
                        reference.getIdentifier().equals(CONSTRUCTOR_REFERENCE)
                                ? reference.resolveInvokedConstructor()
                                : reference.resolve()));
            }
        } else if (n instanceof ClassOrInterfaceType || n instanceof PrimitiveType || n instanceof ArrayType) {
            type = answer(() -> JavaParserNames.type(((Type) n).resolve()));
        } else {
            return null;
        }
        return new NodeFact(file, r, n.getClass().getSimpleName(), type, declaration, flags(n));
    }

    private static String flags(Node n) {
        StringBuilder flags = new StringBuilder();
        if (n.findAncestor(LambdaExpr.class).isPresent()) {
            flags.append(NodeFact.IN_LAMBDA);
        }
        if (n instanceof BinaryExpr) {
            BinaryExpr b = (BinaryExpr) n;
            if (b.getOperator() == BinaryExpr.Operator.PLUS && b.getRight() instanceof StringLiteralExpr) {
                flags.append(NodeFact.STRING_CONCATENATION);
            }
        }
        return flags.toString();
    }

    /** Runs a question to the solver and turns its failures into answers. */
    private static String answer(Supplier<String> c) {
        try {
            return c.get();
        } catch (UnsolvedSymbolException e) {
            return Answer.UNSOLVED;
        } catch (StackOverflowError e) {
            return Answer.EXCEPTION + StackOverflowError.class.getSimpleName();
        } catch (RuntimeException | LinkageError | AssertionError e) {
            return Answer.EXCEPTION + e.getClass().getSimpleName() + "@" + frame(e);
        }
    }

    private static String frame(Throwable e) {
        Throwable root = e;
        while (root.getCause() != null && root.getCause() != root) {
            root = root.getCause();
        }
        if (root instanceof UnsolvedSymbolException) {
            return "cause=UnsolvedSymbolException";
        }
        for (StackTraceElement f : root.getStackTrace()) {
            if (f.getClassName().startsWith("com.github.javaparser")) {
                String c = f.getClassName();
                return c.substring(c.lastIndexOf('.') + 1) + "." + f.getMethodName();
            }
        }
        return "?";
    }
}
