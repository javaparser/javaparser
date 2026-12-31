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
import com.sun.source.tree.*;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreePath;
import com.sun.source.util.TreePathScanner;
import com.sun.source.util.Trees;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import javax.lang.model.element.*;
import javax.lang.model.type.*;
import javax.tools.*;

/**
 * Reference side of the comparison: runs javac (parse + enter + attribute, no annotation
 * processing, no code generation) and writes one fact per tree that has a type or an element.
 *
 * The only non-public javac API used is in {@link JavacNames} (captured wildcards).
 */
public class JavacExtract {

    private static final int MAX_ERRORS_SHOWN = 10;
    private static final String GET_CLASS = "getClass";
    static final String CLONE = "clone";

    /**
     * @throws IllegalStateException if javac reports an error: its answers would not be a reference
     */
    static void run(Path out, Corpus.Project project) throws Exception {
        List<Path> files = project.javaFiles();
        List<Path> classpath = project.classpath();
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        DiagnosticCollector<JavaFileObject> diags = new DiagnosticCollector<>();
        StandardJavaFileManager fm = compiler.getStandardFileManager(diags, null, StandardCharsets.UTF_8);
        List<String> options =
                new ArrayList<>(Arrays.asList("-proc:none", "-Xlint:none", "-nowarn", "-XDshould-stop.at=FLOW"));
        if (!project.release.isEmpty()) {
            options.add("--release");
            options.add(project.release);
        }
        if (!classpath.isEmpty()) {
            StringJoiner joined = new StringJoiner(java.io.File.pathSeparator);
            for (Path entry : classpath) {
                joined.add(entry.toString());
            }
            options.add("-classpath");
            options.add(joined.toString());
        }
        JavacTask task =
                (JavacTask) compiler.getTask(null, fm, diags, options, null, fm.getJavaFileObjectsFromPaths(files));
        Iterable<? extends CompilationUnitTree> units = task.parse();
        task.analyze();
        List<String> errors = new ArrayList<>();
        for (Diagnostic<? extends JavaFileObject> d : diags.getDiagnostics()) {
            if (d.getKind() == Diagnostic.Kind.ERROR) {
                errors.add(d.toString());
            }
        }
        if (!errors.isEmpty()) {
            throw new IllegalStateException("javac reports " + errors.size() + " errors in " + project.name
                    + ", so its answers are not a reference:\n"
                    + String.join("\n", errors.subList(0, Math.min(errors.size(), MAX_ERRORS_SHOWN))));
        }
        System.err.println("javac: files=" + files.size());
        Trees trees = Trees.instance(task);
        SourcePositions sp = trees.getSourcePositions();
        try (PrintWriter w = new PrintWriter(Files.newBufferedWriter(out, StandardCharsets.UTF_8))) {
            for (CompilationUnitTree cu : units) {
                String file = Paths.get(cu.getSourceFile().toUri()).toString();
                LineIndex idx =
                        new LineIndex(cu.getSourceFile().getCharContent(true).toString());
                new TreePathScanner<Void, Void>() {
                    @Override
                    public Void scan(Tree tree, Void v) {
                        if (tree != null && interesting(tree)) {
                            TreePath path = new TreePath(getCurrentPath(), tree);
                            emit(tree, path);
                        }
                        return super.scan(tree, v);
                    }

                    void emit(Tree tree, TreePath path) {
                        long s = sp.getStartPosition(cu, tree);
                        long e = sp.getEndPosition(cu, tree);
                        if (s < 0 || e < 0) {
                            return;
                        }
                        String type = JavacNames.type(typeOf(path, trees, task.getTypes()));
                        String decl = Answer.NOT_AVAILABLE;
                        if (tree instanceof NewClassTree && ((NewClassTree) tree).getClassBody() != null) {
                            decl = Answer.ANONYMOUS_CLASS_CONSTRUCTOR;
                        } else if (tree instanceof MethodInvocationTree) {
                            TreePath select = new TreePath(path, ((MethodInvocationTree) tree).getMethodSelect());
                            decl = JavacNames.decl(trees.getElement(select), trees);
                        } else if (tree instanceof IdentifierTree
                                || tree instanceof MemberSelectTree
                                || tree instanceof NewClassTree
                                || tree instanceof MemberReferenceTree) {
                            decl = JavacNames.decl(trees.getElement(path), trees);
                        }
                        Range range = new Range(idx.position(s), idx.position(e - 1));
                        w.println(new NodeFact(file, range, tree.getKind().name(), type, decl, "").toLine());
                    }
                }.scan(cu, null);
            }
        }
    }

    /**
     * The type of the expression or type at the path. In two cases javac leaves on the tree a type that is not the
     * one of the expression, and the type is taken from elsewhere:
     * <ul>
     * <li>an invocation: the return type of the method as javac instantiated it for this invocation, captured
     * (JLS 15.12.3). On the tree of an invocation that is an argument there is the upper bound of that type;</li>
     * <li>the type node of {@code new C<>(..)}: the type of the creation. On the node of a creation that is an
     * argument there is the declared type {@code C<K,V>}.</li>
     * </ul>
     */
    static TypeMirror typeOf(TreePath path, Trees trees, javax.lang.model.util.Types types) {
        Tree tree = path.getLeaf();
        if (tree instanceof MethodInvocationTree) {
            TreePath select = new TreePath(path, ((MethodInvocationTree) tree).getMethodSelect());
            TypeMirror method = trees.getTypeMirror(select);
            if (method instanceof ExecutableType && !hasReturnTypeGivenByTheLanguage(trees.getElement(select))) {
                TypeMirror result = ((ExecutableType) method).getReturnType();
                return result.getKind() == TypeKind.DECLARED ? types.capture(result) : result;
            }
        }
        if (tree instanceof ParameterizedTypeTree
                && ((ParameterizedTypeTree) tree).getTypeArguments().isEmpty()) {
            Tree parent = path.getParentPath().getLeaf();
            if (parent instanceof NewClassTree && ((NewClassTree) parent).getClassBody() == null) {
                return trees.getTypeMirror(path.getParentPath());
            }
        }
        return trees.getTypeMirror(path);
    }

    /**
     * {@code getClass()} (JLS 4.3.2) and {@code clone()} of an array (JLS 10.7): their return type depends on the
     * receiver and is not the one of the declaration, so it is only on the tree of the invocation.
     */
    static boolean hasReturnTypeGivenByTheLanguage(Element method) {
        if (!(method instanceof ExecutableElement)
                || !((ExecutableElement) method).getParameters().isEmpty()) {
            return false;
        }
        String owner = method.getEnclosingElement().getSimpleName().toString();
        return (method.getSimpleName().contentEquals(GET_CLASS) && owner.equals(Object.class.getSimpleName()))
                || (method.getSimpleName().contentEquals(CLONE) && owner.equals(JavacNames.ARRAY_CLASS));
    }

    static boolean interesting(Tree t) {
        return t instanceof ExpressionTree
                || t instanceof PrimitiveTypeTree
                || t instanceof ArrayTypeTree
                || t instanceof ParameterizedTypeTree
                || t instanceof AnnotatedTypeTree;
    }

    /** Converts a character offset to line and column (1-based, one column per char, as JavaParser does). */
    private static final class LineIndex {
        private final int[] lineStarts;

        LineIndex(String text) {
            List<Integer> starts = new ArrayList<>();
            starts.add(0);
            for (int i = 0; i < text.length(); i++) {
                char c = text.charAt(i);
                if (c == '\n') {
                    starts.add(i + 1);
                } else if (c == '\r') {
                    if (i + 1 < text.length() && text.charAt(i + 1) == '\n') {
                        i++;
                    }
                    starts.add(i + 1);
                }
            }
            lineStarts = starts.stream().mapToInt(Integer::intValue).toArray();
        }

        Position position(long offset) {
            int i = Arrays.binarySearch(lineStarts, (int) offset);
            if (i < 0) {
                i = -i - 2;
            }
            return new Position(i + 1, (int) offset - lineStarts[i] + 1);
        }
    }
}
