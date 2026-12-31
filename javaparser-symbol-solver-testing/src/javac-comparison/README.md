# Comparison of the symbol solver with javac

`JavacComparisonTest` runs javac and the symbol solver on the projects listed in
`corpus/projects.tsv`, compares their answers and fails if the solver agrees with javac less than in
`baseline.tsv`.

It is not part of the normal build: its sources are added only by the Maven profile
`JavacComparison`, because the API of javac cannot be compiled against Java 8. The workflow
`.github/workflows/javac_comparison.yml` runs it once a week and when started by hand, not on pull
requests.

## Run

Needs Maven and git on the path, and JDK 21: it is the JDK the baseline is produced with and the one
the workflow uses. The sources do not compile with a JDK older than 16. From the root of the
repository:

```sh
mvn -PJavacComparison -pl javaparser-symbol-solver-testing -am test
```

The first run fetches the projects into `corpus/work`, which git ignores.

- `-Dcomparison.only=a,b`: only these projects
- `-Dcomparison.reuse=true`: reuse the answers already in the output directory
- `-Dcomparison.captures=true`: tell captured types apart from wildcards (see below). The baseline
  is not checked, and answers written without the option cannot be reused

## Output

In `javaparser-symbol-solver-testing/target/javac-comparison/`:

- `REPORT.md`: counts by project and by construct, changes against the baseline, and the
  differences grouped by symptom, with examples
- `differences.tsv`: one line per difference, with the location and the two answers
- `summary.tsv`: the counts, in the format of `baseline.tsv`

## Updating the baseline

Copy `summary.tsv` over `baseline.tsv` to accept the new counts.

A pull request that changes the answers of the solver updates `baseline.tsv` in the same pull
request, also when the answers get better: the test does not fail on an improvement, and with the
old baseline a later regression of the same size would pass unnoticed.

## What is compared

- the type of every expression and of every type node
- the declaration behind every name
- the method or constructor of every call

The test stops, instead of comparing less, if javac reports an error in a project, if JavaParser
cannot parse a file, or if a node of JavaParser has no javac tree to be compared with.

Each answer of the solver is one of:

- `ok`: the same as javac
- `wrong`: different from javac
- `unsolved`: `UnsolvedSymbolException`
- `exception`: any other exception
- `n/a`: javac has no answer to compare with

## What `ok` means

The two answers are written as text and compared as text. What the text leaves out cannot make an
answer `wrong`:

- a captured type is written as its wildcard, unless `-Dcomparison.captures=true` (next section)
- a type variable is written as its name, without the class or method that declares it
- a nested type is written without the type arguments of the type that encloses it
- an anonymous class is written as such and a local class as its simple name: two of them are not
  told apart
- the name of a type used as an expression (`System` in `System.out`) is compared without type
  arguments
- types nested more than 12 levels deep are cut

A local variable or parameter is identified by the line and column of its name.

The report says how many nodes were not paired with a javac tree of the same position and of the
expected kind, and how they were paired instead.

One cause can give more than one difference. A diamond that the solver does not infer is counted
on the `ObjectCreationExpr` and again on its `ClassOrInterfaceType`: the 1,720 such creations of the
corpus are 3,440 differences.

`ComparatorTest` checks the comparison itself on small sources: that nodes are paired with their own
tree, and that an answer made wrong on purpose is reported.

## The corpus

`corpus/projects.tsv` has one line per project: name, repository, commit, Maven module that gives the
classpath, source directories, and the Java release javac compiles for (`-` for the one of the JDK in
use). jool is compiled with `--release 9`, as its own build does: against the API of a later JDK it
does not compile. The solver always sees the API of the JDK in use.

## Captured types

Given `List<? extends Number> xs`, for javac the type of `xs.get(0)` is not the wildcard
`? extends Number` but a captured type, `capture of ? extends Number`: a type variable that stands
for the one unknown type of this list (JLS 5.1.10). The difference matters to whoever uses the type:

- a captured type has the members of its bound, so `xs.get(0).intValue()` is valid; a wildcard is
  not a type an expression can have
- two captures of the same wildcard are different types: `xs.add(xs.get(0))` does not compile

The solver has no capture conversion and answers with the wildcard. By default the comparison
writes a captured type as its wildcard, so these answers are `ok`. With `-Dcomparison.captures=true`
they are `wrong`, with the symptom `type not captured`.

Two symptoms come from the missing capture conversion also without the option, because there the
type javac gives is not a captured type but one derived from it:

- `wildcard instead of its bound`: the solver gives `? extends Number` where javac gives `Number`
- `bound instead of the captured type`: the solver gives `T` where javac gives the capture of
  `? extends T`, as for a field of type `T` read on a `Tuple2<? extends T, ?>`
