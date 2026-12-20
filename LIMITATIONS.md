# Scope and falsification

The Lean proofs cover primes 5 and 7 and every prime at least 29. Only the last range carries the full rigidity and counting conclusions. The original Challenge file contains seven deliberate statement placeholders. The proof file is Solution. The archived local checker record includes one incompatible tool and shared implementations. It cannot establish priority or peer review.

A set of at most $p+1$ integers hitting all positive-difference $p$-term progressions in $[1,p(p-1)+3]$ would refute the asserted threshold. A changed theorem header, unexpected dependency, failed clean elaboration or incorrect mathematical translation requires a proof audit. A build failure on an unavailable toolchain alone has no mathematical implication.

For the five finite SAT cases, a variable represents each integer and a positive clause requires one hit in each progression. Partition the first $p(p-1)$ sites into $p-1$ disjoint progressions, each requiring one hit. Count each additional hit in those blocks together with all hits among the last three sites. A sequential counter limits this surplus to two. The script adds this equivalent condition for two partitions and checks both covers. It directly checks the set consisting of 1, 2 and the positive multiples of $p$ through $p(p-1)$ on the interval without the final site.

The solver result depends on the encoding and CaDiCaL. A hash authenticates byte equality relative to a trusted copy. It provides no independent unsatisfiability proof. The seven Lean targets use no solver outputs. The [separate external DRAT submission](https://github.com/Deldor14/open-math-agents/pull/1) is cited for comparison only.

[Open verification work](ROADMAP.md) · [Run the checks](REPLICATION.md)
