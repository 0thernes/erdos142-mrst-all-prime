# Scope and falsification

In `v2.0.0`, the pure zero-Mathlib Lean 4.36.0 kernel proof (`MRST.Palomar.mrst_conjecture_4_2_all_primes`) covers **every prime $p \ge 5$** with zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero custom axioms (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`). Complete residue-class rigidity is proved purely algebraically for all primes $p \ge 23$, and the exact extremal enumeration (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) is proved for all primes $p \ge 29$.

The isolated statement file `Challenge.lean` contains nine deliberate `by sorry` placeholders solely in the target theorem bodies; `Solution.lean` discharges all nine byte-for-byte without importing `Challenge.lean`.

A set of at most $p + 1$ integers hitting all positive-difference $p$-term arithmetic progressions in $[1, p(p - 1) + 3]$ for any prime $p \ge 5$ would directly falsify the theorem. A changed theorem header, unexpected axiom dependency, failed clean elaboration, or failed `leanchecker --fresh` replay invalidates the certification.

The repository retains `scripts/check_intermediate_sat.py` and `audit_artifacts/intermediate_sat.json` solely as an independent external cross-check; no Lean theorem depends on any SAT solver or DRAT/LRAT trace. The [separate external DRAT submission](https://github.com/Deldor14/open-math-agents/pull/1) is cited for comparison only.

**What is NOT claimed:** These results determine mixed van der Waerden thresholds where the progression length $p$ grows with the ambient interval $N = p(p-1)+3$. The fixed-length asymptotic formula for $r_k(N)$ in Erdős Problem #142 remains open worldwide. This repository is unrefereed and makes no claim of peer review or mathematical priority.

[Open verification work](ROADMAP.md) · [Run the checks](REPLICATION.md)
