# Mixed van der Waerden thresholds for prime lengths

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes/erdos142-mrst-all-prime](https://github.com/0thernes/erdos142-mrst-all-prime)
- **Version:** `v1.1.0` (2026-12-20) · **Status:** *Not peer reviewed* · **License:** **Apache-2.0** (`LICENSE`)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proofs](Solution.lean) · [Replication](REPLICATION.md) · [Claims](CLAIMS.md) · [Limits](LIMITATIONS.md)

## What is proved?

Write $m=p(p-1)$. In a valid coloring one color avoids a nonconstant $p$-term arithmetic progression and each of the other $p+1$ colors occurs at most once. For primes $p\ge 5$, the first impossible length is $m+3$. This is [Maran, Reddy, Sharma and Tripathi, Conjecture 4.2](https://doi.org/10.1216/RMJ-2018-48-3-885).

| Prime domain | Evidence in this repository |
|---|---|
| 5 and 7 | Lean decision-tree certificates give 23 and 45. |
| 11, 13, 17, 19 and 23 | [Direct SAT checks](audit_artifacts/intermediate_sat.json) give 113, 159, 275, 345 and 509. The solver lies outside the Lean proof. |
| All primes at least 29 | Lean derives the threshold and the numbers of minimum transversals at offsets 0, 1 and 2 from complete residue-class rigidity. |

Separate projects supply kernel proofs for [11](https://github.com/0thernes/erdos-142-atlas/tree/ffd3fb677f8b5767dbc4d68e6c9b45543b4ea30b/lab/prime_thresholds/kernel11) and [13](https://github.com/0thernes/erdos-142-frontier-dossier/tree/82b67606efc5227a2dd0c9c1ce645b47776ecdba/lab/prime_thresholds/kernel13). The [remaining kernel-only obligations](https://github.com/0thernes/erdos-142-frontier-dossier/issues/7) concern 17, 19 and 23. The seven targets below are unchanged. These finite threshold results leave the fixed-length asymptotic problem [Erdős #142](https://www.erdosproblems.com/142) open.

## Selected Palomar Targets (`comparator.json`, 7 declarations)

All seven theorem proofs in `Solution.lean` compile with zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`. Palomar's `lake comparator` checks `Solution.lean` against the isolated zero-import statement file `Challenge.lean` (which contains zero `sorry` in definitions and deliberate `by sorry` placeholders solely in the 7 target theorem statements):

1. `MRST.Palomar.lcm_ge_pow2` — Elementary binomial-LCM lower bound `2^(B - 1) <= M` for any positive common multiple `M` of `1, ..., B` (`[propext, Quot.sound]`).
2. `MRST.Palomar.divisor_obstruction` — All-prime divisor obstruction (Lemma 4.2): for every prime `p >= 29`, `L, j, a, b, c : Nat` satisfying `p - 3 <= 3 * L`, `1 <= j <= p - L`, `1 <= a < p`, `1 <= b < j * p`, `1 <= c < j * p`, and `c = 1 \/ p - 1 <= 2 * L + j`, there exists a single positive integer `d` with `1 <= d <= L + j - 1` that divides none of `a`, `b`, and `c`.
3. `MRST.Palomar.complete_residue_class_all_prime_ge_29` — Complete residue-class rigidity (Theorem 2.1): for every prime `p >= 29` and offset `0 <= s <= 3`, every `p`-AP transversal `H` on `[1, p(p - 1) + s]` of size `countIcc (p * (p - 1) + s) H <= p + 1` contains a full residue class modulo `p` within `[1, p(p - 1) + s]`.
4. `MRST.Palomar.mrst_conjecture_4_2_all_prime_ge_29` — MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `tau_p(m+s) = p - 1 + s` for `0 <= s <= 3`, and `r_p(m+2) = r_p(m+3) = (p-1)^2`) for all primes `p >= 29`.
5. `MRST.Palomar.mrst_exact_extremal_counts_ge_29` — Exact constructive duplicate-free enumeration of distinct minimum `p`-AP transversals (of size `p - 1 + s`, agreed pointwise on `[1, p(p - 1) + s]`) for all primes `p >= 29`, yielding totals `p` (at offset `s = 0`), `1 + p(p - 1)` (at offset `s = 1`), and `2p + (p - 2)p^2` (at offset `s = 2`) in `[1, p(p - 1) + s]`.
6. `MRST.Palomar.mrst_small_primes_5_and_7_exact` — Pure-kernel `BlockCert` refutations certifying `w_2(5; 7) = 23` (854 DFS nodes) and `w_2(7; 9) = 45` (4,906 DFS nodes).
7. `MRST.Palomar.mrst_small_prime_nonclass_exceptions` — Explicit non-class minimal transversal witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)` (`[propext, Quot.sound]`).

## Reproduce the results

~~~sh
python3 scripts/check_targets.py
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean > fresh.txt
python3 scripts/check_targets.py fresh.txt
python3 scripts/oracle_verify.py
python3 -m pip install python-sat==1.9.dev25
python3 scripts/check_intermediate_sat.py
~~~

[The replication guide](REPLICATION.md) describes the checks, failure conditions and optional tools. The [preceding proof revision](https://github.com/0thernes/erdos142-mrst-all-prime/actions/runs/49718530796) passed the original CI workflow. See [Actions](https://github.com/0thernes/erdos142-mrst-all-prime/actions) for current status.

## Interpreting historical verification

[The archived author-side report](audit_artifacts/six_kernel_report.json) records six successful execution modes across four implementation groups. The Lean compiler and the two fresh Lean replay modes share a kernel. The timings describe that run only. The report also records an unsuccessful lean4lean invocation. The signature and negative tests have since been strengthened. No historical run establishes priority or peer review.

| Tool / Mode | Implementation Group | What Was Checked | Result | Time |
|---|---|---|---|---|
| Lean 4.35.0 (`lake build`, 15 jobs) | Lean C++ kernel (shared impl.) | Full library + `Solution` + `VerifyAxioms` | PASS | 0.21s |
| `leanchecker --fresh Solution` | Lean C++ kernel (shared impl.) | Fresh environment replay of `Solution` | PASS | 81.36s |
| `leanchecker-paranoid --fresh Solution` | Lean C++ kernel (shared impl.) | Paranoid fresh replay of `Solution` | PASS | 100.60s |
| `con-leche --verified` | External implementation | Exported environment (59,389 decls) | PASS | 16.99s |
| `con-ron --verified` | External implementation | Exported environment (59,389 decls) | PASS | 11.99s |
| `nanoda_bin` | External implementation | Exported environment (60,822 decls) | PASS | 74.84s |
| `lean4lean --fresh` | External (incompatible) | Incompatible with Lean 4.35.0 `module` `.olean` | N/A | 0.54s |
