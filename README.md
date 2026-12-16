# End-to-End Zero-Mathlib Lean 4 Proof of MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`) for All Primes `p >= 29` and Kernel-Verified `p in {5, 7}`

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes/erdos142-mrst-all-prime](https://github.com/0thernes/erdos142-mrst-all-prime) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.2` (2026-12-15) · **Status:** *Not peer reviewed* · **License:** **Apache-2.0** (`LICENSE`)

## One-Line Purpose

Self-contained, zero-Mathlib Lean 4.35.0 formal proof (no exhaustive formalization-priority search claimed) of complete residue-class rigidity, MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `r_p(m+2) = r_p(m+3) = (p-1)^2`), and exact counts of distinct minimum `p`-AP transversals (`p`, `1 + p(p-1)`, and `2p + (p-2)p^2` for offsets `s = 0, 1, 2` in `[1, p(p-1) + s]`, respectively) for **all** primes `p >= 29`, together with pure-kernel `BlockCert` refutations for `p = 5, 7` and explicit non-class minimal transversal witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)`.

## Selected Palomar Targets (`comparator.json`, 7 declarations)

All seven theorem proofs in `Solution.lean` compile with zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`. Palomar's `lake comparator` checks `Solution.lean` against the isolated zero-import statement file `Challenge.lean` (which contains zero `sorry` in definitions and deliberate `by sorry` placeholders solely in the 7 target theorem statements):

1. `MRST.Palomar.lcm_ge_pow2` — Elementary binomial-LCM lower bound `2^(B - 1) <= M` for any positive common multiple `M` of `1, ..., B` (`[propext, Quot.sound]`).
2. `MRST.Palomar.divisor_obstruction` — All-prime divisor obstruction (Lemma 4.2): for every prime `p >= 29`, `L, j, a, b, c : Nat` satisfying `p - 3 <= 3 * L`, `1 <= j <= p - L`, `1 <= a < p`, `1 <= b < j * p`, `1 <= c < j * p`, and `c = 1 \/ p - 1 <= 2 * L + j`, there exists a single positive integer `d` with `1 <= d <= L + j - 1` that divides none of `a`, `b`, and `c`.
3. `MRST.Palomar.complete_residue_class_all_prime_ge_29` — Complete residue-class rigidity (Theorem 2.1): for every prime `p >= 29` and offset `0 <= s <= 3`, every `p`-AP transversal `H` on `[1, p(p - 1) + s]` of size `countIcc (p * (p - 1) + s) H <= p + 1` contains a full residue class modulo `p` within `[1, p(p - 1) + s]`.
4. `MRST.Palomar.mrst_conjecture_4_2_all_prime_ge_29` — MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `tau_p(m+s) = p - 1 + s` for `0 <= s <= 3`, and `r_p(m+2) = r_p(m+3) = (p-1)^2`) for all primes `p >= 29`.
5. `MRST.Palomar.mrst_exact_extremal_counts_ge_29` — Exact constructive duplicate-free enumeration of distinct minimum `p`-AP transversals (of size `p - 1 + s`, agreed pointwise on `[1, p(p - 1) + s]`) for all primes `p >= 29`, yielding totals `p` (at offset `s = 0`), `1 + p(p - 1)` (at offset `s = 1`), and `2p + (p - 2)p^2` (at offset `s = 2`) in `[1, p(p - 1) + s]`.
6. `MRST.Palomar.mrst_small_primes_5_and_7_exact` — Pure-kernel `BlockCert` refutations certifying `w_2(5; 7) = 23` (854 DFS nodes) and `w_2(7; 9) = 45` (4,906 DFS nodes).
7. `MRST.Palomar.mrst_small_prime_nonclass_exceptions` — Explicit non-class minimal transversal witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)` (`[propext, Quot.sound]`).

## Quickstart (Clean Clone)

```bash
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean
python3 scripts/oracle_verify.py
```

## Verification Summary (Palomar Run vs. Local Tool Runs)

**Palomar sandboxed verification (recorded export via `PalomarRegistry/PalomarSubmission`, e.g., Run `49585909545`):**
- Replays `lake comparator` against `Challenge.lean` and records acceptance by **Lean's default kernel**, **`con-ron`**, and **`NanoDa`**.

**Separate local author-side checks (6 runs across 4 distinct typechecker implementations):**

| Tool / Mode | Implementation Group | What Was Checked | Result | Time |
|---|---|---|---|---|
| Lean 4.35.0 (`lake build`, 15 jobs) | Lean C++ kernel (shared impl.) | Full library + `Solution` + `VerifyAxioms` | PASS | 0.21s |
| `leanchecker --fresh Solution` | Lean C++ kernel (shared impl.) | Fresh environment replay of `Solution` | PASS | 81.36s |
| `leanchecker-paranoid --fresh Solution` | Lean C++ kernel (shared impl.) | Paranoid fresh replay of `Solution` | PASS | 100.60s |
| `con-leche --verified` | Independent external kernel (Rust/C) | Exported environment (59,389 decls) | PASS | 16.99s |
| `con-ron --verified` | Independent external kernel (Rust) | Exported environment (59,389 decls) | PASS | 11.99s |
| `nanoda_bin` | Independent external kernel (Rust) | Exported environment (60,822 decls) | PASS | 74.84s |
| `lean4lean --fresh` | External (not run) | Incompatible with Lean 4.35.0 `module` `.olean` | N/A | 0.54s |
| Challenge/Solution Signature Parity | Local comparator check | 7/7 exact declaration type equality | PASS | 0.00s |
| Live Negative Tamper Test (`w_2(5; 7) <= 22`) | Local Lean typecheck | Deliberate false statement rejected | REJECTED | 0.00s |
| Exact Python Oracle (`scripts/oracle_verify.py`) | Local Python check | Finite cross-checks (6/6 assertions) | PASS | <1.0s |

## Honest Boundary Notice

- **Intermediate Finite Primes `p in {11, 13, 17, 19, 23}`:** Outside this repository's Lean 4 kernel. External finite certificates are recorded in [Deldor14/open-math-agents PR #1](https://github.com/Deldor14/open-math-agents/pull/1) (28 Nov 2026; DRAT traces covering `p in {11, 13, 17, 19, 23, 29, 31}`, e.g., `r_29(815) = 784`, `r_31(933) = 900`) and independently cross-checked via exhaustive backtracking DFS in [`erdos-142-atlas/lab/prime_thresholds/SmallPrime.py`](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/prime_thresholds) (e.g., `p = 23` at `n = 509`, `2,474,409` DFS nodes verifying no `23`-AP transversal of size `<= 24`). Neither external DRAT trace archives nor the Python DFS scripts are embedded in or replayed by this repository's Lean 4 proofs, so independent inspection of the intermediate primes requires inspecting those external artifacts directly.
- **Erdős Problem #142 remains OPEN.** See `CLAIMS.md`, `LIMITATIONS.md`, and `paper/main.pdf`.
