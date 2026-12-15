# End-to-End Zero-Mathlib Lean 4 Proof of MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`) for All Primes `p >= 29` and Kernel-Verified `p in {5, 7}`

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes/erdos142-mrst-all-prime](https://github.com/0thernes/erdos142-mrst-all-prime) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-15) · **Status:** *Not peer reviewed* · **License:** **Apache-2.0** (`LICENSE`)

## One-Line Purpose

First 100% end-to-end, zero-Mathlib Lean 4.35.0 formal proof of complete residue-class rigidity, MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `r_p(m+2) = r_p(m+3) = (p-1)^2`), and exact extremal transversal counts (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) for **all** primes `p >= 29`, plus pure-kernel `BlockCert` refutations for `p = 5, 7` and explicit non-class exception witnesses at `(5,1), (5,2), (7,2)`.

## Selected Palomar Targets (`comparator.json`, 7 declarations)

All seven declarations in `Challenge.lean` / `Solution.lean` compile with zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`:

1. `MRST.Palomar.lcm_ge_pow2` — Elementary binomial-LCM lower bound `2^(B-1) <= M` (`[propext, Quot.sound]`).
2. `MRST.Palomar.divisor_obstruction` — All-prime divisor obstruction (Lemma 4.2) for all primes `p >= 29`.
3. `MRST.Palomar.complete_residue_class_all_prime_ge_29` — Complete residue-class rigidity (Theorem 2.1) for all primes `p >= 29` and `0 <= s <= 3`.
4. `MRST.Palomar.mrst_conjecture_4_2_all_prime_ge_29` — MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `tau_p(m+s) = p - 1 + s`, `r_p(m+2) = r_p(m+3) = (p-1)^2`) for all primes `p >= 29`.
5. `MRST.Palomar.mrst_exact_extremal_counts_ge_29` — Exact constructive duplicate-free enumeration (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) for all primes `p >= 29`.
6. `MRST.Palomar.mrst_small_primes_5_and_7_exact` — Pure-kernel `BlockCert` refutations certifying `w_2(5; 7) = 23` (854 DFS nodes) and `w_2(7; 9) = 45` (4,906 DFS nodes).
7. `MRST.Palomar.mrst_small_prime_nonclass_exceptions` — Explicit non-class minimal transversal witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)` (`[propext, Quot.sound]`).

## Quickstart (Clean Clone)

```bash
lake build MRST Solution VerifyAxioms
lake env lean VerifyAxioms.lean
python3 scripts/oracle_verify.py
```

## Five-Kernel Verification Summary

| Verifier | Result | Time |
|---|---|---|
| Lean 4.35.0 (`lake build`, 15 jobs) | PASS | 0.21s |
| `leanchecker --fresh Solution` | PASS | 81.36s |
| `leanchecker-paranoid --fresh Solution` | PASS | 100.60s |
| `con-leche --verified` (59,389 decls) | PASS | 16.99s |
| `con-ron --verified` (59,389 decls) | PASS | 11.99s |
| `nanoda_bin` (60,822 decls) | PASS | 74.84s |
| `lean4lean --fresh` | N/A (incompatible header on 4.35.0 `module` `.olean`) | 0.54s |
| Challenge/Solution Exact Signature Match | 7/7 PASS | 0.00s |
| Live Negative Tamper Test (`w_2(5; 7) <= 22`) | REJECTED (PASS) | 0.00s |
| Exact Python Oracle | 6/6 PASS | <1.0s |

## Honest Boundary Notice

- **Intermediate Finite Primes `p in {11, 13, 17, 19, 23}`:** Certified externally by Deldor14's DRAT certificates (`p <= 31`, Nov 28, 2026) and independent CaDiCaL + Rust RUP/RAT verification, NOT replayed inside our Lean 4 kernel.
- **Erdős Problem #142 remains OPEN.** See `CLAIMS.md`, `LIMITATIONS.md`, and `paper/main.pdf`.
