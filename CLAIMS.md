# Claims Ledger (Build Standard B04)

| ID | Claim | Verification Method | Evidence | Status |
|---|---|---|---|---|
| C1 | `2^(B-1) <= M` for any positive common multiple `M` of `1..B` | 5 Lean 4 kernels + Python oracle (`1..60`) | `MRST.Palomar.lcm_ge_pow2` | VERIFIED |
| C2 | Divisor obstruction (Lemma 4.2) for all primes `p >= 29` | 5 Lean 4 kernels + Python oracle | `MRST.Palomar.divisor_obstruction` | VERIFIED |
| C3 | Complete residue-class rigidity (Theorem 2.1) for all primes `p >= 29`, `0 <= s <= 3` | 5 Lean 4 kernels | `MRST.Palomar.complete_residue_class_all_prime_ge_29` | VERIFIED |
| C4 | MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`, `r_p(m+2) = r_p(m+3) = (p-1)^2`) for all primes `p >= 29` | 5 Lean 4 kernels | `MRST.Palomar.mrst_conjecture_4_2_all_prime_ge_29` | VERIFIED |
| C5 | Exact extremal minimal transversal counts `p`, `1+p(p-1)`, `2p+(p-2)p^2` for all primes `p >= 29` | 5 Lean 4 kernels + Python oracle | `MRST.Palomar.mrst_exact_extremal_counts_ge_29` | VERIFIED |
| C6 | Pure-kernel `w_2(5; 7) = 23` and `w_2(7; 9) = 45` | 5 Lean 4 kernels (`BlockCert`) + `p=5` brute-force oracle | `MRST.Palomar.mrst_small_primes_5_and_7_exact` | VERIFIED |
| C7 | Explicit non-class minimal transversals at `(5,1), (5,2), (7,2)` | 5 Lean 4 kernels + Python oracle | `MRST.Palomar.mrst_small_prime_nonclass_exceptions` | VERIFIED |
| C8 | MRST thresholds for `p in {11, 13, 17, 19, 23}` | Exact Python block and LCM replay | `scripts/intermediate_primes.py` and `audit_artifacts/intermediate_primes.json` | VERIFIED IN PYTHON |
| C9 | General Erdős Problem #142 asymptotic formula for `r_k(N)` | N/A | Explicitly marked OPEN | OPEN |
