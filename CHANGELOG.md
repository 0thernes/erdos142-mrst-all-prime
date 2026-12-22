# Changelog

## [2.0.0] - 2026-12-22

- **COMPLETE ALL-PRIME PURE-KERNEL CLOSURE (`∀ p prime ≥ 5`, ZERO `native_decide`, ZERO GAPS):** Upgraded toolchain to Lean 4.36.0 (zero Mathlib) and discharged ALL remaining primes `p ∈ {11, 13, 17, 19, 23}` inside the pure Lean 4 kernel with `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Algebraic closure of `p = 23` (zero search):** Extended `MRST/RunRigidity.lean` (`singleton_run_constant_ge_17`), `MRST/DivisorObstruction.lean` (`divisor_obstruction_ge_23`, `coprime6_lt280`), and `MRST/MainTheorem.lean` (`complete_residue_class_all_prime_ge_23`, `mrst_conjecture_4_2_all_prime_ge_23`) to prove complete residue-class rigidity and MRST Conjecture 4.2 algebraically for every prime `p >= 23`.
- **Algebraic pruning + pure-kernel `WordTrie` shards for `p ∈ {11, 13, 17, 19}`:** Added `no_transversal_ge9_run_17_19` (algebraically eliminating 92/153 patterns of `p = 17` and 145/190 patterns of `p = 19`), plus `MRST/MiddleKernel.lean` (zero-`native_decide` `WordTrie` + stride-384 packed big-Nat `fastReject`) and 30 load-balanced pure-kernel `decide +kernel` shards (`Cert11_{0..1}`, `Cert13_{0..3}`, `Cert17_{0..11}`, `Cert19_{0..11}`) unified in `MRST/AllPrimes.lean`.
- **Palomar Targets expanded from 7 → 9:** Preserved all 7 original `v1.1.0` targets byte-for-byte and added `MRST.Palomar.complete_residue_class_all_prime_ge_23` (Target 8) and `MRST.Palomar.mrst_conjecture_4_2_all_primes` (Target 9).
- Verified via `lake build MRST Solution VerifyAxioms`, `lake env leanchecker --fresh Solution`, `scripts/check_targets.py`, `scripts/oracle_verify.py`, `scripts/check_archive.py`, and updated AMS-LaTeX preprint (`paper/main.pdf`).

## [1.1.0] - 2026-12-20

- Add direct SAT evidence and endpoint witnesses for five intermediate primes, separate from the proof targets.
- Check complete theorem headers and all seven dependency reports. Add four negative controls. Replace machine-specific paths in the optional replay.
- Enumerate the canonical transversals for 29 and 31 in the Python oracle.
- Correct the paper and claims ledger on checker independence, the statement placeholders and the scope of verification. The seven Lean targets are unchanged.

## Earlier point releases

[1.0.2](https://github.com/0thernes/erdos142-mrst-all-prime/releases/tag/v1.0.2) · [1.0.1](https://github.com/0thernes/erdos142-mrst-all-prime/releases/tag/v1.0.1)

## [1.0.0] - 2026-12-15

- Initial release of the end-to-end, zero-Mathlib Lean 4.35.0 proof of MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`), complete residue-class rigidity (Theorem 2.1), and exact extremal transversal counts (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) for ALL primes `p >= 29`.
- Added pure-kernel `BlockCert` decision-tree refutations for `p = 5` (854 DFS nodes) and `p = 7` (4,906 DFS nodes) plus explicit non-class witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)`.
- Published 5-page AMS-LaTeX preprint (`paper/main.pdf`) and arXiv bundle (`paper/arxiv_submission.tar.gz`).
