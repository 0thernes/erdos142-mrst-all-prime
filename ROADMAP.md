# Roadmap

1. **Completed (`v1.0.0`):** End-to-end zero-Mathlib Lean 4.35.0 proof of complete residue-class rigidity, MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`), and exact extremal transversal counts for ALL primes `p >= 29`, plus pure-kernel `BlockCert` refutations for `p = 5` and `p = 7`.
2. **Future Engineering Follow-Up:** Replay the five intermediate finite primes `p in {11, 13, 17, 19, 23}` (currently certified externally by Deldor14's DRAT traces and standalone Rust RUP/RAT checking) inside the pure Lean 4 kernel without `bv_decide`, closing `p >= 5` inside a single Lean 4 kernel.
3. **Registry Submissions:** Submit `0thernes/erdos142-mrst-all-prime` to Palomar Registry, Zenodo, arXiv (`math.CO`), and Software Heritage.
