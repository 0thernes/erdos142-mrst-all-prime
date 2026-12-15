# Changelog

## [1.0.0] - 2026-12-15

- Initial release of the first 100% end-to-end, zero-Mathlib Lean 4.35.0 proof of MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`), complete residue-class rigidity (Theorem 2.1), and exact extremal transversal counts (`p`, `1 + p(p-1)`, `2p + (p-2)p^2`) for ALL primes `p >= 29`.
- Added pure-kernel `BlockCert` decision-tree refutations for `p = 5` (854 DFS nodes) and `p = 7` (4,906 DFS nodes) plus explicit non-class witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)`.
- Verified all 7 Palomar targets across five independent Lean 4.35.0 kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and a 6-check exact Python oracle.
- Published 5-page AMS-LaTeX preprint (`paper/main.pdf`) and arXiv bundle (`paper/arxiv_submission.tar.gz`).
