# Limitations & What Would Prove Us Wrong (Build Standard B41–B42)

1. **Lean kernel boundary.** The Lean targets cover primes `p >= 29` and `p = 5, 7`. The intermediate cases `p = 11, 13, 17, 19, 23` have a self-contained Python check. Its correctness depends on the block argument and the Python implementation. The earlier external DRAT certificates remain an independent check.
2. **Erdős Problem #142 Status:** Resolving MRST Conjecture 4.2 establishes exact finite prime thresholds `r_p(p(p-1)+3) = (p-1)^2`, NOT the general asymptotic formula for `r_k(N)`. Erdős Problem #142 remains open.
3. **Peer Review:** This repository and preprint are unrefereed (`self-assessed` in `formalization.yaml`), though mechanically verified across five independent Lean 4.35.0 kernels.
4. **Third-Party Verifier (`lean4lean`):** Bundled `lean4lean` exits with `incompatible header` on Lean 4.35.0 `module` `.olean` files and is reported honestly as `N/A`.
5. **What Would Falsify Our Claims:** Finding any counterexample to any statement in `Challenge.lean`, any discrepancy between `Challenge.lean` and `Solution.lean`, any forbidden axiom outside `[propext, Classical.choice, Quot.sound]`, or any kernel rejection on a clean clone.
