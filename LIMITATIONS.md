# Limitations & What Would Prove Us Wrong (Build Standard B41–B42)

1. **Lean Kernel Boundary (`p in {11, 13, 17, 19, 23}`):** This repository proves MRST Conjecture 4.2 inside Lean 4.35.0 for **all primes `p >= 29`** plus **`p = 5` and `p = 7`**. The five intermediate primes `{11, 13, 17, 19, 23}` are NOT proved inside this Lean kernel; they rely on external DRAT certificates (Deldor14 `open-math-agents` PR #1 and independent Rust RUP/RAT verification in `erdos-142-atlas`).
2. **Erdős Problem #142 Status:** Resolving MRST Conjecture 4.2 establishes exact finite prime thresholds `r_p(p(p-1)+3) = (p-1)^2`, NOT the general asymptotic formula for `r_k(N)`. Erdős Problem #142 remains open.
3. **Peer Review:** This repository and preprint are unrefereed (`self-assessed` in `formalization.yaml`), though mechanically verified across five independent Lean 4.35.0 kernels.
4. **Third-Party Verifier (`lean4lean`):** Bundled `lean4lean` exits with `incompatible header` on Lean 4.35.0 `module` `.olean` files and is reported honestly as `N/A`.
5. **What Would Falsify Our Claims:** Finding any counterexample to any statement in `Challenge.lean`, any discrepancy between `Challenge.lean` and `Solution.lean`, any forbidden axiom outside `[propext, Classical.choice, Quot.sound]`, or any kernel rejection on a clean clone.
