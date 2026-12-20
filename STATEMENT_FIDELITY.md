# Statement Fidelity Audit (`Challenge.lean` vs. Standard Mathematical Literature)

Every theorem in `Challenge.lean` is defined from first principles on `Nat` without Mathlib:

1. **`IsPrimeNat p`:** `2 <= p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` (exact textbook definition of integer primality).
2. **`IsAPTransversal p N H`:** Every `a >= 1, d >= 1` with `a + (p - 1) * d <= N` has `i < p` with `H (a + i * d) = true`. Matches exact `p`-AP transversal on `[1, N]`; complement `IsAPFree p N A` matches exact Erdős–Turán `p`-AP-free sets on `[1, N]`.
3. **`countIcc N H`:** Exact cardinality of `{x ∈ [1, N] : H x = true}` via `listSum (List.range N) (fun i => if H (i + 1) then 1 else 0)`.
4. **`HasFullClass p N H`:** Existence of `u ∈ [1, p]` such that every `x ∈ [1, N]` with `x % p = u % p` lies in `H`.
5. **Exact MRST Conjecture 4.2 Equivalence:** `w_2(p; p+2) = p(p-1) + 3` is proved directly as the exact pair: (a) existence of a `p`-AP transversal of `[1, m+2]` of size `p+1`, and (b) every `p`-AP transversal of `[1, m+3]` has size `>= p+2`, alongside `r_p(m+2) = r_p(m+3) = (p-1)^2`.
6. **Declaration header comparison:** `scripts/check_targets.py` compares all seven declaration headers through the final assignment, including the inner let binding. This textual test is specific to these two files. An elaborating comparator is required to check equality in the separate environments.
