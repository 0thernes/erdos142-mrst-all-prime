module

public import MRST.Core
public import MRST.RunRigidity
public import MRST.DivisorObstruction
public import MRST.MainTheorem
public import MRST.SmallPrimes
public import MRST.AllPrimes

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Root module for Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`, v2.0.0):
COMPLETE PURE-KERNEL ZERO-MATHLIB LEAN 4.36.0 PROOF OF MRST CONJECTURE 4.2
(`w_2(p; p + 2) = p(p - 1) + 3`, `τ_p(m + s) = p - 1 + s` for `0 ≤ s ≤ 3`, and
`r_p(m + 2) = r_p(m + 3) = (p - 1)^2`) FOR EVERY PRIME `p ≥ 5` (ZERO GAPS, ZERO `native_decide`).
-/
