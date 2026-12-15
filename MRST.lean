module

public import MRST.Core
public import MRST.RunRigidity
public import MRST.DivisorObstruction
public import MRST.MainTheorem
public import MRST.SmallPrimes

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Root module for Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
World-first 100% end-to-end zero-Mathlib Lean 4.35.0 proof of MRST Conjecture 4.2
(`w_2(p; p + 2) = p(p - 1) + 3`, complete residue-class rigidity, and exact extremal counts)
for ALL primes `p ≥ 29`, plus pure-kernel verified `p = 5`, `p = 7`, and non-class exception witnesses.
-/
