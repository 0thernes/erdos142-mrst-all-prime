/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — Pillar 5.
Discharges all 9 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and standard axioms only.
-/
module

public import MRST

@[expose] public section

namespace MRST.Palomar

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsAPTransversal (p N : Nat) (H : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + (p - 1) * d ≤ N → ∃ i < p, H (a + i * d) = true

def IsAPFree (p N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + (p - 1) * d ≤ N → ∃ i < p, A (a + i * d) = false

def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

def countIcc (N : Nat) (H : Nat → Bool) : Nat :=
  listSum (List.range N) (fun i => if H (i + 1) then 1 else 0)

def HasFullClass (p N : Nat) (H : Nat → Bool) : Prop :=
  ∃ u : Nat, 1 ≤ u ∧ u ≤ p ∧ ∀ x : Nat, 1 ≤ x → x ≤ N → x % p = u % p → H x = true

def minTransversalChar (p : Nat) : (s : Nat) → List (Nat → Bool)
  | 0 => (List.range p).map (fun u0 => fun x => decide (x % p = (u0 + 1) % p))
  | 1 =>
    (fun x => decide (x % p = 1 % p)) ::
    (List.range (p - 1)).flatMap (fun u0 =>
      (List.range p).map (fun q => fun x => decide (x % p = (u0 + 2) % p) || decide (x = 1 + q * p)))
  | 2 =>
    (List.range p).map (fun q => fun x => decide (x % p = 1 % p) || decide (x = 2 + q * p)) ++
    (List.range p).map (fun q => fun x => decide (x % p = 2 % p) || decide (x = 1 + q * p)) ++
    (List.range (p - 2)).flatMap (fun u0 =>
      (List.range p).flatMap (fun q1 =>
        (List.range p).map (fun q2 =>
          fun x => decide (x % p = (u0 + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p))))
  | _ => []

def eqOnIcc (N : Nat) (H1 H2 : Nat → Bool) : Prop :=
  ∀ x, 1 ≤ x → x ≤ N → H1 x = H2 x

def except5_1 : Nat → Bool := fun x => ([5, 6, 7, 12, 17] : List Nat).contains x
def except5_2 : Nat → Bool := fun x => ([1, 6, 11, 16, 17, 18] : List Nat).contains x
def except7_2 : Nat → Bool := fun x => ([7, 14, 21, 28, 35, 36, 37, 38] : List Nat).contains x

/-! ### Headline Theorems (9 Targets — Byte-Exact Match to `Challenge.lean`) -/

/-- Target 1: Binomial-LCM lower bound `2^(B - 1) ≤ M` for any positive common multiple `M` of `1, ..., B`. -/
theorem lcm_ge_pow2 (B M : Nat) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hdiv : ∀ d : Nat, 1 ≤ d → d ≤ B → d ∣ M) :
    2 ^ (B - 1) ≤ M :=
  MRST.lcm_ge_pow2 hB hM hdiv

/-- Target 2: Divisor obstruction (Lemma 4.2) for all primes `p ≥ 29`:
    given integers `L, j, a, b, c` with `p - 3 ≤ 3 * L`, `1 ≤ j ≤ p - L`, `1 ≤ a < p`,
    `1 ≤ b < j * p`, `1 ≤ c < j * p`, and `(c = 1 ∨ p - 1 ≤ 2 * L + j)`, there exists a single
    positive integer `d` with `1 ≤ d ≤ L + j - 1` that divides none of `a`, `b`, and `c`. -/
theorem divisor_obstruction (p L j a b c : Nat)
    (hp : IsPrimeNat p) (hp29 : 29 ≤ p)
    (hL : p - 3 ≤ 3 * L) (hj1 : 1 ≤ j) (hjU : j ≤ p - L)
    (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p)
    (hc1 : 1 ≤ c) (hcU : c < j * p)
    (hcase : c = 1 ∨ p - 1 ≤ 2 * L + j) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ (d ∣ a) ∧ ¬ (d ∣ b) ∧ ¬ (d ∣ c) :=
  MRST.divisor_obstruction hp hp29 hL hj1 hjU ha1 haU hb1 hbU hc1 hcU hcase

/-- Target 3: Complete residue-class rigidity (Theorem 2.1): for every prime `p ≥ 29`, every offset
    `0 ≤ s ≤ 3`, and every `p`-AP transversal `H ⊆ [1, p(p - 1) + s]` of size `|H| ≤ p + 1`,
    `H` contains every element of `[1, p(p - 1) + s]` belonging to some residue class modulo `p`. -/
theorem complete_residue_class_all_prime_ge_29 (p s : Nat) (H : Nat → Bool)
    (hp : IsPrimeNat p) (hp29 : 29 ≤ p) (hs : s ≤ 3)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1) :
    HasFullClass p (p * (p - 1) + s) H :=
  MRST.complete_residue_class_all_prime_ge_29 hp hp29 hs htr hsize

/-- Target 4: **MRST CONJECTURE 4.2 (Theorem 1.1)** for ALL primes `p ≥ 29`:
    `w_2(p; p + 2) = p(p - 1) + 3`, `τ_p(m + s) = p - 1 + s` (`0 ≤ s ≤ 3`), and `r_p(m + 2) = r_p(m + 3) = (p - 1)^2`. -/
theorem mrst_conjecture_4_2_all_prime_ge_29 (p : Nat) (hp : IsPrimeNat p) (hp29 : 29 ≤ p) :
    let m := p * (p - 1)
    (∃ H, IsAPTransversal p (m + 2) H ∧ countIcc (m + 2) H = p + 1) ∧
    (∀ H, IsAPTransversal p (m + 3) H → p + 2 ≤ countIcc (m + 3) H) ∧
    (∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
              (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H)) ∧
    (∃ A, IsAPFree p (m + 2) A ∧ countIcc (m + 2) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 2) A → countIcc (m + 2) A ≤ (p - 1) * (p - 1)) ∧
    (∃ A, IsAPFree p (m + 3) A ∧ countIcc (m + 3) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 3) A → countIcc (m + 3) A ≤ (p - 1) * (p - 1)) :=
  MRST.mrst_conjecture_4_2_all_prime_ge_29 hp hp29

/-- Target 5: Exact distinct minimum transversal counts (Corollary 2.2): for every prime `p ≥ 29`,
    on `[1, p(p - 1) + s]` the number of distinct minimum `p`-AP transversals (size `p - 1 + s`)
    is `p` for `s = 0`, `1 + p(p - 1)` for `s = 1`, and `2p + (p - 2)p^2` for `s = 2`. -/
theorem mrst_exact_extremal_counts_ge_29 (p : Nat) (hp : IsPrimeNat p) (hp29 : 29 ≤ p) :
    (minTransversalChar p 0).length = p ∧
    (minTransversalChar p 1).length = 1 + p * (p - 1) ∧
    (minTransversalChar p 2).length = 2 * p + (p - 2) * p ^ 2 ∧
    (∀ s ≤ 2, ∀ H ∈ minTransversalChar p s,
      IsAPTransversal p (p * (p - 1) + s) H ∧ countIcc (p * (p - 1) + s) H = p - 1 + s) ∧
    (∀ s ≤ 2, ∀ H : Nat → Bool,
      IsAPTransversal p (p * (p - 1) + s) H → countIcc (p * (p - 1) + s) H = p - 1 + s →
      ∃ H0 ∈ minTransversalChar p s, eqOnIcc (p * (p - 1) + s) H H0) ∧
    (∀ s ≤ 2, ∀ i j : Nat,
      (hi : i < (minTransversalChar p s).length) → (hj : j < (minTransversalChar p s).length) →
      eqOnIcc (p * (p - 1) + s) ((minTransversalChar p s)[i]'hi) ((minTransversalChar p s)[j]'hj) → i = j) :=
  MRST.mrst_exact_extremal_counts_ge_29 hp hp29

/-- Target 6: **PURE-KERNEL SMALL-PRIME THRESHOLDS** `w_2(5; 7) = 23` and `w_2(7; 9) = 45`. -/
theorem mrst_small_primes_5_and_7_exact :
    ((∃ H, IsAPTransversal 5 22 H ∧ countIcc 22 H = 6) ∧
     (∀ H, IsAPTransversal 5 23 H → 7 ≤ countIcc 23 H)) ∧
    ((∃ H, IsAPTransversal 7 44 H ∧ countIcc 44 H = 8) ∧
     (∀ H, IsAPTransversal 7 45 H → 9 ≤ countIcc 45 H)) :=
  ⟨MRST.mrst_p5_exact, MRST.mrst_p7_exact⟩

/-- Target 7: **EXPLICIT NON-CLASS EXCEPTIONS** at `(5, 1)`, `(5, 2)`, and `(7, 2)`. -/
theorem mrst_small_prime_nonclass_exceptions :
    (IsAPTransversal 5 21 except5_1 ∧ countIcc 21 except5_1 = 5 ∧ ¬ HasFullClass 5 21 except5_1) ∧
    (IsAPTransversal 5 22 except5_2 ∧ countIcc 22 except5_2 = 6 ∧ ¬ HasFullClass 5 22 except5_2) ∧
    (IsAPTransversal 7 44 except7_2 ∧ countIcc 44 except7_2 = 8 ∧ ¬ HasFullClass 7 44 except7_2) :=
  MRST.mrst_small_prime_nonclass_exceptions

/-- Target 8: **COMPLETE RESIDUE-CLASS RIGIDITY FOR ALL PRIMES `p ≥ 23`** (purely algebraic,
    closing `p = 23` without search or SAT): for every prime `p ≥ 23`, every `0 ≤ s ≤ 3`, and
    every `p`-AP transversal `H ⊆ [1, p(p - 1) + s]` of size `≤ p + 1`, `H` contains a full
    residue class modulo `p`. -/
theorem complete_residue_class_all_prime_ge_23 (p s : Nat) (H : Nat → Bool)
    (hp : IsPrimeNat p) (hp23 : 23 ≤ p) (hs : s ≤ 3)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1) :
    HasFullClass p (p * (p - 1) + s) H :=
  MRST.complete_residue_class_all_prime_ge_23 hp hp23 hs htr hsize

/-- Target 9: **COMPLETE ALL-PRIME MRST CONJECTURE 4.2 (`∀ p prime ≥ 5`, ZERO GAPS, PURE KERNEL)**:
    for EVERY prime `p ≥ 5` (`p = 5, 7, 11, 13, 17, 19` and all `p ≥ 23`), setting `m := p * (p - 1)`:
    `w_2(p; p + 2) = m + 3`, `τ_p(m + s) = p - 1 + s` (`0 ≤ s ≤ 3`), and `r_p(m + 2) = r_p(m + 3) = (p - 1)^2`. -/
theorem mrst_conjecture_4_2_all_primes (p : Nat) (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    let m := p * (p - 1)
    (∃ H, IsAPTransversal p (m + 2) H ∧ countIcc (m + 2) H = p + 1) ∧
    (∀ H, IsAPTransversal p (m + 3) H → p + 2 ≤ countIcc (m + 3) H) ∧
    (∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
              (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H)) ∧
    (∃ A, IsAPFree p (m + 2) A ∧ countIcc (m + 2) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 2) A → countIcc (m + 2) A ≤ (p - 1) * (p - 1)) ∧
    (∃ A, IsAPFree p (m + 3) A ∧ countIcc (m + 3) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 3) A → countIcc (m + 3) A ≤ (p - 1) * (p - 1)) :=
  MRST.mrst_conjecture_4_2_all_primes hp hp5

end MRST.Palomar
