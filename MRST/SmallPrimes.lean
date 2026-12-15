/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
Pure-kernel Lean 4 proofs of:
  1. `mrst_p5_exact`: `w_2(5; 7) = 23` (`τ_5(22) = 6`, `τ_5(23) ≥ 7`, 854 DFS nodes).
  2. `mrst_p7_exact`: `w_2(7; 9) = 45` (`τ_7(44) = 8`, `τ_7(45) ≥ 9`, 4,906 DFS nodes).
  3. `mrst_small_prime_nonclass_exceptions`: explicit minimum-size transversals containing
     NO full residue class at `(5, 1)`, `(5, 2)`, and `(7, 2)`.
-/
module

public import MRST.SmallPrimesCert5
public import MRST.SmallPrimesCert7

@[expose] public section

namespace MRST

private theorem isPrime_5 : IsPrimeNat 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem isPrime_7 : IsPrimeNat 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hmod : 7 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Pure-kernel proof of `w_2(5; 7) = 23`: witness of size 6 on `[1, 22]` and zero transversals of size `≤ 6` on `[1, 23]`. -/
theorem mrst_p5_exact :
    (∃ H, IsAPTransversal 5 22 H ∧ countIcc 22 H = 6) ∧
    (∀ H, IsAPTransversal 5 23 H → 7 ≤ countIcc 23 H) := by
  refine ⟨⟨canonWitness 5 2, canonWitness_isTransversal (s := 2) isPrime_5 (by decide), canonWitness_count (p := 5) (s := 2) (by decide) (by decide)⟩, ?_⟩
  have hsing : ∀ u, 1 ≤ u → u < 5 → checkSinglesComplete 5 u (singlesLit5 u) = true := by
    have h := singlesLit5_complete
    simp only [Bool.and_eq_true] at h
    intro u hu1 hu5
    have hc : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  exact exclude_small_prime_from_certs (p := 5) (by decide) singlesLit5 hsing all_patterns_p5_ok

/-- Pure-kernel proof of `w_2(7; 9) = 45`: witness of size 8 on `[1, 44]` and zero transversals of size `≤ 8` on `[1, 45]`. -/
theorem mrst_p7_exact :
    (∃ H, IsAPTransversal 7 44 H ∧ countIcc 44 H = 8) ∧
    (∀ H, IsAPTransversal 7 45 H → 9 ≤ countIcc 45 H) := by
  refine ⟨⟨canonWitness 7 2, canonWitness_isTransversal (s := 2) isPrime_7 (by decide), canonWitness_count (p := 7) (s := 2) (by decide) (by decide)⟩, ?_⟩
  have hsing : ∀ u, 1 ≤ u → u < 7 → checkSinglesComplete 7 u (singlesLit7 u) = true := by
    have h := singlesLit7_complete
    simp only [Bool.and_eq_true] at h
    intro u hu1 hu7
    have hc : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1.1
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  exact exclude_small_prime_from_certs (p := 7) (by decide) singlesLit7 hsing all_patterns_p7_ok

/-! ### Non-Class Exception Witnesses at `(5, 1)`, `(5, 2)`, and `(7, 2)` -/

def except5_1 : Nat → Bool := fun x => ([5, 6, 7, 12, 17] : List Nat).contains x
def except5_2 : Nat → Bool := fun x => ([1, 6, 11, 16, 17, 18] : List Nat).contains x
def except7_2 : Nat → Bool := fun x => ([7, 14, 21, 28, 35, 36, 37, 38] : List Nat).contains x

private def checkTransversalFinite (p N : Nat) (H : Nat → Bool) : Bool :=
  (List.range N).all (fun d0 =>
    let d := d0 + 1
    (List.range N).all (fun a0 =>
      let a := a0 + 1
      if !(decide (a + (p - 1) * d ≤ N)) then true
      else (List.range p).any (fun i => H (a + i * d))))

private theorem checkTransversalFinite_sound {p N : Nat} {H : Nat → Bool}
    (hp : 2 ≤ p) (hok : checkTransversalFinite p N H = true) :
    IsAPTransversal p N H := by
  intro a d hd ha hle
  have hd_lt : d - 1 < N := by
    have : d ≤ (p - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have ha_lt : a - 1 < N := by omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hok (d - 1) (List.mem_range.mpr hd_lt)) (a - 1) (List.mem_range.mpr ha_lt)
  rw [show d - 1 + 1 = d by omega, show a - 1 + 1 = a by omega] at h1
  simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h1
  obtain ⟨i, hi_r, hHi⟩ := h1
  exact ⟨i, List.mem_range.mp hi_r, hHi⟩

private def checkNoFullClassFinite (p N : Nat) (H : Nat → Bool) : Bool :=
  (List.range p).all (fun u0 =>
    let u := u0 + 1
    (List.range N).any (fun x0 =>
      let x := x0 + 1
      decide (x % p = u % p) && !H x))

private theorem checkNoFullClassFinite_sound {p N : Nat} {H : Nat → Bool}
    (hok : checkNoFullClassFinite p N H = true) :
    ¬ HasFullClass p N H := by
  rintro ⟨u, hu1, hup, hCu⟩
  have h1 := List.all_eq_true.mp hok (u - 1) (List.mem_range.mpr (by omega))
  rw [show u - 1 + 1 = u by omega] at h1
  obtain ⟨x0, hx0_r, hx0_ok⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx0_ok
  have hx0_lt := List.mem_range.mp hx0_r
  have htrue := hCu (x0 + 1) (by omega) (by omega) hx0_ok.1
  rw [htrue] at hx0_ok; cases hx0_ok.2

/-- Explicit minimum-size transversals WITHOUT a full residue class at `(5, 1)`, `(5, 2)`, and `(7, 2)`,
    proving that residue-class rigidity genuinely fails at `p ∈ {5, 7}` even though `w_2(p; p + 2) = p(p - 1) + 3` holds. -/
theorem mrst_small_prime_nonclass_exceptions :
    (IsAPTransversal 5 21 except5_1 ∧ countIcc 21 except5_1 = 5 ∧ ¬ HasFullClass 5 21 except5_1) ∧
    (IsAPTransversal 5 22 except5_2 ∧ countIcc 22 except5_2 = 6 ∧ ¬ HasFullClass 5 22 except5_2) ∧
    (IsAPTransversal 7 44 except7_2 ∧ countIcc 44 except7_2 = 8 ∧ ¬ HasFullClass 7 44 except7_2) := by
  exact ⟨⟨checkTransversalFinite_sound (by decide) (by decide), by decide, checkNoFullClassFinite_sound (by decide)⟩,
         ⟨checkTransversalFinite_sound (by decide) (by decide), by decide, checkNoFullClassFinite_sound (by decide)⟩,
         ⟨checkTransversalFinite_sound (by decide) (by decide), by decide, checkNoFullClassFinite_sound (by decide)⟩⟩

end MRST
