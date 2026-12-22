/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

COMPLETE END-TO-END PURE-KERNEL ALL-PRIME PROOF OF MRST CONJECTURE 4.2 (`∀ p prime ≥ 5`):
  - `p = 5, 7`: pure-kernel `SmallPrimes.lean` (`SmallPrimesCert5`, `SmallPrimesCert7`).
  - `p = 11, 13`: pure-kernel `Cert11`, `Cert13` (zero `native_decide`).
  - `p = 17, 19`: algebraic `L ≥ 9` pruning (`no_transversal_ge9_run_17_19`) + pure-kernel
    `Cert17` (61 patterns) & `Cert19` (45 patterns) (zero `native_decide`).
  - `p ≥ 23` (including `p = 23`!): 100% algebraic proof in `MainTheorem.lean` (zero search).

Every theorem depends STRICTLY on `[propext, Classical.choice, Quot.sound]`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/
module

public import MRST.MainTheorem
public import MRST.SmallPrimes
public import MRST.Cert11
public import MRST.Cert13
public import MRST.Cert17
public import MRST.Cert19

@[expose] public section

namespace MRST

/-- Adding endpoint `N + 1` to any `p`-AP transversal on `[1, N]` yields a `p`-AP transversal on `[1, N + 1]`
    with size `+1`. Hence `τ_p(N + 1) ≥ K + 1 → τ_p(N) ≥ K`. -/
theorem transversal_step_down {p N K : Nat} (hp1 : 1 ≤ p)
    (hstep : ∀ H, IsAPTransversal p (N + 1) H → K + 1 ≤ countIcc (N + 1) H) :
    ∀ H, IsAPTransversal p N H → K ≤ countIcc N H := by
  intro H htr
  let H' : Nat → Bool := fun x => if x = N + 1 then true else H x
  have htr' : IsAPTransversal p (N + 1) H' := by
    intro a d hd ha hle
    by_cases hN : a + (p - 1) * d ≤ N
    · obtain ⟨i, hi, hHi⟩ := htr a d hd ha hN
      refine ⟨i, hi, ?_⟩
      dsimp [H']
      by_cases he : a + i * d = N + 1
      · simp [he]
      · simp [he, hHi]
    · refine ⟨p - 1, by omega, ?_⟩
      have heq : a + (p - 1) * d = N + 1 := by omega
      simp [H', heq]
  have hcnt' : countIcc (N + 1) H' = countIcc N H + 1 := by
    unfold countIcc
    rw [listSum_range_succ]
    have h1 : listSum (List.range N) (fun i => if H' (i + 1) = true then 1 else 0) =
              listSum (List.range N) (fun i => if H (i + 1) = true then 1 else 0) :=
      listSum_congr (fun i hi => by
        have hilt := List.mem_range.mp hi
        have hne : i ≠ N := by omega
        simp [H', hne])
    rw [h1]; simp [H']
  have hge := hstep H' htr'
  omega

/-- From `τ_p(p*(p-1) + 3) ≥ p + 2`, deduce ALL 7 conjuncts of MRST Conjecture 4.2 for prime `p ≥ 5`. -/
theorem mrst_conjecture_4_2_of_upper {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (hup3 : ∀ H, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H) :
    let m := p * (p - 1)
    (∃ H, IsAPTransversal p (m + 2) H ∧ countIcc (m + 2) H = p + 1) ∧
    (∀ H, IsAPTransversal p (m + 3) H → p + 2 ≤ countIcc (m + 3) H) ∧
    (∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
              (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H)) ∧
    (∃ A, IsAPFree p (m + 2) A ∧ countIcc (m + 2) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 2) A → countIcc (m + 2) A ≤ (p - 1) * (p - 1)) ∧
    (∃ A, IsAPFree p (m + 3) A ∧ countIcc (m + 3) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 3) A → countIcc (m + 3) A ≤ (p - 1) * (p - 1)) := by
  intro m
  have hup2 : ∀ H, IsAPTransversal p (m + 2) H → p + 1 ≤ countIcc (m + 2) H :=
    transversal_step_down (N := m + 2) (K := p + 1) (by omega) hup3
  have hup1 : ∀ H, IsAPTransversal p (m + 1) H → p ≤ countIcc (m + 1) H :=
    transversal_step_down (N := m + 1) (K := p) (by omega) hup2
  have hup0 : ∀ H, IsAPTransversal p m H → p - 1 ≤ countIcc m H :=
    transversal_step_down (N := m) (K := p - 1) (by omega) (by
      intro H htr; have := hup1 H htr; omega)
  have hsq : (p - 1) * (p - 1) + (p - 1) = m := by
    have h1 : (p - 1) * p = (p - 1) * (p - 1) + (p - 1) := by
      conv => lhs; arg 2; rw [show p = (p - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    dsimp [m]; rw [Nat.mul_comm p (p - 1), h1]
  have hall_s : ∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
      (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H) := by
    intro s hs
    refine ⟨⟨canonWitness p s, canonWitness_isTransversal hp (by omega), canonWitness_count (by omega) (by omega)⟩,
            fun H htr => ?_⟩
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have := hup0 H htr; omega
    · have := hup1 H htr; omega
    · have := hup2 H htr; omega
    · have := hup3 H htr; dsimp [m] at *; omega
  have h2 := hall_s 2 (by decide)
  have h3 := hall_s 3 (by decide)
  refine ⟨by obtain ⟨H, h1, h2'⟩ := h2.1; exact ⟨H, h1, by omega⟩,
          hup3,
          hall_s,
          ?_, ?_, ?_, ?_⟩
  · obtain ⟨H, htr, hcnt⟩ := h2.1
    refine ⟨fun x => !H x, (isAPFree_iff_compl_transversal p (m + 2) _).mpr (by
      intro a d hd ha hle; obtain ⟨i, hi, hHi⟩ := htr a d hd ha hle; exact ⟨i, hi, by simp [hHi]⟩), ?_⟩
    have hcomp := countIcc_compl_add (m + 2) (fun x => !H x)
    have hdn : countIcc (m + 2) (fun x => !(!H x)) = countIcc (m + 2) H := by
      unfold countIcc; exact listSum_congr (fun i _ => by cases hH : H (i + 1) <;> simp [hH])
    omega
  · intro A hfree
    have htr := (isAPFree_iff_compl_transversal p (m + 2) A).mp hfree
    have hge := h2.2 _ htr
    have hcomp := countIcc_compl_add (m + 2) A
    omega
  · obtain ⟨H, htr, hcnt⟩ := h3.1
    refine ⟨fun x => !H x, (isAPFree_iff_compl_transversal p (m + 3) _).mpr (by
      intro a d hd ha hle; obtain ⟨i, hi, hHi⟩ := htr a d hd ha hle; exact ⟨i, hi, by simp [hHi]⟩), ?_⟩
    have hcomp := countIcc_compl_add (m + 3) (fun x => !H x)
    have hdn : countIcc (m + 3) (fun x => !(!H x)) = countIcc (m + 3) H := by
      unfold countIcc; exact listSum_congr (fun i _ => by cases hH : H (i + 1) <;> simp [hH])
    omega
  · intro A hfree
    have htr := (isAPFree_iff_compl_transversal p (m + 3) A).mp hfree
    have hge := h3.2 _ htr
    have hcomp := countIcc_compl_add (m + 3) A
    omega

/-- **MASTER THEOREM — MRST CONJECTURE 4.2 FOR EVERY PRIME `p ≥ 5` (ZERO GAPS, ZERO `native_decide`):**
    For EVERY prime `p ≥ 5`, setting `m = p * (p - 1)`:
    1. Mixed van der Waerden threshold `w_2(p; p + 2) = m + 3`.
    2. Exact minimum transversal size `τ_p(m + s) = p - 1 + s` for all `0 ≤ s ≤ 3`.
    3. Exact `p`-AP-free extremal numbers `r_p(m + 2) = r_p(m + 3) = (p - 1)^2`. -/
theorem mrst_conjecture_4_2_all_primes {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    let m := p * (p - 1)
    (∃ H, IsAPTransversal p (m + 2) H ∧ countIcc (m + 2) H = p + 1) ∧
    (∀ H, IsAPTransversal p (m + 3) H → p + 2 ≤ countIcc (m + 3) H) ∧
    (∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
              (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H)) ∧
    (∃ A, IsAPFree p (m + 2) A ∧ countIcc (m + 2) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 2) A → countIcc (m + 2) A ≤ (p - 1) * (p - 1)) ∧
    (∃ A, IsAPFree p (m + 3) A ∧ countIcc (m + 3) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 3) A → countIcc (m + 3) A ≤ (p - 1) * (p - 1)) := by
  by_cases hp23 : 23 ≤ p
  · exact mrst_conjecture_4_2_all_prime_ge_23 hp hp23
  · have hsmall : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      have hall : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨
                  p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 := by omega
      rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inl rfl)
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p5_exact.2
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p7_exact.2
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p11_upper
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p13_upper
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p17_upper
    · exact mrst_conjecture_4_2_of_upper hp hp5 mrst_p19_upper

end MRST
