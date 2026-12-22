/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
COMPLETE END-TO-END ZERO-MATHLIB LEAN 4 PROOFS OF:
  - Theorem 2.1 (`complete_residue_class_all_prime_ge_29`): for EVERY prime `p ≥ 29`
    and `0 ≤ s ≤ 3`, every `p`-AP transversal on `[1, p*(p-1) + s]` of size `≤ p + 1`
    contains an entire residue class modulo `p`.
  - Theorem 1.1 (`mrst_conjecture_4_2_all_prime_ge_29`): for EVERY prime `p ≥ 29`,
    `τ_p(p*(p-1) + 2) = p + 1`, `τ_p(p*(p-1) + 3) = p + 2`, `w_2(p; p + 2) = p*(p-1) + 3`,
    and `r_p(p*(p-1) + 2) = r_p(p*(p-1) + 3) = (p - 1)^2`.
  - Corollary 2.2 (`mrst_exact_extremal_counts_ge_29`): exact extremal counts
    `p`, `1 + p*(p-1)`, and `2*p + (p-2)*p^2` for `s = 0, 1, 2` for ALL primes `p ≥ 29`.
-/
module

public import MRST.RunRigidity
public import MRST.DivisorObstruction

@[expose] public section

namespace MRST

/-! ### Part 1: Reflection Symmetry of `[1, N]` -/

/-- Reflection `x ↦ N + 1 - x` on `[1, N]`. -/
def reflectSet (N : Nat) (H : Nat → Bool) (x : Nat) : Bool :=
  if 1 ≤ x ∧ x ≤ N then H (N + 1 - x) else false

theorem reflectSet_isTransversal {p N : Nat} {H : Nat → Bool}
    (hp : 1 ≤ p) (htr : IsAPTransversal p N H) :
    IsAPTransversal p N (reflectSet N H) := by
  intro a d hd ha hle
  let a' := N + 1 - (a + (p - 1) * d)
  have ha'1 : 1 ≤ a' := by dsimp [a']; omega
  have ha'le : a' + (p - 1) * d ≤ N := by dsimp [a']; omega
  obtain ⟨i, hi, hHi⟩ := htr a' d hd ha'1 ha'le
  let i' := p - 1 - i
  refine ⟨i', by omega, ?_⟩
  have hx1 : 1 ≤ a + i' * d := by omega
  have hxN : a + i' * d ≤ N := by
    have : i' * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have heq : N + 1 - (a + i' * d) = a' + i * d := by
    have hmul : i' * d + i * d = (p - 1) * d := by
      rw [← Nat.add_mul, show i' + i = p - 1 by dsimp [i']; omega]
    dsimp [a']; omega
  unfold reflectSet; simp only [hx1, hxN, and_self, ↓reduceIte, heq]; exact hHi

theorem reflectSet_count {N : Nat} (H : Nat → Bool) :
    countIcc N (reflectSet N H) = countIcc N H := by
  unfold countIcc
  rw [← listSum_range_reverse]
  apply listSum_congr; intro i hi
  have hilt := List.mem_range.mp hi
  unfold reflectSet
  have h1 : 1 ≤ N - 1 - i + 1 ∧ N - 1 - i + 1 ≤ N := by omega
  simp only [h1, and_self, ↓reduceIte]
  have heq : N + 1 - (N - 1 - i + 1) = i + 1 := by omega
  rw [heq]

theorem hasFullClass_of_reflect {p N : Nat} {H : Nat → Bool}
    (hp : 1 ≤ p) (hfc : HasFullClass p N (reflectSet N H)) :
    HasFullClass p N H := by
  obtain ⟨u, hu1, hup, hCu⟩ := hfc
  let r := (N + 1 + p - u % p) % p
  let v := if r = 0 then p else r
  refine ⟨v, by dsimp [v]; split <;> omega, by dsimp [v]; split <;> (have := Nat.mod_lt (N + 1 + p - u % p) (by omega : 0 < p); omega), ?_⟩
  intro x hx1 hxN hxmod
  let y := N + 1 - x
  have hy1 : 1 ≤ y := by dsimp [y]; omega
  have hyN : y ≤ N := by dsimp [y]; omega
  have hymod : y % p = u % p := by
    have hv_mod : v % p = r := by
      dsimp only [v]
      split
      · rename_i hr0; rw [Nat.mod_self, hr0]
      · exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    rw [hv_mod] at hxmod
    have hsum : x + y = N + 1 := by dsimp [y]; omega
    have hum : u % p < p := Nat.mod_lt u (by omega)
    have h1 : (x % p + y % p) % p = (N + 1) % p := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, hsum]
    have h2 : (r + u % p) % p = (N + 1) % p := by
      dsimp only [r]
      rw [Nat.mod_add_mod, show N + 1 + p - u % p + u % p = N + 1 + p by omega, Nat.add_mod_right]
    rw [hxmod] at h1
    have hr_lt : r < p := Nat.mod_lt _ (by omega)
    have hy_lt : y % p < p := Nat.mod_lt y (by omega)
    have h12 : (r + y % p) % p = (r + u % p) % p := h1.trans h2.symm
    have hcancel : ∀ a b : Nat, a < p → b < p → (r + a) % p = (r + b) % p → a = b := by
      intro a b ha hb heq
      by_cases h1a : r + a < p <;> by_cases h1b : r + b < p
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at heq; omega
      · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1b] at heq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    exact hcancel (y % p) (u % p) hy_lt hum h12
  have hry := hCu y hy1 hyN hymod
  unfold reflectSet at hry
  simp only [hy1, hyN, and_self, ↓reduceIte] at hry
  rwa [show N + 1 - y = x by dsimp [y]; omega] at hry

/-! ### Part 2: Unified Right-Missing-Point Contradiction (`no_right_missing_point`) -/

private theorem no_right_missing_point_core {p s off : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp17 : 17 ≤ p) (hs : s ≤ 3)
    (hoff : off = 0 ∨ off = s)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1)
    {start L : Nat}
    (hsub : start + L ≤ p - 1)
    (hL : p - 3 ≤ 3 * L)
    (hsing : ∀ i < L, blockCount H p off (start + i) = 1)
    (hmaxL : start = 0 ∨ 2 ≤ blockCount H p off (start - 1))
    (hmaxLen : ∀ a len : Nat, a + len ≤ p - 1 → (∀ i < len, blockCount H p off (a + i) = 1) → len ≤ L)
    (hobs : ∀ j a b c : Nat, 1 ≤ j → j ≤ p - L →
      1 ≤ a → a < p → 1 ≤ b → b < j * p → b % p ≠ 0 → 1 ≤ c → c < j * p → c % p ≠ 0 →
      (c = 1 ∨ p - 1 ≤ 2 * L + j) →
      ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c) :
    let f0 := uniqueOffset H p off start
    let x := off + start * p + f0
    ∀ B : Nat, L ≤ B → x + B * p ≤ p * (p - 1) + s → H (x + B * p) = true := by
  intro f0 x
  have hN_blocks : off + (p - 1) * p ≤ p * (p - 1) + s := by
    rw [Nat.mul_comm (p - 1) p]; rcases hoff with rfl | rfl <;> omega
  have hconst := singleton_run_constant_ge_17 hp hp17 htr hsize hN_blocks hsub hL hsing
  have hf0_spec := uniqueOffset_spec (hsing 0 (by omega))
  have hf0_1 : 1 ≤ f0 := hf0_spec.1
  have hf0_p : f0 ≤ p := hf0_spec.2.1
  have hrun_hit : ∀ i < L, H (x + i * p) = true := by
    intro i hi
    have hsp := uniqueOffset_spec (hsing i hi)
    have hfi : uniqueOffset H p off (start + i) = f0 := hconst i hi
    have heq : off + (start + i) * p + uniqueOffset H p off (start + i) = x + i * p := by
      rw [hfi, Nat.add_mul]; dsimp [x]; omega
    exact heq ▸ hsp.2.2.1
  -- Strong induction on `B` (`L ≤ B`): prove no first missing point `t = x + B * p` exists!
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro hLB htN
    by_cases hHt : H (x + B * p) = true
    · exact hHt
    · exfalso
      let t := x + B * p
      have hHt_f : H t = false := Bool.eq_false_iff.mpr hHt
      have hall_prev : ∀ q < B, H (x + q * p) = true := by
        intro q hq
        by_cases hqL : q < L
        · exact hrun_hit q hqL
        · exact ih q hq (by omega) (by
            have : q * p ≤ B * p := Nat.mul_le_mul_right p (by omega)
            omega)
      let j := B - L + 1
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hB_lt_p : B < p := by
        by_cases hge : p ≤ B
        · exfalso
          have h1 : p * p ≤ B * p := Nat.mul_le_mul_right p hge
          have h2 : p * (p - 1) + p = p * p := by
            conv => rhs; arg 2; rw [show p = (p - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          dsimp [x] at htN; omega
        · omega
      have hjU : j ≤ p - L := by dsimp [j]; omega
      have hB_eq : B = L + j - 1 := by dsimp [j]; omega
      -- Candidate region `R = [R0, t - 1]` where `R0 = off + 1 + (start + L) * p`:
      let R0 := off + 1 + (start + L) * p
      have hR0_le_t : R0 ≤ t := by
        have h1 : (start + L) * p ≤ (start + B) * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (start + B) * p = start * p + B * p := Nat.add_mul start B p
        dsimp [R0, t, x]; omega
      let candLen := t - R0
      let isCand : Nat → Bool := fun y => H y && decide (y % p ≠ x % p)
      let cands := (List.range candLen).filterMap (fun k => if isCand (R0 + k) then some (R0 + k) else none)
      -- Property 1: every `d ∈ [1, B]` satisfies `blocksD p d (t - y)` for some `y ∈ cands` (and for `d = 1`, `t - y < p`)!
      have hdiv_cand : ∀ d, 1 ≤ d → d ≤ B → ∃ y ∈ cands, blocksD p d (t - y) ∧ (d = 1 → t - y < p) := by
        intro d hd1 hdB
        have hstart_ge : x + d ≤ t - (p - 1) * d := by
          have h1 : B * p = (B - d) * p + d * p := by rw [← Nat.add_mul, show B - d + d = B by omega]
          have h2 : (p - 1) * d + d = d * p := by
            rw [Nat.mul_comm d p]; conv => rhs; rw [show p = (p - 1) + 1 by omega]
            rw [Nat.add_mul, Nat.one_mul]
          dsimp [t]; omega
        let a_ap := t - (p - 1) * d
        have hap_end : a_ap + (p - 1) * d ≤ p * (p - 1) + s := by
          have : (p - 1) * d ≤ t := by
            have h1 : (p - 1) * d ≤ d * p := by rw [Nat.mul_comm d p]; exact Nat.mul_le_mul_right d (by omega)
            have h2 : d * p ≤ B * p := Nat.mul_le_mul_right p hdB
            dsimp [t]; omega
          dsimp [a_ap]; omega
        obtain ⟨i, hi, hHi⟩ := htr a_ap d hd1 (by dsimp [a_ap, x]; omega) hap_end
        let y := a_ap + i * d
        have hy_le_t : y ≤ t := by
          have h1 : i * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
          have h2 : (p - 1) * d ≤ t := by
            have ha : (p - 1) * d ≤ d * p := by rw [Nat.mul_comm d p]; exact Nat.mul_le_mul_right d (by omega)
            have hb : d * p ≤ B * p := Nat.mul_le_mul_right p hdB
            dsimp [t]; omega
          dsimp [y, a_ap]; omega
        have hi_lt : i < p - 1 := by
          by_cases heq : i = p - 1
          · exfalso
            have hy_eq_t : y = t := by
              have h2 : (p - 1) * d ≤ t := by
                have ha : (p - 1) * d ≤ d * p := by rw [Nat.mul_comm d p]; exact Nat.mul_le_mul_right d (by omega)
                have hb : d * p ≤ B * p := Nat.mul_le_mul_right p hdB
                dsimp [t]; omega
              dsimp [y, a_ap]; rw [heq]; omega
            rw [show a_ap + i * d = t from hy_eq_t, hHt_f] at hHi; cases hHi
          · omega
        have hdiff_eq : t - y = (p - 1 - i) * d := by
          have hmul : (p - 1 - i) * d + i * d = (p - 1) * d := by
            rw [← Nat.add_mul, show p - 1 - i + i = p - 1 by omega]
          have h2 : (p - 1) * d ≤ t := by
            have ha : (p - 1) * d ≤ d * p := by rw [Nat.mul_comm d p]; exact Nat.mul_le_mul_right d (by omega)
            have hb : d * p ≤ B * p := Nat.mul_le_mul_right p hdB
            dsimp [t]; omega
          dsimp [y, a_ap]; omega
        have hmod_ne : y % p ≠ x % p := by
          intro hmod
          have htmod : t % p = x % p := by dsimp [t]; rw [Nat.add_mul_mod_self_right]
          have hdvd_p : p ∣ (p - 1 - i) * d := by
            have h1 : y + (p - 1 - i) * d = t := by omega
            have h2 : (y + (p - 1 - i) * d) % p = y % p := by rw [h1, htmod, hmod]
            rw [Nat.add_mod] at h2
            have hy_m := Nat.mod_lt y (by omega : 0 < p)
            have hdd_m := Nat.mod_lt ((p - 1 - i) * d) (by omega : 0 < p)
            have hzero : ((p - 1 - i) * d) % p = 0 := by
              by_cases hlt : y % p + ((p - 1 - i) * d) % p < p
              · rw [Nat.mod_eq_of_lt hlt] at h2; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
            exact Nat.dvd_of_mod_eq_zero hzero
          rcases prime_dvd_mul_imp hp hdvd_p with h1 | h2
          · have := Nat.le_of_dvd (by omega) h1; omega
          · have := Nat.le_of_dvd (by omega) h2; omega
        -- Prove `R0 ≤ y` (cannot lie in the constant run since `y % p ≠ x % p`, nor before it since `y > x`)!
        have hy_ge_R0 : R0 ≤ y := by
          by_cases hlt : y < R0
          · exfalso
            have hy_gt_x : x < y := by dsimp [y]; omega
            -- So `y` lies in `[off + 1 + start * p, off + (start + L) * p]`!
            let delta := y - (off + 1 + start * p)
            have hdelta_lt : delta < L * p := by
              have : (start + L) * p = start * p + L * p := Nat.add_mul start L p
              dsimp [delta, R0] at *; omega
            let q := delta / p
            let r0 := delta % p
            have hq_lt : q < L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdelta_lt)
            have hr0_lt : r0 < p := Nat.mod_lt delta (by omega)
            have hy_form : y = off + (start + q) * p + (r0 + 1) := by
              have hdiv : q * p + r0 = delta := by rw [Nat.mul_comm]; exact Nat.div_add_mod delta p
              have hmul : (start + q) * p = start * p + q * p := Nat.add_mul start q p
              dsimp [delta, x] at hdiv hy_gt_x ⊢; omega
            have hsp := uniqueOffset_spec (hsing q hq_lt)
            have hr_eq : r0 + 1 = f0 := by
              have := hsp.2.2.2 (r0 + 1) (by omega) (by omega) (hy_form ▸ hHi)
              exact this.trans (hconst q hq_lt)
            have hymod_x : y % p = x % p := by
              rw [hy_form, hr_eq, Nat.add_mul]
              have h1 : (off + (start * p + q * p) + f0) = (off + start * p + f0) + q * p := by omega
              rw [h1, Nat.add_mul_mod_self_right]
            exact hmod_ne hymod_x
          · omega
        have hy_ne_t : y ≠ t := fun h => by rw [show a_ap + i * d = t from h, hHt_f] at hHi; cases hHi
        have hy_lt_t : y < t := by omega
        have hy_in : y ∈ cands := by
          apply List.mem_filterMap.mpr
          refine ⟨y - R0, List.mem_range.mpr (by dsimp [candLen]; omega), ?_⟩
          have heq : R0 + (y - R0) = y := by omega
          have hHy : H y = true := hHi
          rw [heq]; simp [isCand, hHy, hmod_ne]
        refine ⟨y, hy_in, ⟨⟨p - 1 - i, by rw [hdiff_eq, Nat.mul_comm]⟩, by
            rw [hdiff_eq]; exact Nat.mul_le_mul_right d (by omega)⟩,
          fun hd_eq1 => by rw [hdiff_eq, hd_eq1, Nat.mul_one]; omega⟩
      -- Property 2: every `y ∈ cands` satisfies `1 ≤ t - y < j * p` AND `(t - y) % p ≠ 0`!
      have hcand_dist : ∀ y ∈ cands, 1 ≤ t - y ∧ t - y < j * p ∧ (t - y) % p ≠ 0 := by
        intro y hy
        obtain ⟨k, hk_r, hk_eq⟩ := List.mem_filterMap.mp hy
        have hk_lt : k < candLen := List.mem_range.mp hk_r
        have ⟨hy_eq, hisC⟩ : R0 + k = y ∧ isCand y = true := by
          cases hc : isCand (R0 + k) with
          | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hk_eq; cases hk_eq
          | true => simp only [hc, ↓reduceIte] at hk_eq; injection hk_eq with h; exact ⟨h, h ▸ hc⟩
        have hymod_ne : y % p ≠ x % p := of_decide_eq_true ((Bool.and_eq_true _ _).mp hisC).2
        have hjp : t - R0 < j * p := by
          have hBL : B = L + (j - 1) := by omega
          have h1 : B * p = L * p + (j - 1) * p := by rw [hBL, Nat.add_mul]
          have h2 : (start + L) * p = start * p + L * p := Nat.add_mul start L p
          have h3 : (j - 1) * p + p = j * p := by
            conv => rhs; rw [show j = (j - 1) + 1 by omega]
            rw [Nat.add_mul, Nat.one_mul]
          dsimp [t, x, R0]; omega
        have hsub_ne0 : (t - y) % p ≠ 0 := by
          intro h0
          have htmod : t % p = x % p := by dsimp [t]; rw [Nat.add_mul_mod_self_right]
          have hy_le : y ≤ t := by dsimp [candLen] at hk_lt; omega
          have h1 : (y + (t - y)) % p = t % p := by rw [Nat.add_sub_of_le hy_le]
          rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod, htmod] at h1
          exact hymod_ne h1
        dsimp [candLen] at hk_lt; exact ⟨by omega, by omega, hsub_ne0⟩
      -- Property 3: Bound `cands.length` (≤ 2 if `t` is in tail, ≤ 3 if `t` is in full block; and if `= 3`, `p - 1 ≤ 2 * L + j`)!
      have hcands_len_eq : cands.length = listSum (List.range candLen) (fun k => if isCand (R0 + k) then 1 else 0) := by
        have aux : ∀ (l : List Nat),
            (l.filterMap (fun k => if isCand (R0 + k) then some (R0 + k) else none)).length =
            listSum l (fun k => if isCand (R0 + k) then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih =>
            rw [List.filterMap_cons, listSum_cons]
            cases isCand (R0 + a) <;> simp [ih] <;> omega
        exact aux (List.range candLen)
      -- Count total hits in `[R0, t - 1]`: each of the `j - 1` class points `x + (L + r) * p` (`r < j - 1`)
      -- lies in `[R0, t - 1]` with `H = true` AND `isCand = false`!
      have hcands_plus_class : cands.length + (j - 1) ≤ countSeg R0 candLen H := by
        have hpart : countSeg R0 candLen H = cands.length +
            listSum (List.range candLen) (fun k => if (H (R0 + k) && decide ((R0 + k) % p = x % p)) = true then 1 else 0) := by
          rw [hcands_len_eq]; unfold countSeg; rw [← listSum_add]
          apply listSum_congr; intro k _
          cases hHk : H (R0 + k) <;> by_cases hm : (R0 + k) % p = x % p <;> simp [isCand, hHk, hm]
        have hclass_ge : j - 1 ≤ listSum (List.range candLen) (fun k => if (H (R0 + k) && decide ((R0 + k) % p = x % p)) = true then 1 else 0) := by
          have hsub_seg : (j - 1) * p ≤ candLen := by
            have hBL : B = L + (j - 1) := by omega
            have h1 : B * p = L * p + (j - 1) * p := by rw [hBL, Nat.add_mul]
            have h2 : (start + L) * p = start * p + L * p := Nat.add_mul start L p
            dsimp [candLen, t, x, R0]; omega
          have hmono : listSum (List.range ((j - 1) * p)) (fun k => if (H (R0 + k) && decide ((R0 + k) % p = x % p)) = true then 1 else 0) ≤
              listSum (List.range candLen) (fun k => if (H (R0 + k) && decide ((R0 + k) % p = x % p)) = true then 1 else 0) := by
            conv => rhs; rw [show candLen = (j - 1) * p + (candLen - (j - 1) * p) by omega]
            rw [listSum_range_add]; omega
          have hblock_each : j - 1 ≤ listSum (List.range ((j - 1) * p)) (fun k => if (H (R0 + k) && decide ((R0 + k) % p = x % p)) = true then 1 else 0) := by
            rw [listSum_range_mul]
            have h1 : listSum (List.range (j - 1)) (fun _ => 1) ≤
                listSum (List.range (j - 1)) (fun r => listSum (List.range p) (fun u =>
                  if (H (R0 + (r * p + u)) && decide ((R0 + (r * p + u)) % p = x % p)) = true then 1 else 0)) :=
              listSum_le_congr (fun r hr => by
                have hrlt := List.mem_range.mp hr
                have hge := listSum_ge_of_mem (f := fun u =>
                  if (H (R0 + (r * p + u)) && decide ((R0 + (r * p + u)) % p = x % p)) = true then 1 else 0)
                  (List.mem_range.mpr (show f0 - 1 < p by omega))
                have heq : R0 + (r * p + (f0 - 1)) = x + (L + r) * p := by
                  have h1 : (start + L) * p = start * p + L * p := Nat.add_mul start L p
                  have h2 : (L + r) * p = L * p + r * p := Nat.add_mul L r p
                  dsimp [R0, x]; omega
                have hHhit : H (x + (L + r) * p) = true := hall_prev (L + r) (by omega)
                have hmod_eq : (x + (L + r) * p) % p = x % p := Nat.add_mul_mod_self_right _ _ _
                rw [heq, hHhit, hmod_eq] at hge
                simp only [decide_true, Bool.and_true, ↓reduceIte] at hge; exact hge)
            rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
          omega
        omega
      -- Helper to finish once we know `cands.length ≤ 2` OR `(cands.length = 3 ∧ p - 1 ≤ 2 * L + j)`!
      have hfinish : (cands.length ≤ 2) ∨ (cands.length = 3 ∧ p - 1 ≤ 2 * L + j) → False := by
        intro hbound
        obtain ⟨ya, hya_in, _, hya_short⟩ := hdiv_cand 1 (by decide) (by omega)
        have hya_ltp : t - ya < p := hya_short rfl
        have hya_pos : 1 ≤ t - ya := (hcand_dist ya hya_in).1
        obtain ⟨u, v, huv⟩ := List.append_of_mem hya_in
        let rest := u ++ v
        have hrest_len : rest.length + 1 = cands.length := by
          have hl := congrArg List.length huv
          simp only [List.length_append, List.length_cons] at hl
          dsimp [rest]; rw [List.length_append]; omega
        have hrest_sub : ∀ y ∈ rest, y ∈ cands := fun y hy => by
          rw [huv]; rcases List.mem_append.mp hy with hu | hv
          · exact List.mem_append.mpr (Or.inl hu)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem ya hv))
        have hcand_mem : ∀ y ∈ cands, y = ya ∨ y ∈ rest := fun y hy => by
          rw [huv] at hy; rcases List.mem_append.mp hy with hu | hyav
          · exact Or.inr (List.mem_append.mpr (Or.inl hu))
          · rcases List.mem_cons.mp hyav with rfl | hv
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append.mpr (Or.inr hv))
        have h1_lt_jp : 1 < j * p := by
          have : 1 * p ≤ j * p := Nat.mul_le_mul_right p hj1; omega
        have h1_mod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        cases hr : rest with
        | nil =>
          obtain ⟨d, hd1, hdB, hna, _, _⟩ := hobs j (t - ya) 1 1 hj1 hjU
            hya_pos hya_ltp (by decide) h1_lt_jp h1_mod (by decide) h1_lt_jp h1_mod (Or.inl rfl)
          obtain ⟨y, hy_in, hdy, _⟩ := hdiv_cand d hd1 (by omega)
          rcases hcand_mem y hy_in with rfl | hmr
          · exact hna hdy
          · rw [hr] at hmr; cases hmr
        | cons yb rest1 =>
          have hyb_in : yb ∈ cands := hrest_sub yb (by rw [hr]; exact List.mem_cons_self ..)
          have ⟨hyb_pos, hyb_lt, hyb_mod⟩ := hcand_dist yb hyb_in
          cases hr1 : rest1 with
          | nil =>
            obtain ⟨d, hd1, hdB, hna, hnb, _⟩ := hobs j (t - ya) (t - yb) 1 hj1 hjU
              hya_pos hya_ltp hyb_pos hyb_lt hyb_mod (by decide) h1_lt_jp h1_mod (Or.inl rfl)
            obtain ⟨y, hy_in, hdy, _⟩ := hdiv_cand d hd1 (by omega)
            rcases hcand_mem y hy_in with rfl | hmr
            · exact hna hdy
            · rw [hr, hr1] at hmr; rcases List.mem_cons.mp hmr with rfl | hn
              · exact hnb hdy
              · cases hn
          | cons yc rest2 =>
            cases hr2 : rest2 with
            | cons _ _ =>
              rw [hr, hr1, hr2] at hrest_len; simp at hrest_len
              rcases hbound with h2 | ⟨h3, _⟩ <;> omega
            | nil =>
              have h2L : p - 1 ≤ 2 * L + j := by
                rw [hr, hr1, hr2] at hrest_len; simp at hrest_len
                rcases hbound with h2 | ⟨_, h2L⟩ <;> omega
              have hyc_in : yc ∈ cands := hrest_sub yc (by rw [hr, hr1]; simp)
              have ⟨hyc_pos, hyc_lt, hyc_mod⟩ := hcand_dist yc hyc_in
              obtain ⟨d, hd1, hdB, hna, hnb, hnc⟩ := hobs j (t - ya) (t - yb) (t - yc) hj1 hjU
                hya_pos hya_ltp hyb_pos hyb_lt hyb_mod hyc_pos hyc_lt hyc_mod (Or.inr h2L)
              obtain ⟨y, hy_in, hdy, _⟩ := hdiv_cand d hd1 (by omega)
              rcases hcand_mem y hy_in with rfl | hmr
              · exact hna hdy
              · rw [hr, hr1, hr2] at hmr
                rcases List.mem_cons.mp hmr with rfl | hmr1
                · exact hnb hdy
                · rcases List.mem_cons.mp hmr1 with rfl | hn
                  · exact hnc hdy
                  · cases hn
      -- Now prove the cardinality bound on `cands` (`|cands| ≤ 2`, or `|cands| = 3 ∧ p - 1 ≤ 2 * L + j`)!
      apply hfinish
      by_cases hfull_t : start + L + j ≤ p - 1
      · have hseg_le : countSeg R0 candLen H ≤ blocksSum H p off (start + L) j := by
          rw [blocksSum_eq_countSeg]
          have hlen_le : candLen ≤ j * p := by
            have hBL : B = L + (j - 1) := by omega
            have h1 : B * p = L * p + (j - 1) * p := by rw [hBL, Nat.add_mul]
            have h2 : (start + L) * p = start * p + L * p := Nat.add_mul start L p
            have h3 : (j - 1) * p + p = j * p := by
              conv => rhs; rw [show j = (j - 1) + 1 by omega]
              rw [Nat.add_mul, Nat.one_mul]
            dsimp [candLen, t, x, R0]; omega
          conv => rhs; rw [show j * p = candLen + (j * p - candLen) by omega]
          rw [countSeg_add]; dsimp only [R0]; omega
        have hwin_le := blocksSum_le_window_plus_two (by omega) htr hsize hN_blocks hfull_t
        have hcand_le3 : cands.length ≤ 3 := by omega
        by_cases hle2 : cands.length ≤ 2
        · exact Or.inl hle2
        · right
          have hcand3 : cands.length = 3 := by omega
          have hwin_eq : blocksSum H p off (start + L) j = j + 2 := by omega
          have hout_eq1 : ∀ k < p - 1, (k < start + L ∨ start + L + j ≤ k) → blockCount H p off k = 1 := by
            intro k hk hout
            have hfull := blocksSum_le_countIcc (p := p) (off := off) (k0 := 0) (n := p - 1) (H := H) (by simpa using hN_blocks)
            have hsplit : blocksSum H p off 0 (p - 1) =
                blocksSum H p off 0 (start + L) + blocksSum H p off (start + L) j +
                blocksSum H p off (start + L + j) (p - 1 - (start + L + j)) := by
              unfold blocksSum
              have h1 : listSum (List.range (p - 1)) (fun i => blockCount H p off (0 + i)) =
                  listSum (List.range (start + L + j)) (fun i => blockCount H p off (0 + i)) +
                  listSum (List.range (p - 1 - (start + L + j))) (fun i => blockCount H p off (0 + (start + L + j + i))) := by
                conv => lhs; rw [show p - 1 = (start + L + j) + (p - 1 - (start + L + j)) by omega]
                exact listSum_range_add _ _ _
              rw [h1, listSum_range_add]
              congr 1
              · congr 1; exact listSum_congr (fun i _ => by simp)
              · exact listSum_congr (fun i _ => by simp)
            have hge1 : ∀ r < p - 1, 1 ≤ blockCount H p off r := fun r hr =>
              blockCount_ge_one (by omega) htr (by
                have : (r + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
                exact Nat.le_trans (Nat.add_le_add_left this off) hN_blocks)
            have hpre_ge : start + L ≤ blocksSum H p off 0 (start + L) := by
              unfold blocksSum
              have h1 := listSum_le_congr (l := List.range (start + L)) (f := fun _ => 1)
                (g := fun i => blockCount H p off (0 + i)) (fun i hi => by have := List.mem_range.mp hi; simpa using hge1 i (by omega))
              rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
            have hpost_ge : p - 1 - (start + L + j) ≤ blocksSum H p off (start + L + j) (p - 1 - (start + L + j)) := by
              unfold blocksSum
              have h1 := listSum_le_congr (l := List.range (p - 1 - (start + L + j))) (f := fun _ => 1)
                (g := fun i => blockCount H p off (start + L + j + i)) (fun i hi => by have := List.mem_range.mp hi; exact hge1 _ (by omega))
              rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
            have hpre_eq : blocksSum H p off 0 (start + L) = start + L := by omega
            have hpost_eq : blocksSum H p off (start + L + j) (p - 1 - (start + L + j)) = p - 1 - (start + L + j) := by omega
            by_cases hk2 : blockCount H p off k = 1
            · exact hk2
            · exfalso
              have hk_ge2 : 2 ≤ blockCount H p off k := by have := hge1 k hk; omega
              rcases hout with hlt | hge
              · have h1 : start + L + 1 ≤ blocksSum H p off 0 (start + L) := by
                  unfold blocksSum
                  have hle : listSum (List.range (start + L)) (fun i => if i == k then 2 else 1) ≤
                      listSum (List.range (start + L)) (fun i => blockCount H p off (0 + i)) :=
                    listSum_le_congr (fun i hi => by
                      have hilt := List.mem_range.mp hi
                      by_cases heq : i = k
                      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]; exact hk_ge2
                      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hge1 i (by omega))
                  have heval : listSum (List.range (start + L)) (fun i => if i == k then 2 else 1) = start + L + 1 := by
                    have hc : listSum (List.range (start + L)) (fun i => if i == k then 2 else 1) =
                        listSum (List.range (start + L)) (fun i => (if i == k then 1 else 0) + 1) :=
                      listSum_congr (fun i _ => by cases (i == k) <;> rfl)
                    rw [hc, listSum_add, listSum_const, List.length_range, Nat.mul_one,
                        listSum_range_beq_val (start + L) k 1 hlt]
                    omega
                  omega
                omega
              · let k' := k - (start + L + j)
                have hk'_lt : k' < p - 1 - (start + L + j) := by dsimp [k']; omega
                have h1 : p - 1 - (start + L + j) + 1 ≤ blocksSum H p off (start + L + j) (p - 1 - (start + L + j)) := by
                  unfold blocksSum
                  have hle : listSum (List.range (p - 1 - (start + L + j))) (fun i => if i == k' then 2 else 1) ≤
                      listSum (List.range (p - 1 - (start + L + j))) (fun i => blockCount H p off (start + L + j + i)) :=
                    listSum_le_congr (fun i hi => by
                      have hilt := List.mem_range.mp hi
                      by_cases heq : i = k'
                      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
                        rwa [show start + L + j + k' = k by dsimp [k']; omega]
                      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hge1 _ (by omega))
                  have heval : listSum (List.range (p - 1 - (start + L + j))) (fun i => if i == k' then 2 else 1) =
                      p - 1 - (start + L + j) + 1 := by
                    have hc : listSum (List.range (p - 1 - (start + L + j))) (fun i => if i == k' then 2 else 1) =
                        listSum (List.range (p - 1 - (start + L + j))) (fun i => (if i == k' then 1 else 0) + 1) :=
                      listSum_congr (fun i _ => by cases (i == k') <;> rfl)
                    rw [hc, listSum_add, listSum_const, List.length_range, Nat.mul_one,
                        listSum_range_beq_val (p - 1 - (start + L + j)) k' 1 hk'_lt]
                    omega
                  omega
                omega
          have hstart0 : start = 0 := by
            rcases hmaxL with h0 | h2
            · exact h0
            · exfalso
              have := hout_eq1 (start - 1) (by omega) (Or.inl (by omega))
              omega
          have htail_le : p - 1 - (L + j) ≤ L :=
            hmaxLen (L + j) (p - 1 - (L + j)) (by omega) (fun i hi => by
              rw [hstart0, Nat.zero_add] at hout_eq1
              exact hout_eq1 (L + j + i) (by omega) (Or.inr (by omega)))
          exact ⟨hcand3, by omega⟩
      · have hoff0 : off = 0 := by
          rcases hoff with h0 | hs_eq
          · exact h0
          · exfalso
            have h1 : (p - 1) * p ≤ (start + B) * p := Nat.mul_le_mul_right p (by omega)
            rw [Nat.mul_comm (p - 1) p, Nat.add_mul] at h1
            dsimp [t, x] at htN; omega
        have hstart_eq : start + L + (j - 1) = p - 1 := by
          have hlt : start + B < p := by
            by_cases hge : p ≤ start + B
            · exfalso
              have h1 : p * p ≤ (start + B) * p := Nat.mul_le_mul_right p hge
              have h2 : p * (p - 1) + p = p * p := by
                conv => rhs; arg 2; rw [show p = (p - 1) + 1 by omega]
                rw [Nat.mul_add, Nat.mul_one]
              rw [Nat.add_mul] at h1; dsimp [t, x] at htN; omega
            · omega
          omega
        have hpre_ge : start + L ≤ blocksSum H p off 0 (start + L) := by
          unfold blocksSum
          have h1 := listSum_le_congr (l := List.range (start + L)) (f := fun _ => 1)
            (g := fun i => blockCount H p off (0 + i)) (fun i hi => by
              have hilt := List.mem_range.mp hi
              exact blockCount_ge_one (by omega) htr (by
                have : (0 + i + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
                exact Nat.le_trans (Nat.add_le_add_left this off) hN_blocks))
          rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
        have hdisj_sum : blocksSum H p off 0 (start + L) + countSeg R0 candLen H ≤ countIcc (p * (p - 1) + s) H := by
          rw [blocksSum_eq_countSeg, countIcc_eq_countSeg, hoff0]
          have hlen_N : p * (p - 1) + s = (start + L) * p + candLen + (p * (p - 1) + s - ((start + L) * p + candLen)) := by
            dsimp [candLen, R0]; rw [hoff0]; omega
          conv => rhs; rw [hlen_N]
          rw [countSeg_add, countSeg_add]
          have hR0_eq : 1 + (start + L) * p = R0 := by dsimp [R0]; rw [hoff0]
          have h0_eq : 0 + 1 + 0 * p = 1 := by omega
          rw [h0_eq, hR0_eq]; omega
        exact Or.inl (by omega)

/-! ### Part 3: Headline Theorems (Generalized `p ≥ 23`, `p ∈ {17, 19}` with `L ≥ 9`, and `p ≥ 29`) -/

private theorem complete_residue_class_core {p s : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp17 : 17 ≤ p) (hs : s ≤ 3)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1)
    {start L : Nat}
    (hsub : start + L ≤ p - 1)
    (hL : p - 3 ≤ 3 * L)
    (hsing : ∀ i < L, blockCount H p 0 (start + i) = 1)
    (hmaxL : start = 0 ∨ 2 ≤ blockCount H p 0 (start - 1))
    (hmaxR : start + L = p - 1 ∨ 2 ≤ blockCount H p 0 (start + L))
    (hmaxLen : ∀ a len : Nat, a + len ≤ p - 1 → (∀ i < len, blockCount H p 0 (a + i) = 1) → len ≤ L)
    (hobs : ∀ j a b c : Nat, 1 ≤ j → j ≤ p - L →
      1 ≤ a → a < p → 1 ≤ b → b < j * p → b % p ≠ 0 → 1 ≤ c → c < j * p → c % p ≠ 0 →
      (c = 1 ∨ p - 1 ≤ 2 * L + j) →
      ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c) :
    HasFullClass p (p * (p - 1) + s) H := by
  have hN0 : 0 + (p - 1) * p ≤ p * (p - 1) + s := by rw [Nat.mul_comm (p - 1) p]; omega
  have hconst := singleton_run_constant_ge_17 (off := 0) hp hp17 htr hsize hN0 hsub hL hsing
  let f0 := uniqueOffset H p 0 start
  let x := 0 + start * p + f0
  have hf0_spec := uniqueOffset_spec (hsing 0 (by omega))
  have hf0_1 : 1 ≤ f0 := hf0_spec.1
  have hf0_p : f0 ≤ p := hf0_spec.2.1
  -- All class points to the RIGHT of the run (including the run itself) are in `H`!
  have hright_all : ∀ B : Nat, L ≤ B → x + B * p ≤ p * (p - 1) + s → H (x + B * p) = true :=
    no_right_missing_point_core hp hp17 hs (Or.inl rfl) htr hsize hsub hL hsing hmaxL hmaxLen hobs
  have hrun_all : ∀ i < L, H (x + i * p) = true := fun i hi => by
    have hsp := uniqueOffset_spec (hsing i hi)
    have heq : 0 + (start + i) * p + uniqueOffset H p 0 (start + i) = x + i * p := by
      rw [hconst i hi, Nat.add_mul]; dsimp [x]; omega
    exact heq ▸ hsp.2.2.1
  -- Check whether ALL class points to the LEFT of the run are ALSO in `H`!
  by_cases hleft_all : ∀ q < start, H (f0 + q * p) = true
  · -- Every point in `[1, N]` congruent to `f0 mod p` lies in `H`!
    refine ⟨f0, hf0_1, hf0_p, fun y hy1 hyN hymod => ?_⟩
    -- Write `y = f0 + q * p` (or `y = q * p` when `f0 = p`)!
    have hform : ∃ q : Nat, y = f0 + q * p := by
      by_cases hfp : f0 = p
      · have hm0 : y % p = 0 := by rw [hymod, hfp, Nat.mod_self]
        have hdiv : p * (y / p) = y := by have := Nat.div_add_mod y p; omega
        have hqpos : 1 ≤ y / p := by
          have h0le : 0 ≤ y / p := Nat.zero_le _
          by_cases h0 : y / p = 0
          · rw [h0, Nat.mul_zero] at hdiv; omega
          · omega
        refine ⟨y / p - 1, ?_⟩
        have hm : p * (y / p) = p + (y / p - 1) * p := by
          rw [Nat.mul_comm p (y / p)]; conv => lhs; arg 1; rw [show y / p = 1 + (y / p - 1) by omega]
          rw [Nat.add_mul, Nat.one_mul]
        rw [hfp]; omega
      · have hmod_f0 : y % p = f0 := by rw [hymod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨y / p, ?_⟩
        have := Nat.div_add_mod y p
        rw [Nat.mul_comm] at this; omega
    obtain ⟨q, rfl⟩ := hform
    by_cases hqs : q < start
    · exact hleft_all q hqs
    · by_cases hqL : q < start + L
      · have := hrun_all (q - start) (by omega)
        rwa [show x + (q - start) * p = f0 + q * p by
          have : start * p + (q - start) * p = q * p := by rw [← Nat.add_mul, show start + (q - start) = q by omega]
          dsimp [x]; omega] at this
      · have := hright_all (q - start) (by omega) (by
          have : start * p + (q - start) * p = q * p := by rw [← Nat.add_mul, show start + (q - start) = q by omega]
          dsimp [x]; omega)
        rwa [show x + (q - start) * p = f0 + q * p by
          have : start * p + (q - start) * p = q * p := by rw [← Nat.add_mul, show start + (q - start) = q by omega]
          dsimp [x]; omega] at this
  · -- Some class point to the LEFT of the run is missing! Reflect `H ↦ H'` (tail moves to `[1, s]`, `off = s`)!
    exfalso
    let N := p * (p - 1) + s
    let H' := reflectSet N H
    have htr' : IsAPTransversal p N H' := reflectSet_isTransversal (by omega) htr
    have hsize' : countIcc N H' ≤ p + 1 := by rw [reflectSet_count]; exact hsize
    -- Under reflection `y ↦ N + 1 - y`, full block `k` (`[1 + k*p, (k+1)*p]`) maps bijectively to
    -- reflected full block `p - 2 - k` (`[s + 1 + (p - 2 - k)*p, s + (p - 1 - k)*p]`)!
    have hblock_ref : ∀ k < p - 1, blockCount H' p s (p - 2 - k) = blockCount H p 0 k := by
      intro k hk
      unfold blockCount countSeg
      rw [← listSum_range_reverse]
      apply listSum_congr; intro i hi
      have hilt := List.mem_range.mp hi
      unfold H' reflectSet
      have harg_eq : s + 1 + (p - 2 - k) * p + (p - 1 - i) = N + 1 - (0 + 1 + k * p + i) := by
        have hmul : (p - 2 - k) * p + (k + 1) * p = (p - 1) * p := by
          rw [← Nat.add_mul, show p - 2 - k + (k + 1) = p - 1 by omega]
        rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at hmul
        dsimp [N]; omega
      have hbd : 1 ≤ s + 1 + (p - 2 - k) * p + (p - 1 - i) ∧ s + 1 + (p - 2 - k) * p + (p - 1 - i) ≤ N := by
        rw [harg_eq]
        have h1 : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at h1
        dsimp [N]; omega
      simp only [hbd.1, hbd.2, and_self, ↓reduceIte]
      have hinv : N + 1 - (N + 1 - (0 + 1 + k * p + i)) = 0 + 1 + k * p + i := by
        have h1 : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at h1
        dsimp [N]; omega
      rw [harg_eq, hinv]
    let start' := p - 1 - (start + L)
    have hsub' : start' + L ≤ p - 1 := by dsimp [start']; omega
    have hsing' : ∀ i < L, blockCount H' p s (start' + i) = 1 := by
      intro i hi
      have hidx : start' + i = p - 2 - (start + L - 1 - i) := by dsimp [start']; omega
      rw [hidx, hblock_ref (start + L - 1 - i) (by omega)]
      have := hsing (L - 1 - i) (by omega)
      rwa [show start + (L - 1 - i) = start + L - 1 - i by omega] at this
    have hmaxL' : start' = 0 ∨ 2 ≤ blockCount H' p s (start' - 1) := by
      by_cases hstR : start + L = p - 1
      · exact Or.inl (by dsimp [start']; omega)
      · right
        have hR2 : 2 ≤ blockCount H p 0 (start + L) := hmaxR.resolve_left hstR
        have hidx : start' - 1 = p - 2 - (start + L) := by dsimp [start']; omega
        rw [hidx, hblock_ref (start + L) (by omega)]
        exact hR2
    have hmaxLen' : ∀ a len : Nat, a + len ≤ p - 1 → (∀ i < len, blockCount H' p s (a + i) = 1) → len ≤ L := by
      intro a len hle hall1
      apply hmaxLen (p - 1 - (a + len)) len (by omega)
      intro i hi
      have hidx : p - 1 - (a + len) + i = p - 2 - (a + len - 1 - i) := by omega
      have h1 := hblock_ref (p - 1 - (a + len) + i) (by omega)
      rw [show p - 2 - (p - 1 - (a + len) + i) = a + (len - 1 - i) by omega] at h1
      rw [← h1]
      exact hall1 (len - 1 - i) (by omega)
    have hright' := no_right_missing_point_core hp hp17 hs (Or.inr rfl) htr' hsize' hsub' hL hsing' hmaxL' hmaxLen' hobs
    -- Compute the reflected offset `f0' = p + 1 - f0` in block `start'`!
    have hf0'_eq : uniqueOffset H' p s start' = p + 1 - f0 := by
      have hsp := uniqueOffset_spec (hsing' 0 (by omega))
      symm; apply hsp.2.2.2 (p + 1 - f0) (by omega) (by omega)
      rw [Nat.add_zero]
      unfold H' reflectSet
      have hmul2 : (start + L) * p = (start + L - 1) * p + p := by
        have : start + L = (start + L - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul, Nat.one_mul]
      have harg : s + start' * p + (p + 1 - f0) = N + 1 - (0 + (start + L - 1) * p + f0) := by
        have hmul : start' * p + (start + L) * p = (p - 1) * p := by
          rw [← Nat.add_mul, show start' + (start + L) = p - 1 by dsimp [start']; omega]
        rw [Nat.mul_comm (p - 1) p] at hmul
        dsimp [N]; omega
      have hbd : 1 ≤ s + start' * p + (p + 1 - f0) ∧ s + start' * p + (p + 1 - f0) ≤ N := by
        rw [harg]
        have h1 : (start + L) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hsub
        rw [Nat.mul_comm (p - 1) p] at h1
        dsimp [N]; omega
      simp only [hbd.1, hbd.2, and_self, ↓reduceIte]
      have hinv : N + 1 - (N + 1 - (0 + (start + L - 1) * p + f0)) = x + (L - 1) * p := by
        have h1 : (start + L) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hsub
        have h3 : (start + L - 1) * p = start * p + (L - 1) * p := by
          rw [show start + L - 1 = start + (L - 1) by omega, Nat.add_mul]
        rw [Nat.mul_comm (p - 1) p] at h1
        dsimp [N, x]; omega
      rw [harg, hinv]
      exact hrun_all (L - 1) (by omega)
    -- Extract a missing point `f0 + q * p` with `q < start` (`H (f0 + q * p) = false`)!
    have hex_q : ∃ q < start, H (f0 + q * p) = false := by
      have hdec : ¬ ((List.range start).all (fun q => H (f0 + q * p)) = true) := by
        intro h; apply hleft_all; intro q hq
        exact List.all_eq_true.mp h q (List.mem_range.mpr hq)
      have aux : ∀ (l : List Nat) (P : Nat → Bool), l.all P ≠ true → ∃ q ∈ l, P q = false := by
        intro l P; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
          intro h; rw [List.all_cons] at h
          cases hPa : P a with
          | false => exact ⟨a, List.mem_cons_self .., hPa⟩
          | true =>
            rw [hPa, Bool.true_and] at h
            obtain ⟨q, hq, hPq⟩ := ih h
            exact ⟨q, List.mem_cons_of_mem a hq, hPq⟩
      obtain ⟨q, hqm, hqf⟩ := aux (List.range start) (fun q => H (f0 + q * p)) hdec
      exact ⟨q, List.mem_range.mp hqm, hqf⟩
    obtain ⟨q, hq_lt, hHq_f⟩ := hex_q
    -- Its reflection `N + 1 - (f0 + q * p)` equals `x' + B' * p` with `B' = start + L - 1 - q ≥ L`!
    let B' := start + L - 1 - q
    have hB'_ge : L ≤ B' := by dsimp [B']; omega
    have href_eq : s + start' * p + uniqueOffset H' p s start' + B' * p = N + 1 - (f0 + q * p) := by
      rw [hf0'_eq]
      have hmul : (start' + B') * p + (q + 1) * p = (p - 1) * p := by
        rw [← Nat.add_mul, show start' + B' + (q + 1) = p - 1 by dsimp [start', B']; omega]
      rw [Nat.add_mul, Nat.succ_mul, Nat.mul_comm (p - 1) p] at hmul
      dsimp [N]; omega
    have hleN' : s + start' * p + uniqueOffset H' p s start' + B' * p ≤ N := by
      rw [href_eq]; omega
    have hH'_true := hright' B' hB'_ge hleN'
    rw [href_eq] at hH'_true
    unfold H' reflectSet at hH'_true
    have hbd' : 1 ≤ N + 1 - (f0 + q * p) ∧ N + 1 - (f0 + q * p) ≤ N := by
      have h1 : (q + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at h1
      dsimp [N]; omega
    simp only [hbd', and_self, ↓reduceIte] at hH'_true
    have hinv' : N + 1 - (N + 1 - (f0 + q * p)) = f0 + q * p := by
      have h1 : (q + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at h1
      dsimp [N]; omega
    rw [hinv', hHq_f] at hH'_true; cases hH'_true

/-- **Sharpened Theorem 2.1 (`complete_residue_class_all_prime_ge_23`):**
    For EVERY prime `p ≥ 23` (closing `p = 23` purely algebraically!) and EVERY `0 ≤ s ≤ 3`,
    every `p`-AP transversal `H` on `[1, p*(p-1) + s]` of size `≤ p + 1` contains a full residue class mod `p`. -/
theorem complete_residue_class_all_prime_ge_23 {p s : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp23 : 23 ≤ p) (hs : s ≤ 3)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1) :
    HasFullClass p (p * (p - 1) + s) H := by
  have hN0 : 0 + (p - 1) * p ≤ p * (p - 1) + s := by rw [Nat.mul_comm (p - 1) p]; omega
  obtain ⟨start, L, hsub, hL, hsing, hmaxL, hmaxR, hmaxLen⟩ :=
    exists_longest_singleton_run (off := 0) (by omega) htr hsize hN0
  exact complete_residue_class_core hp (by omega) hs htr hsize hsub hL hsing hmaxL hmaxR hmaxLen
    (fun j a b c hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase =>
      divisor_obstruction_ge_23 hp hp23 hL hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase)

/-- **Theorem 2.1 (`complete_residue_class_all_prime_ge_29`):**
    For EVERY prime `p ≥ 29` and EVERY `0 ≤ s ≤ 3`, every `p`-AP transversal `H` on
    `[1, p*(p-1) + s]` of size `≤ p + 1` contains an ENTIRE residue class modulo `p`! -/
theorem complete_residue_class_all_prime_ge_29 {p s : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp29 : 29 ≤ p) (hs : s ≤ 3)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hsize : countIcc (p * (p - 1) + s) H ≤ p + 1) :
    HasFullClass p (p * (p - 1) + s) H :=
  complete_residue_class_all_prime_ge_23 hp (by omega) hs htr hsize

/-- **Algebraic Pruning Lemma for `p ∈ {17, 19}` (`no_transversal_ge9_run_17_19`):**
    On `[1, p*(p-1) + 3]`, NO `p`-AP transversal `H` of size `≤ p + 1` can possess any
    singleton run of length `L ≥ 9` (eliminating 92/153 patterns for `p = 17` and 145/190 for `p = 19`!). -/
theorem no_transversal_ge9_run_17_19 {p : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp1719 : p = 17 ∨ p = 19)
    (htr : IsAPTransversal p (p * (p - 1) + 3) H)
    (hsize : countIcc (p * (p - 1) + 3) H ≤ p + 1)
    {st ln : Nat} (hsub0 : st + ln ≤ p - 1) (hln9 : 9 ≤ ln)
    (hsing0 : ∀ i < ln, blockCount H p 0 (st + i) = 1) : False := by
  have hp17 : 17 ≤ p := by rcases hp1719 with rfl | rfl <;> omega
  have hN0 : 0 + (p - 1) * p ≤ p * (p - 1) + 3 := by rw [Nat.mul_comm (p - 1) p]; omega
  obtain ⟨start, L, hsub, hL, hsing, hmaxL, hmaxR, hmaxLen⟩ :=
    exists_longest_singleton_run (off := 0) (by omega) htr hsize hN0
  have hL9 : 9 ≤ L := Nat.le_trans hln9 (hmaxLen st ln hsub0 hsing0)
  have hfc := complete_residue_class_core hp hp17 (Nat.le_refl 3) htr hsize hsub hL hsing hmaxL hmaxR hmaxLen
    (fun j a b c hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase =>
      divisor_obstruction_17_19_ge9 hp1719 hL9 hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase)
  have hge := hasFullClass_count_ge (p := p) (s := 3) (by omega) (by omega) htr hfc
  omega

/-- **Sharpened Theorem 1.1 (`mrst_conjecture_4_2_all_prime_ge_23`):**
    Purely algebraic proof of MRST Conjecture 4.2 for ALL primes `p ≥ 23` (closing `p = 23` with zero search!). -/
theorem mrst_conjecture_4_2_all_prime_ge_23 {p : Nat} (hp : IsPrimeNat p) (hp23 : 23 ≤ p) :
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
    by_cases hle : countIcc (m + s) H ≤ p + 1
    · have hfc := complete_residue_class_all_prime_ge_23 hp hp23 hs htr hle
      exact hasFullClass_count_ge (by omega) (by omega) htr hfc
    · omega
  have h2 := hall_s 2 (by decide)
  have h3 := hall_s 3 (by decide)
  refine ⟨by obtain ⟨H, h1, h2'⟩ := h2.1; exact ⟨H, h1, by omega⟩,
          fun H htr => by have := h3.2 H htr; omega,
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

/-- **Theorem 1.1 (`mrst_conjecture_4_2_all_prime_ge_29`):**
    For EVERY prime `p ≥ 29`, setting `m = p * (p - 1)`:
    1. Sharp minimum transversal size at `m + s` (`0 ≤ s ≤ 3`) is `p - 1 + s`,
       in particular `τ_p(m + 2) = p + 1` and `τ_p(m + 3) = p + 2`.
    2. Mixed van der Waerden threshold `w_2(p; p + 2) = m + 3`:
       there exists a transversal of size `p + 1` on `[1, m + 2]`, and EVERY transversal
       on `[1, m + 3]` has size `≥ p + 2`.
    3. Exact `p`-AP-free extremal numbers `r_p(m + 2) = r_p(m + 3) = (p - 1)^2`:
       there exist `p`-AP-free sets of size `(p - 1)^2` on both `[1, m + 2]` and `[1, m + 3]`,
       and EVERY `p`-AP-free set on `[1, m + 2]` or `[1, m + 3]` has size `≤ (p - 1)^2`. -/
theorem mrst_conjecture_4_2_all_prime_ge_29 {p : Nat} (hp : IsPrimeNat p) (hp29 : 29 ≤ p) :
    let m := p * (p - 1)
    -- (1) Threshold `w_2(p; p + 2) = m + 3`:
    (∃ H, IsAPTransversal p (m + 2) H ∧ countIcc (m + 2) H = p + 1) ∧
    (∀ H, IsAPTransversal p (m + 3) H → p + 2 ≤ countIcc (m + 3) H) ∧
    -- (2) Sharp minimum transversals for `s = 0, 1, 2, 3`:
    (∀ s ≤ 3, (∃ H, IsAPTransversal p (m + s) H ∧ countIcc (m + s) H = p - 1 + s) ∧
              (∀ H, IsAPTransversal p (m + s) H → p - 1 + s ≤ countIcc (m + s) H)) ∧
    -- (3) Exact `r_p(m + 2) = r_p(m + 3) = (p - 1)^2`:
    (∃ A, IsAPFree p (m + 2) A ∧ countIcc (m + 2) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 2) A → countIcc (m + 2) A ≤ (p - 1) * (p - 1)) ∧
    (∃ A, IsAPFree p (m + 3) A ∧ countIcc (m + 3) A = (p - 1) * (p - 1)) ∧
    (∀ A, IsAPFree p (m + 3) A → countIcc (m + 3) A ≤ (p - 1) * (p - 1)) :=
  mrst_conjecture_4_2_all_prime_ge_23 hp (by omega)

/-! ### Part 4: Corollary 2.2 — Exact Extremal Counts for ALL Primes `p ≥ 29` -/

/-- Exact canonical list of minimum transversals on `[1, p*(p-1) + s]` for `s ∈ {0, 1, 2}`:
    encoded as lists of hit elements in `[1, N]`.
    - `s = 0`: `p` classes `u ∈ {1, ..., p}`, each giving `C_u`. Count = `p`.
    - `s = 1`: class `u = 1` (1 set: `C_1`), OR short class `u ∈ {2, ..., p}` plus one choice `q ∈ [0, p)` in `C_1`.
      Count = `1 + (p - 1) * p = 1 + p * (p - 1)`.
    - `s = 2`: long class `u = 1` + choice in `C_2` (`p` sets), long class `u = 2` + choice in `C_1` (`p` sets),
      OR short class `u ∈ {3, ..., p}` + choices `(q1, q2) ∈ [0, p)^2` in `C_1, C_2` (`(p - 2) * p^2` sets).
      Count = `2 * p + (p - 2) * p^2`. -/
def classList (p N u : Nat) : List Nat :=
  (List.range N).filterMap (fun i => if (i + 1) % p == u % p then some (i + 1) else none)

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

/-- Predicate: two subsets of `[1, N]` agree on `[1, N]`. -/
def eqOnIcc (N : Nat) (H1 H2 : Nat → Bool) : Prop :=
  ∀ x, 1 ≤ x → x ≤ N → H1 x = H2 x

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hc : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hc a (List.mem_cons_self ..),
        ih (fun y hy => hc y (List.mem_cons_of_mem a hy)), List.length_cons, Nat.succ_mul]
    omega

/-- **Corollary 2.2 (`mrst_exact_extremal_counts_ge_29`):**
    For EVERY prime `p ≥ 29` and EVERY `s ∈ {0, 1, 2}`:
    1. `minTransversalChar p s` has exact length `p` (`s = 0`), `1 + p * (p - 1)` (`s = 1`),
       and `2 * p + (p - 2) * p ^ 2` (`s = 2`).
    2. Every member of `minTransversalChar p s` is a minimum `p`-AP transversal on `[1, p*(p-1) + s]`
       of size `p - 1 + s`.
    3. Every minimum `p`-AP transversal `H` on `[1, p*(p-1) + s]` agrees on `[1, p*(p-1) + s]` with
       a UNIQUE element (unique index) of `minTransversalChar p s`! -/
theorem mrst_exact_extremal_counts_ge_29 {p : Nat} (hp : IsPrimeNat p) (hp29 : 29 ≤ p) :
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
      eqOnIcc (p * (p - 1) + s) ((minTransversalChar p s)[i]'hi) ((minTransversalChar p s)[j]'hj) → i = j) := by
  -- Exact lengths (part 1):
  have hlen0 : (minTransversalChar p 0).length = p := by
    simp [minTransversalChar]
  have hlen1 : (minTransversalChar p 1).length = 1 + p * (p - 1) := by
    have hdef : minTransversalChar p 1 =
        (fun x => decide (x % p = 1 % p)) ::
        (List.range (p - 1)).flatMap (fun u0 =>
          (List.range p).map (fun q => fun x => decide (x % p = (u0 + 2) % p) || decide (x = 1 + q * p))) := rfl
    rw [hdef, List.length_cons, length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range, Nat.mul_comm]
    omega
  have hlen2 : (minTransversalChar p 2).length = 2 * p + (p - 2) * p ^ 2 := by
    have hdef : minTransversalChar p 2 =
        (List.range p).map (fun q => fun x => decide (x % p = 1 % p) || decide (x = 2 + q * p)) ++
        (List.range p).map (fun q => fun x => decide (x % p = 2 % p) || decide (x = 1 + q * p)) ++
        (List.range (p - 2)).flatMap (fun u0 =>
          (List.range p).flatMap (fun q1 =>
            (List.range p).map (fun q2 =>
              fun x => decide (x % p = (u0 + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p)))) := rfl
    rw [hdef, List.length_append, List.length_append, List.length_map, List.length_map, List.length_range,
        length_flatMap_const _ _ (p * p) (fun _ _ => by
          rw [length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range]),
        List.length_range]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; omega
  -- Helper: count of `{x ∈ [1, p*(p-1) + s] : x % p = u % p}` is `p` if `1 ≤ u ≤ s`, else `p - 1` (for `1 ≤ u ≤ p`, `s < p`)!
  have hclass_cnt : ∀ s u, s < p → 1 ≤ u → u ≤ p →
      countIcc (p * (p - 1) + s) (fun x => decide (x % p = u % p)) = if u ≤ s then p else p - 1 := by
    intro s u hs hu1 hup
    rw [Nat.mul_comm p (p - 1), countIcc_eq_countSeg, countSeg_add, countSeg_mul]
    have hblk : ∀ q ∈ List.range (p - 1), countSeg (1 + q * p) p (fun x => decide (x % p = u % p)) = 1 := by
      intro q _
      unfold countSeg
      have hcon : listSum (List.range p) (fun i => if decide ((1 + q * p + i) % p = u % p) = true then 1 else 0) =
          listSum (List.range p) (fun i => if i == u - 1 then 1 else 0) :=
        listSum_congr (fun i hi => by
          have hilt := List.mem_range.mp hi
          have hm1 : (1 + q * p + i) % p = (1 + i) % p := by
            rw [show 1 + q * p + i = (1 + i) + q * p by omega, Nat.add_mul_mod_self_right]
          rw [hm1]
          by_cases heq : i = u - 1
          · subst heq; rw [show 1 + (u - 1) = u by omega]; simp
          · have hne : (1 + i) % p ≠ u % p := by
              by_cases hu_p : u = p
              · subst hu_p; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
              · have hult : u < p := by omega
                rw [Nat.mod_eq_of_lt hult]
                by_cases hi_p : 1 + i = p
                · rw [hi_p, Nat.mod_self]; omega
                · have hilt2 : 1 + i < p := by omega
                  rw [Nat.mod_eq_of_lt hilt2]; omega
            simp [hne, beq_false_of_ne heq])
      rw [hcon]
      exact listSum_range_beq_val p (u - 1) 1 (by omega)
    have hmain : listSum (List.range (p - 1)) (fun q => countSeg (1 + q * p) p (fun x => decide (x % p = u % p))) = p - 1 := by
      rw [listSum_congr hblk, listSum_const, List.length_range, Nat.mul_one]
    have htail : countSeg (1 + (p - 1) * p) s (fun x => decide (x % p = u % p)) = if u ≤ s then 1 else 0 := by
      unfold countSeg
      by_cases hus : u ≤ s
      · simp only [hus, ↓reduceIte]
        have hcon : listSum (List.range s) (fun i => if decide ((1 + (p - 1) * p + i) % p = u % p) = true then 1 else 0) =
            listSum (List.range s) (fun i => if i == u - 1 then 1 else 0) :=
          listSum_congr (fun i hi => by
            have hilt := List.mem_range.mp hi
            have hm1 : (1 + (p - 1) * p + i) % p = (1 + i) % p := by
              rw [show 1 + (p - 1) * p + i = (1 + i) + (p - 1) * p by omega, Nat.add_mul_mod_self_right]
            rw [hm1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases heq : i = u - 1
            · subst heq; simp [show 1 + (u - 1) = u by omega]
            · simp [beq_false_of_ne heq, show 1 + i ≠ u by omega])
        rw [hcon]
        exact listSum_range_beq_val s (u - 1) 1 (by omega)
      · simp only [hus, ↓reduceIte]
        have hcon0 : listSum (List.range s) (fun i => if decide ((1 + (p - 1) * p + i) % p = u % p) = true then 1 else 0) =
            listSum (List.range s) (fun _ => 0) :=
          listSum_congr (fun i hi => by
            have hilt := List.mem_range.mp hi
            have hm1 : (1 + (p - 1) * p + i) % p = 1 + i := by
              rw [show 1 + (p - 1) * p + i = (1 + i) + (p - 1) * p by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hne : (1 + (p - 1) * p + i) % p ≠ u % p := by
              rw [hm1]
              by_cases hup' : u = p
              · subst hup'; rw [Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hne])
        rw [hcon0, listSum_const, Nat.mul_zero]
    rw [hmain, htail]; split <;> omega
  -- Helper: adding one disjoint point `pt ∈ [1, N]` adds 1 to `countIcc N`!
  have hadd_pt : ∀ (N pt : Nat) (F : Nat → Bool), 1 ≤ pt → pt ≤ N → F pt = false →
      countIcc N (fun x => F x || decide (x = pt)) = countIcc N F + 1 := by
    intro N pt F hpt1 hptN hFpt
    unfold countIcc
    have hsplit : listSum (List.range N) (fun i => if (F (i + 1) || decide (i + 1 = pt)) = true then 1 else 0) =
        listSum (List.range N) (fun i => (if F (i + 1) = true then 1 else 0) + (if i == pt - 1 then 1 else 0)) :=
      listSum_congr (fun i _ => by
        by_cases heq : i = pt - 1
        · subst heq; rw [show pt - 1 + 1 = pt by omega, hFpt]; simp
        · simp [beq_false_of_ne heq, show i + 1 ≠ pt by omega])
    rw [hsplit, listSum_add]
    congr 1
    exact listSum_range_beq_val N (pt - 1) 1 (by omega)
  -- Helper: a set containing class `u` and hitting every long class `1 .. s` is a transversal on `[1, p*(p-1)+s]`!
  have htr_of_class_and_long : ∀ (s u : Nat) (H : Nat → Bool), s ≤ 2 → 1 ≤ u → u ≤ p →
      (∀ x, 1 ≤ x → x ≤ p * (p - 1) + s → x % p = u % p → H x = true) →
      (∀ r, 1 ≤ r → r ≤ s → ∃ q < p, H (r + q * p) = true) →
      IsAPTransversal p (p * (p - 1) + s) H := by
    intro s u H hs hu1 hup hCu hlong a d hd ha hle
    have hd_le_p : d ≤ p := by
      by_cases hgt : p < d
      · exfalso
        have h1 : (p - 1) * (p + 1) ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) (by omega)
        have h2 : (p - 1) * (p + 1) = p * (p - 1) + (p - 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
        omega
      · omega
    by_cases hdp : d < p
    · obtain ⟨i, hi, hmod⟩ := prime_ap_hits_every_residue (a := a) (d := d) (u := u) hp hd hdp
      have hle_i : a + i * d ≤ p * (p - 1) + s := by
        have : i * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      exact ⟨i, hi, hCu _ (by omega) hle_i hmod⟩
    · have hdeq : d = p := by omega
      rw [hdeq] at hle ⊢
      have ha_le_s : a ≤ s := by rw [Nat.mul_comm (p - 1) p] at hle; omega
      obtain ⟨q, hq, hHq⟩ := hlong a ha ha_le_s
      exact ⟨q, hq, hHq⟩
  -- Helper: two sets containing full classes `u1 ≠ u2` cannot agree on `[1, N]` when `N ≥ p * (p - 1)` and `count ≤ p + 1`!
  -- Even simpler: if `eqOnIcc N H1 H2` and `H1` is a full class `u` + points in `{1..s}`, the UNIQUE full class in `H1` is `u`!
  have huniq_class : ∀ s u1 u2, s ≤ 2 → 1 ≤ u1 → u1 ≤ p → 1 ≤ u2 → u2 ≤ p →
      ∀ H : Nat → Bool, countIcc (p * (p - 1) + s) H ≤ p + 1 →
      (∀ x, 1 ≤ x → x ≤ p * (p - 1) + s → x % p = u1 % p → H x = true) →
      (∀ x, 1 ≤ x → x ≤ p * (p - 1) + s → x % p = u2 % p → H x = true) → u1 = u2 := by
    intro s u1 u2 hs hu1 hu1p hu2 hu2p H hsize hC1 hC2
    by_cases heq : u1 = u2
    · exact heq
    · exfalso
      have hmod_ne : u1 % p ≠ u2 % p := by
        by_cases h1 : u1 = p <;> by_cases h2 : u2 = p
        · omega
        · subst h1; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
        · subst h2; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact heq
      have hdisj : countIcc (p * (p - 1) + s) (fun x => decide (x % p = u1 % p)) +
          countIcc (p * (p - 1) + s) (fun x => decide (x % p = u2 % p)) ≤ countIcc (p * (p - 1) + s) H := by
        unfold countIcc; rw [← listSum_add]
        apply listSum_le_congr; intro i hi
        have hilt := List.mem_range.mp hi
        dsimp only
        by_cases hm1 : (i + 1) % p = u1 % p
        · have hm2 : (i + 1) % p ≠ u2 % p := by omega
          have hH := hC1 (i + 1) (by omega) (by omega) hm1
          simp only [decide_eq_true hm1, decide_eq_false hm2, hH, Bool.false_eq_true, ↓reduceIte]; decide
        · by_cases hm2 : (i + 1) % p = u2 % p
          · have hH := hC2 (i + 1) (by omega) (by omega) hm2
            simp only [decide_eq_false hm1, decide_eq_true hm2, hH, Bool.false_eq_true, ↓reduceIte]; decide
          · simp only [decide_eq_false hm1, decide_eq_false hm2, Bool.false_eq_true, ↓reduceIte]; omega
      rw [hclass_cnt s u1 (by omega) hu1 hu1p, hclass_cnt s u2 (by omega) hu2 hu2p] at hdisj
      split at hdisj <;> split at hdisj <;> omega
  -- Helper: if `F` contains `C_u`, hits every long class `1..s`, and `countIcc N F = countIcc N G` with `G ≤ F` on `[1, N]`, then `eqOnIcc N F G`!
  have heq_of_sub_cnt : ∀ N (G F : Nat → Bool),
      (∀ x, 1 ≤ x → x ≤ N → G x = true → F x = true) →
      countIcc N G = countIcc N F → eqOnIcc N F G := by
    intro N G F hsub hcnt x hx1 hxN
    by_cases heq : F x = G x
    · exact heq
    · exfalso
      cases hGx : G x with
      | true => rw [hGx, hsub x hx1 hxN hGx] at heq; exact heq rfl
      | false =>
        have hFx : F x = true := by cases hF : F x <;> simp_all
        -- Then `countIcc N G + 1 ≤ countIcc N F`!
        have hlt : countIcc N G + 1 ≤ countIcc N F := by
          unfold countIcc
          have h1 : listSum (List.range N) (fun i => (if G (i + 1) = true then 1 else 0) + (if i == x - 1 then 1 else 0)) ≤
              listSum (List.range N) (fun i => if F (i + 1) = true then 1 else 0) :=
            listSum_le_congr (fun i hi => by
              have hilt := List.mem_range.mp hi
              by_cases hix : i = x - 1
              · subst hix; rw [show x - 1 + 1 = x by omega, hGx, hFx]; simp
              · simp only [beq_false_of_ne hix, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                cases hG : G (i + 1) with
                | false => simp
                | true => rw [hsub (i + 1) (by omega) (by omega) hG]; simp)
          rw [listSum_add] at h1
          have hpt : listSum (List.range N) (fun i => if i == x - 1 then 1 else 0) = 1 :=
            listSum_range_beq_val N (x - 1) 1 (by omega)
          omega
        omega
  -- Part 2: every member of `minTransversalChar p s` is a minimum transversal!
  have hsound : ∀ s ≤ 2, ∀ H ∈ minTransversalChar p s,
      IsAPTransversal p (p * (p - 1) + s) H ∧ countIcc (p * (p - 1) + s) H = p - 1 + s := by
    intro s hs H hH
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · -- `s = 0`
      obtain ⟨u0, hu0_m, rfl⟩ := List.mem_map.mp hH
      have hu0 := List.mem_range.mp hu0_m
      refine ⟨htr_of_class_and_long 0 (u0 + 1) _ (by decide) (by omega) (by omega)
                (fun x _ _ hm => by simp [hm]) (fun r hr1 hr0 => by omega), ?_⟩
      rw [hclass_cnt 0 (u0 + 1) (by omega) (by omega) (by omega)]; simp
    · -- `s = 1`
      rcases List.mem_cons.mp hH with rfl | hrest
      · refine ⟨htr_of_class_and_long 1 1 _ (by decide) (by decide) (by omega)
                  (fun x _ _ hm => by simp [hm]) (fun r hr1 hr1' => ⟨0, by omega, by simp [show r = 1 by omega]⟩), ?_⟩
        rw [hclass_cnt 1 1 (by omega) (by decide) (by omega)]; simp; omega
      · obtain ⟨u0, hu0_m, hq_m⟩ := List.mem_flatMap.mp hrest
        obtain ⟨q, hq_r, rfl⟩ := List.mem_map.mp hq_m
        have hu0 := List.mem_range.mp hu0_m
        have hq := List.mem_range.mp hq_r
        have hmod_ne : (1 + q * p) % p ≠ (u0 + 2) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hup : u0 + 2 = p
          · rw [hup, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hpt_le : 1 + q * p ≤ p * (p - 1) + 1 := by
          have : q * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        refine ⟨htr_of_class_and_long 1 (u0 + 2) _ (by decide) (by omega) (by omega)
                  (fun x _ _ hm => by simp [hm])
                  (fun r hr1 hr1' => ⟨q, hq, by simp [show r = 1 by omega]⟩), ?_⟩
        rw [hadd_pt (p * (p - 1) + 1) (1 + q * p) (fun x => decide (x % p = (u0 + 2) % p)) (by omega) hpt_le (decide_eq_false hmod_ne),
            hclass_cnt 1 (u0 + 2) (by omega) (by omega) (by omega)]
        simp [show ¬ (u0 + 2 ≤ 1) by omega]
    · -- `s = 2`
      simp only [minTransversalChar, List.mem_append] at hH
      rcases hH with (h1 | h2) | h3
      · obtain ⟨q, hq_r, rfl⟩ := List.mem_map.mp h1
        have hq := List.mem_range.mp hq_r
        have hpt_le : 2 + q * p ≤ p * (p - 1) + 2 := by
          have : q * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        have hmod_ne : (2 + q * p) % p ≠ 1 % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨htr_of_class_and_long 2 1 _ (by decide) (by decide) (by omega)
                  (fun x _ _ hm => by simp [hm])
                  (fun r hr1 hr2 => by
                    by_cases hr_1 : r = 1
                    · exact ⟨0, by omega, by simp [hr_1]⟩
                    · exact ⟨q, hq, by simp [show r = 2 by omega]⟩), ?_⟩
        rw [hadd_pt (p * (p - 1) + 2) (2 + q * p) (fun x => decide (x % p = 1 % p)) (by omega) hpt_le (decide_eq_false hmod_ne),
            hclass_cnt 2 1 (by omega) (by decide) (by omega)]
        simp; omega
      · obtain ⟨q, hq_r, rfl⟩ := List.mem_map.mp h2
        have hq := List.mem_range.mp hq_r
        have hpt_le : 1 + q * p ≤ p * (p - 1) + 2 := by
          have : q * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        have hmod_ne : (1 + q * p) % p ≠ 2 % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨htr_of_class_and_long 2 2 _ (by decide) (by decide) (by omega)
                  (fun x _ _ hm => by simp [hm])
                  (fun r hr1 hr2 => by
                    by_cases hr_2 : r = 2
                    · exact ⟨0, by omega, by simp [hr_2]⟩
                    · exact ⟨q, hq, by simp [show r = 1 by omega]⟩), ?_⟩
        rw [hadd_pt (p * (p - 1) + 2) (1 + q * p) (fun x => decide (x % p = 2 % p)) (by omega) hpt_le (decide_eq_false hmod_ne),
            hclass_cnt 2 2 (by omega) (by decide) (by omega)]
        simp; omega
      · obtain ⟨u0, hu0_m, hq1_m⟩ := List.mem_flatMap.mp h3
        obtain ⟨q1, hq1_r, hq2_m⟩ := List.mem_flatMap.mp hq1_m
        obtain ⟨q2, hq2_r, rfl⟩ := List.mem_map.mp hq2_m
        have hu0 := List.mem_range.mp hu0_m
        have hq1 := List.mem_range.mp hq1_r
        have hq2 := List.mem_range.mp hq2_r
        have hpt1_le : 1 + q1 * p ≤ p * (p - 1) + 2 := by
          have : q1 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        have hpt2_le : 2 + q2 * p ≤ p * (p - 1) + 2 := by
          have : q2 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        have hne1 : (1 + q1 * p) % p ≠ (u0 + 3) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hup : u0 + 3 = p
          · rw [hup, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne2 : (2 + q2 * p) % p ≠ (u0 + 3) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hup : u0 + 3 = p
          · rw [hup, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne12 : 2 + q2 * p ≠ 1 + q1 * p := by
          intro h
          have hm := congrArg (· % p) h
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
          omega
        refine ⟨htr_of_class_and_long 2 (u0 + 3) _ (by decide) (by omega) (by omega)
                  (fun x _ _ hm => by simp [hm])
                  (fun r hr1 hr2 => by
                    by_cases hr_1 : r = 1
                    · exact ⟨q1, hq1, by simp [hr_1]⟩
                    · exact ⟨q2, hq2, by simp [show r = 2 by omega]⟩), ?_⟩
        rw [hadd_pt (p * (p - 1) + 2) (2 + q2 * p)
              (fun x => decide (x % p = (u0 + 3) % p) || decide (x = 1 + q1 * p)) (by omega) hpt2_le (by rw [decide_eq_false hne2, decide_eq_false hne12]; rfl),
            hadd_pt (p * (p - 1) + 2) (1 + q1 * p)
              (fun x => decide (x % p = (u0 + 3) % p)) (by omega) hpt1_le (decide_eq_false hne1),
            hclass_cnt 2 (u0 + 3) (by omega) (by omega) (by omega)]
        simp [show ¬ (u0 + 3 ≤ 2) by omega]
  -- Part 3: completeness — every minimum transversal agrees on `[1, N]` with some `H0 ∈ minTransversalChar p s`!
  have hcomplete : ∀ s ≤ 2, ∀ H : Nat → Bool,
      IsAPTransversal p (p * (p - 1) + s) H → countIcc (p * (p - 1) + s) H = p - 1 + s →
      ∃ H0 ∈ minTransversalChar p s, eqOnIcc (p * (p - 1) + s) H H0 := by
    intro s hs H htr hcnt
    have ⟨u, hu1, hup, hCu⟩ := complete_residue_class_all_prime_ge_29 hp hp29 (by omega) htr (by omega)
    have hlong_hit : ∀ r, 1 ≤ r → r ≤ s → ∃ q < p, H (r + q * p) = true := by
      intro r hr1 hrs
      have hap : r + (p - 1) * p ≤ p * (p - 1) + s := by rw [Nat.mul_comm (p - 1) p]; omega
      exact htr r p (by omega) hr1 hap
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · let H0 : Nat → Bool := fun x => decide (x % p = (u - 1 + 1) % p)
      have hmem : H0 ∈ minTransversalChar p 0 := List.mem_map.mpr ⟨u - 1, List.mem_range.mpr (by omega), rfl⟩
      have hcnt0 := (hsound 0 (by decide) H0 hmem).2
      refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => by
        dsimp [H0] at h0; rw [show u - 1 + 1 = u by omega] at h0
        exact hCu x hx1 hxN (of_decide_eq_true h0)) (hcnt0.trans hcnt.symm)⟩
    · by_cases hu_1 : u = 1
      · subst hu_1
        let H0 : Nat → Bool := fun x => decide (x % p = 1 % p)
        have hmem : H0 ∈ minTransversalChar p 1 := List.mem_cons_self ..
        have hcnt0 := (hsound 1 (by decide) H0 hmem).2
        refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => hCu x hx1 hxN (of_decide_eq_true h0)) (hcnt0.trans hcnt.symm)⟩
      · obtain ⟨q, hq, hHq⟩ := hlong_hit 1 (by decide) (by decide)
        let H0 : Nat → Bool := fun x => decide (x % p = (u - 2 + 2) % p) || decide (x = 1 + q * p)
        have hmem : H0 ∈ minTransversalChar p 1 :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u - 2, List.mem_range.mpr (by omega),
            List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩⟩)
        have hcnt0 := (hsound 1 (by decide) H0 hmem).2
        refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => by
          dsimp [H0] at h0; rw [show u - 2 + 2 = u by omega] at h0
          rcases (Bool.or_eq_true _ _).mp h0 with hm | hpt
          · exact hCu x hx1 hxN (of_decide_eq_true hm)
          · rw [of_decide_eq_true hpt]; exact hHq) (hcnt0.trans hcnt.symm)⟩
    · by_cases hu_1 : u = 1
      · subst hu_1
        obtain ⟨q, hq, hHq⟩ := hlong_hit 2 (by decide) (by decide)
        let H0 : Nat → Bool := fun x => decide (x % p = 1 % p) || decide (x = 2 + q * p)
        have hmem : H0 ∈ minTransversalChar p 2 :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩))))
        have hcnt0 := (hsound 2 (by decide) H0 hmem).2
        refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => by
          rcases (Bool.or_eq_true _ _).mp h0 with hm | hpt
          · exact hCu x hx1 hxN (of_decide_eq_true hm)
          · rw [of_decide_eq_true hpt]; exact hHq) (hcnt0.trans hcnt.symm)⟩
      · by_cases hu_2 : u = 2
        · subst hu_2
          obtain ⟨q, hq, hHq⟩ := hlong_hit 1 (by decide) (by decide)
          let H0 : Nat → Bool := fun x => decide (x % p = 2 % p) || decide (x = 1 + q * p)
          have hmem : H0 ∈ minTransversalChar p 2 :=
            List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩))))
          have hcnt0 := (hsound 2 (by decide) H0 hmem).2
          refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => by
            rcases (Bool.or_eq_true _ _).mp h0 with hm | hpt
            · exact hCu x hx1 hxN (of_decide_eq_true hm)
            · rw [of_decide_eq_true hpt]; exact hHq) (hcnt0.trans hcnt.symm)⟩
        · obtain ⟨q1, hq1, hHq1⟩ := hlong_hit 1 (by decide) (by decide)
          obtain ⟨q2, hq2, hHq2⟩ := hlong_hit 2 (by decide) (by decide)
          let H0 : Nat → Bool := fun x => decide (x % p = (u - 3 + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p)
          have hmem : H0 ∈ minTransversalChar p 2 :=
            List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨u - 3, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨q1, List.mem_range.mpr hq1,
                List.mem_map.mpr ⟨q2, List.mem_range.mpr hq2, rfl⟩⟩⟩))
          have hcnt0 := (hsound 2 (by decide) H0 hmem).2
          refine ⟨H0, hmem, heq_of_sub_cnt _ H0 H (fun x hx1 hxN h0 => by
            dsimp [H0] at h0; rw [show u - 3 + 3 = u by omega] at h0
            rcases (Bool.or_eq_true _ _).mp h0 with h01 | hpt2
            · rcases (Bool.or_eq_true _ _).mp h01 with hm | hpt1
              · exact hCu x hx1 hxN (of_decide_eq_true hm)
              · rw [of_decide_eq_true hpt1]; exact hHq1
            · rw [of_decide_eq_true hpt2]; exact hHq2) (hcnt0.trans hcnt.symm)⟩
  -- Part 4: pairwise distinctness on `[1, p*(p-1) + s]` of all indexed entries of `minTransversalChar p s`!
  have hdistinct : ∀ s ≤ 2, ∀ i j : Nat,
      (hi : i < (minTransversalChar p s).length) → (hj : j < (minTransversalChar p s).length) →
      eqOnIcc (p * (p - 1) + s) ((minTransversalChar p s)[i]'hi) ((minTransversalChar p s)[j]'hj) → i = j := by
    -- Helper: index decoding for `(List.range a).flatMap (fun x => (List.range b).map (f x))`!
    have hget_map : ∀ {α : Type} (n i : Nat) (f : Nat → α) (hi : i < ((List.range n).map f).length),
        ((List.range n).map f)[i]'hi = f i := by
      intro α n i f hi; simp
    have hget_flatMap_range : ∀ {α : Type} (a b idx : Nat) (g : Nat → List α)
        (hg : ∀ x < a, (g x).length = b) (hb : 0 < b)
        (hidx : idx < ((List.range a).flatMap g).length),
        ((List.range a).flatMap g)[idx]'hidx =
          (g (idx / b))[idx % b]'(by
            have htot : ((List.range a).flatMap g).length = a * b := by
              rw [length_flatMap_const _ _ b (fun x hx => hg x (List.mem_range.mp hx)), List.length_range]
            have hq : idx / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            rw [hg (idx / b) hq]; exact Nat.mod_lt idx hb) := by
      intro α a b idx g hg hb
      induction a generalizing idx with
      | zero => intro h; simp at h
      | succ m ih =>
        intro hidx
        have htot_m : ((List.range m).flatMap g).length = m * b := by
          rw [length_flatMap_const _ _ b (fun x hx => hg x (by have := List.mem_range.mp hx; omega)), List.length_range]
        have hsplit : (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hidx_eq : ((List.range (m + 1)).flatMap g)[idx]'hidx =
            ((List.range m).flatMap g ++ g m)[idx]'(by rwa [← hsplit]) := by
          congr 1
        rw [hidx_eq]
        by_cases hlt : idx < m * b
        · rw [List.getElem_append_left (by omega)]
          exact ih idx (fun x hx => hg x (by omega)) (by omega)
        · rw [List.getElem_append_right (by omega)]
          have hq : idx / b = m := by
            have htot_all : ((List.range (m + 1)).flatMap g).length = (m + 1) * b := by
              rw [length_flatMap_const _ _ b (fun x hx => hg x (List.mem_range.mp hx)), List.length_range]
            have hlt1 : idx < (m + 1) * b := by omega
            have hge1 : m * b ≤ idx := by omega
            have hltq : idx / b < m + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt1)
            have hgeq : m ≤ idx / b := Nat.le_div_iff_mul_le hb |>.mpr hge1
            omega
          have hr : idx - ((List.range m).flatMap g).length = idx % b := by
            have hdiv := Nat.div_add_mod idx b
            rw [hq, Nat.mul_comm b m] at hdiv; omega
          simp only [hq, hr]
    intro s hs i j hi hj heq
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · -- `s = 0`: `H_i = C_{i+1}`, `H_j = C_{j+1}`!
      have hi' : i < p := by rw [hlen0] at hi; exact hi
      have hj' : j < p := by rw [hlen0] at hj; exact hj
      have hFi : (minTransversalChar p 0)[i]'hi = fun x => decide (x % p = (i + 1) % p) := by
        unfold minTransversalChar; simp
      have hFj : (minTransversalChar p 0)[j]'hj = fun x => decide (x % p = (j + 1) % p) := by
        unfold minTransversalChar; simp
      rw [hFi, hFj] at heq
      have h1 := heq (i + 1) (by omega) (by have : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p (by omega); omega)
      have h2 : (i + 1) % p = (j + 1) % p := by
        simp only [decide_true] at h1
        exact of_decide_eq_true h1.symm
      by_cases hi_p : i + 1 = p <;> by_cases hj_p : j + 1 = p
      · omega
      · rw [hi_p, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [hj_p, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    · -- `s = 1`: `i = 0` has full class `1`, `i = 1 + u0 * p + q` has full class `u0 + 2` + point `1 + q * p`!
      have hi_cnt := (hsound 1 (by decide) _ (List.getElem_mem hi)).2
      have hi_le : countIcc (p * (p - 1) + 1) ((minTransversalChar p 1)[i]'hi) ≤ p + 1 := by omega
      have hdec1 : ∀ k (hk : k < (minTransversalChar p 1).length),
          (k = 0 ∧ (minTransversalChar p 1)[k]'hk = fun x => decide (x % p = 1 % p)) ∨
          (1 ≤ k ∧ (k - 1) / p < p - 1 ∧
            (minTransversalChar p 1)[k]'hk = fun x => decide (x % p = ((k - 1) / p + 2) % p) || decide (x = 1 + ((k - 1) % p) * p)) := by
        intro k hk
        cases k with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ k' =>
          right
          have hk'_lt : k' < (p - 1) * p := by rw [hlen1] at hk; rw [Nat.mul_comm]; omega
          refine ⟨by omega, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk'_lt), ?_⟩
          change ((List.range (p - 1)).flatMap (fun u0 =>
            (List.range p).map (fun q => fun x => decide (x % p = (u0 + 2) % p) || decide (x = 1 + q * p))))[k']'(by
              rw [length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range]; exact hk'_lt) = _
          rw [hget_flatMap_range (p - 1) p k' _ (fun _ _ => by simp) (by omega)]
          simp
      rcases hdec1 i hi with ⟨rfl, hFi⟩ | ⟨hi1, hu_i, hFi⟩ <;> rcases hdec1 j hj with ⟨rfl, hFj⟩ | ⟨hj1, hu_j, hFj⟩
      · rfl
      · exfalso
        rw [hFi, hFj] at heq
        have hj_ge0 : 0 ≤ (j - 1) / p := Nat.zero_le _
        have hu_eq := huniq_class 1 1 ((j - 1) / p + 2) (by decide) (by decide) (by omega) (by omega) (by omega)
          (fun x => decide (x % p = 1 % p)) (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm])
          (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · exfalso
        rw [hFi, hFj] at heq
        have hi_ge0 : 0 ≤ (i - 1) / p := Nat.zero_le _
        have hu_eq := huniq_class 1 ((i - 1) / p + 2) 1 (by decide) (by omega) (by omega) (by decide) (by omega)
          (fun x => decide (x % p = ((i - 1) / p + 2) % p) || decide (x = 1 + ((i - 1) % p) * p)) (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm])
          (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · rw [hFi, hFj] at heq
        have hi_ge0 : 0 ≤ (i - 1) / p := Nat.zero_le _
        have hj_ge0 : 0 ≤ (j - 1) / p := Nat.zero_le _
        have hu_eq := huniq_class 1 ((i - 1) / p + 2) ((j - 1) / p + 2) (by decide)
          (by omega) (by omega) (by omega) (by omega)
          (fun x => decide (x % p = ((i - 1) / p + 2) % p) || decide (x = 1 + ((i - 1) % p) * p)) (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm])
          (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        -- Now evaluate at `1 + ((i - 1) % p) * p` to force `(i - 1) % p = (j - 1) % p`!
        let qi := (i - 1) % p
        let qj := (j - 1) % p
        have hqi_lt : qi < p := Nat.mod_lt _ (by omega)
        have hpt_le : 1 + qi * p ≤ p * (p - 1) + 1 := by
          have : qi * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at this; omega
        have hev := heq (1 + qi * p) (by omega) hpt_le
        dsimp only at hev
        have hmod_ne : (1 + qi * p) % p ≠ ((j - 1) / p + 2) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hjp : (j - 1) / p + 2 = p
          · rw [hjp, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        change (decide ((1 + qi * p) % p = ((i - 1) / p + 2) % p) || decide (1 + qi * p = 1 + qi * p)) =
               (decide ((1 + qi * p) % p = ((j - 1) / p + 2) % p) || decide (1 + qi * p = 1 + qj * p)) at hev
        rw [decide_eq_false hmod_ne] at hev
        simp only [decide_true, Bool.or_true, Bool.false_or] at hev
        have hpt_eq : 1 + qi * p = 1 + qj * p := of_decide_eq_true hev.symm
        have hq_eq : qi = qj := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : qi * p = qj * p)
        have hdiv_i : p * ((i - 1) / p) + qi = i - 1 := Nat.div_add_mod (i - 1) p
        have hdiv_j : p * ((j - 1) / p) + qj = j - 1 := Nat.div_add_mod (j - 1) p
        have hq_div : (i - 1) / p = (j - 1) / p := by omega
        rw [hq_div, hq_eq] at hdiv_i; omega
    · -- `s = 2`: decode each index `k` into its `(u, q1, q2)` specification and recover `(u, q1, q2)` uniquely!
      have hi_cnt := (hsound 2 (by decide) _ (List.getElem_mem hi)).2
      have hi_le : countIcc (p * (p - 1) + 2) ((minTransversalChar p 2)[i]'hi) ≤ p + 1 := by omega
      have hdec2 : ∀ k (hk : k < (minTransversalChar p 2).length),
          (k < p ∧ (minTransversalChar p 2)[k]'hk = fun x => decide (x % p = 1 % p) || decide (x = 2 + k * p)) ∨
          (p ≤ k ∧ k < 2 * p ∧ (minTransversalChar p 2)[k]'hk = fun x => decide (x % p = 2 % p) || decide (x = 1 + (k - p) * p)) ∨
          (2 * p ≤ k ∧ (k - 2 * p) / (p * p) < p - 2 ∧
            (minTransversalChar p 2)[k]'hk =
              fun x => decide (x % p = ((k - 2 * p) / (p * p) + 3) % p) ||
                decide (x = 1 + (((k - 2 * p) % (p * p)) / p) * p) ||
                decide (x = 2 + (((k - 2 * p) % (p * p)) % p) * p)) := by
        intro k hk
        have hk_len : k < 2 * p + (p - 2) * (p * p) := by
          rw [hlen2] at hk; simpa [Nat.pow_succ, Nat.pow_zero] using hk
        let L1 := (List.range p).map (fun q => fun x => decide (x % p = 1 % p) || decide (x = 2 + q * p))
        let L2 := (List.range p).map (fun q => fun x => decide (x % p = 2 % p) || decide (x = 1 + q * p))
        let L3 := (List.range (p - 2)).flatMap (fun u0 =>
          (List.range p).flatMap (fun q1 =>
            (List.range p).map (fun q2 =>
              fun x => decide (x % p = (u0 + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p))))
        have hdef2 : minTransversalChar p 2 = (L1 ++ L2) ++ L3 := rfl
        have hget_eq : (minTransversalChar p 2)[k]'hk = ((L1 ++ L2) ++ L3)[k]'(by rwa [← hdef2]) := by
          congr 1
        by_cases hk1 : k < p
        · left; refine ⟨hk1, ?_⟩
          rw [hget_eq, List.getElem_append_left (by simp [L1, L2]; omega), List.getElem_append_left (by simp [L1]; omega)]
          simp [L1]
        · by_cases hk2 : k < 2 * p
          · right; left; refine ⟨by omega, hk2, ?_⟩
            rw [hget_eq, List.getElem_append_left (by simp [L1, L2]; omega), List.getElem_append_right (by simp [L1]; omega)]
            simp [L1, L2]
          · right; right
            let k' := k - 2 * p
            have hk'_lt : k' < (p - 2) * (p * p) := by dsimp [k']; omega
            have hdiv_lt : k' / (p * p) < p - 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk'_lt)
            refine ⟨by omega, hdiv_lt, ?_⟩
            rw [hget_eq, List.getElem_append_right (by simp [L1, L2]; omega)]
            have hlen_pre : (L1 ++ L2).length = 2 * p := by simp [L1, L2]; omega
            have hpp : 0 < p * p := Nat.mul_pos (by omega) (by omega)
            have hstep1 := hget_flatMap_range (p - 2) (p * p) k'
              (fun u0 => (List.range p).flatMap (fun q1 => (List.range p).map (fun q2 =>
                fun x => decide (x % p = (u0 + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p))))
              (fun _ _ => by rw [length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range]) hpp
              (by rw [length_flatMap_const _ _ (p * p) (fun _ _ => by rw [length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range]),
                      List.length_range]; exact hk'_lt)
            simp only [hlen_pre]
            change L3[k']'_ = _
            dsimp only [L3]; rw [hstep1]
            have hstep2 := hget_flatMap_range p p (k' % (p * p))
              (fun q1 => (List.range p).map (fun q2 =>
                fun x => decide (x % p = (k' / (p * p) + 3) % p) || decide (x = 1 + q1 * p) || decide (x = 2 + q2 * p)))
              (fun _ _ => by simp) (by omega)
              (by rw [length_flatMap_const _ _ p (fun _ _ => by simp), List.length_range]; exact Nat.mod_lt _ hpp)
            rw [hstep2]; simp [k']
      -- Extract the unique full class `u` and compare!
      have huniq2 := huniq_class 2
      rcases hdec2 i hi with ⟨hi1, hFi⟩ | ⟨hi1, hi2, hFi⟩ | ⟨hi1, hui, hFi⟩ <;>
        rcases hdec2 j hj with ⟨hj1, hFj⟩ | ⟨hj1, hj2, hFj⟩ | ⟨hj1, huj, hFj⟩
      · -- Both branch 1 (`u = 1`): compare at `2 + i * p`!
        rw [hFi, hFj] at heq
        have hev := heq (2 + i * p) (by omega) (by have : i * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega); rw [Nat.mul_comm (p - 1) p] at this; omega)
        dsimp only at hev
        have hm : (2 + i * p) % p ≠ 1 % p := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [decide_eq_false hm] at hev
        simp only [decide_true, Bool.or_true, Bool.false_or] at hev
        have hpeq := of_decide_eq_true hev.symm
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : i * p = j * p)
      · exfalso; rw [hFi, hFj] at heq
        have := huniq2 1 2 (by decide) (by decide) (by omega) (by decide) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · exfalso; rw [hFi, hFj] at heq
        have hj_ge0 : 0 ≤ (j - 2 * p) / (p * p) := Nat.zero_le _
        have := huniq2 1 ((j - 2 * p) / (p * p) + 3) (by decide) (by decide) (by omega) (by omega) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · exfalso; rw [hFi, hFj] at heq
        have := huniq2 2 1 (by decide) (by decide) (by omega) (by decide) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · -- Both branch 2 (`u = 2`): compare at `1 + (i - p) * p`!
        rw [hFi, hFj] at heq
        have hev := heq (1 + (i - p) * p) (by omega) (by have : (i - p) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega); rw [Nat.mul_comm (p - 1) p] at this; omega)
        dsimp only at hev
        have hm : (1 + (i - p) * p) % p ≠ 2 % p := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [decide_eq_false hm] at hev
        simp only [decide_true, Bool.or_true, Bool.false_or] at hev
        have hpeq := of_decide_eq_true hev.symm
        have hsub : i - p = j - p := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : (i - p) * p = (j - p) * p)
        omega
      · exfalso; rw [hFi, hFj] at heq
        have hj_ge0 : 0 ≤ (j - 2 * p) / (p * p) := Nat.zero_le _
        have := huniq2 2 ((j - 2 * p) / (p * p) + 3) (by decide) (by decide) (by omega) (by omega) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · exfalso; rw [hFi, hFj] at heq
        have hi_ge0 : 0 ≤ (i - 2 * p) / (p * p) := Nat.zero_le _
        have := huniq2 ((i - 2 * p) / (p * p) + 3) 1 (by decide) (by omega) (by omega) (by decide) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · exfalso; rw [hFi, hFj] at heq
        have hi_ge0 : 0 ≤ (i - 2 * p) / (p * p) := Nat.zero_le _
        have := huniq2 ((i - 2 * p) / (p * p) + 3) 2 (by decide) (by omega) (by omega) (by decide) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        omega
      · -- Both branch 3: recover `u`, `q1`, and `q2` uniquely!
        rw [hFi, hFj] at heq
        have hi_ge0 : 0 ≤ (i - 2 * p) / (p * p) := Nat.zero_le _
        have hj_ge0 : 0 ≤ (j - 2 * p) / (p * p) := Nat.zero_le _
        have hu_eq := huniq2 ((i - 2 * p) / (p * p) + 3) ((j - 2 * p) / (p * p) + 3) (by decide)
          (by omega) (by omega) (by omega) (by omega) _ (hFi ▸ hi_le)
          (fun x _ _ hm => by simp [hm]) (fun x hx1 hxN hm => by have h := heq x hx1 hxN; dsimp only at h; rw [h]; simp [hm])
        let qi1 := ((i - 2 * p) % (p * p)) / p
        let qi2 := ((i - 2 * p) % (p * p)) % p
        let qj1 := ((j - 2 * p) % (p * p)) / p
        let qj2 := ((j - 2 * p) % (p * p)) % p
        have hqi1_lt : qi1 < p := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))
        have hqi2_lt : qi2 < p := Nat.mod_lt _ (by omega)
        -- Evaluate at `1 + qi1 * p`!
        have hev1 := heq (1 + qi1 * p) (by omega) (by have : qi1 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega); rw [Nat.mul_comm (p - 1) p] at this; omega)
        have hm1 : (1 + qi1 * p) % p ≠ ((j - 2 * p) / (p * p) + 3) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hjp : (j - 2 * p) / (p * p) + 3 = p
          · rw [hjp, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne12 : 1 + qi1 * p ≠ 2 + qj2 * p := by
          intro h; have := congrArg (· % p) h
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change (decide ((1 + qi1 * p) % p = ((i - 2 * p) / (p * p) + 3) % p) || decide (1 + qi1 * p = 1 + qi1 * p) || decide (1 + qi1 * p = 2 + qi2 * p)) =
               (decide ((1 + qi1 * p) % p = ((j - 2 * p) / (p * p) + 3) % p) || decide (1 + qi1 * p = 1 + qj1 * p) || decide (1 + qi1 * p = 2 + qj2 * p)) at hev1
        rw [decide_eq_false hm1, decide_eq_false hne12] at hev1
        simp only [decide_true, Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false] at hev1
        have hq1_eq : qi1 = qj1 := by
          have h1 := of_decide_eq_true hev1.symm
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : qi1 * p = qj1 * p)
        -- Evaluate at `2 + qi2 * p`!
        have hev2 := heq (2 + qi2 * p) (by omega) (by have : qi2 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega); rw [Nat.mul_comm (p - 1) p] at this; omega)
        have hm2 : (2 + qi2 * p) % p ≠ ((j - 2 * p) / (p * p) + 3) % p := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hjp : (j - 2 * p) / (p * p) + 3 = p
          · rw [hjp, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne21 : 2 + qi2 * p ≠ 1 + qj1 * p := by
          intro h; have := congrArg (· % p) h
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change (decide ((2 + qi2 * p) % p = ((i - 2 * p) / (p * p) + 3) % p) || decide (2 + qi2 * p = 1 + qi1 * p) || decide (2 + qi2 * p = 2 + qi2 * p)) =
               (decide ((2 + qi2 * p) % p = ((j - 2 * p) / (p * p) + 3) % p) || decide (2 + qi2 * p = 1 + qj1 * p) || decide (2 + qi2 * p = 2 + qj2 * p)) at hev2
        rw [decide_eq_false hm2, decide_eq_false hne21] at hev2
        simp only [decide_true, Bool.or_true, Bool.false_or] at hev2
        have hq2_eq : qi2 = qj2 := by
          have h2 := of_decide_eq_true hev2.symm
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : qi2 * p = qj2 * p)
        have hrm_i := Nat.div_add_mod ((i - 2 * p) % (p * p)) p
        have hrm_j := Nat.div_add_mod ((j - 2 * p) % (p * p)) p
        have hrm_eq : (i - 2 * p) % (p * p) = (j - 2 * p) % (p * p) := by
          have h1 : p * qi1 + qi2 = (i - 2 * p) % (p * p) := hrm_i
          have h2 : p * qj1 + qj2 = (j - 2 * p) % (p * p) := hrm_j
          rw [hq1_eq, hq2_eq] at h1; omega
        have hdiv_i := Nat.div_add_mod (i - 2 * p) (p * p)
        have hdiv_j := Nat.div_add_mod (j - 2 * p) (p * p)
        have hq_div : (i - 2 * p) / (p * p) = (j - 2 * p) / (p * p) := by omega
        rw [hq_div, hrm_eq] at hdiv_i; omega
  exact ⟨hlen0, hlen1, hlen2, hsound, hcomplete, hdistinct⟩

end MRST
