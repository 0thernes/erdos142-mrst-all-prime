/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
Complete end-to-end zero-Mathlib Lean 4 proofs of:
  1. `exists_longest_singleton_run`: every `p`-AP transversal of size `≤ p + 1` contains a
     maximal run of `L` consecutive singly-occupied `p`-blocks with `3 * L ≥ p - 3`.
  2. `singleton_run_local` (Lemma 3.1): nonincreasing offsets, mod-`d` distinctness on every
     `d`-block subrun, and `(j - i) ∣ (f i - f j)`.
  3. `singleton_run_constant` (Lemma 3.2): for every prime `p ≥ 29`, the offsets on a
     longest singleton run are CONSTANT (`f i = f 0` for all `i < L`).
-/
module

public import MRST.Core

@[expose] public section

namespace MRST

/-- Number of hits of `H` in the `k`-th `p`-block `[off + 1 + k * p, off + (k + 1) * p]`. -/
def blockCount (H : Nat → Bool) (p off k : Nat) : Nat :=
  countSeg (off + 1 + k * p) p H

/-- Total hits across `n` consecutive full blocks starting at block `k0`. -/
def blocksSum (H : Nat → Bool) (p off k0 n : Nat) : Nat :=
  listSum (List.range n) (fun i => blockCount H p off (k0 + i))

theorem blocksSum_eq_countSeg (H : Nat → Bool) (p off k0 n : Nat) :
    blocksSum H p off k0 n = countSeg (off + 1 + k0 * p) (n * p) H := by
  unfold blocksSum blockCount
  rw [countSeg_mul]
  apply listSum_congr; intro i _
  congr 1; rw [Nat.add_mul]; omega

theorem blockCount_ge_one {p off N k : Nat} {H : Nat → Bool}
    (hp : 1 ≤ p) (htr : IsAPTransversal p N H)
    (hle : off + (k + 1) * p ≤ N) :
    1 ≤ blockCount H p off k := by
  have hap : off + 1 + k * p + (p - 1) * 1 ≤ N := by
    rw [Nat.mul_one]; rw [Nat.succ_mul] at hle; omega
  obtain ⟨i, hi, hHi⟩ := htr (off + 1 + k * p) 1 (by decide) (by omega) hap
  rw [Nat.mul_one] at hHi
  unfold blockCount countSeg
  have hge := listSum_ge_of_mem (f := fun r => if H (off + 1 + k * p + r) = true then 1 else 0)
    (List.mem_range.mpr hi)
  simp [hHi] at hge; exact hge

theorem blocksSum_le_countIcc {p off N k0 n : Nat} {H : Nat → Bool}
    (hle : off + (k0 + n) * p ≤ N) :
    blocksSum H p off k0 n ≤ countIcc N H := by
  rw [blocksSum_eq_countSeg, countIcc_eq_countSeg]
  have h1 : N = (off + k0 * p) + n * p + (N - (off + (k0 + n) * p)) := by
    have hmul : (k0 + n) * p = k0 * p + n * p := Nat.add_mul k0 n p; omega
  rw [h1, countSeg_add, countSeg_add]
  have heq : 1 + (off + k0 * p) = off + 1 + k0 * p := by omega
  rw [heq]; omega

theorem blocksSum_le_window_plus_two {p off N k0 n : Nat} {H : Nat → Bool}
    (hp : 2 ≤ p) (htr : IsAPTransversal p N H)
    (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N)
    (hsub : k0 + n ≤ p - 1) :
    blocksSum H p off k0 n ≤ n + 2 := by
  have hfull : blocksSum H p off 0 (p - 1) ≤ countIcc N H :=
    blocksSum_le_countIcc (by simpa using hN)
  have hsplit : blocksSum H p off 0 (p - 1) =
      blocksSum H p off 0 k0 + blocksSum H p off k0 n + blocksSum H p off (k0 + n) (p - 1 - (k0 + n)) := by
    unfold blocksSum
    have h1 : listSum (List.range (p - 1)) (fun i => blockCount H p off (0 + i)) =
        listSum (List.range (k0 + n)) (fun i => blockCount H p off (0 + i)) +
        listSum (List.range (p - 1 - (k0 + n))) (fun i => blockCount H p off (0 + (k0 + n + i))) := by
      conv => lhs; rw [show p - 1 = (k0 + n) + (p - 1 - (k0 + n)) by omega]
      exact listSum_range_add _ _ _
    rw [h1, listSum_range_add]
    congr 1
    · congr 1
      exact listSum_congr (fun i _ => by simp)
    · exact listSum_congr (fun i _ => by simp)
  have hpre : k0 ≤ blocksSum H p off 0 k0 := by
    unfold blocksSum
    have h1 : listSum (List.range k0) (fun _ => 1) ≤ listSum (List.range k0) (fun i => blockCount H p off (0 + i)) :=
      listSum_le_congr (fun i hi => by
        have hilt := List.mem_range.mp hi
        exact blockCount_ge_one (by omega) htr (by
          have : (i + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          simpa using Nat.le_trans (Nat.add_le_add_left this off) hN))
    rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
  have hpost : p - 1 - (k0 + n) ≤ blocksSum H p off (k0 + n) (p - 1 - (k0 + n)) := by
    unfold blocksSum
    have h1 : listSum (List.range (p - 1 - (k0 + n))) (fun _ => 1) ≤
        listSum (List.range (p - 1 - (k0 + n))) (fun i => blockCount H p off (k0 + n + i)) :=
      listSum_le_congr (fun i hi => by
        have hilt := List.mem_range.mp hi
        exact blockCount_ge_one (by omega) htr (by
          have : (k0 + n + i + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          exact Nat.le_trans (Nat.add_le_add_left this off) hN))
    rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
  omega

/-! ### Part 1: Longest Singleton Run Extraction (`3 * L ≥ p - 3`) -/

private theorem range_filter_sorted {n : Nat} (P : Nat → Bool) :
    ∀ l, l = (List.range n).filter P →
      (∀ x ∈ l, x < n ∧ P x = true) ∧
      (∀ x < n, P x = true → x ∈ l) ∧
      (∀ a b, ∀ pre mid suf, l = pre ++ a :: mid ++ b :: suf → a < b) := by
  intro l rfl
  refine ⟨fun x hx => by have := List.mem_filter.mp hx; exact ⟨List.mem_range.mp this.1, this.2⟩,
          fun x hx hPx => List.mem_filter.mpr ⟨List.mem_range.mpr hx, hPx⟩, ?_⟩
  -- Pairwise `<` holds for `List.range n` and is preserved by `List.filter`!
  have hpw : ∀ (xs : List Nat), xs.Pairwise (· < ·) → (xs.filter P).Pairwise (· < ·) := by
    intro xs h; induction xs with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
      simp only [List.filter_cons]
      split
      · exact List.pairwise_cons.mpr ⟨fun z hz => hy z (List.mem_filter.mp hz).1, ih hys⟩
      · exact ih hys
  have hr_pw : (List.range n).Pairwise (· < ·) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => by
        simp at hy; subst hy; exact List.mem_range.mp hx⟩
  have hfl_pw := hpw (List.range n) hr_pw
  intro a b pre mid suf heq
  rw [heq, List.pairwise_append] at hfl_pw
  have h2 := (List.pairwise_append.mp hfl_pw.1).2.2
  -- Even simpler: `a` precedes `b` in `pre ++ a :: mid ++ b :: suf`!
  have hb_in : b ∈ mid ++ b :: suf := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  have hpw_tail : (a :: (mid ++ b :: suf)).Pairwise (· < ·) := by
    have heq2 : pre ++ a :: mid ++ b :: suf = pre ++ (a :: (mid ++ b :: suf)) := by simp [List.append_assoc]
    rw [heq2] at heq
    have hpw2 := hpw (List.range n) hr_pw
    rw [heq, List.pairwise_append] at hpw2
    exact hpw2.2.1
  exact (List.pairwise_cons.mp hpw_tail).1 b hb_in

theorem exists_longest_singleton_run {p off N : Nat} {H : Nat → Bool}
    (hp : 5 ≤ p) (htr : IsAPTransversal p N H)
    (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N) :
    ∃ start L : Nat,
      start + L ≤ p - 1 ∧
      p - 3 ≤ 3 * L ∧
      (∀ i < L, blockCount H p off (start + i) = 1) ∧
      (start = 0 ∨ 2 ≤ blockCount H p off (start - 1)) ∧
      (start + L = p - 1 ∨ 2 ≤ blockCount H p off (start + L)) ∧
      (∀ a len : Nat, a + len ≤ p - 1 → (∀ i < len, blockCount H p off (a + i) = 1) → len ≤ L) := by
  let isBad : Nat → Bool := fun k => decide (2 ≤ blockCount H p off k)
  let bads := (List.range (p - 1)).filter isBad
  have hall_ge1 : ∀ k < p - 1, 1 ≤ blockCount H p off k := fun k hk =>
    blockCount_ge_one (by omega) htr (by
      have : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      exact Nat.le_trans (Nat.add_le_add_left this off) hN)
  have hsum_le : blocksSum H p off 0 (p - 1) ≤ p + 1 :=
    Nat.le_trans (blocksSum_le_countIcc (by simpa using hN)) hsize
  -- Prove `bads.length ≤ 2` via excess sum!
  have hbads_le2 : bads.length ≤ 2 := by
    have hexcess : listSum (List.range (p - 1)) (fun k => if isBad k then 1 else 0) + (p - 1) ≤
        blocksSum H p off 0 (p - 1) := by
      unfold blocksSum
      have h1 : listSum (List.range (p - 1)) (fun k => (if isBad k = true then 1 else 0) + 1) ≤
          listSum (List.range (p - 1)) (fun k => blockCount H p off (0 + k)) :=
        listSum_le_congr (fun k hk => by
          have hklt := List.mem_range.mp hk
          have hge1 := hall_ge1 k hklt
          rw [Nat.zero_add]
          by_cases h2 : 2 ≤ blockCount H p off k
          · simp only [isBad, h2, decide_true, ↓reduceIte]
          · simp only [isBad, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega)
      rw [listSum_add, listSum_const, List.length_range, Nat.mul_one] at h1
      exact h1
    have hlen_eq : bads.length = listSum (List.range (p - 1)) (fun k => if isBad k then 1 else 0) := by
      have aux : ∀ (l : List Nat), (l.filter isBad).length = listSum l (fun k => if isBad k then 1 else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filter_cons, listSum_cons]
          cases isBad x <;> simp [ih] <;> omega
      exact aux (List.range (p - 1))
    omega
  have ⟨hmem_b, hiff_b, hord_b⟩ := range_filter_sorted isBad bads rfl
  have hnot_bad_eq1 : ∀ k < p - 1, k ∉ bads → blockCount H p off k = 1 := by
    intro k hk hnot
    have hge1 := hall_ge1 k hk
    by_cases h2 : 2 ≤ blockCount H p off k
    · exact absurd (hiff_b k hk (decide_eq_true h2)) hnot
    · omega
  cases hb : bads with
  | nil =>
    refine ⟨0, p - 1, by omega, by omega,
      fun i hi => by simpa using hnot_bad_eq1 i (by omega) (by rw [hb]; simp),
      Or.inl rfl, Or.inl (by omega), fun a len hle _ => by omega⟩
  | cons b1 rest =>
    have hb1_lt : b1 < p - 1 := (hmem_b b1 (by rw [hb]; exact List.mem_cons_self ..)).1
    have hb1_ge2 : 2 ≤ blockCount H p off b1 :=
      of_decide_eq_true (hmem_b b1 (by rw [hb]; exact List.mem_cons_self ..)).2
    cases hrest : rest with
    | nil =>
      rw [hrest] at hb
      by_cases hcmp : p - 2 - b1 ≤ b1
      · refine ⟨0, b1, by omega, by omega,
          fun i hi => by simpa using hnot_bad_eq1 i (by omega) (by rw [hb]; simp; omega),
          Or.inl rfl, Or.inr (by simpa using hb1_ge2),
          fun a len hle hall1 => by
            by_cases ha : a ≤ b1
            · by_cases hhit : b1 < a + len
              · exfalso
                have := hall1 (b1 - a) (by omega)
                rw [show a + (b1 - a) = b1 by omega] at this; omega
              · omega
            · omega⟩
      · refine ⟨b1 + 1, p - 2 - b1, by omega, by omega,
          fun i hi => hnot_bad_eq1 (b1 + 1 + i) (by omega) (by rw [hb]; simp; omega),
          Or.inr (by simpa using hb1_ge2), Or.inl (by omega),
          fun a len hle hall1 => by
            by_cases ha : a ≤ b1
            · by_cases hhit : b1 < a + len
              · exfalso
                have := hall1 (b1 - a) (by omega)
                rw [show a + (b1 - a) = b1 by omega] at this; omega
              · omega
            · omega⟩
    | cons b2 rest2 =>
      cases hrest2 : rest2 with
      | cons _ _ => rw [hrest, hrest2] at hb; rw [hb] at hbads_le2; simp at hbads_le2
      | nil =>
        rw [hrest, hrest2] at hb
        have hb2_lt : b2 < p - 1 := (hmem_b b2 (by rw [hb]; simp)).1
        have hb2_ge2 : 2 ≤ blockCount H p off b2 := of_decide_eq_true (hmem_b b2 (by rw [hb]; simp)).2
        have hb12 : b1 < b2 := hord_b b1 b2 [] [] [] (by simpa using hb)
        let L1 := b1
        let L2 := b2 - b1 - 1
        let L3 := p - 2 - b2
        have hrun_le : ∀ a len, a + len ≤ p - 1 → (∀ i < len, blockCount H p off (a + i) = 1) →
            len ≤ L1 ∨ len ≤ L2 ∨ len ≤ L3 := by
          intro a len hle hall1
          have hno1 : ¬ (a ≤ b1 ∧ b1 < a + len) := by
            rintro ⟨h1, h2⟩
            have := hall1 (b1 - a) (by omega); rw [show a + (b1 - a) = b1 by omega] at this; omega
          have hno2 : ¬ (a ≤ b2 ∧ b2 < a + len) := by
            rintro ⟨h1, h2⟩
            have := hall1 (b2 - a) (by omega); rw [show a + (b2 - a) = b2 by omega] at this; omega
          dsimp [L1, L2, L3]; omega
        by_cases h1 : L2 ≤ L1 ∧ L3 ≤ L1
        · refine ⟨0, L1, by dsimp [L1]; omega, by dsimp [L1, L2, L3] at *; omega,
            fun i hi => by simpa using hnot_bad_eq1 i (by dsimp [L1] at hi; omega) (by rw [hb]; simp; dsimp [L1] at hi; omega),
            Or.inl rfl, Or.inr (by dsimp [L1]; simpa using hb1_ge2),
            fun a len hle hall1 => by rcases hrun_le a len hle hall1 with h | h | h <;> omega⟩
        · by_cases h2 : L1 ≤ L2 ∧ L3 ≤ L2
          · refine ⟨b1 + 1, L2, by dsimp [L2]; omega, by dsimp [L1, L2, L3] at *; omega,
              fun i hi => hnot_bad_eq1 (b1 + 1 + i) (by dsimp [L2] at hi; omega) (by rw [hb]; simp; dsimp [L2] at hi; omega),
              Or.inr (by simpa using hb1_ge2), Or.inr (by rw [show b1 + 1 + L2 = b2 by dsimp [L2]; omega]; exact hb2_ge2),
              fun a len hle hall1 => by rcases hrun_le a len hle hall1 with h | h | h <;> omega⟩
          · refine ⟨b2 + 1, L3, by dsimp [L3]; omega, by dsimp [L1, L2, L3] at *; omega,
              fun i hi => hnot_bad_eq1 (b2 + 1 + i) (by dsimp [L3] at hi; omega) (by rw [hb]; simp; dsimp [L3] at hi; omega),
              Or.inr (by simpa using hb2_ge2), Or.inl (by dsimp [L3]; omega),
              fun a len hle hall1 => by rcases hrun_le a len hle hall1 with h | h | h <;> omega⟩

/-! ### Part 2: Local Modular Constraints (`lem:local`) -/

/-- Extract the unique offset `f i ∈ [1, p]` of the unique hit in block `start + i`
    (so the hit is `off + (start + i) * p + f i`). -/
def uniqueOffset (H : Nat → Bool) (p off k : Nat) : Nat :=
  match (List.range p).find? (fun r => H (off + 1 + k * p + r)) with
  | some r => r + 1
  | none => 1

theorem uniqueOffset_spec {H : Nat → Bool} {p off k : Nat}
    (h1 : blockCount H p off k = 1) :
    let f := uniqueOffset H p off k
    1 ≤ f ∧ f ≤ p ∧
    H (off + k * p + f) = true ∧
    ∀ r : Nat, 1 ≤ r → r ≤ p → H (off + k * p + r) = true → r = f := by
  obtain ⟨r0, hr0_lt, hHr0, huniq⟩ := countSeg_eq_one_exists_unique h1
  have hfind : (List.range p).find? (fun r => H (off + 1 + k * p + r)) = some r0 := by
    cases hf : (List.range p).find? (fun r => H (off + 1 + k * p + r)) with
    | none =>
      have := List.find?_eq_none.mp hf r0 (List.mem_range.mpr hr0_lt)
      rw [hHr0] at this; exact absurd rfl this
    | some r1 =>
      have hr1_mem := List.mem_of_find?_eq_some hf
      have hr1_ok := List.find?_some hf
      have := huniq r1 (List.mem_range.mp hr1_mem) hr1_ok
      rw [this]
  have hf_eq : uniqueOffset H p off k = r0 + 1 := by unfold uniqueOffset; rw [hfind]
  dsimp only; rw [hf_eq]
  refine ⟨by omega, by omega, by rwa [show off + k * p + (r0 + 1) = off + 1 + k * p + r0 by omega], ?_⟩
  intro r hr1 hrp hHr
  have hsub := huniq (r - 1) (by omega) (by rwa [show off + 1 + k * p + (r - 1) = off + k * p + r by omega])
  omega

/-- Every `d` consecutive full blocks (`1 ≤ d`, `off + (k0 + d) * p ≤ N`) contain at least one hit
    in EVERY residue class modulo `d`. -/
theorem blocks_hit_every_residue_mod_d {p off N k0 d : Nat} {H : Nat → Bool}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (htr : IsAPTransversal p N H)
    (hle : off + (k0 + d) * p ≤ N) (r : Nat) (hr : r < d) :
    ∃ x : Nat, off + 1 + k0 * p ≤ x ∧ x ≤ off + (k0 + d) * p ∧ x % d = r ∧ H x = true := by
  -- Start at the unique element `a ∈ [off + 1 + k0 * p, off + d + k0 * p]` with `a % d = r`!
  let base := off + 1 + k0 * p
  let shift := (r + d - base % d) % d
  let a := base + shift
  have hshift_lt : shift < d := Nat.mod_lt _ (by omega)
  have hamod : a % d = r := by
    dsimp only [a, shift]
    have hbm : base % d < d := Nat.mod_lt _ (by omega)
    have h1 : (base + (r + d - base % d) % d) % d = (base % d + (r + d - base % d)) % d := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
    rw [h1, show base % d + (r + d - base % d) = r + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hap : a + (p - 1) * d ≤ off + (k0 + d) * p := by
    have h1 : (k0 + d) * p = k0 * p + d * p := Nat.add_mul k0 d p
    have h2 : d * p = d + (p - 1) * d := by
      conv => lhs; rw [Nat.mul_comm d p, show p = 1 + (p - 1) by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [a, base]; omega
  obtain ⟨i, hi, hHi⟩ := htr a d hd (by dsimp [a, base]; omega) (Nat.le_trans hap hle)
  refine ⟨a + i * d, by dsimp [a, base]; omega, ?_, ?_, hHi⟩
  · have : i * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  · rw [Nat.add_mul_mod_self_right, hamod]

/-- **Lemma 3.1 (`lem:local`):** On any run `[start, start + L)` of singly-occupied full blocks:
    (a) `f` is nonincreasing (`i ≤ j < L → f j ≤ f i`),
    (b) for every `d`-block subrun (`1 ≤ d ≤ L`, `a + d ≤ L`), the `d` hits have pairwise distinct residues mod `d`,
    (c) for every `0 ≤ i < j < L`, `(j - i) ∣ (f i - f j)`. -/
theorem singleton_run_local {p off N start L : Nat} {H : Nat → Bool}
    (hp : 2 ≤ p) (htr : IsAPTransversal p N H)
    (hN : off + (start + L) * p ≤ N)
    (hsing : ∀ i < L, blockCount H p off (start + i) = 1) :
    let f : Nat → Nat := fun i => uniqueOffset H p off (start + i)
    let x : Nat → Nat := fun i => off + (start + i) * p + f i
    (∀ i j, i ≤ j → j < L → f j ≤ f i) ∧
    (∀ a d, 1 ≤ d → a + d ≤ L → ∀ i j, i < d → j < d → x (a + i) % d = x (a + j) % d → i = j) ∧
    (∀ i j, i < j → j < L → (j - i) ∣ (f i - f j)) := by
  intro f x
  have hf_spec : ∀ i < L, 1 ≤ f i ∧ f i ≤ p ∧ H (x i) = true ∧
      ∀ r, 1 ≤ r → r ≤ p → H (off + (start + i) * p + r) = true → r = f i :=
    fun i hi => uniqueOffset_spec (hsing i hi)
  -- (a) Nonincreasing: if `f i < f (i + 1)`, the `p` sites `[x i + 1, x i + p]` contain NO hit!
  have hstep_dec : ∀ i, i + 1 < L → f (i + 1) ≤ f i := by
    intro i hi
    by_cases hle : f (i + 1) ≤ f i
    · exact hle
    · exfalso
      have ⟨hf0_1, hf0_p, _, huniq0⟩ := hf_spec i (by omega)
      have ⟨hf1_1, hf1_p, _, huniq1⟩ := hf_spec (i + 1) hi
      have hap : x i + 1 + (p - 1) * 1 ≤ N := by
        have h1 : (start + i + 2) * p ≤ (start + L) * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (start + i + 2) * p = (start + i) * p + 2 * p := Nat.add_mul (start + i) 2 p
        rw [Nat.mul_one]; dsimp only [x]; omega
      obtain ⟨t, ht, hHt⟩ := htr (x i + 1) 1 (by decide) (by dsimp [x]; omega) hap
      rw [Nat.mul_one] at hHt
      let y := x i + 1 + t
      by_cases hy0 : y ≤ off + (start + i + 1) * p
      · -- `y` lies in block `start + i` with offset `> f i`!
        let r := f i + 1 + t
        have hr_le : r ≤ p := by dsimp only [y, x, r] at *; rw [Nat.succ_mul] at hy0; omega
        have heq : off + (start + i) * p + r = y := by dsimp [y, x, r]; omega
        have := huniq0 r (by dsimp [r]; omega) hr_le (heq.symm ▸ hHt)
        dsimp [r] at this; omega
      · -- `y` lies in block `start + i + 1` with offset `< f (i + 1)`!
        let r := f i + 1 + t - p
        have hr1 : 1 ≤ r := by dsimp only [y, x, r] at *; rw [Nat.succ_mul] at hy0; omega
        have hrp : r ≤ p := by dsimp [r]; omega
        have heq : off + (start + (i + 1)) * p + r = y := by
          dsimp [y, x, r]; rw [show start + (i + 1) = start + i + 1 by omega, Nat.succ_mul]; omega
        have := huniq1 r hr1 hrp (heq.symm ▸ hHt)
        dsimp [r] at this; omega
  have hdec : ∀ i j, i ≤ j → j < L → f j ≤ f i := by
    intro i j hij hj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    induction k with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hstep_dec (i + m) (by omega)
      rw [show i + (m + 1) = i + m + 1 by omega]; omega
  -- Helper: any hit `y` inside the `d` blocks `[start + a, start + a + d)` equals `x (a + q)` for some `q < d`!
  have hhit_in_run : ∀ a d, a + d ≤ L → ∀ y,
      off + 1 + (start + a) * p ≤ y → y ≤ off + (start + a + d) * p → H y = true →
      ∃ q < d, y = x (a + q) := by
    intro a d had y hy1 hy2 hHy
    let delta := y - (off + 1 + (start + a) * p)
    have hdelta_lt : delta < d * p := by
      have : (start + a + d) * p = (start + a) * p + d * p := Nat.add_mul (start + a) d p
      dsimp [delta]; omega
    let q := delta / p
    let r0 := delta % p
    have hq_lt : q < d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdelta_lt)
    have hr0_lt : r0 < p := Nat.mod_lt delta (by omega)
    have hy_eq : y = off + (start + (a + q)) * p + (r0 + 1) := by
      have hdiv : q * p + r0 = delta := by
        have := Nat.div_add_mod delta p
        rw [Nat.mul_comm] at this; exact this
      have hmul : (start + (a + q)) * p = (start + a) * p + q * p := by
        rw [show start + (a + q) = (start + a) + q by omega, Nat.add_mul]
      dsimp [delta] at hdiv ⊢; omega
    have hr_eq : r0 + 1 = f (a + q) :=
      (hf_spec (a + q) (by omega)).2.2.2 (r0 + 1) (by omega) (by omega) (hy_eq ▸ hHy)
    exact ⟨q, hq_lt, by rw [hy_eq, hr_eq]⟩
  -- (b) Distinct residues mod `d` in every `d`-block subrun!
  have hsurj_d : ∀ a d, 1 ≤ d → a + d ≤ L → ∀ r < d, ∃ q < d, x (a + q) % d = r := by
    intro a d hd had r hr
    have hleN : off + (start + a + d) * p ≤ N := by
      have : (start + a + d) * p ≤ (start + L) * p := Nat.mul_le_mul_right p (by omega)
      omega
    obtain ⟨y, hy1, hy2, hymod, hHy⟩ := blocks_hit_every_residue_mod_d (k0 := start + a) (by omega) hd htr hleN r hr
    obtain ⟨q, hq, rfl⟩ := hhit_in_run a d had y hy1 hy2 hHy
    exact ⟨q, hq, hymod⟩
  have hdist_d : ∀ a d, 1 ≤ d → a + d ≤ L → ∀ i j, i < d → j < d → x (a + i) % d = x (a + j) % d → i = j := by
    intro a d hd had i j hi hj hmod
    by_cases heq : i = j
    · exact heq
    · exfalso
      -- Count distinct residues hit by `g q = x (a + q) % d` over `q ∈ [0, d)`:
      -- Every `r < d` has count `≥ 1` (`hsurj_d`), yet `r0 = x (a + i) % d` has count `≥ 2`,
      -- so total sum `∑_{r < d} count(r) ≥ d + 1`, contradicting total sum `= d`!
      let g : Nat → Nat := fun q => x (a + q) % d
      let cnt (r : Nat) : Nat := listSum (List.range d) (fun q => if g q == r then 1 else 0)
      have htot : listSum (List.range d) cnt = d := by
        unfold cnt; rw [listSum_range_swap]
        have h1 : ∀ q ∈ List.range d, listSum (List.range d) (fun r => if g q == r then 1 else 0) = 1 :=
          fun q _ => listSum_range_beq_left d (g q) (Nat.mod_lt _ (by omega))
        rw [listSum_congr h1, listSum_const, List.length_range, Nat.mul_one]
      have hge1 : ∀ r < d, 1 ≤ cnt r := by
        intro r hr
        obtain ⟨q, hq, hqmod⟩ := hsurj_d a d hd had r hr
        have h := listSum_ge_of_mem (f := fun t => if g t == r then 1 else 0) (List.mem_range.mpr hq)
        have hgq : g q = r := hqmod
        rw [hgq] at h; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
      let r0 := g i
      have hr0_lt : r0 < d := Nat.mod_lt _ (by omega)
      have hge2 : 2 ≤ cnt r0 := by
        have h := listSum_ge_two_of_ne List.nodup_range (List.mem_range.mpr hi) (List.mem_range.mpr hj) heq
          (f := fun t => if g t == r0 then 1 else 0)
        have hgi : g i = r0 := rfl
        have hgj : g j = r0 := hmod.symm
        rw [hgi, hgj] at h; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
      have hlb : d + 1 ≤ listSum (List.range d) cnt := by
        have h1 : listSum (List.range d) (fun r => if r == r0 then 2 else 1) ≤ listSum (List.range d) cnt :=
          listSum_le_congr (fun r hr => by
            have hrlt := List.mem_range.mp hr
            by_cases hrr0 : r = r0
            · subst hrr0; simp [hge2]
            · simp [beq_false_of_ne hrr0, hge1 r hrlt])
        have h2 : listSum (List.range d) (fun r => if r == r0 then 2 else 1) = d + 1 := by
          have hc : listSum (List.range d) (fun r => if r == r0 then 2 else 1) =
              listSum (List.range d) (fun r => (if r == r0 then 1 else 0) + 1) :=
            listSum_congr (fun r _ => by cases (r == r0) <;> rfl)
          rw [hc, listSum_add, listSum_const, List.length_range, Nat.mul_one]
          have h1pt : listSum (List.range d) (fun r => if r == r0 then 1 else 0) = 1 :=
            listSum_range_beq_val d r0 1 hr0_lt
          omega
        omega
      omega
  -- (c) Divisibility: for `i < j < L`, `(j - i) ∣ (f i - f j)`!
  have hdvd : ∀ i j, i < j → j < L → (j - i) ∣ (f i - f j) := by
    intro i j hij hjL
    let d := j - i
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    -- Compare `[i, i + d)` and `[i + 1, i + 1 + d)`: `x i % d` must occur in `[i + 1, i + 1 + d)`!
    obtain ⟨q, hq, hqmod⟩ := hsurj_d (i + 1) d hd1 (by dsimp [d]; omega) (x i % d) (Nat.mod_lt _ (by omega))
    -- If `q < d - 1`, then `i + 1 + q = i + (q + 1)` with `0 < q + 1 < d`, contradicting `hdist_d i d`!
    have hq_last : q = d - 1 := by
      by_cases hlt : q + 1 < d
      · exfalso
        have h0 := hdist_d i d hd1 (by dsimp [d]; omega) 0 (q + 1) (by omega) hlt
          (by rw [show i + (q + 1) = (i + 1) + q by omega, hqmod, Nat.add_zero])
        omega
      · omega
    have hmod_ij : x j % d = x i % d := by
      rw [hq_last] at hqmod
      rwa [show i + 1 + (d - 1) = j by dsimp [d]; omega] at hqmod
    -- `x j + (f i - f j) = x i + d * p`!
    have hfi_ge : f j ≤ f i := hdec i j (by omega) hjL
    have heq_x : x j + (f i - f j) = x i + d * p := by
      dsimp only [x]
      have hmul : (start + j) * p = (start + i) * p + d * p := by
        rw [show start + j = (start + i) + d by dsimp [d]; omega, Nat.add_mul]
      omega
    have hmod0 : (f i - f j) % d = 0 := by
      have h1 : (x j + (f i - f j)) % d = (x i + d * p) % d := congrArg (· % d) heq_x
      rw [Nat.add_mul_mod_self_left] at h1
      have h2 : (x j + (f i - f j)) % d = (x j % d + (f i - f j)) % d := (Nat.mod_add_mod _ _ _).symm
      rw [h2, hmod_ij] at h1
      have h3 : (x i % d + (f i - f j)) % d = (x i % d + (f i - f j) % d) % d := by rw [Nat.add_mod_mod]
      rw [h3] at h1
      have hxi_lt := Nat.mod_lt (x i) (by omega : 0 < d)
      have hsub_lt := Nat.mod_lt (f i - f j) (by omega : 0 < d)
      by_cases hlt : x i % d + (f i - f j) % d < d
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hsub : (x i % d + (f i - f j) % d) % d = x i % d + (f i - f j) % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1; omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  exact ⟨hdec, hdist_d, hdvd⟩

/-! ### Part 3: Constant Run Theorem (`lem:constant`) for All Primes `p ≥ 29` -/

/-- Layer-cake bound: if `n` positive integers `a 0, ..., a (n - 1)` each occur at most twice,
    then `4 * ∑_{i < n} a i ≥ (n + 1) * n`. -/
private theorem sum_ge_of_mult_le_two (n : Nat) (a : Nat → Nat)
    (hpos : ∀ i < n, 1 ≤ a i)
    (hmult : ∀ v : Nat, listSum (List.range n) (fun i => if a i == v then 1 else 0) ≤ 2) :
    (n + 1) * n ≤ 4 * listSum (List.range n) a := by
  -- For every `m ≥ 1`, at most `2 * (m - 1)` indices have `a i < m`!
  have hge_m : ∀ m : Nat, 1 ≤ m →
      n ≤ listSum (List.range n) (fun i => if m ≤ a i then 1 else 0) + 2 * (m - 1) := by
    intro m hm
    have hsplit : listSum (List.range n) (fun i => if m ≤ a i then 1 else 0) +
        listSum (List.range n) (fun i => if a i < m then 1 else 0) = n := by
      rw [← listSum_add]
      have hc : listSum (List.range n) (fun i => (if m ≤ a i then 1 else 0) + (if a i < m then 1 else 0)) =
          listSum (List.range n) (fun _ => 1) :=
        listSum_congr (fun i _ => by by_cases h : m ≤ a i <;> simp [h, show ¬ (a i < m) ↔ m ≤ a i by omega])
      rw [hc, listSum_const, List.length_range, Nat.mul_one]
    have hlt_le : listSum (List.range n) (fun i => if a i < m then 1 else 0) ≤ 2 * (m - 1) := by
      have hdecomp : listSum (List.range n) (fun i => if a i < m then 1 else 0) =
          listSum (List.range (m - 1)) (fun v0 => listSum (List.range n) (fun i => if a i == v0 + 1 then 1 else 0)) := by
        rw [listSum_range_swap]
        apply listSum_congr; intro i hi
        have hilt := List.mem_range.mp hi
        have hai1 := hpos i hilt
        by_cases hlt : a i < m
        · simp only [hlt, ↓reduceIte]
          have hcon : listSum (List.range (m - 1)) (fun v0 => if (a i == v0 + 1) = true then 1 else 0) =
              listSum (List.range (m - 1)) (fun v0 => if (a i - 1 == v0) = true then 1 else 0) :=
            listSum_congr (fun v0 _ => by
              by_cases h : a i - 1 = v0
              · have heq : a i = v0 + 1 := by omega
                simp [heq]
              · have hne : a i ≠ v0 + 1 := by omega
                simp [beq_false_of_ne h, beq_false_of_ne hne])
          rw [hcon, listSum_range_beq_left (m - 1) (a i - 1) (by omega)]
        · simp only [hlt, ↓reduceIte]
          symm
          rw [listSum_congr (g := fun _ => 0) (fun v0 hv => by
            have := List.mem_range.mp hv
            simp [beq_false_of_ne (by omega : a i ≠ v0 + 1)]), listSum_const, Nat.mul_zero]
      rw [hdecomp]
      have hle2 := listSum_le_congr (l := List.range (m - 1)) (fun v0 _ => hmult (v0 + 1))
      rw [listSum_const, List.length_range] at hle2; omega
    omega
  -- Sum over `m = 1 .. K` where `K = (n + 1) / 2`!
  let K := (n + 1) / 2
  have hlayer : ∀ i < n, listSum (List.range K) (fun m0 => if m0 + 1 ≤ a i then 1 else 0) ≤ a i := by
    intro i _
    have aux : ∀ r u, listSum (List.range r) (fun m0 => if m0 + 1 ≤ u then 1 else 0) ≤ u := by
      intro r u; induction r with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [listSum_range_succ]
        by_cases h : k + 1 ≤ u
        · have hle_k : listSum (List.range k) (fun m0 => if m0 + 1 ≤ u then 1 else 0) ≤ k := by
            have h1 := listSum_le_congr (l := List.range k)
              (f := fun m0 => if m0 + 1 ≤ u then 1 else 0) (g := fun _ => 1)
              (fun m0 _ => by split <;> decide)
            rw [listSum_const, List.length_range, Nat.mul_one] at h1; exact h1
          simp [h]; omega
        · simp [h]; exact ih
    exact aux K (a i)
  have hsum_ge : listSum (List.range K) (fun m0 => n - 2 * m0) ≤ listSum (List.range n) a := by
    have h1 : listSum (List.range K) (fun m0 => n - 2 * m0) ≤
        listSum (List.range K) (fun m0 => listSum (List.range n) (fun i => if m0 + 1 ≤ a i then 1 else 0)) :=
      listSum_le_congr (fun m0 _ => by
        have := hge_m (m0 + 1) (by omega)
        rw [Nat.add_sub_cancel] at this; omega)
    rw [listSum_range_swap] at h1
    exact Nat.le_trans h1 (listSum_le_congr (fun i hi => hlayer i (List.mem_range.mp hi)))
  -- Compute `4 * ∑_{m0 < K} (n - 2 * m0) ≥ (n + 1) * n`!
  have htri : ∀ r, 2 * listSum (List.range r) (fun m0 => m0) + r = r * r := by
    intro r; induction r with
    | zero => decide
    | succ k ih =>
      rw [listSum_range_succ, Nat.mul_add]
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
  have hsum_exact : listSum (List.range K) (fun m0 => n - 2 * m0) +
      2 * listSum (List.range K) (fun m0 => m0) = K * n := by
    have hmul : 2 * listSum (List.range K) (fun m0 => m0) = listSum (List.range K) (fun m0 => 2 * m0) := by
      clear hsum_ge hge_m hlayer
      induction K with
      | zero => rfl
      | succ k ih => rw [listSum_range_succ, listSum_range_succ, Nat.mul_add, ih]
    rw [hmul, ← listSum_add]
    have hc : listSum (List.range K) (fun m0 => (n - 2 * m0) + 2 * m0) = listSum (List.range K) (fun _ => n) :=
      listSum_congr (fun m0 hm0 => by have := List.mem_range.mp hm0; dsimp [K] at this; omega)
    rw [hc, listSum_const, List.length_range]
  have hK_tri := htri K
  -- `4 * S + 4 * K^2 = 4 * K * n + 4 * K ⇒ 4 * S ≥ (n + 1) * n` (check even/odd `n`)!
  have hS_ge : (n + 1) * n ≤ 4 * listSum (List.range K) (fun m0 => n - 2 * m0) := by
    have h4 : 4 * listSum (List.range K) (fun m0 => n - 2 * m0) + 4 * (K * K) = 4 * (K * n) + 4 * K := by omega
    have hmul2 : K * (2 * K) = 2 * (K * K) := by rw [← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc]
    have hsq2 : (2 * K) * (2 * K) = 4 * (K * K) := by rw [Nat.mul_assoc, hmul2]; omega
    -- Either `n = 2 * K` or `n = 2 * K - 1`!
    by_cases heven : n % 2 = 0
    · have hn2 : n = 2 * K := by dsimp [K]; omega
      rw [hn2] at h4 ⊢
      have h1 : (2 * K + 1) * (2 * K) = 4 * (K * K) + 2 * K := by
        rw [Nat.add_mul, Nat.one_mul, hsq2]
      have h2 : 4 * (K * (2 * K)) = 8 * (K * K) := by rw [hmul2]; omega
      omega
    · have hn1 : n + 1 = 2 * K := by dsimp [K]; omega
      have hK1 : 1 ≤ K := by dsimp [K]; omega
      have h1 : (n + 1) * n + 2 * K = 4 * (K * K) := by
        rw [hn1, show n = 2 * K - 1 by omega]
        have hm : 2 * K * (2 * K - 1) + 2 * K = 2 * K * (2 * K) := by
          have : 2 * K * ((2 * K - 1) + 1) = 2 * K * (2 * K - 1) + 2 * K := Nat.mul_succ _ _
          rw [show 2 * K - 1 + 1 = 2 * K by omega] at this; omega
        omega
      have h2 : 4 * (K * n) + 4 * K = 8 * (K * K) := by
        have hm : K * n + K = K * (n + 1) := (Nat.mul_succ K n).symm
        rw [hn1, hmul2] at hm
        omega
      omega
  omega

/-- Auxiliary multiplicity bound for the large-gap case `L < g = p - 2 * m ≤ p - 1`:
    at most 2 adjacent pairs in the singleton run can share the same drop `2 * m`. -/
private theorem mult_le_two_of_large_gap {p off N start L m : Nat} {H : Nat → Bool}
    (hp2 : 2 ≤ p) (htr : IsAPTransversal p N H) (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N) (hsub : start + L ≤ p - 1)
    (hsing : ∀ i < L, blockCount H p off (start + i) = 1)
    (hstrict : ∀ i, i + 1 < L → uniqueOffset H p off (start + (i + 1)) < uniqueOffset H p off (start + i))
    (hδ_even : ∀ i < L - 1, (uniqueOffset H p off (start + i) - uniqueOffset H p off (start + (i + 1))) % 2 = 0)
    (hm_lt : 2 * m < p) (hg_gt : L < p - 2 * m) (hg_le : p - 2 * m ≤ p - 1) :
    listSum (List.range (L - 1))
      (fun i => if ((uniqueOffset H p off (start + i) - uniqueOffset H p off (start + (i + 1))) / 2 == m) = true then 1 else 0) ≤ 2 := by
  let f : Nat → Nat := fun i => uniqueOffset H p off (start + i)
  let x : Nat → Nat := fun i => off + (start + i) * p + f i
  let δ : Nat → Nat := fun i => f i - f (i + 1)
  let halfδ : Nat → Nat := fun i => δ i / 2
  let g := p - 2 * m
  have hg1 : 1 ≤ g := by dsimp [g]; omega
  have hf_spec : ∀ i < L, 1 ≤ f i ∧ f i ≤ p ∧ H (x i) = true ∧
      ∀ r, 1 ≤ r → r ≤ p → H (off + (start + i) * p + r) = true → r = f i :=
    fun i hi => uniqueOffset_spec (hsing i hi)
  let w := if start + g ≤ p - 1 then start else p - 1 - g
  have hw_sub : w + g ≤ p - 1 := by dsimp [w]; split <;> omega
  have hw_cov : w ≤ start ∧ start + L ≤ w + g := by dsimp [w]; split <;> omega
  have hwin_sum : blocksSum H p off w g ≤ g + 2 :=
    blocksSum_le_window_plus_two hp2 htr hsize hN hw_sub
  let W0 := off + 1 + w * p
  let segCnt (r : Nat) : Nat :=
    listSum (List.range (g * p)) (fun t => if (H (W0 + t) && ((W0 + t) % g == r)) = true then 1 else 0)
  have hseg_tot : listSum (List.range g) segCnt = blocksSum H p off w g := by
    rw [blocksSum_eq_countSeg]; unfold segCnt countSeg; rw [listSum_range_swap]
    apply listSum_congr; intro t _
    cases hHt : H (W0 + t) with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      symm; rw [listSum_const, Nat.mul_zero]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact listSum_range_beq_left g ((W0 + t) % g) (Nat.mod_lt _ (by omega))
  let badCnt (r : Nat) : Nat :=
    listSum (List.range (L - 1)) (fun i => if ((halfδ i == m) && (x (i + 1) % g == r)) = true then 1 else 0)
  have hbad_sum : listSum (List.range g) badCnt =
      listSum (List.range (L - 1)) (fun i => if (halfδ i == m) = true then 1 else 0) := by
    unfold badCnt; rw [listSum_range_swap]
    apply listSum_congr; intro i _
    cases hm_i : (halfδ i == m) with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      symm; rw [listSum_const, Nat.mul_zero]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact listSum_range_beq_left g (x (i + 1) % g) (Nat.mod_lt _ (by omega))
  have hx_strict : ∀ a b, a < b → b < L → x a < x b := by
    intro a b hab hbL
    have hfa := (hf_spec a (by omega)).2.1
    have hfb := (hf_spec b hbL).1
    have hmul : (start + a + 1) * p ≤ (start + b) * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.succ_mul] at hmul
    dsimp [x]; omega
  have hx_in_win : ∀ k < L, W0 ≤ x k ∧ x k < W0 + g * p := by
    intro k hk
    have hfk := hf_spec k hk
    have h1 : w * p ≤ (start + k) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (start + k + 1) * p ≤ (w + g) * p := Nat.mul_le_mul_right p (by omega)
    have h2a : (start + k + 1) * p = (start + k) * p + p := Nat.succ_mul _ _
    have h2b : (w + g) * p = w * p + g * p := Nat.add_mul w g p
    dsimp [W0, x]; omega
  have hgen : ∀ (dom l : List Nat) (Q : Nat → Bool), l.Nodup → (∀ z ∈ l, z ∈ dom ∧ Q z = true) →
      l.length ≤ listSum dom (fun z => if Q z = true then 1 else 0) := by
    intro dom l Q hnd hall
    induction l generalizing dom with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
      obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨ha_dom, ha_Q⟩ := hall a (List.mem_cons_self ..)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ha_dom
      have hrec := ih (u ++ v) hnd' (fun y hy => by
        obtain ⟨hy_uv, hy_Q⟩ := hall y (List.mem_cons_of_mem a hy)
        refine ⟨?_, hy_Q⟩
        rcases List.mem_append.mp hy_uv with hu | hav
        · exact List.mem_append.mpr (Or.inl hu)
        · rcases List.mem_cons.mp hav with rfl | hv
          · exact absurd hy ha_not
          · exact List.mem_append.mpr (Or.inr hv))
      rw [listSum_append, listSum_cons, ha_Q]
      rw [listSum_append] at hrec
      simp only [List.length_cons, ↓reduceIte]; omega
  have hbad_le_seg : ∀ r < g, badCnt r + 1 ≤ segCnt r := by
    intro r hr
    have hseg1 : 1 ≤ segCnt r := by
      have hleN : off + (w + g) * p ≤ N := by
        have : (w + g) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hw_sub
        omega
      obtain ⟨y, hy1, hy2, hymod, hHy⟩ := blocks_hit_every_residue_mod_d (k0 := w) (by omega) hg1 htr hleN r hr
      have ht_lt : y - W0 < g * p := by
        have : (w + g) * p = w * p + g * p := Nat.add_mul w g p
        dsimp [W0]; omega
      have hge := listSum_ge_of_mem (f := fun t => if (H (W0 + t) && ((W0 + t) % g == r)) = true then 1 else 0)
        (List.mem_range.mpr ht_lt)
      have heq : W0 + (y - W0) = y := by dsimp [W0]; omega
      rw [heq, hHy, hymod] at hge
      simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at hge; exact hge
    by_cases hb0 : badCnt r = 0
    · omega
    · let P : Nat → Bool := fun i => (halfδ i == m) && (x (i + 1) % g == r)
      have hex : ∃ i0 < L - 1, P i0 = true ∧ ∀ j < i0, P j = false := by
        -- Induct on `k` to find the smallest index `< L - 1` satisfying `P`!
        have hpos : 0 < badCnt r := by omega
        obtain ⟨i1, hi1_mem, hi1_pos⟩ := exists_of_listSum_pos hpos
        have hi1_P : P i1 = true := by
          cases hq : P i1 with
          | true => rfl
          | false => rw [show ((halfδ i1 == m) && (x (i1 + 1) % g == r)) = false from hq] at hi1_pos; simp at hi1_pos
        have hfind_min : ∀ n, (∃ i < n, P i = true) → ∃ i0 < n, P i0 = true ∧ ∀ j < i0, P j = false := by
          intro n; induction n with
          | zero => rintro ⟨i, hi, _⟩; omega
          | succ k ih =>
            rintro ⟨i, hi, hPi⟩
            by_cases hprev : ∃ j < k, P j = true
            · obtain ⟨i0, hi0, hP0, hmin⟩ := ih hprev
              exact ⟨i0, by omega, hP0, hmin⟩
            · have hik : i = k := by
                by_cases hlt : i < k
                · exact absurd ⟨i, hlt, hPi⟩ hprev
                · omega
              subst i
              refine ⟨k, Nat.lt_succ_self k, hPi, fun j hj => ?_⟩
              cases hPj : P j with
              | false => rfl
              | true => exact absurd ⟨j, hj, hPj⟩ hprev
        exact hfind_min (L - 1) ⟨i1, List.mem_range.mp hi1_mem, hi1_P⟩
      obtain ⟨i0, hi0_lt, hi0_P, hi0_min⟩ := hex
      have hi0_pair : halfδ i0 = m ∧ x (i0 + 1) % g = r := by
        simpa [P, Bool.and_eq_true, beq_iff_eq] using hi0_P
      let goodIs := (List.range (L - 1)).filter P
      let ts := (x i0 - W0) :: goodIs.map (fun i => x (i + 1) - W0)
      have hts_nd : ts.Nodup := by
        apply List.nodup_cons.mpr
        constructor
        · intro hmem
          obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem
          have ⟨hi_r, hi_P⟩ := List.mem_filter.mp hi_mem
          have hi_lt := List.mem_range.mp hi_r
          have hi_ge : i0 ≤ i := by
            by_cases hlt : i < i0
            · have := hi0_min i hlt; rw [hi_P] at this; exact absurd this (by decide)
            · omega
          have hlt_x := hx_strict i0 (i + 1) (by omega) (by omega)
          have h1 := (hx_in_win i0 (by omega)).1
          have h2 := (hx_in_win (i + 1) (by omega)).1
          omega
        · have hgood_nd : goodIs.Nodup := by
            have aux : ∀ (l : List Nat), l.Nodup → (l.filter P).Nodup := by
              intro l hnd; induction l with
              | nil => simp
              | cons y ys ih =>
                obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
                rw [List.filter_cons]; split
                · exact List.nodup_cons.mpr ⟨fun h => hy (List.mem_filter.mp h).1, ih hys⟩
                · exact ih hys
            exact aux _ List.nodup_range
          have hmap_nd : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < L - 1) →
              (l.map (fun i => x (i + 1) - W0)).Nodup := by
            intro l hnd hlt; induction l with
            | nil => simp
            | cons y ys ih =>
              obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, ih hys (fun z hz => hlt z (List.mem_cons_of_mem y hz))⟩
              obtain ⟨z, hz, heq⟩ := List.mem_map.mp hmem
              have hylt := hlt y (List.mem_cons_self ..)
              have hzlt := hlt z (List.mem_cons_of_mem y hz)
              have hy1 := (hx_in_win (y + 1) (by omega)).1
              have hz1 := (hx_in_win (z + 1) (by omega)).1
              have hxe : x (y + 1) = x (z + 1) := by omega
              by_cases hyz : y = z
              · subst hyz; exact hy hz
              · by_cases hlt' : y < z
                · have := hx_strict (y + 1) (z + 1) (by omega) (by omega); omega
                · have := hx_strict (z + 1) (y + 1) (by omega) (by omega); omega
          exact hmap_nd goodIs hgood_nd (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
      have hts_ok : ∀ t ∈ ts, t < g * p ∧ (H (W0 + t) && ((W0 + t) % g == r)) = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hmap
        · have ⟨hw1, hw2⟩ := hx_in_win i0 (by omega)
          have hgap0 : x (i0 + 1) = x i0 + g := by
            have hev := hδ_even i0 hi0_lt
            have hδi : δ i0 = 2 * m := by dsimp [halfδ, δ, f] at *; omega
            have h1 : (start + (i0 + 1)) * p = (start + i0) * p + p := by
              rw [show start + (i0 + 1) = start + i0 + 1 by omega, Nat.succ_mul]
            have h2 := hstrict i0 (by omega)
            dsimp [x, g, δ, f] at *; omega
          have hmod0 : x i0 % g = r := by rw [← hi0_pair.2, hgap0, Nat.add_mod_right]
          have heq : W0 + (x i0 - W0) = x i0 := by omega
          refine ⟨by omega, ?_⟩
          rw [heq, (hf_spec i0 (by omega)).2.2.1, hmod0]; simp
        · obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hmap
          have ⟨hi_r, hi_P⟩ := List.mem_filter.mp hi_mem
          have hi_lt := List.mem_range.mp hi_r
          simp only [P, Bool.and_eq_true, beq_iff_eq] at hi_P
          have ⟨hw1, hw2⟩ := hx_in_win (i + 1) (by omega)
          have heq : W0 + (x (i + 1) - W0) = x (i + 1) := by omega
          refine ⟨by omega, ?_⟩
          rw [heq, (hf_spec (i + 1) (by omega)).2.2.1, hi_P.2]; simp
      have hlen_le : ts.length ≤ segCnt r :=
        hgen (List.range (g * p)) ts (fun t => H (W0 + t) && ((W0 + t) % g == r)) hts_nd
          (fun t ht => ⟨List.mem_range.mpr (hts_ok t ht).1, (hts_ok t ht).2⟩)
      have hgood_len : goodIs.length = badCnt r := by
        have aux : ∀ (l : List Nat), (l.filter P).length = listSum l (fun i => if P i = true then 1 else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons y ys ih => rw [List.filter_cons, listSum_cons]; cases P y <;> simp [ih] <;> omega
        exact aux (List.range (L - 1))
      have hts_len : ts.length = badCnt r + 1 := by dsimp [ts]; simp [hgood_len]
      omega
  have hsum_le : listSum (List.range g) (fun r => badCnt r + 1) ≤ listSum (List.range g) segCnt :=
    listSum_le_congr (fun r hr => hbad_le_seg r (List.mem_range.mp hr))
  rw [listSum_add, listSum_const, List.length_range, Nat.mul_one, hbad_sum, hseg_tot] at hsum_le
  change listSum (List.range (L - 1)) (fun i => if (halfδ i == m) = true then 1 else 0) ≤ 2
  omega

/-- **Lemma 3.2 (`lem:constant`):** For every prime `p ≥ 29`, the offsets on any singleton run
    of length `L` with `3 * L ≥ p - 3` are CONSTANT (`f i = f 0` for all `i < L`). -/
theorem singleton_run_constant {p off N start L : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp29 : 29 ≤ p)
    (htr : IsAPTransversal p N H)
    (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N)
    (hsub : start + L ≤ p - 1)
    (hL : p - 3 ≤ 3 * L)
    (hsing : ∀ i < L, blockCount H p off (start + i) = 1) :
    ∀ i < L, uniqueOffset H p off (start + i) = uniqueOffset H p off start := by
  let f : Nat → Nat := fun i => uniqueOffset H p off (start + i)
  let x : Nat → Nat := fun i => off + (start + i) * p + f i
  have hL9 : 9 ≤ L := by omega
  have hN_run : off + (start + L) * p ≤ N := by
    have : (start + L) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hsub
    omega
  have ⟨hdec, hdist, hdvd⟩ := singleton_run_local (by omega) htr hN_run hsing
  change ∀ i j, i ≤ j → j < L → f j ≤ f i at hdec
  change ∀ a d, 1 ≤ d → a + d ≤ L → ∀ i j, i < d → j < d → x (a + i) % d = x (a + j) % d → i = j at hdist
  change ∀ i j, i < j → j < L → (j - i) ∣ (f i - f j) at hdvd
  have hf_spec : ∀ i < L, 1 ≤ f i ∧ f i ≤ p ∧ H (x i) = true ∧
      ∀ r, 1 ≤ r → r ≤ p → H (off + (start + i) * p + r) = true → r = f i :=
    fun i hi => uniqueOffset_spec (hsing i hi)
  have hT_le : f 0 - f (L - 1) ≤ p - 1 := by
    have h1 := (hf_spec 0 (by omega)).2.1
    have h2 := (hf_spec (L - 1) (by omega)).1
    omega
  -- Prove `f 0 = f (L - 1)` by contradiction; monotonicity then forces `f i = f 0` for all `i < L`!
  have hconst_ends : f 0 = f (L - 1) := by
    by_cases heq : f 0 = f (L - 1)
    · exact heq
    · exfalso
      let T := f 0 - f (L - 1)
      have hT_pos : 1 ≤ T := by have := hdec 0 (L - 1) (by omega) (by omega); dsimp [T]; omega
      -- Show `L * (L - 2) ≤ 2 * T` in both cases!
      have h2T : L * (L - 2) ≤ 2 * T := by
        by_cases hflat : ∃ i, i + 1 < L ∧ f i = f (i + 1)
        · -- Case 1: some adjacent pair has `f i = f (i + 1)`.
          obtain ⟨i, hi, hfi⟩ := hflat
          have hcop_consec : ∀ k : Nat, Nat.gcd k (k + 1) = 1 := by
            intro k
            have h1 : Nat.gcd k (k + 1) ∣ 1 := by
              have ha := Nat.gcd_dvd_left k (k + 1)
              have hb := Nat.gcd_dvd_right k (k + 1)
              exact (Nat.dvd_add_right ha).mp hb
            exact Nat.eq_one_of_dvd_one h1
          have hmul_dvd : ∀ k m : Nat, k ∣ m → (k + 1) ∣ m → k * (k + 1) ∣ m := fun k m h1 h2 =>
            Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop_consec k) h1 h2
          by_cases hleft : f 0 = f i
          · -- `f 0 = f 1`, so `(L - 1) ∣ T` and `(L - 2) ∣ T`!
            have hf1 : f 1 = f 0 := by
              have h1 := hdec 0 1 (by omega) (by omega)
              have h2 := hdec 1 (i + 1) (by omega) hi
              omega
            have hd1 : (L - 1) ∣ T := by simpa [T] using hdvd 0 (L - 1) (by omega) (by omega)
            have hd2 : (L - 2) ∣ T := by
              have := hdvd 1 (L - 1) (by omega) (by omega)
              rw [hf1, show L - 1 - 1 = L - 2 by omega] at this; exact this
            have hdprod : (L - 2) * (L - 1) ∣ T := by
              have := hmul_dvd (L - 2) T hd2 (by rwa [show L - 2 + 1 = L - 1 by omega])
              rwa [show L - 2 + 1 = L - 1 by omega] at this
            have hge := Nat.le_of_dvd hT_pos hdprod
            have hcmp : L * (L - 2) ≤ 2 * ((L - 2) * (L - 1)) := by
              have h1 : L ≤ 2 * (L - 1) := by omega
              have h2 := Nat.mul_le_mul_left (L - 2) h1
              rw [Nat.mul_comm (L - 2) L] at h2
              rw [← Nat.mul_assoc, Nat.mul_comm (L - 2) 2, Nat.mul_assoc] at h2
              exact h2
            omega
          · by_cases hright : f (i + 1) = f (L - 1)
            · -- `f (L - 2) = f (L - 1)`, so `(L - 1) ∣ T` and `(L - 2) ∣ T`!
              have hfL2 : f (L - 2) = f (L - 1) := by
                have h1 := hdec i (L - 2) (by omega) (by omega)
                have h2 := hdec (L - 2) (L - 1) (by omega) (by omega)
                omega
              have hd1 : (L - 1) ∣ T := by simpa [T] using hdvd 0 (L - 1) (by omega) (by omega)
              have hd2 : (L - 2) ∣ T := by
                have := hdvd 0 (L - 2) (by omega) (by omega)
                rw [hfL2, Nat.sub_zero] at this; exact this
              have hdprod : (L - 2) * (L - 1) ∣ T := by
                have := hmul_dvd (L - 2) T hd2 (by rwa [show L - 2 + 1 = L - 1 by omega])
                rwa [show L - 2 + 1 = L - 1 by omega] at this
              have hge := Nat.le_of_dvd hT_pos hdprod
              have hcmp : L * (L - 2) ≤ 2 * ((L - 2) * (L - 1)) := by
                have h1 : L ≤ 2 * (L - 1) := by omega
                have h2 := Nat.mul_le_mul_left (L - 2) h1
                rw [Nat.mul_comm (L - 2) L] at h2
                rw [← Nat.mul_assoc, Nat.mul_comm (L - 2) 2, Nat.mul_assoc] at h2
                exact h2
              omega
            · -- Strictly interior equal pair (`0 < i` and `i + 1 < L - 1`)!
              have hi_pos : 1 ≤ i := by
                by_cases h0 : i = 0
                · subst h0; exact absurd rfl hleft
                · omega
              have hi_lt : i + 1 < L - 1 := by
                by_cases hlast : i + 1 = L - 1
                · rw [hlast] at hright; exact absurd rfl hright
                · omega
              let a := i
              let b := L - 2 - i
              have ha_drop : 1 ≤ f 0 - f i := by have := hdec 0 i (by omega) (by omega); omega
              have hb_drop : 1 ≤ f (i + 1) - f (L - 1) := by have := hdec (i + 1) (L - 1) (by omega) (by omega); omega
              have ha_ge : a * (a + 1) ≤ f 0 - f i := by
                have h1 : a ∣ (f 0 - f i) := by simpa [a] using hdvd 0 i (by omega) (by omega)
                have h2 : (a + 1) ∣ (f 0 - f i) := by
                  have := hdvd 0 (i + 1) (by omega) hi
                  rwa [← hfi, Nat.sub_zero] at this
                exact Nat.le_of_dvd ha_drop (hmul_dvd a _ h1 h2)
              have hb_ge : b * (b + 1) ≤ f (i + 1) - f (L - 1) := by
                have h1 : b ∣ (f (i + 1) - f (L - 1)) := by
                  have := hdvd (i + 1) (L - 1) (by omega) (by omega)
                  rwa [show L - 1 - (i + 1) = b by dsimp [b]; omega] at this
                have h2 : (b + 1) ∣ (f (i + 1) - f (L - 1)) := by
                  have := hdvd i (L - 1) (by omega) (by omega)
                  rwa [hfi, show L - 1 - i = b + 1 by dsimp [b]; omega] at this
                exact Nat.le_of_dvd hb_drop (hmul_dvd b _ h1 h2)
              have hT_eq : T = (f 0 - f i) + (f (i + 1) - f (L - 1)) := by
                have h1 := hdec 0 i (by omega) (by omega)
                have h2 := hdec (i + 1) (L - 1) (by omega) (by omega)
                dsimp [T]; omega
              -- `2 * (a*(a+1) + b*(b+1)) ≥ (a + b) * (a + b + 2) = (L - 2) * L`!
              have halg : (a + b) * (a + b + 2) ≤ 2 * (a * (a + 1) + b * (b + 1)) := by
                have hexpL : (a + b) * (a + b + 2) = a * a + b * b + 2 * (a * b) + 2 * a + 2 * b := by
                  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
                  omega
                have hexpR : 2 * (a * (a + 1) + b * (b + 1)) = 2 * (a * a) + 2 * (b * b) + 2 * a + 2 * b := by
                  rw [Nat.mul_add 2, Nat.mul_add a, Nat.mul_add b, Nat.mul_one, Nat.mul_one,
                      Nat.mul_add 2, Nat.mul_add 2]; omega
                have hsq : 2 * (a * b) ≤ a * a + b * b := by
                  by_cases hab : a ≤ b
                  · have h1 : (b - a) * (b - a) + 2 * (a * b) = a * a + b * b := by
                      have hba : a + (b - a) = b := by omega
                      have hsqb : b * b = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
                        conv => lhs; rw [← hba]
                        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (b - a) a]; omega
                      have hmul : a * b = a * a + a * (b - a) := by
                        conv => lhs; rw [← hba]
                        rw [Nat.mul_add]
                      omega
                    omega
                  · have h1 : (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
                      have hab' : b + (a - b) = a := by omega
                      have hsqa : a * a = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
                        conv => lhs; rw [← hab']
                        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (a - b) b]; omega
                      have hmul : a * b = b * b + b * (a - b) := by
                        conv => lhs; rw [Nat.mul_comm, ← hab']
                        rw [Nat.mul_add]
                      omega
                    omega
                omega
              have habL : a + b = L - 2 := by dsimp [a, b]; omega
              rw [habL, show L - 2 + 2 = L by omega, Nat.mul_comm] at halg
              omega
        · -- Case 2: EVERY adjacent drop `δ i = f i - f (i + 1)` is strictly positive!
          have hstrict : ∀ i, i + 1 < L → f (i + 1) < f i := by
            intro i hi
            have hle := hdec i (i + 1) (by omega) hi
            by_cases he : f i = f (i + 1)
            · exact absurd ⟨i, hi, he⟩ hflat
            · omega
          have hp_odd : p % 2 = 1 := by
            by_cases hm : p % 2 = 0
            · exfalso; rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
            · omega
          let δ : Nat → Nat := fun i => f i - f (i + 1)
          have hδ_even : ∀ i < L - 1, δ i % 2 = 0 ∧ 2 ≤ δ i := by
            intro i hi
            have hpos := hstrict i (by omega)
            have hne2 : x (i + 0) % 2 ≠ x (i + 1) % 2 := by
              intro h; exact absurd (hdist i 2 (by decide) (by omega) 0 1 (by decide) (by decide) h) (by decide)
            rw [Nat.add_zero] at hne2
            have hgap : x (i + 1) + δ i = x i + p := by
              dsimp only [x, δ]
              have : (start + (i + 1)) * p = (start + i) * p + p := by
                rw [show start + (i + 1) = start + i + 1 by omega, Nat.succ_mul]
              omega
            have hmod : (x (i + 1) + δ i) % 2 = (x i + p) % 2 := congrArg (· % 2) hgap
            have hδ0 : δ i % 2 = 0 := by omega
            exact ⟨hδ0, by dsimp [δ] at hδ0 ⊢; omega⟩
          -- Prove each drop value `v = 2 * m` (`m ≥ 1`) occurs at most TWICE among `i < L - 1`!
          let halfδ : Nat → Nat := fun i => δ i / 2
          have hhalf_pos : ∀ i < L - 1, 1 ≤ halfδ i := fun i hi => by
            have := (hδ_even i hi).2; dsimp [halfδ]; omega
          have hmult : ∀ m : Nat, listSum (List.range (L - 1)) (fun i => if halfδ i == m then 1 else 0) ≤ 2 := by
            intro m
            by_cases hm0 : m = 0
            · subst hm0
              have h0 : listSum (List.range (L - 1)) (fun i => if halfδ i == 0 then 1 else 0) = 0 := by
                rw [listSum_congr (g := fun _ => 0) (fun i hi => by
                  have := hhalf_pos i (List.mem_range.mp hi)
                  simp [beq_false_of_ne (by omega : halfδ i ≠ 0)]), listSum_const, Nat.mul_zero]
              omega
            · by_cases h2m_ge : p ≤ 2 * m
              · -- `δ i ≤ p - 1`, so `halfδ i = m` NEVER occurs!
                have h0 : listSum (List.range (L - 1)) (fun i => if halfδ i == m then 1 else 0) = 0 := by
                  rw [listSum_congr (g := fun _ => 0) (fun i hi => by
                    have hilt := List.mem_range.mp hi
                    have hle : δ i ≤ p - 1 := by
                      have h1 := (hf_spec i (by omega)).2.1
                      have h2 := (hf_spec (i + 1) (by omega)).1
                      dsimp [δ]; omega
                    simp [beq_false_of_ne (by dsimp [halfδ]; omega : halfδ i ≠ m)]), listSum_const, Nat.mul_zero]
                omega
              · let g := p - 2 * m
                have hg1 : 1 ≤ g := by dsimp [g]; omega
                have hgp : g ≤ p - 1 := by dsimp [g]; omega
                -- If `g = 1`, `δ i = p - 1` contradicts `L ≥ 9` (`T ≤ p - 1`)!
                by_cases hg_eq1 : g = 1
                · have h0 : listSum (List.range (L - 1)) (fun i => if halfδ i == m then 1 else 0) = 0 := by
                    rw [listSum_congr (g := fun _ => 0) (fun i hi => by
                      have hilt := List.mem_range.mp hi
                      have hne : halfδ i ≠ m := by
                        intro hm_eq
                        have hδi : δ i = p - 1 := by
                          have hev := (hδ_even i hilt).1; dsimp [halfδ, g] at *; omega
                        -- Pick another index `j ≠ i` in `[0, L - 1)`!
                        have hT_big : p ≤ T := by
                          by_cases hi0 : i = 0
                          · subst hi0
                            have h1 := hstrict 1 (by omega)
                            have h2 := hdec 2 (L - 1) (by omega) (by omega)
                            dsimp [T, δ] at *; omega
                          · have h1 := hstrict 0 (by omega)
                            have h2 := hdec 1 i (by omega) (by omega)
                            have h3 := hdec (i + 1) (L - 1) (by omega) (by omega)
                            dsimp [T, δ] at *; omega
                        omega
                      simp [beq_false_of_ne hne]), listSum_const, Nat.mul_zero]
                  omega
                · by_cases hg_leL : g ≤ L
                  · -- `2 ≤ g ≤ L`: impossible by `hdist` on a `g`-block subrun!
                    have h0 : listSum (List.range (L - 1)) (fun i => if halfδ i == m then 1 else 0) = 0 := by
                      rw [listSum_congr (g := fun _ => 0) (fun i hi => by
                        have hilt := List.mem_range.mp hi
                        have hne : halfδ i ≠ m := by
                          intro hm_eq
                          have hδi : δ i = 2 * m := by have := (hδ_even i hilt).1; dsimp [halfδ] at *; omega
                          have hgap : x (i + 1) = x i + g := by
                            dsimp only [x, g]
                            have h1 : (start + (i + 1)) * p = (start + i) * p + p := by
                              rw [show start + (i + 1) = start + i + 1 by omega, Nat.succ_mul]
                            have h2 := hstrict i (by omega)
                            dsimp only [δ] at hδi; omega
                          let a0 := if i + g ≤ L then i else L - g
                          have ha0_le : a0 + g ≤ L := by dsimp [a0]; split <;> omega
                          have hi_in : a0 ≤ i ∧ i + 1 < a0 + g := by dsimp [a0]; split <;> omega
                          have hmod_eq : x (a0 + (i - a0)) % g = x (a0 + (i - a0 + 1)) % g := by
                            rw [show a0 + (i - a0) = i by omega, show a0 + (i - a0 + 1) = i + 1 by omega, hgap, Nat.add_mod_right]
                          have := hdist a0 g (by omega) ha0_le (i - a0) (i - a0 + 1) (by omega) (by omega) hmod_eq
                          omega
                        simp [beq_false_of_ne hne]), listSum_const, Nat.mul_zero]
                    omega
                  · exact mult_le_two_of_large_gap (by omega) htr hsize hN hsub hsing hstrict
                      (fun i hi => (hδ_even i hi).1) (by omega) (by dsimp [g] at *; omega) (by dsimp [g] at *; omega)
          -- Apply layer-cake theorem to `halfδ` (`n = L - 1`): `L * (L - 1) ≤ 4 * ∑ halfδ = 2 * T`!
          have hlayer := sum_ge_of_mult_le_two (L - 1) halfδ hhalf_pos hmult
          have htele : 2 * listSum (List.range (L - 1)) halfδ = T := by
            have h2h : 2 * listSum (List.range (L - 1)) halfδ = listSum (List.range (L - 1)) δ := by
              have hmul : ∀ (l : List Nat) (g : Nat → Nat), 2 * listSum l g = listSum l (fun i => 2 * g i) := by
                intro l g; induction l with
                | nil => rfl
                | cons y ys ih => rw [listSum_cons, listSum_cons, Nat.mul_add, ih]
              rw [hmul]
              exact listSum_congr (fun i hi => by
                have hev := (hδ_even i (List.mem_range.mp hi)).1; dsimp [halfδ]; omega)
            rw [h2h]
            have hsum_δ : ∀ k, k < L → listSum (List.range k) δ = f 0 - f k := by
              intro k hk; induction k with
              | zero => simp [listSum_nil]
              | succ r ih =>
                rw [listSum_range_succ, ih (by omega)]
                have h1 := hdec 0 r (by omega) (by omega)
                have h2 := hdec r (r + 1) (by omega) hk
                dsimp [δ]; omega
            exact hsum_δ (L - 1) (by omega)
          have hL_ge : L * (L - 2) ≤ L * (L - 1) := Nat.mul_le_mul_left L (by omega)
          rw [show L - 1 + 1 = L by omega] at hlayer
          omega
      -- Final arithmetic contradiction: `2 * (p - 1) ≤ 6 * L + 4 < 7 * L ≤ L * (L - 2) ≤ 2 * T ≤ 2 * (p - 1)`!
      have h7L : 7 * L ≤ L * (L - 2) := by
        rw [Nat.mul_comm L (L - 2)]; exact Nat.mul_le_mul_right L (by omega)
      omega
  intro i hi
  have h1 := hdec 0 i (by omega) hi
  have h2 := hdec i (L - 1) (by omega) (by omega)
  change f i = f 0
  omega

/-! ### Part 5: Extension of `singleton_run_constant` to ALL Primes `p ≥ 17` (`p = 17, 19, 23`) -/

/-- Exact recursive backtracker for reversed nondecreasing offset-difference lists
    `g = [0, g_1, ..., g_{L-1}]` (`g_i = f (L - 1 - i) - f (L - 1) < p`) satisfying
    `hdvd` (`(k - i) ∣ (g_k - g_i)`) and `hdist` (all `((L - 1 - r) * p + g_r) % d` distinct
    on every window of length `d ≤ L`), rejecting any nonconstant list outside the unique
    constant-step arithmetic families `(p = 17, L = 5, step = 4)` and `(p = 19, step = 2)`. -/
private def checkDvdStep (g : List Nat) (v : Nat) : Bool :=
  (List.range g.length).all (fun i =>
    let gi := g.getD i 0
    decide (gi ≤ v) && decide ((v - gi) % (g.length - i) = 0))

private def checkDistWindow (p L : Nat) (g : List Nat) : Bool :=
  (List.range (L - 1)).all (fun d0 =>
    let d := d0 + 2
    (List.range (L + 1 - d)).all (fun a =>
      (List.range d).all (fun i =>
        (List.range d).all (fun j =>
          if i < j then
            let xi := (L - 1 - (a + i)) * p + g.getD (a + i) 0
            let xj := (L - 1 - (a + j)) * p + g.getD (a + j) 0
            decide (xi % d ≠ xj % d)
          else true))))

private def isAllowedSmallRun (p L : Nat) (g : List Nat) : Bool :=
  decide (g.getD (L - 1) 0 = 0) ||
  (decide (p = 17 ∧ L = 5) && (List.range 5).all (fun i => decide (g.getD i 0 = 4 * i))) ||
  (decide (p = 19) && (List.range L).all (fun i => decide (g.getD i 0 = 2 * i)))

private def searchRevRuns (p L : Nat) : Nat → List Nat → Bool
  | 0, g => !checkDistWindow p L g || isAllowedSmallRun p L g
  | rem + 1, g =>
    let last := g.getD (g.length - 1) 0
    (List.range (p - last)).all (fun off =>
      let v := last + off
      if checkDvdStep g v then searchRevRuns p L rem (g ++ [v]) else true)

private theorem searchRevRuns_sound {p L : Nat} :
    ∀ (rem : Nat) (pref suf : List Nat),
      pref.length + rem = L →
      suf.length = rem →
      pref ≠ [] →
      (∀ i < (pref ++ suf).length, (pref ++ suf).getD i 0 < p) →
      (∀ i j, i < j → j < (pref ++ suf).length →
        (pref ++ suf).getD i 0 ≤ (pref ++ suf).getD j 0 ∧
        (j - i) ∣ ((pref ++ suf).getD j 0 - (pref ++ suf).getD i 0)) →
      searchRevRuns p L rem pref = true →
      checkDistWindow p L (pref ++ suf) = true →
      isAllowedSmallRun p L (pref ++ suf) = true := by
  intro rem
  induction rem with
  | zero =>
    intro pref suf _ hsuf _ _ _ hsr hdist
    cases suf with
    | nil =>
      rw [List.append_nil] at hdist ⊢
      simp only [searchRevRuns, hdist, Bool.not_true, Bool.false_or] at hsr
      exact hsr
    | cons _ _ => simp at hsuf
  | succ r ih =>
    intro pref suf hlen hsuf hne hlt hstep hsr hdist
    cases suf with
    | nil => simp at hsuf
    | cons v rest =>
      have hplen : 1 ≤ pref.length := by cases pref with | nil => exact absurd rfl hne | cons _ _ => simp
      have hget_left : ∀ i < pref.length, (pref ++ v :: rest).getD i 0 = pref.getD i 0 := fun i hi => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hget_v : (pref ++ v :: rest).getD pref.length 0 = v := by
        simp [List.getD_eq_getElem?_getD]
      have hlast_le : pref.getD (pref.length - 1) 0 ≤ v := by
        have h := (hstep (pref.length - 1) pref.length (by omega) (by simp)).1
        rw [hget_left (pref.length - 1) (by omega), hget_v] at h; exact h
      have hv_lt : v < p := by
        have h := hlt pref.length (by simp)
        rwa [hget_v] at h
      let last := pref.getD (pref.length - 1) 0
      have hoff_lt : v - last < p - last := by dsimp [last]; omega
      have hbranch := List.all_eq_true.mp hsr (v - last) (List.mem_range.mpr hoff_lt)
      have hv_eq : last + (v - last) = v := by dsimp [last]; omega
      have hchk : checkDvdStep pref v = true := by
        unfold checkDvdStep
        rw [List.all_eq_true]; intro i hi
        have hilt := List.mem_range.mp hi
        have h := hstep i pref.length hilt (by simp)
        rw [hget_left i hilt, hget_v] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h.1, Nat.mod_eq_zero_of_dvd h.2⟩
      dsimp only at hbranch
      rw [show pref.getD (pref.length - 1) 0 + (v - last) = v from hv_eq, hchk] at hbranch
      simp only [↓reduceIte] at hbranch
      have happ : (pref ++ [v]) ++ rest = pref ++ v :: rest := by simp [List.append_assoc]
      rw [← happ] at hlt hstep hdist ⊢
      exact ih (pref ++ [v]) rest (by simp; omega) (by simp at hsuf; omega) (by simp) hlt hstep hbranch hdist

private theorem small_runs_17_19_23 :
    searchRevRuns 17 5 4 [0] = true ∧
    searchRevRuns 19 6 5 [0] = true ∧
    searchRevRuns 23 7 6 [0] = true := by
  decide +kernel

private theorem singleton_run_constant_window {p L0 off N start : Nat} {H : Nat → Bool}
    (hp_case : (p = 17 ∧ L0 = 5) ∨ (p = 19 ∧ L0 = 6) ∨ (p = 23 ∧ L0 = 7))
    (htr : IsAPTransversal p N H)
    (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N)
    (hsub : start + L0 ≤ p - 1)
    (hsing : ∀ i < L0, blockCount H p off (start + i) = 1) :
    ∀ i < L0, uniqueOffset H p off (start + i) = uniqueOffset H p off start := by
  have hp_ge5 : 5 ≤ p := by rcases hp_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hL0_ge5 : 5 ≤ L0 := by rcases hp_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hN0 : off + (start + L0) * p ≤ N := by
    have : (start + L0) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hsub
    omega
  have ⟨hdec0, hdist0, hdvd0⟩ := singleton_run_local (by omega) htr hN0 hsing
  let f0 : Nat → Nat := fun i => uniqueOffset H p off (start + i)
  change ∀ i j, i ≤ j → j < L0 → f0 j ≤ f0 i at hdec0
  change ∀ a d, 1 ≤ d → a + d ≤ L0 → ∀ i j, i < d → j < d →
    (off + (start + (a + i)) * p + f0 (a + i)) % d = (off + (start + (a + j)) * p + f0 (a + j)) % d → i = j at hdist0
  change ∀ i j, i < j → j < L0 → (j - i) ∣ (f0 i - f0 j) at hdvd0
  have hf0_spec : ∀ i < L0, 1 ≤ f0 i ∧ f0 i ≤ p := fun i hi =>
    ⟨(uniqueOffset_spec (hsing i hi)).1, (uniqueOffset_spec (hsing i hi)).2.1⟩
  let g : List Nat := (List.range L0).map (fun r => f0 (L0 - 1 - r) - f0 (L0 - 1))
  have hg_get : ∀ r < L0, g.getD r 0 = f0 (L0 - 1 - r) - f0 (L0 - 1) := by
    intro r hr
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
  have hg_head : g = [0] ++ g.tail := by
    have hg0 : g[0]? = some 0 := by
      simp [g, List.getElem?_map, List.getElem?_range (by omega : 0 < L0)]
    cases hg : g with
    | nil => rw [hg] at hg0; cases hg0
    | cons a as =>
      rw [hg] at hg0; simp at hg0; subst hg0; rfl
  have hsr_ok : searchRevRuns p L0 (L0 - 1) [0] = true := by
    rcases hp_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact small_runs_17_19_23.1
    · exact small_runs_17_19_23.2.1
    · exact small_runs_17_19_23.2.2
  have hallow : isAllowedSmallRun p L0 g = true := by
    rw [hg_head]
    apply searchRevRuns_sound (L0 - 1) [0] g.tail
    · simp; omega
    · rw [List.length_tail]; simp [g]
    · simp
    · intro i hi
      rw [← hg_head] at hi ⊢
      have hilt : i < L0 := by simp [g] at hi; exact hi
      rw [hg_get i hilt]
      have h1 := (hf0_spec (L0 - 1 - i) (by omega)).2
      have h2 := (hf0_spec (L0 - 1) (by omega)).1
      omega
    · intro i j hij hj
      rw [← hg_head] at hj ⊢
      have hjlt : j < L0 := by simp [g] at hj; exact hj
      rw [hg_get i (by omega), hg_get j hjlt]
      have hle1 := hdec0 (L0 - 1 - j) (L0 - 1 - i) (by omega) (by omega)
      have hle2 := hdec0 (L0 - 1 - i) (L0 - 1) (by omega) (by omega)
      have hd := hdvd0 (L0 - 1 - j) (L0 - 1 - i) (by omega) (by omega)
      refine ⟨by omega, ?_⟩
      have heq_sub : (f0 (L0 - 1 - j) - f0 (L0 - 1)) - (f0 (L0 - 1 - i) - f0 (L0 - 1)) =
          f0 (L0 - 1 - j) - f0 (L0 - 1 - i) := by omega
      have heq_idx : (L0 - 1 - i) - (L0 - 1 - j) = j - i := by omega
      rw [heq_sub]; rwa [heq_idx] at hd
    · exact hsr_ok
    · rw [← hg_head]
      unfold checkDistWindow
      rw [List.all_eq_true]; intro d0 hd0
      have hd0lt := List.mem_range.mp hd0
      rw [List.all_eq_true]; intro a ha
      have halt := List.mem_range.mp ha
      rw [List.all_eq_true]; intro i hi
      have hilt := List.mem_range.mp hi
      rw [List.all_eq_true]; intro j hj
      have hjlt := List.mem_range.mp hj
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, decide_eq_true_eq]
        rw [hg_get (a + i) (by omega), hg_get (a + j) (by omega)]
        intro hmod
        let d := d0 + 2
        let a' := L0 - (a + d)
        have ha'_le : a' + d ≤ L0 := by dsimp [a', d]; omega
        let i' := d - 1 - j
        let j' := d - 1 - i
        have hi'_lt : i' < d := by dsimp [i', d]; omega
        have hj'_lt : j' < d := by dsimp [j', d]; omega
        have hidx_i : a' + j' = L0 - 1 - (a + i) := by dsimp [a', j', d]; omega
        have hidx_j : a' + i' = L0 - 1 - (a + j) := by dsimp [a', i', d]; omega
        have hle_i := hdec0 (L0 - 1 - (a + i)) (L0 - 1) (by omega) (by omega)
        have hle_j := hdec0 (L0 - 1 - (a + j)) (L0 - 1) (by omega) (by omega)
        let C := off + start * p + f0 (L0 - 1)
        have hxi_eq : off + (start + (a' + j')) * p + f0 (a' + j') =
            C + ((L0 - 1 - (a + i)) * p + (f0 (L0 - 1 - (a + i)) - f0 (L0 - 1))) := by
          rw [hidx_i, Nat.add_mul]; dsimp [C]; omega
        have hxj_eq : off + (start + (a' + i')) * p + f0 (a' + i') =
            C + ((L0 - 1 - (a + j)) * p + (f0 (L0 - 1 - (a + j)) - f0 (L0 - 1))) := by
          rw [hidx_j, Nat.add_mul]; dsimp [C]; omega
        have hmod_x : (off + (start + (a' + i')) * p + f0 (a' + i')) % d =
            (off + (start + (a' + j')) * p + f0 (a' + j')) % d := by
          rw [hxi_eq, hxj_eq, Nat.add_mod C, Nat.add_mod C, hmod]
        have heq_ij := hdist0 a' d (by dsimp [d]; omega) ha'_le i' j' hi'_lt hj'_lt hmod_x
        dsimp [i', j', d] at heq_ij; omega
      · simp [hij]
  have hf0_const : f0 0 = f0 (L0 - 1) := by
    unfold isAllowedSmallRun at hallow
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hallow
    rcases hallow with (h0 | ⟨⟨hp17eq, hL0eq⟩, hstep4⟩) | ⟨hp19eq, hstep2⟩
    · rw [hg_get (L0 - 1) (by omega), Nat.sub_self] at h0
      have := hdec0 0 (L0 - 1) (by omega) (by omega)
      omega
    · exfalso
      have hget4 : ∀ r < 5, f0 (4 - r) - f0 4 = 4 * r := fun r hr => by
        have := of_decide_eq_true (List.all_eq_true.mp hstep4 r (List.mem_range.mpr hr))
        rw [hg_get r (by omega), hL0eq] at this; exact this
      have hdrop4 : ∀ i < 4, f0 i - f0 (i + 1) = 4 := fun i hi => by
        have h1 := hget4 (4 - i) (by omega)
        have h2 := hget4 (3 - i) (by omega)
        have hle1 := hdec0 i 4 (by omega) (by omega)
        have hle2 := hdec0 (i + 1) 4 (by omega) (by omega)
        rw [show 4 - (4 - i) = i by omega] at h1
        rw [show 4 - (3 - i) = i + 1 by omega] at h2
        omega
      have hmult2 := mult_le_two_of_large_gap (p := p) (off := off) (N := N) (start := start) (L := L0) (m := 2)
        (by omega) htr hsize hN hsub hsing
        (fun i hi => by have := hdrop4 i (by omega); have := hdec0 i (i + 1) (by omega) (by omega); dsimp [f0] at *; omega)
        (fun i hi => by have := hdrop4 i (by omega); dsimp [f0] at *; omega)
        (by omega) (by omega) (by omega)
      have h4_le : listSum (List.range 4) (fun _ => 1) = 4 := by decide
      have hsum4 : listSum (List.range (L0 - 1))
          (fun i => if ((uniqueOffset H p off (start + i) - uniqueOffset H p off (start + (i + 1))) / 2 == 2) = true then 1 else 0) = 4 := by
        rw [hL0eq, show 5 - 1 = 4 by decide, ← h4_le]
        apply listSum_congr; intro i hi
        have := hdrop4 i (List.mem_range.mp hi)
        dsimp [f0] at this; simp [this]
      omega
    · exfalso
      have hL0eq : L0 = 6 := by rcases hp_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hget2 : ∀ r < 6, f0 (5 - r) - f0 5 = 2 * r := fun r hr => by
        have := of_decide_eq_true (List.all_eq_true.mp hstep2 r (List.mem_range.mpr (by omega)))
        rw [hg_get r (by omega), hL0eq] at this; exact this
      have hdrop2 : ∀ i < 5, f0 i - f0 (i + 1) = 2 := fun i hi => by
        have h1 := hget2 (5 - i) (by omega)
        have h2 := hget2 (4 - i) (by omega)
        have hle1 := hdec0 i 5 (by omega) (by omega)
        have hle2 := hdec0 (i + 1) 5 (by omega) (by omega)
        rw [show 5 - (5 - i) = i by omega] at h1
        rw [show 5 - (4 - i) = i + 1 by omega] at h2
        omega
      have hmult1 := mult_le_two_of_large_gap (p := p) (off := off) (N := N) (start := start) (L := L0) (m := 1)
        (by omega) htr hsize hN hsub hsing
        (fun i hi => by have := hdrop2 i (by omega); have := hdec0 i (i + 1) (by omega) (by omega); dsimp [f0] at *; omega)
        (fun i hi => by have := hdrop2 i (by omega); dsimp [f0] at *; omega)
        (by omega) (by omega) (by omega)
      have h5_le : listSum (List.range 5) (fun _ => 1) = 5 := by decide
      have hsum5 : listSum (List.range (L0 - 1))
          (fun i => if ((uniqueOffset H p off (start + i) - uniqueOffset H p off (start + (i + 1))) / 2 == 1) = true then 1 else 0) = 5 := by
        rw [hL0eq, show 6 - 1 = 5 by decide, ← h5_le]
        apply listSum_congr; intro i hi
        have := hdrop2 i (List.mem_range.mp hi)
        dsimp [f0] at this; simp [this]
      omega
  intro i hi
  have h1 := hdec0 0 i (by omega) hi
  have h2 := hdec0 i (L0 - 1) (by omega) (by omega)
  change f0 i = f0 0
  omega

/-- Generalized **Lemma 3.2 (`singleton_run_constant_ge_17`):**
    For EVERY prime `p ≥ 17` (closing `p = 17, 19, 23` in addition to all `p ≥ 29`),
    the offsets on any singleton run of length `L` with `3 * L ≥ p - 3` are CONSTANT. -/
theorem singleton_run_constant_ge_17 {p off N start L : Nat} {H : Nat → Bool}
    (hp : IsPrimeNat p) (hp17 : 17 ≤ p)
    (htr : IsAPTransversal p N H)
    (hsize : countIcc N H ≤ p + 1)
    (hN : off + (p - 1) * p ≤ N)
    (hsub : start + L ≤ p - 1)
    (hL : p - 3 ≤ 3 * L)
    (hsing : ∀ i < L, blockCount H p off (start + i) = 1) :
    ∀ i < L, uniqueOffset H p off (start + i) = uniqueOffset H p off start := by
  by_cases hp29 : 29 ≤ p
  · exact singleton_run_constant hp hp29 htr hsize hN hsub hL hsing
  · have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 := by
      have h12 : p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨
                 p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 := by omega
      rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inl rfl)
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exact Or.inr (Or.inr rfl)
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 5 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
    -- Extract concrete window size `L0 ∈ {5, 6, 7}` matching `p ∈ {17, 19, 23}`!
    have hex_L0 : ∃ L0, ((p = 17 ∧ L0 = 5) ∨ (p = 19 ∧ L0 = 6) ∨ (p = 23 ∧ L0 = 7)) ∧ 5 ≤ L0 ∧ L0 ≤ L := by
      rcases hp_cases with rfl | rfl | rfl
      · exact ⟨5, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
      · exact ⟨6, Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, by omega⟩
      · exact ⟨7, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩
    obtain ⟨L0, hcase, hL0_5, hL0_le⟩ := hex_L0
    have hwin : ∀ s0, s0 + L0 ≤ L → ∀ i < L0,
        uniqueOffset H p off (start + (s0 + i)) = uniqueOffset H p off (start + s0) := by
      intro s0 hs0 i hi
      rw [← Nat.add_assoc]
      exact singleton_run_constant_window hcase htr hsize hN (by omega)
        (fun j hj => by rw [Nat.add_assoc]; exact hsing (s0 + j) (by omega)) i hi
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      have hk := ih (by omega)
      by_cases hkl : k + 1 < L0
      · simpa using hwin 0 (by omega) (k + 1) hkl
      · have ha := hwin (k + 1 - (L0 - 1)) (by omega) (L0 - 2) (by omega)
        have hb := hwin (k + 1 - (L0 - 1)) (by omega) (L0 - 1) (by omega)
        rw [show k + 1 - (L0 - 1) + (L0 - 2) = k by omega] at ha
        rw [show k + 1 - (L0 - 1) + (L0 - 1) = k + 1 by omega] at hb
        exact hb.trans (ha.symm.trans hk)

end MRST
