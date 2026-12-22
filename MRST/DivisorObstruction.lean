/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
Pure zero-Mathlib Lean 4 proofs of:
  1. `lcm_ge_pow2` (Lemma 4.1): any positive common multiple `M` of `1, ..., B` satisfies `2^(B - 1) ≤ M`.
  2. `divisor_obstruction` (Lemma 4.2): for EVERY prime `p ≥ 29`, `3 * L ≥ p - 3`, `1 ≤ j ≤ p - L`,
     `B = L + j - 1`, and positive `a < p`, `b, c < j * p` with `c = 1 ∨ p - 1 ≤ 2 * L + j`,
     there exists `d ∈ [1, B]` dividing NONE of `a, b, c`.
-/
module

public import MRST.Core

@[expose] public section

namespace MRST

/-! ### Part 1: Binomial Coefficients & `lcm(1, ..., B) ≥ 2^(B - 1)` -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem chooseNat_eq_zero_of_lt {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r => unfold chooseNat; rw [ih (by omega), ih (by omega)]

theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => unfold chooseNat; rw [ih]; simp [chooseNat]; omega

theorem chooseNat_sum (n : Nat) :
    listSum (List.range (n + 1)) (fun i => chooseNat n i) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hhead : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      intro k; induction k with
      | zero => rfl
      | succ r ihr =>
        rw [List.range_succ (n := r + 1), List.range_succ (n := r), List.map_append, List.map_cons, List.map_nil, ← List.cons_append, ← ihr, ← List.range_succ (n := r)]
    have hmap : ∀ (l : List Nat) (g : Nat → Nat),
        listSum (l.map (· + 1)) g = listSum l (fun i => g (i + 1)) := by
      intro l g; induction l with
      | nil => rfl
      | cons x xs ihl => rw [List.map_cons, listSum_cons, listSum_cons, ihl]
    rw [hhead (m + 1), listSum_cons, hmap]
    have hsplit : listSum (List.range (m + 1)) (fun i => chooseNat (m + 1) (i + 1)) =
        listSum (List.range (m + 1)) (fun i => chooseNat m i) +
        listSum (List.range (m + 1)) (fun i => chooseNat m (i + 1)) := by
      rw [← listSum_add]; rfl
    rw [hsplit, ih]
    have hshift : 1 + listSum (List.range (m + 1)) (fun i => chooseNat m (i + 1)) =
        listSum (List.range (m + 1)) (fun i => chooseNat m i) := by
      rw [listSum_range_succ, chooseNat_eq_zero_of_lt (Nat.lt_succ_self m), Nat.add_zero]
      rw [hhead m, listSum_cons, hmap]; simp [chooseNat]
    have h0 : chooseNat (m + 1) 0 = 1 := rfl
    rw [h0, Nat.pow_succ]; omega

theorem mul_chooseNat_succ (n i : Nat) :
    (i + 1) * chooseNat (n + 1) (i + 1) = (n + 1) * chooseNat n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ _ => simp [chooseNat]
  | succ m ih =>
    cases i with
    | zero => simp [chooseNat, chooseNat_one]; omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      change (k + 2) * (chooseNat (m + 1) (k + 1) + chooseNat (m + 1) (k + 2)) =
        (m + 2) * (chooseNat m k + chooseNat m (k + 1))
      rw [Nat.mul_add]
      have ha : (k + 2) * chooseNat (m + 1) (k + 1) =
          (k + 1) * chooseNat (m + 1) (k + 1) + chooseNat (m + 1) (k + 1) := by
        rw [Nat.succ_mul]
      rw [ha, h1, h2]
      have hstep : chooseNat (m + 1) (k + 1) = chooseNat m k + chooseNat m (k + 1) := rfl
      rw [hstep, Nat.mul_add (m + 2), Nat.succ_mul (m + 1), Nat.succ_mul (m + 1)]
      omega

theorem sub_mul_chooseNat (n i : Nat) (hi : i ≤ n) :
    (n - i) * chooseNat n i = (i + 1) * chooseNat n (i + 1) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases i with
    | zero => simp [chooseNat, chooseNat_one]; omega
    | succ k =>
      have hk_le : k ≤ m := by omega
      have hih := ih k hk_le
      have hsucc := mul_chooseNat_succ m (k + 1)
      have hsub_eq : m + 1 - (k + 1) = m - k := by omega
      rw [hsub_eq]
      change (m - k) * (chooseNat m k + chooseNat m (k + 1)) = (k + 2) * chooseNat (m + 1) (k + 2)
      rw [Nat.mul_add, hih, hsucc, ← Nat.add_mul]
      congr 1; omega

/-- Lemma 4.1 (`lem:lcm`): For `B ≥ 1`, any positive common multiple `M` of `1, ..., B`
    satisfies `2^(B - 1) ≤ M`. -/
theorem lcm_ge_pow2 {B M : Nat} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hdiv : ∀ d : Nat, 1 ≤ d → d ≤ B → d ∣ M) :
    2 ^ (B - 1) ≤ M := by
  have hdvd_bin : ∀ i : Nat, ∀ n : Nat, i ≤ n → n < B → (n + 1) * chooseNat n i ∣ M := by
    intro i
    induction i with
    | zero =>
      intro n _ hn
      simp only [chooseNat, Nat.mul_one]
      exact hdiv (n + 1) (by omega) (by omega)
    | succ k ih =>
      intro n hkn hn
      have hn1 : 1 ≤ n := by omega
      let n' := n - 1
      have hn_eq : n = n' + 1 := by omega
      -- Both `(n + 1) * M` and `(n - k) * M` are divisible by `(k + 1) * D`!
      have h1 : (k + 1) * ((n + 1) * chooseNat n (k + 1)) ∣ (n + 1) * M := by
        have hih1 : (n' + 1) * chooseNat n' k ∣ M := ih n' (by omega) (by omega)
        have hmul : (n + 1) * ((n' + 1) * chooseNat n' k) ∣ (n + 1) * M :=
          Nat.mul_dvd_mul_left (n + 1) hih1
        have heq : (k + 1) * ((n + 1) * chooseNat n (k + 1)) = (n + 1) * ((n' + 1) * chooseNat n' k) := by
          rw [hn_eq]
          have hc := mul_chooseNat_succ n' k
          rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) (n' + 1 + 1), Nat.mul_assoc, hc]
        rwa [heq]
      have h2 : (k + 1) * ((n + 1) * chooseNat n (k + 1)) ∣ (n - k) * M := by
        have hih2 : (n + 1) * chooseNat n k ∣ M := ih n (by omega) hn
        have hmul : (n - k) * ((n + 1) * chooseNat n k) ∣ (n - k) * M :=
          Nat.mul_dvd_mul_left (n - k) hih2
        have heq : (k + 1) * ((n + 1) * chooseNat n (k + 1)) = (n - k) * ((n + 1) * chooseNat n k) := by
          have hc := sub_mul_chooseNat n k (by omega)
          rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) (n + 1), Nat.mul_assoc, ← hc,
              ← Nat.mul_assoc, Nat.mul_comm (n + 1) (n - k), Nat.mul_assoc]
        rwa [heq]
      -- Since `(n + 1) * M = (n - k) * M + (k + 1) * M`, cancel `(k + 1)`!
      have hsum : (n - k) * M + (k + 1) * M = (n + 1) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [← hsum] at h1
      have h3 : (k + 1) * ((n + 1) * chooseNat n (k + 1)) ∣ (k + 1) * M :=
        (Nat.dvd_add_right h2).mp h1
      exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos k)).mp h3
  -- Apply at `n = B - 1`: `B * chooseNat (B - 1) i ≤ M` for all `i < B`!
  have hle_each : ∀ i ∈ List.range B, B * chooseNat (B - 1) i ≤ M := by
    intro i hi
    have hilt : i < B := List.mem_range.mp hi
    have hd := hdvd_bin i (B - 1) (by omega) (by omega)
    rw [show B - 1 + 1 = B by omega] at hd
    exact Nat.le_of_dvd (by omega) hd
  have hsum_le : listSum (List.range B) (fun i => B * chooseNat (B - 1) i) ≤ B * M := by
    have h1 := listSum_le_congr hle_each
    rw [listSum_const, List.length_range] at h1
    exact h1
  have hsum_eq : listSum (List.range B) (fun i => B * chooseNat (B - 1) i) = B * 2 ^ (B - 1) := by
    have hmul : ∀ (l : List Nat) (f : Nat → Nat), listSum l (fun i => B * f i) = B * listSum l f := by
      intro l f; induction l with
      | nil => simp [listSum_nil]
      | cons x xs ih => rw [listSum_cons, listSum_cons, ih, Nat.mul_add]
    have hB_eq : B = (B - 1) + 1 := by omega
    rw [hmul]; conv => lhs; arg 2; arg 1; rw [hB_eq]
    rw [chooseNat_sum]
  rw [hsum_eq] at hsum_le
  exact Nat.le_of_mul_le_mul_left hsum_le (by omega)

/-! ### Part 2: Analytic Growth (`p ≥ 73`) & Exact Finite Table (`29 ≤ p < 73`) -/

def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

theorem lcmUpTo_pos (B : Nat) : 0 < lcmUpTo B := by
  induction B with
  | zero => decide
  | succ n ih =>
    unfold lcmUpTo
    exact Nat.pos_of_ne_zero (fun h => by
      have := Nat.lcm_eq_zero_iff.mp h
      omega)

theorem lcmUpTo_dvd_of_common {B M : Nat} (hdiv : ∀ d, 1 ≤ d → d ≤ B → d ∣ M) :
    lcmUpTo B ∣ M := by
  induction B with
  | zero => exact Nat.one_dvd M
  | succ n ih =>
    unfold lcmUpTo
    exact Nat.lcm_dvd (ih (fun d hd1 hdn => hdiv d hd1 (by omega))) (hdiv (n + 1) (by omega) (Nat.le_refl _))

theorem dvd_lcmUpTo {B d : Nat} (hd1 : 1 ≤ d) (hdB : d ≤ B) : d ∣ lcmUpTo B := by
  induction B with
  | zero => omega
  | succ n ih =>
    unfold lcmUpTo
    by_cases h : d = n + 1
    · subst h; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem lcmUpTo_mono {B1 B2 : Nat} (h : B1 ≤ B2) : lcmUpTo B1 ≤ lcmUpTo B2 :=
  Nat.le_of_dvd (lcmUpTo_pos B2) (lcmUpTo_dvd_of_common (fun d hd1 hdB1 => dvd_lcmUpTo hd1 (by omega)))

theorem pow2_ge_4_cube : ∀ t : Nat, 24 ≤ t → 4 * (3 * t + 3) ^ 3 ≤ 2 ^ (t - 1) := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = 24 + k := ⟨t - 24, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (24 + (m + 1) - 1) = 2 * 2 ^ (24 + m - 1) := by
      rw [show 24 + (m + 1) - 1 = (24 + m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    -- Compare `(3*(24+m+1)+3)^3` vs `2 * (3*(24+m)+3)^3`: let `u = 3*(24+m)+3 ≥ 75`, then `(u+3)^3 ≤ 2 * u^3`!
    let u := 3 * (24 + m) + 3
    have hu : 75 ≤ u := by dsimp [u]; omega
    have hstep : (u + 3) ^ 3 ≤ 2 * u ^ 3 := by
      -- `(u + 3)^3 = u^3 + 9 u^2 + 27 u + 27`, and for `u ≥ 75`, `9 u^2 + 27 u + 27 ≤ u^3`!
      have h1 : 9 * u ^ 2 + 27 * u + 27 ≤ u ^ 3 := by
        have ha : 10 * u ^ 2 ≤ u ^ 3 := by
          have : 10 * (u * u) ≤ u * (u * u) := Nat.mul_le_mul_right (u * u) (by omega)
          simpa [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc] using this
        have hb : 27 * u + 27 ≤ u ^ 2 := by
          have : 28 * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
          have hsq : u ^ 2 = u * u := by simp [Nat.pow_succ, Nat.pow_zero]
          omega
        omega
      have hexp_gen : ∀ x : Nat, (x + 3) ^ 3 = x ^ 3 + 9 * x ^ 2 + 27 * x + 27 := fun x => by
        have hsq : (x + 3) * (x + 3) = x * x + 6 * x + 9 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
            Nat.mul_assoc 6 x x, Nat.mul_comm (x * x) 3]
        omega
      have hexp := hexp_gen u
      omega
    have hLHS : 3 * (24 + (m + 1)) + 3 = u + 3 := by dsimp [u]; omega
    rw [hLHS]
    have h4 : 4 * (u + 3) ^ 3 ≤ 4 * (2 * u ^ 3) := Nat.mul_le_mul_left 4 hstep
    have h8 : 4 * (2 * u ^ 3) = 2 * (4 * u ^ 3) := by omega
    have h2prev : 2 * (4 * u ^ 3) ≤ 2 * 2 ^ (24 + m - 1) := Nat.mul_le_mul_left 2 hprev
    omega

theorem sq_le_4_pow2 (j : Nat) (hj : 1 ≤ j) : j ^ 2 ≤ 4 * 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      cases m' with
      | zero => decide
      | succ r =>
        have hprev := ih (by omega)
        have hpow : 4 * 2 ^ (r + 3 + 1 - 1) = 2 * (4 * 2 ^ (r + 2 + 1 - 1)) := by
          rw [show r + 3 + 1 - 1 = (r + 2 + 1 - 1) + 1 by omega, Nat.pow_succ]; omega
        rw [hpow]
        have hsq : (r + 4) ^ 2 ≤ 2 * (r + 3) ^ 2 := by
          have e1 : (r + 4) ^ 2 = r * r + 8 * r + 16 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have e2 : (r + 3) ^ 2 = r * r + 6 * r + 9 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          omega
        have hprev' : (r + 3) ^ 2 ≤ 4 * 2 ^ (r + 2 + 1 - 1) := by simpa using hprev
        have h2 : 2 * (r + 3) ^ 2 ≤ 2 * (4 * 2 ^ (r + 2 + 1 - 1)) := Nat.mul_le_mul_left 2 hprev'
        have hgoal_eq : r + 1 + 1 + 1 + 1 = r + 4 := by omega
        rw [hgoal_eq]
        omega

/-- Small prime list for `29 ≤ p < 73`. -/
def smallPrimes29to71 : List Nat := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def hasSmallDiv (n : Nat) : Bool :=
  (List.range n).any (fun d => decide (2 ≤ d ∧ d < n ∧ n % d = 0))

private theorem primes29to71_complete :
    (List.range 73).all (fun p =>
      if p < 29 then true
      else hasSmallDiv p || smallPrimes29to71.contains p) = true := by
  decide

private theorem smallPrimes_lcm_table :
    smallPrimes29to71.all (fun p =>
      let ell := (p - 1) / 3
      (List.range (p - ell)).all (fun j0 =>
        let j := j0 + 1
        let b0 := ell + j - 1
        let e := max b0 ((p + j) / 2 - 1)
        decide (j * p ^ 2 ≤ lcmUpTo b0) &&
        (decide (j ^ 2 * p ^ 3 ≤ lcmUpTo e) ||
          (decide (p = 29) && (decide (j = 4) || decide (j = 6)) && decide (15 ≤ e))))) = true := by
  decide

private def coprime6 : List Nat := [5, 7, 8, 9, 11, 13]

private def countDivs6 (x : Nat) : Nat :=
  listSum coprime6 (fun d => if x % d == 0 then 1 else 0)

private theorem coprime6_lt29 :
    (List.range 29).all (fun x => if x = 0 then true else decide (countDivs6 x ≤ 1)) = true := by
  decide

private theorem coprime6_lt174 :
    (List.range 174).all (fun x => if x = 0 then true else decide (countDivs6 x ≤ 2)) = true := by
  decide

/-- **Lemma 4.2 (`lem:cover` — Divisor Obstruction for ALL Primes `p ≥ 29`):**
    Under the distance bounds of Theorem 2.1, some `d ∈ [1, B]` divides NONE of `a, b, c`. -/
theorem divisor_obstruction {p L j a b c : Nat}
    (hp : IsPrimeNat p) (hp29 : 29 ≤ p)
    (hL : p - 3 ≤ 3 * L) (hj1 : 1 ≤ j) (hjU : j ≤ p - L)
    (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p)
    (hc1 : 1 ≤ c) (hcU : c < j * p)
    (hcase : c = 1 ∨ p - 1 ≤ 2 * L + j) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ (d ∣ a) ∧ ¬ (d ∣ b) ∧ ¬ (d ∣ c) := by
  let B := L + j - 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  -- Proof by contradiction: suppose every `d ∈ [1, B]` divides `a` or `b` or `c`.
  by_cases hex : ∃ d : Nat, 1 ≤ d ∧ d ≤ B ∧ ¬ (d ∣ a) ∧ ¬ (d ∣ b) ∧ ¬ (d ∣ c)
  · exact hex
  · exfalso
    have hall : ∀ d, 1 ≤ d → d ≤ B → d ∣ a ∨ d ∣ b ∨ d ∣ c := by
      intro d hd1 hdB
      by_cases h1 : d ∣ a
      · exact Or.inl h1
      · by_cases h2 : d ∣ b
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : d ∣ c
          · exact Or.inr (Or.inr h3)
          · exact absurd ⟨d, hd1, hdB, h1, h2, h3⟩ hex
    have hdiv_prod : ∀ d, 1 ≤ d → d ≤ B → d ∣ a * b * c := by
      intro d hd1 hdB
      rcases hall d hd1 hdB with h1 | h2 | h3
      · exact Nat.dvd_trans h1 (Nat.dvd_trans (Nat.dvd_mul_right a b) (Nat.dvd_mul_right (a * b) c))
      · exact Nat.dvd_trans h2 (Nat.dvd_trans (Nat.dvd_mul_left b a) (Nat.dvd_mul_right (a * b) c))
      · exact Nat.dvd_trans h3 (Nat.dvd_mul_left c (a * b))
    have hM_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha1 hb1) hc1
    have hprod_lt3 : a * b * c < j ^ 2 * p ^ 3 := by
      have hab : a * b < p * (j * p) := by
        have h1 : a * b < p * b := Nat.mul_lt_mul_of_pos_right haU hb1
        have h2 : p * b < p * (j * p) := Nat.mul_lt_mul_of_pos_left hbU (by omega)
        omega
      have habc : a * b * c < p * (j * p) * (j * p) := by
        have h1 : a * b * c < (p * (j * p)) * c := Nat.mul_lt_mul_of_pos_right hab hc1
        have h2 : (p * (j * p)) * c < (p * (j * p)) * (j * p) :=
          Nat.mul_lt_mul_of_pos_left hcU (Nat.mul_pos (by omega) (Nat.mul_pos hj1 (by omega)))
        omega
      have hrhs : p * (j * p) * (j * p) = j ^ 2 * p ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        calc p * (j * p) * (j * p)
            = (j * (p * p)) * (j * p) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm p j, Nat.mul_assoc]
          _ = j * ((p * p) * (j * p)) := by rw [Nat.mul_assoc]
          _ = j * (j * ((p * p) * p)) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (p * p) j, Nat.mul_assoc]
          _ = (j * j) * (p * p * p) := by rw [← Nat.mul_assoc]
      omega
    by_cases hp73 : 73 ≤ p
    · -- Analytic branch (`p ≥ 73` ⇒ `L ≥ 24`): `j^2 * p^3 ≤ 2^(B - 1) ≤ a * b * c`!
      have hL24 : 24 ≤ L := by omega
      have h1 := pow2_ge_4_cube L hL24
      have h2 := sq_le_4_pow2 j hj1
      have hp_le : p ≤ 3 * L + 3 := by omega
      have hp3 : p ^ 3 ≤ (3 * L + 3) ^ 3 := by
        have hsq : p * p ≤ (3 * L + 3) * (3 * L + 3) := Nat.mul_le_mul hp_le hp_le
        have hcu : p * p * p ≤ (3 * L + 3) * (3 * L + 3) * (3 * L + 3) := Nat.mul_le_mul hsq hp_le
        simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using hcu
      have h4_le : 4 * (j ^ 2 * p ^ 3) ≤ 4 * 2 ^ (B - 1) := by
        have hm1 : 4 * (j ^ 2 * p ^ 3) = j ^ 2 * (4 * p ^ 3) := by
          rw [Nat.mul_comm 4, Nat.mul_assoc, Nat.mul_comm (p ^ 3) 4]
        have hm2 : j ^ 2 * (4 * p ^ 3) ≤ (4 * 2 ^ (j - 1)) * 2 ^ (L - 1) :=
          Nat.mul_le_mul h2 (Nat.le_trans (Nat.mul_le_mul_left 4 hp3) h1)
        have hm3 : (4 * 2 ^ (j - 1)) * 2 ^ (L - 1) = 4 * 2 ^ (B - 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_add]
          congr 2; dsimp [B]; omega
        omega
      have hj2p3_le : j ^ 2 * p ^ 3 ≤ 2 ^ (B - 1) := by omega
      have hlcm : 2 ^ (B - 1) ≤ a * b * c := lcm_ge_pow2 hB1 hM_pos hdiv_prod
      omega
    · -- Finite prime branch (`29 ≤ p < 73`): exact kernel-checked `lcmUpTo` table + 6-coprime packing!
      have hp_in : p ∈ smallPrimes29to71 := by
        have hchk := List.all_eq_true.mp primes29to71_complete p (List.mem_range.mpr (by omega))
        have hnot29 : ¬ (p < 29) := by omega
        simp only [hnot29, ↓reduceIte, Bool.or_eq_true] at hchk
        rcases hchk with hdiv_s | hmem
        · exfalso
          obtain ⟨d, _, hd_ok⟩ := List.any_eq_true.mp hdiv_s
          have ⟨hd2, hdp, hmod0⟩ := of_decide_eq_true hd_ok
          rcases hp.2 d (Nat.dvd_of_mod_eq_zero hmod0) with h1 | hEq <;> omega
        · exact List.contains_iff_mem.mp hmem
      let ell := (p - 1) / 3
      have hL_ge : ell ≤ L := by dsimp [ell]; omega
      have hj0_lt : j - 1 < p - ell := by dsimp [ell]; omega
      have hrow := List.all_eq_true.mp (List.all_eq_true.mp smallPrimes_lcm_table p hp_in) (j - 1) (List.mem_range.mpr hj0_lt)
      have hj_eq : j - 1 + 1 = j := by omega
      simp only [hj_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
      let b0 := ell + j - 1
      let e := max b0 ((p + j) / 2 - 1)
      have hlcm_le_M : lcmUpTo B ≤ a * b * c :=
        Nat.le_of_dvd hM_pos (lcmUpTo_dvd_of_common hdiv_prod)
      rcases hcase with rfl | h2L
      · -- Subcase `c = 1`: `a * b < j * p^2 ≤ lcmUpTo b0 ≤ lcmUpTo B ≤ a * b * 1`!
        have hb0_le_B : b0 ≤ B := by dsimp [b0, B]; omega
        have hlcm_b0 : lcmUpTo b0 ≤ lcmUpTo B := lcmUpTo_mono hb0_le_B
        have hab_lt : a * b * 1 < j * p ^ 2 := by
          have h1 : a * b < p * b := Nat.mul_lt_mul_of_pos_right haU hb1
          have h2 : p * b < p * (j * p) := Nat.mul_lt_mul_of_pos_left hbU (by omega)
          have h3 : p * (j * p) = j * p ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [← Nat.mul_assoc, Nat.mul_comm p j, Nat.mul_assoc]
          omega
        have hrow1 : j * p ^ 2 ≤ lcmUpTo b0 := hrow.1
        omega
      · -- Subcase `p - 1 ≤ 2 * L + j`: `B ≥ e`!
        have he_le_B : e ≤ B := by
          dsimp [e, b0, B]
          exact Nat.max_le.mpr ⟨by omega, by omega⟩
        rcases hrow.2 with hge | ⟨⟨hp29eq, hj46⟩, he15⟩
        · have hlcm_e : lcmUpTo e ≤ lcmUpTo B := lcmUpTo_mono he_le_B
          have hge' : j ^ 2 * p ^ 3 ≤ lcmUpTo e := hge
          omega
        · -- Exceptional pairs `(p, j) = (29, 4)` and `(29, 6)`: `B ≥ 15`, 6-coprime `{5,7,8,9,11,13}` packing!
          have hB15 : 15 ≤ B := Nat.le_trans he15 he_le_B
          have ha29 : a < 29 := by omega
          have hb174 : b < 174 := by rcases hj46 with rfl | rfl <;> omega
          have hc174 : c < 174 := by rcases hj46 with rfl | rfl <;> omega
          have hca : countDivs6 a ≤ 1 := by
            have h := List.all_eq_true.mp coprime6_lt29 a (List.mem_range.mpr ha29)
            simp only [show a ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
          have hcb : countDivs6 b ≤ 2 := by
            have h := List.all_eq_true.mp coprime6_lt174 b (List.mem_range.mpr hb174)
            simp only [show b ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
          have hcc : countDivs6 c ≤ 2 := by
            have h := List.all_eq_true.mp coprime6_lt174 c (List.mem_range.mpr hc174)
            simp only [show c ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
          have h6_le : 6 ≤ countDivs6 a + countDivs6 b + countDivs6 c := by
            unfold countDivs6
            rw [← listSum_add, ← listSum_add]
            have h1 : listSum coprime6 (fun _ => 1) = 6 := by decide
            rw [← h1]
            apply listSum_le_congr; intro d hd
            have hd_rng : 1 ≤ d ∧ d ≤ 15 := by
              have h : coprime6.all (fun x => decide (1 ≤ x ∧ x ≤ 15)) = true := by decide
              exact of_decide_eq_true (List.all_eq_true.mp h d hd)
            rcases hall d hd_rng.1 (Nat.le_trans hd_rng.2 hB15) with hda | hdb | hdc
            · have hm : (a % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hda)
              simp only [hm, ↓reduceIte]; omega
            · have hm : (b % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdb)
              simp only [hm, ↓reduceIte]; omega
            · have hm : (c % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdc)
              simp only [hm, ↓reduceIte]; omega
          omega

/-! ### Part 3: Sharpened Divisor Obstruction for `p = 23` (All `L ≥ 7`) and `p ∈ {17, 19}` (`L ≥ 9`) -/

/-- Exact blocking relation from a `p`-AP ending at `t`: a candidate `y` blocks step `d`
    iff `d ∣ (t - y)` AND `t - y ≤ (p - 1) * d` (since `t - y = (p - 1 - i) * d` with `i < p - 1`). -/
def blocksD (p d v : Nat) : Prop :=
  d ∣ v ∧ v ≤ (p - 1) * d

private def blockMask (p B v : Nat) : Nat :=
  (List.range B).foldl (fun acc d0 =>
    let d := d0 + 1
    if v % d == 0 && decide (v ≤ (p - 1) * d) then acc ||| (1 <<< d0) else acc) 0

private theorem blockMask_testBit {p B v d : Nat} (hd1 : 1 ≤ d) (hdB : d ≤ B) :
    (blockMask p B v).testBit (d - 1) = (v % d == 0 && decide (v ≤ (p - 1) * d)) := by
  unfold blockMask
  suffices aux : ∀ (n : Nat) (acc : Nat),
      ((List.range n).foldl (fun acc d0 =>
        let d' := d0 + 1
        if v % d' == 0 && decide (v ≤ (p - 1) * d') then acc ||| (1 <<< d0) else acc) acc).testBit (d - 1) =
      (acc.testBit (d - 1) || (decide (d - 1 < n) && (v % d == 0 && decide (v ≤ (p - 1) * d)))) by
    have h := aux B 0
    simp only [Nat.zero_testBit, Bool.false_or, show d - 1 < B by omega, decide_true, Bool.true_and] at h
    exact h
  intro n
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih acc
    by_cases hdm : d - 1 = m
    · have hd_eq : m + 1 = d := by omega
      have hlt_m : ¬ (d - 1 < m) := by omega
      have hlt_s : d - 1 < m + 1 := by omega
      simp only [hlt_m, decide_false, Bool.false_and, Bool.or_false] at hprev
      simp only [hd_eq]
      cases hcond : (v % d == 0 && decide (v ≤ (p - 1) * d)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_false]
        exact hprev
      | true =>
        simp only [↓reduceIte, show d - 1 < d by omega, decide_true, Bool.true_and, Nat.testBit_or, hprev,
          Nat.testBit_shiftLeft, show m ≤ d - 1 by omega, show d - 1 - m = 0 by omega,
          Nat.testBit_zero, Bool.or_true]
    · have hbit_ne : ((1 <<< m).testBit (d - 1)) = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : m ≤ d - 1
        · have hpos : d - 1 - m ≠ 0 := by omega
          have h1 : Nat.testBit 1 (d - 1 - m) = false := by
            cases hr : d - 1 - m with
            | zero => omega
            | succ k => simp [Nat.testBit_succ]
          simp [hle, h1]
        · simp [hle]
      have hiff_lt : decide (d - 1 < m + 1) = decide (d - 1 < m) := by
        by_cases h : d - 1 < m <;> simp [h, show d - 1 < m + 1 ↔ d - 1 < m by omega]
      rw [hiff_lt]
      cases hcond : (v % (m + 1) == 0 && decide (v ≤ (p - 1) * (m + 1))) with
      | false => simpa [hcond] using hprev
      | true =>
        simp only [hcond, ↓reduceIte, Nat.testBit_or, hbit_ne, Bool.or_false]
        exact hprev

private def insertDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x == y then y :: ys else y :: insertDedup x ys

private theorem mem_insertDedup {x z : Nat} {l : List Nat} :
    z ∈ insertDedup x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertDedup]
  | cons y ys ih =>
    unfold insertDedup
    by_cases h : x = y
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact Or.inl rfl
        · exact h'
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hys)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hys)
      · rintro (rfl | rfl | hys)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hys)

private def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertDedup x (dedupNat xs)

private theorem mem_dedupNat {z : Nat} {l : List Nat} : z ∈ dedupNat l ↔ z ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih => simp [dedupNat, mem_insertDedup, ih]

private def masksA (p B : Nat) : List Nat :=
  dedupNat ((List.range (p - 1)).map (fun k => blockMask p B (k + 1)))

private def masksB (p B j : Nat) : List Nat :=
  dedupNat (((List.range (j * p - 1)).filter (fun k => (k + 1) % p != 0)).map (fun k => blockMask p B (k + 1)))

private def checkNoCoverC1 (p B j : Nat) : Bool :=
  let allD := (1 <<< B) - 1
  let mA := masksA p B
  let mB := masksB p B j
  mA.all (fun ma => mB.all (fun mb => (ma ||| mb) != allD))

private def checkNoCoverFull (p B j : Nat) : Bool :=
  let allD := (1 <<< B) - 1
  let mA := masksA p B
  let mB := masksB p B j
  mA.all (fun ma =>
    mB.all (fun mb =>
      let ab := ma ||| mb
      mB.all (fun mc => (ab ||| mc) != allD)))

private theorem blockMask_lt_pow2 (p B v : Nat) : blockMask p B v < 2 ^ B := by
  unfold blockMask
  suffices aux : ∀ (n : Nat) (acc : Nat), n ≤ B → acc < 2 ^ B →
      ((List.range n).foldl (fun acc d0 =>
        let d := d0 + 1
        if v % d == 0 && decide (v ≤ (p - 1) * d) then acc ||| (1 <<< d0) else acc) acc) < 2 ^ B by
    exact aux B 0 (Nat.le_refl B) (Nat.two_pow_pos B)
  intro n; induction n with
  | zero => intro acc _ hacc; exact hacc
  | succ m ih =>
    intro acc hm hacc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpv := ih acc (by omega) hacc
    dsimp only
    by_cases hc : (v % (m + 1) == 0 && decide (v ≤ (p - 1) * (m + 1))) = true
    · simp only [hc, ↓reduceIte]
      apply Nat.or_lt_two_pow hpv
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · simp only [hc]; exact hpv

private theorem checkNoCoverC1_sound {p B j a b : Nat}
    (_hB : 1 ≤ B) (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p) (hbp : b % p ≠ 0)
    (hchk : checkNoCoverC1 p B j = true) :
    ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b := by
  by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b
  · exact hex
  · exfalso
    have hma : blockMask p B a ∈ masksA p B := by
      unfold masksA; rw [mem_dedupNat, List.mem_map]
      exact ⟨a - 1, List.mem_range.mpr (by omega), by rw [show a - 1 + 1 = a by omega]⟩
    have hmb : blockMask p B b ∈ masksB p B j := by
      unfold masksB; rw [mem_dedupNat, List.mem_map]
      refine ⟨b - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, by rw [show b - 1 + 1 = b by omega]⟩
      rw [show b - 1 + 1 = b by omega]; exact bne_iff_ne.mpr hbp
    have hne := List.all_eq_true.mp (List.all_eq_true.mp hchk _ hma) _ hmb
    have hne' : (blockMask p B a ||| blockMask p B b) ≠ (1 <<< B) - 1 := bne_iff_ne.mp hne
    apply hne'
    apply Nat.eq_of_testBit_eq; intro k
    have hlt_or : (blockMask p B a ||| blockMask p B b) < 2 ^ B :=
      Nat.or_lt_two_pow (blockMask_lt_pow2 p B a) (blockMask_lt_pow2 p B b)
    have hrhs_bit : ((1 <<< B) - 1).testBit k = decide (k < B) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    rw [hrhs_bit]
    by_cases hk : k < B
    · simp only [hk, decide_true, Nat.testBit_or]
      rw [show k = (k + 1) - 1 by omega, blockMask_testBit (by omega) (by omega), blockMask_testBit (by omega) (by omega)]
      by_cases h1 : blocksD p (k + 1) a
      · have : (a % (k + 1) == 0 && decide (a ≤ (p - 1) * (k + 1))) = true := by
          simp [Nat.mod_eq_zero_of_dvd h1.1, h1.2]
        simp [this]
      · by_cases h2 : blocksD p (k + 1) b
        · have : (b % (k + 1) == 0 && decide (b ≤ (p - 1) * (k + 1))) = true := by
            simp [Nat.mod_eq_zero_of_dvd h2.1, h2.2]
          simp [this]
        · exact absurd ⟨k + 1, by omega, by omega, h1, h2⟩ hex
    · simp only [hk, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_or (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem checkNoCoverFull_sound {p B j a b c : Nat}
    (_hB : 1 ≤ B) (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p) (hbp : b % p ≠ 0)
    (hc1 : 1 ≤ c) (hcU : c < j * p) (hcp : c % p ≠ 0)
    (hchk : checkNoCoverFull p B j = true) :
    ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c := by
  by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c
  · exact hex
  · exfalso
    have hma : blockMask p B a ∈ masksA p B := by
      unfold masksA; rw [mem_dedupNat, List.mem_map]
      exact ⟨a - 1, List.mem_range.mpr (by omega), by rw [show a - 1 + 1 = a by omega]⟩
    have hmb : blockMask p B b ∈ masksB p B j := by
      unfold masksB; rw [mem_dedupNat, List.mem_map]
      refine ⟨b - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, by rw [show b - 1 + 1 = b by omega]⟩
      rw [show b - 1 + 1 = b by omega]; exact bne_iff_ne.mpr hbp
    have hmc : blockMask p B c ∈ masksB p B j := by
      unfold masksB; rw [mem_dedupNat, List.mem_map]
      refine ⟨c - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, by rw [show c - 1 + 1 = c by omega]⟩
      rw [show c - 1 + 1 = c by omega]; exact bne_iff_ne.mpr hcp
    have hne := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk _ hma) _ hmb) _ hmc
    have hne' : ((blockMask p B a ||| blockMask p B b) ||| blockMask p B c) ≠ (1 <<< B) - 1 := bne_iff_ne.mp hne
    apply hne'
    apply Nat.eq_of_testBit_eq; intro k
    have hlt_or : ((blockMask p B a ||| blockMask p B b) ||| blockMask p B c) < 2 ^ B :=
      Nat.or_lt_two_pow (Nat.or_lt_two_pow (blockMask_lt_pow2 p B a) (blockMask_lt_pow2 p B b)) (blockMask_lt_pow2 p B c)
    have hrhs_bit : ((1 <<< B) - 1).testBit k = decide (k < B) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    rw [hrhs_bit]
    by_cases hk : k < B
    · simp only [hk, decide_true, Nat.testBit_or]
      rw [show k = (k + 1) - 1 by omega, blockMask_testBit (by omega) (by omega),
          blockMask_testBit (by omega) (by omega), blockMask_testBit (by omega) (by omega)]
      by_cases h1 : blocksD p (k + 1) a
      · have : (a % (k + 1) == 0 && decide (a ≤ (p - 1) * (k + 1))) = true := by
          simp [Nat.mod_eq_zero_of_dvd h1.1, h1.2]
        simp [this]
      · by_cases h2 : blocksD p (k + 1) b
        · have : (b % (k + 1) == 0 && decide (b ≤ (p - 1) * (k + 1))) = true := by
            simp [Nat.mod_eq_zero_of_dvd h2.1, h2.2]
          simp [this]
        · by_cases h3 : blocksD p (k + 1) c
          · have : (c % (k + 1) == 0 && decide (c ≤ (p - 1) * (k + 1))) = true := by
              simp [Nat.mod_eq_zero_of_dvd h3.1, h3.2]
            simp [this]
          · exact absurd ⟨k + 1, by omega, by omega, h1, h2, h3⟩ hex
    · simp only [hk, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_or (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem coprime6_lt280 :
    (List.range 280).all (fun x => if x = 0 then true else decide (countDivs6 x ≤ 2)) = true := by
  decide +kernel

/-- Pure-kernel table covering ALL `(L, j)` pairs for `p = 23` (`L ≥ 7`), `p = 19` (`L ≥ 9`),
    and `p = 17` (`L ≥ 9`): each pair beats `lcmUpTo`, `coprime6` (`B ≥ 13 ∧ j*p ≤ 280 ∧ p ≤ 29`),
    or exact `checkNoCoverC1/Full` (only small `B ≤ 12`!). -/
private def checkPrimeRange (p Lmin : Nat) : Bool :=
  (List.range (p - Lmin)).all (fun l0 =>
    let L := Lmin + l0
    (List.range (p - L)).all (fun j0 =>
      let j := j0 + 1
      let B := L + j - 1
      let okC1 := decide (j * p ^ 2 ≤ lcmUpTo B) || checkNoCoverC1 p B j
      let okFull := decide (2 * L + j < p - 1) ||
                    decide (j ^ 2 * p ^ 3 ≤ lcmUpTo B) ||
                    decide (13 ≤ B ∧ p ≤ 29 ∧ j * p ≤ 280) ||
                    checkNoCoverFull p B j
      okC1 && okFull))

private theorem table_23_19_17_ge9 :
    checkPrimeRange 23 7 = true ∧
    checkPrimeRange 19 9 = true ∧
    checkPrimeRange 17 9 = true := by
  decide +kernel

private theorem divisor_obstruction_from_table {p Lmin L j a b c : Nat}
    (htab : checkPrimeRange p Lmin = true) (hLmin1 : 1 ≤ Lmin)
    (hLmin : Lmin ≤ L) (hLp : L < p) (hj1 : 1 ≤ j) (hjU : j ≤ p - L)
    (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p) (hbp : b % p ≠ 0)
    (hc1 : 1 ≤ c) (hcU : c < j * p) (hcp : c % p ≠ 0)
    (hcase : c = 1 ∨ p - 1 ≤ 2 * L + j) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c := by
  let B := L + j - 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp htab (L - Lmin) (List.mem_range.mpr (by omega)))
    (j - 1) (List.mem_range.mpr (by omega))
  have hLeq : Lmin + (L - Lmin) = L := by omega
  have hjeq : j - 1 + 1 = j := by omega
  simp only [hLeq, hjeq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  rcases hcase with rfl | h2L
  · rcases hrow.1 with hlcm | hchk
    · by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d 1
      · exact hex
      · exfalso
        have hdiv : ∀ d, 1 ≤ d → d ≤ B → d ∣ a * b := by
          intro d hd1 hdB
          by_cases h1 : blocksD p d a
          · exact Nat.dvd_trans h1.1 (Nat.dvd_mul_right a b)
          · by_cases h2 : blocksD p d b
            · exact Nat.dvd_trans h2.1 (Nat.dvd_mul_left b a)
            · by_cases h3 : blocksD p d 1
              · exact Nat.dvd_trans h3.1 (Nat.one_dvd _)
              · exact absurd ⟨d, hd1, hdB, h1, h2, h3⟩ hex
        have hle : lcmUpTo (L + j - 1) ≤ a * b :=
          Nat.le_of_dvd (Nat.mul_pos ha1 hb1) (lcmUpTo_dvd_of_common hdiv)
        have hlt : a * b < j * p ^ 2 := by
          have h1 : a * b < p * b := Nat.mul_lt_mul_of_pos_right haU hb1
          have h2 : p * b < p * (j * p) := Nat.mul_lt_mul_of_pos_left hbU (by omega)
          have h3 : p * (j * p) = j * p ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [← Nat.mul_assoc, Nat.mul_comm p j, Nat.mul_assoc]
          omega
        omega
    · obtain ⟨d, hd1, hdB, hna, hnb⟩ := checkNoCoverC1_sound hB1 ha1 haU hb1 hbU hbp hchk
      by_cases hd_eq1 : d = 1
      · exfalso; apply hna; subst hd_eq1; exact ⟨Nat.one_dvd a, by omega⟩
      · refine ⟨d, hd1, hdB, hna, hnb, fun h => ?_⟩
        have := Nat.le_of_dvd (by decide) h.1; omega
  · rcases hrow.2 with ((hbad | hlcm) | ⟨hB13, hp29, hjp280⟩) | hchk
    · omega
    · by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c
      · exact hex
      · exfalso
        have hdiv : ∀ d, 1 ≤ d → d ≤ B → d ∣ a * b * c := by
          intro d hd1 hdB
          by_cases h1 : blocksD p d a
          · exact Nat.dvd_trans h1.1 (Nat.dvd_trans (Nat.dvd_mul_right a b) (Nat.dvd_mul_right (a * b) c))
          · by_cases h2 : blocksD p d b
            · exact Nat.dvd_trans h2.1 (Nat.dvd_trans (Nat.dvd_mul_left b a) (Nat.dvd_mul_right (a * b) c))
            · by_cases h3 : blocksD p d c
              · exact Nat.dvd_trans h3.1 (Nat.dvd_mul_left c (a * b))
              · exact absurd ⟨d, hd1, hdB, h1, h2, h3⟩ hex
        have hle : lcmUpTo (L + j - 1) ≤ a * b * c :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha1 hb1) hc1) (lcmUpTo_dvd_of_common hdiv)
        have hlt : a * b * c < j ^ 2 * p ^ 3 := by
          have hab : a * b < p * (j * p) := by
            have h1 : a * b < p * b := Nat.mul_lt_mul_of_pos_right haU hb1
            have h2 : p * b < p * (j * p) := Nat.mul_lt_mul_of_pos_left hbU (by omega)
            omega
          have habc : a * b * c < p * (j * p) * (j * p) := by
            have h1 : a * b * c < (p * (j * p)) * c := Nat.mul_lt_mul_of_pos_right hab hc1
            have h2 : (p * (j * p)) * c < (p * (j * p)) * (j * p) :=
              Nat.mul_lt_mul_of_pos_left hcU (Nat.mul_pos (by omega) (Nat.mul_pos hj1 (by omega)))
            omega
          have hrhs : p * (j * p) * (j * p) = j ^ 2 * p ^ 3 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            calc p * (j * p) * (j * p)
                = (j * (p * p)) * (j * p) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm p j, Nat.mul_assoc]
              _ = j * ((p * p) * (j * p)) := by rw [Nat.mul_assoc]
              _ = j * (j * ((p * p) * p)) := by
                  congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (p * p) j, Nat.mul_assoc]
              _ = (j * j) * (p * p * p) := by rw [← Nat.mul_assoc]
          omega
        omega
    · -- Fast 6-coprime packing (`{5, 7, 8, 9, 11, 13} ⊆ [1, B]`): `countDivs6 a ≤ 1`, `b, c ≤ 2`!
      by_cases hex : ∃ d, 1 ≤ d ∧ d ≤ B ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c
      · exact hex
      · exfalso
        have hca : countDivs6 a ≤ 1 := by
          have h := List.all_eq_true.mp coprime6_lt29 a (List.mem_range.mpr (by omega))
          simp only [show a ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
        have hcb : countDivs6 b ≤ 2 := by
          have h := List.all_eq_true.mp coprime6_lt280 b (List.mem_range.mpr (by omega))
          simp only [show b ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
        have hcc : countDivs6 c ≤ 2 := by
          have h := List.all_eq_true.mp coprime6_lt280 c (List.mem_range.mpr (by omega))
          simp only [show c ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at h; exact h
        have h6_le : 6 ≤ countDivs6 a + countDivs6 b + countDivs6 c := by
          unfold countDivs6
          rw [← listSum_add, ← listSum_add]
          have h1 : listSum coprime6 (fun _ => 1) = 6 := by decide
          rw [← h1]
          apply listSum_le_congr; intro d hd
          have hd_rng : 1 ≤ d ∧ d ≤ 13 := by
            have h : coprime6.all (fun x => decide (1 ≤ x ∧ x ≤ 13)) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp h d hd)
          by_cases h1a : blocksD p d a
          · have hm : (a % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h1a.1)
            simp only [hm, ↓reduceIte]; omega
          · by_cases h2b : blocksD p d b
            · have hm : (b % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h2b.1)
              simp only [hm, ↓reduceIte]; omega
            · by_cases h3c : blocksD p d c
              · have hm : (c % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h3c.1)
                simp only [hm, ↓reduceIte]; omega
              · exact absurd ⟨d, hd_rng.1, Nat.le_trans hd_rng.2 hB13, h1a, h2b, h3c⟩ hex
        omega
    · exact checkNoCoverFull_sound hB1 ha1 haU hb1 hbU hbp hc1 hcU hcp hchk

/-- **Sharpened Lemma 4.2 for ALL Primes `p ≥ 23`:** -/
theorem divisor_obstruction_ge_23 {p L j a b c : Nat}
    (hp : IsPrimeNat p) (hp23 : 23 ≤ p)
    (hL : p - 3 ≤ 3 * L) (hj1 : 1 ≤ j) (hjU : j ≤ p - L)
    (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p) (hbp : b % p ≠ 0)
    (hc1 : 1 ≤ c) (hcU : c < j * p) (hcp : c % p ≠ 0)
    (hcase : c = 1 ∨ p - 1 ≤ 2 * L + j) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c := by
  by_cases hp29 : 29 ≤ p
  · obtain ⟨d, hd1, hdB, hna, hnb, hnc⟩ := divisor_obstruction hp hp29 hL hj1 hjU ha1 haU hb1 hbU hc1 hcU hcase
    exact ⟨d, hd1, hdB, fun h => hna h.1, fun h => hnb h.1, fun h => hnc h.1⟩
  · have hp23_eq : p = 23 := by
      have h6 : p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 5 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
      · exfalso; rcases hp.2 2 (by decide) with h | h <;> omega
    subst hp23_eq
    exact divisor_obstruction_from_table table_23_19_17_ge9.1 (by omega) (by omega) (by omega) hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase

/-- **Sharpened Lemma 4.2 for `p ∈ {17, 19}` whenever `L ≥ 9`:** -/
theorem divisor_obstruction_17_19_ge9 {p L j a b c : Nat}
    (hp1719 : p = 17 ∨ p = 19)
    (hL9 : 9 ≤ L) (hj1 : 1 ≤ j) (hjU : j ≤ p - L)
    (ha1 : 1 ≤ a) (haU : a < p)
    (hb1 : 1 ≤ b) (hbU : b < j * p) (hbp : b % p ≠ 0)
    (hc1 : 1 ≤ c) (hcU : c < j * p) (hcp : c % p ≠ 0)
    (hcase : c = 1 ∨ p - 1 ≤ 2 * L + j) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ L + j - 1 ∧ ¬ blocksD p d a ∧ ¬ blocksD p d b ∧ ¬ blocksD p d c := by
  rcases hp1719 with rfl | rfl
  · exact divisor_obstruction_from_table table_23_19_17_ge9.2.2 (by omega) hL9 (by omega) hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase
  · exact divisor_obstruction_from_table table_23_19_17_ge9.2.1 (by omega) hL9 (by omega) hj1 hjU ha1 haU hb1 hbU hbp hc1 hcU hcp hcase

end MRST
