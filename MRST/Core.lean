/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
Core definitions, list/sum arithmetic utilities, modular progression geometry,
transversal/AP-free complement duality, and explicit sharp residue-class
witnesses for MRST Conjecture 4.2 (`w_2(p; p+2) = p(p-1) + 3`).
-/
module

@[expose] public section

namespace MRST

/-- Pure elementary primality predicate on `Nat` (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A Boolean subset `H : Nat → Bool` is a `p`-AP transversal on `[1, N]` iff it hits
    every `p`-term arithmetic progression `a, a + d, ..., a + (p - 1) * d` in `[1, N]` (`d ≥ 1`). -/
def IsAPTransversal (p N : Nat) (H : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + (p - 1) * d ≤ N → ∃ i < p, H (a + i * d) = true

/-- A Boolean subset `A : Nat → Bool` is `p`-AP-free on `[1, N]` iff no `p`-AP in `[1, N]`
    lies wholly inside `A`. -/
def IsAPFree (p N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → 1 ≤ a → a + (p - 1) * d ≤ N → ∃ i < p, A (a + i * d) = false

/-- Sum of `f` over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

/-- Count of elements in `[1, N]` belonging to `H`. -/
def countIcc (N : Nat) (H : Nat → Bool) : Nat :=
  listSum (List.range N) (fun i => if H (i + 1) then 1 else 0)

/-- Count of elements in `[a, a + len - 1]` belonging to `H`. -/
def countSeg (a len : Nat) (H : Nat → Bool) : Nat :=
  listSum (List.range len) (fun i => if H (a + i) then 1 else 0)

/-- Residue class `C_u = {x ∈ [1, N] : x ≡ u (mod p)}` for `1 ≤ u ≤ p` is contained in `H`. -/
def HasFullClass (p N : Nat) (H : Nat → Bool) : Prop :=
  ∃ u : Nat, 1 ≤ u ∧ u ≤ p ∧ ∀ x : Nat, 1 ≤ x → x ≤ N → x % p = u % p → H x = true

/-- Complement duality between `p`-AP-free sets and `p`-AP transversals. -/
theorem isAPFree_iff_compl_transversal (p N : Nat) (A : Nat → Bool) :
    IsAPFree p N A ↔ IsAPTransversal p N (fun x => !A x) := by
  constructor <;> intro h a d hd ha hle
  · obtain ⟨i, hi, hfa⟩ := h a d hd ha hle
    exact ⟨i, hi, by simp [hfa]⟩
  · obtain ⟨i, hi, hta⟩ := h a d hd ha hle
    exact ⟨i, hi, by cases hx : A (a + i * d) <;> simp_all⟩

/-! ### List-Sum Algebra -/

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + f x), ih (f x), Nat.add_assoc]

theorem listSum_nil {α : Type} (f : α → Nat) : listSum ([] : List α) f = 0 := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    listSum (x :: xs) f = f x + listSum xs f := by
  unfold listSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift xs f (f x)

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    rw [List.cons_append, listSum_cons, listSum_cons, ih, Nat.add_assoc]

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_le_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]; omega

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    rw [listSum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem listSum_range_succ (n : Nat) (f : Nat → Nat) :
    listSum (List.range (n + 1)) f = listSum (List.range n) f + f n := by
  rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]

theorem listSum_range_add (m n : Nat) (f : Nat → Nat) :
    listSum (List.range (m + n)) f =
      listSum (List.range m) f + listSum (List.range n) (fun i => f (m + i)) := by
  induction n with
  | zero => simp [listSum_nil]
  | succ k ih =>
    rw [← Nat.add_assoc, listSum_range_succ, listSum_range_succ, ih, Nat.add_assoc]

theorem listSum_range_mul (k b : Nat) (f : Nat → Nat) :
    listSum (List.range (k * b)) f =
      listSum (List.range k) (fun q => listSum (List.range b) (fun r => f (q * b + r))) := by
  induction k with
  | zero => simp [listSum_nil]
  | succ n ih =>
    rw [Nat.succ_mul, listSum_range_add, listSum_range_succ, ih]

theorem listSum_range_swap (m n : Nat) (f : Nat → Nat → Nat) :
    listSum (List.range m) (fun i => listSum (List.range n) (fun j => f i j)) =
      listSum (List.range n) (fun j => listSum (List.range m) (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [List.range_zero, listSum_nil]
    symm
    have h0 : listSum (List.range n) (fun _ => 0) = 0 := by rw [listSum_const, Nat.mul_zero]
    exact h0
  | succ k ih =>
    rw [listSum_range_succ, ih]
    symm
    rw [← listSum_add]
    exact listSum_congr (fun j _ => listSum_range_succ k (fun i => f i j))

theorem listSum_pos_of_mem {α : Type} {l : List α} {f : α → Nat} {x : α}
    (hx : x ∈ l) (hpos : 0 < f x) : 0 < listSum l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [listSum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem listSum_ge_of_mem {α : Type} {l : List α} {f : α → Nat} {x : α}
    (hx : x ∈ l) : f x ≤ listSum l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [listSum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem listSum_ge_two_of_ne {α : Type} {l : List α} {f : α → Nat} {x y : α}
    (hnd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    f x + f y ≤ listSum l f := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [listSum_cons]
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · have := listSum_ge_of_mem (f := f) hy'; omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have := listSum_ge_of_mem (f := f) hx'; omega
      · have := ih hnd' hx' hy'; omega

theorem exists_of_listSum_pos {α : Type} {l : List α} {f : α → Nat}
    (h : 0 < listSum l f) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [listSum_nil] at h
  | cons x xs ih =>
    rw [listSum_cons] at h
    by_cases hfx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hfx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

theorem countIcc_compl_add (N : Nat) (A : Nat → Bool) :
    countIcc N A + countIcc N (fun x => !A x) = N := by
  unfold countIcc
  rw [← listSum_add]
  have h1 : listSum (List.range N) (fun i => (if A (i + 1) = true then 1 else 0) + (if (!A (i + 1)) = true then 1 else 0)) =
      listSum (List.range N) (fun _ => 1) :=
    listSum_congr (fun i _ => by cases A (i + 1) <;> rfl)
  rw [h1, listSum_const, List.length_range, Nat.mul_one]

theorem countIcc_eq_countSeg (N : Nat) (H : Nat → Bool) :
    countIcc N H = countSeg 1 N H := by
  unfold countIcc countSeg
  exact listSum_congr (fun i _ => by rw [Nat.add_comm])

theorem countSeg_add (a m n : Nat) (H : Nat → Bool) :
    countSeg a (m + n) H = countSeg a m H + countSeg (a + m) n H := by
  unfold countSeg
  rw [listSum_range_add]
  congr 1
  exact listSum_congr (fun i _ => by rw [Nat.add_assoc])

theorem countSeg_mul (a k b : Nat) (H : Nat → Bool) :
    countSeg a (k * b) H = listSum (List.range k) (fun q => countSeg (a + q * b) b H) := by
  unfold countSeg
  rw [listSum_range_mul]
  exact listSum_congr (fun q _ => listSum_congr (fun r _ => by rw [Nat.add_assoc]))

theorem countSeg_eq_one_exists_unique {a len : Nat} {H : Nat → Bool}
    (h1 : countSeg a len H = 1) :
    ∃ r < len, H (a + r) = true ∧ ∀ r' < len, H (a + r') = true → r' = r := by
  obtain ⟨r, hr_mem, hr_pos⟩ := exists_of_listSum_pos (show 0 < countSeg a len H by omega)
  have hr : r < len := List.mem_range.mp hr_mem
  have hHr : H (a + r) = true := by cases hx : H (a + r) <;> simp_all
  refine ⟨r, hr, hHr, fun r' hr' hHr' => ?_⟩
  by_cases heq : r' = r
  · exact heq
  · exfalso
    have h2 : (if H (a + r) = true then 1 else 0) + (if H (a + r') = true then 1 else 0) ≤ countSeg a len H := by
      unfold countSeg
      exact listSum_ge_two_of_ne (f := fun i => if H (a + i) = true then 1 else 0) (List.nodup_range) hr_mem (List.mem_range.mpr hr') (Ne.symm heq)
    simp [hHr, hHr'] at h2; omega

theorem countSeg_le_len (a len : Nat) (H : Nat → Bool) :
    countSeg a len H ≤ len := by
  unfold countSeg
  have h1 : listSum (List.range len) (fun i => if H (a + i) = true then 1 else 0) ≤
      listSum (List.range len) (fun _ => 1) :=
    listSum_le_congr (fun i _ => by cases H (a + i) <;> decide)
  rw [listSum_const, List.length_range, Nat.mul_one] at h1
  exact h1

theorem listSum_range_reverse (n : Nat) (f : Nat → Nat) :
    listSum (List.range n) (fun i => f (n - 1 - i)) = listSum (List.range n) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hhead : ∀ t, List.range (t + 1) = 0 :: (List.range t).map (· + 1) := by
      intro t; induction t with
      | zero => rfl
      | succ m ihm =>
        rw [List.range_succ (n := m + 1), List.range_succ (n := m), List.map_append, List.map_cons, List.map_nil, ← List.cons_append, ← ihm, ← List.range_succ (n := m)]
    have hmap : ∀ (l : List Nat) (g : Nat → Nat),
        listSum (l.map (· + 1)) g = listSum l (fun i => g (i + 1)) := by
      intro l g; induction l with
      | nil => rfl
      | cons x xs ihl => rw [List.map_cons, listSum_cons, listSum_cons, ihl]
    have hlhs : listSum (List.range (k + 1)) (fun i => f (k + 1 - 1 - i)) =
        f k + listSum (List.range k) (fun i => f (k - 1 - i)) := by
      rw [hhead k, listSum_cons, hmap]
      have hsub : listSum (List.range k) (fun i => f (k + 1 - 1 - (i + 1))) =
          listSum (List.range k) (fun i => f (k - 1 - i)) :=
        listSum_congr (fun i hi => by have := List.mem_range.mp hi; congr 1; omega)
      rw [hsub]; congr 1
    rw [hlhs, ih, listSum_range_succ, Nat.add_comm]

theorem listSum_range_beq_val (n a v : Nat) (ha : a < n) :
    listSum (List.range n) (fun r => if (r == a) = true then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [listSum_range_succ]
    by_cases heq : m = a
    · subst heq
      have h0 : listSum (List.range m) (fun r => if (r == m) = true then v else 0) = 0 := by
        have hc := listSum_congr (l := List.range m) (f := fun r => if (r == m) = true then v else 0) (g := fun _ => 0)
          (fun r hr => by have := List.mem_range.mp hr; simp [beq_false_of_ne (by omega : r ≠ m)])
        rw [hc, listSum_const, Nat.mul_zero]
      rw [h0]; simp
    · rw [ih (by omega)]; simp [beq_false_of_ne heq]

theorem listSum_range_beq_left (n a : Nat) (ha : a < n) :
    listSum (List.range n) (fun r => if (a == r) = true then 1 else 0) = 1 := by
  have hc := listSum_congr (l := List.range n)
    (f := fun r => if (a == r) = true then 1 else 0)
    (g := fun r => if (r == a) = true then 1 else 0)
    (fun r _ => by
      by_cases h : a = r
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)])
  rw [hc]; exact listSum_range_beq_val n a 1 ha

/-! ### Prime Arithmetic Helpers -/

theorem prime_coprime_of_lt {p d : Nat} (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdlt : d < p) :
    Nat.gcd d p = 1 := by
  have hdvd : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  rcases hp.2 _ hdvd with h1 | hEq
  · exact h1
  · exfalso
    have hle : Nat.gcd d p ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d p)
    omega

theorem prime_dvd_mul_imp {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hEq
      · exact h1
      · exfalso; exact ha (hEq ▸ Nat.gcd_dvd_right p a)
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)

/-- Every `p`-AP of step `1 ≤ d < p` visits every residue class modulo `p` (for prime `p`). -/
theorem prime_ap_hits_every_residue {p a d u : Nat} (hp : IsPrimeNat p)
    (hd1 : 1 ≤ d) (hdlt : d < p) :
    ∃ i < p, (a + i * d) % p = u % p := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Consider the `p` values `(a + i * d) % p` for `i ∈ [0, p)`. They are pairwise distinct!
  have hmod_cancel : ∀ A B : Nat, (A + B) % p = A % p → p ∣ B := by
    intro A B h
    rw [Nat.add_mod] at h
    have hA := Nat.mod_lt A hp0
    have hB := Nat.mod_lt B hp0
    have hB0 : B % p = 0 := by
      by_cases hlt : A % p + B % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hsub : (A % p + B % p) % p = A % p + B % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h; omega
    exact Nat.dvd_of_mod_eq_zero hB0
  have hinj : ∀ i j, i < p → j < p → (a + i * d) % p = (a + j * d) % p → i = j := by
    intro i j hi hj hmod
    by_cases hle : i ≤ j
    · have hsub : p ∣ (j - i) * d := by
        have h1 : a + i * d + (j - i) * d = a + j * d := by
          rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hle]
        exact hmod_cancel (a + i * d) ((j - i) * d) (by rw [h1, hmod])
      rcases prime_dvd_mul_imp hp hsub with hji | hd_div
      · have hzero : j - i = 0 := by
          obtain ⟨k, hk⟩ := hji
          cases k with
          | zero => omega
          | succ k' =>
            have : p ≤ j - i := by rw [hk]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos k')
            omega
        omega
      · exfalso
        have := Nat.le_of_dvd (by omega) hd_div; omega
    · have hsub : p ∣ (i - j) * d := by
        have h1 : a + j * d + (i - j) * d = a + i * d := by
          rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega : j ≤ i)]
        exact hmod_cancel (a + j * d) ((i - j) * d) (by rw [h1, ← hmod])
      rcases prime_dvd_mul_imp hp hsub with hij | hd_div
      · have hzero : i - j = 0 := by
          obtain ⟨k, hk⟩ := hij
          cases k with
          | zero => omega
          | succ k' =>
            have : p ≤ i - j := by rw [hk]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos k')
            omega
        omega
      · exfalso
        have := Nat.le_of_dvd (by omega) hd_div; omega
  -- Pigeonhole on `[0, p)`: an injective map `f : [0, p) → [0, p)` is surjective!
  let f : Nat → Nat := fun i => (a + i * d) % p
  have hsum_all : listSum (List.range p) (fun r => listSum (List.range p) (fun i => if f i == r then 1 else 0)) = p := by
    rw [listSum_range_swap]
    have hinner : ∀ i ∈ List.range p, listSum (List.range p) (fun r => if f i == r then 1 else 0) = 1 :=
      fun i _ => listSum_range_beq_left p (f i) (Nat.mod_lt _ hp0)
    rw [listSum_congr hinner, listSum_const, List.length_range, Nat.mul_one]
  have hle1 : ∀ r ∈ List.range p, listSum (List.range p) (fun i => if f i == r then 1 else 0) ≤ 1 := by
    intro r _
    by_cases h0 : listSum (List.range p) (fun i => if f i == r then 1 else 0) = 0
    · omega
    · obtain ⟨i0, hi0_mem, hi0_pos⟩ := exists_of_listSum_pos (by omega : 0 < listSum (List.range p) (fun i => if f i == r then 1 else 0))
      have hi0 : i0 < p := List.mem_range.mp hi0_mem
      have hfi0 : f i0 = r := by
        cases hq : (f i0 == r) with
        | false => simp [hq] at hi0_pos
        | true => exact beq_iff_eq.mp hq
      have hcon : listSum (List.range p) (fun i => if f i == r then 1 else 0) =
          listSum (List.range p) (fun i => if i0 == i then 1 else 0) :=
        listSum_congr (fun i hi_mem => by
          have hi := List.mem_range.mp hi_mem
          by_cases heq : i0 = i
          · subst heq; simp [hfi0]
          · have hne1 : (i0 == i) = false := beq_false_of_ne heq
            have hne2 : (f i == r) = false := beq_false_of_ne (fun h => heq (hinj i0 i hi0 hi (hfi0.trans h.symm)))
            simp [hne1, hne2])
      rw [hcon, listSum_range_beq_left p i0 hi0]
      exact Nat.le_refl 1
  -- If `u % p` had count 0, total sum would be `≤ p - 1`, contradicting `= p`!
  have hpos_u : 0 < listSum (List.range p) (fun i => if f i == u % p then 1 else 0) := by
    by_cases h0 : listSum (List.range p) (fun i => if f i == u % p then 1 else 0) = 0
    · exfalso
      let r0 := u % p
      have hr0 : r0 < p := Nat.mod_lt u hp0
      have hsplit : listSum (List.range p) (fun r => listSum (List.range p) (fun i => if f i == r then 1 else 0)) ≤ p - 1 := by
        have h1 : listSum (List.range p) (fun r => listSum (List.range p) (fun i => if f i == r then 1 else 0)) ≤
            listSum (List.range p) (fun r => if r == r0 then 0 else 1) :=
          listSum_le_congr (fun r hr => by
            by_cases heq : r = r0
            · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_of_eq h0
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hle1 r hr)
        have h2 : listSum (List.range p) (fun r => if r == r0 then 0 else 1) +
            listSum (List.range p) (fun r => if r == r0 then 1 else 0) = p := by
          rw [← listSum_add]
          have hc : listSum (List.range p) (fun r => (if (r == r0) = true then 0 else 1) + (if (r == r0) = true then 1 else 0)) =
              listSum (List.range p) (fun _ => 1) :=
            listSum_congr (fun r _ => by cases (r == r0) <;> rfl)
          rw [hc, listSum_const, List.length_range, Nat.mul_one]
        have h3 : 1 ≤ listSum (List.range p) (fun r => if r == r0 then 1 else 0) := by
          rw [listSum_range_beq_val p r0 1 hr0]; exact Nat.le_refl 1
        omega
      omega
    · omega
  obtain ⟨i, hi_mem, hi_pos⟩ := exists_of_listSum_pos hpos_u
  refine ⟨i, List.mem_range.mp hi_mem, ?_⟩
  cases hq : (f i == u % p) with
  | false => simp [hq] at hi_pos
  | true => exact beq_iff_eq.mp hq

/-! ### Explicit Sharp Residue-Class Transversal Witnesses (`p - 1 + s`) -/

/-- Canonical sharp transversal of size `p - 1 + s` on `[1, p*(p-1) + s]` (`0 ≤ s < p`):
    takes the full residue class `p` (`{p, 2p, ..., (p-1)p}`, size `p - 1`) plus the `s` tail points
    `{p*(p-1) + 1, ..., p*(p-1) + s}` (one point in each long class `1, ..., s`). -/
def canonWitness (p s : Nat) (x : Nat) : Bool :=
  decide (x % p = 0) || decide (p * (p - 1) < x ∧ x ≤ p * (p - 1) + s)

theorem canonWitness_count {p s : Nat} (hp : 2 ≤ p) (_hs : s < p) :
    countIcc (p * (p - 1) + s) (canonWitness p s) = p - 1 + s := by
  rw [Nat.mul_comm p (p - 1), countIcc_eq_countSeg, countSeg_add, countSeg_mul]
  have hblock : ∀ q ∈ List.range (p - 1), countSeg (1 + q * p) p (canonWitness p s) = 1 := by
    intro q hq
    have hq_lt : q < p - 1 := List.mem_range.mp hq
    unfold countSeg
    have hcon : listSum (List.range p) (fun i => if canonWitness p s (1 + q * p + i) = true then 1 else 0) =
        listSum (List.range p) (fun i => if i == p - 1 then 1 else 0) :=
      listSum_congr (fun i hi => by
        have hilt := List.mem_range.mp hi
        have hle_m : 1 + q * p + i ≤ p * (p - 1) := by
          have h1 : (q + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.mul_comm (p - 1) p] at h1
          rw [Nat.succ_mul] at h1; omega
        have hnot_tail : ¬ (p * (p - 1) < 1 + q * p + i ∧ 1 + q * p + i ≤ p * (p - 1) + s) := by omega
        by_cases heq : i = p - 1
        · subst heq
          have hmod0 : (1 + q * p + (p - 1)) % p = 0 := by
            have : 1 + q * p + (p - 1) = (q + 1) * p := by rw [Nat.succ_mul]; omega
            rw [this, Nat.mul_mod_left]
          simp [canonWitness, hmod0]
        · have hmodne : (1 + q * p + i) % p ≠ 0 := by
            have h1 : (1 + q * p + i) % p = (1 + i) % p := by
              have : 1 + q * p + i = (1 + i) + q * p := by omega
              rw [this, Nat.add_mul_mod_self_right]
            rw [h1]; have : 1 + i < p := by omega
            rw [Nat.mod_eq_of_lt this]; omega
          simp [canonWitness, hmodne, hnot_tail, beq_false_of_ne heq])
    rw [hcon]
    exact listSum_range_beq_val p (p - 1) 1 (by omega)
  have hmain : listSum (List.range (p - 1)) (fun q => countSeg (1 + q * p) p (canonWitness p s)) = p - 1 := by
    rw [listSum_congr hblock, listSum_const, List.length_range, Nat.mul_one]
  have htail : countSeg (1 + (p - 1) * p) s (canonWitness p s) = s := by
    unfold countSeg
    have hcon : listSum (List.range s) (fun i => if canonWitness p s (1 + (p - 1) * p + i) = true then 1 else 0) =
        listSum (List.range s) (fun _ => 1) :=
      listSum_congr (fun i hi => by
        have hilt := List.mem_range.mp hi
        have hmul : (p - 1) * p = p * (p - 1) := Nat.mul_comm _ _
        simp [canonWitness, hmul]; omega)
    rw [hcon, listSum_const, List.length_range, Nat.mul_one]
  rw [hmain, htail]

theorem canonWitness_isTransversal {p s : Nat} (hp : IsPrimeNat p) (hs : s < p) :
    IsAPTransversal p (p * (p - 1) + s) (canonWitness p s) := by
  intro a d hd ha hle
  have hp2 := hp.1
  have hd_le_p : d ≤ p := by
    by_cases hgt : p < d
    · exfalso
      have h1 : (p - 1) * (p + 1) ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) (by omega)
      have h2 : (p - 1) * (p + 1) = p * (p - 1) + (p - 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    · omega
  by_cases hdp : d < p
  · obtain ⟨i, hi, hmod⟩ := prime_ap_hits_every_residue (a := a) (d := d) (u := 0) hp hd hdp
    exact ⟨i, hi, by simp [canonWitness, hmod]⟩
  · have hdeq : d = p := by omega
    rw [hdeq] at hle ⊢
    refine ⟨p - 1, by omega, ?_⟩
    have hgt : p * (p - 1) < a + (p - 1) * p := by rw [Nat.mul_comm (p - 1) p]; omega
    simp only [canonWitness, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨hgt, hle⟩

/-- Any transversal on `[1, p*(p-1) + s]` (`0 ≤ s < p`) containing an entire residue class mod `p`
    has cardinality at least `p - 1 + s`. -/
theorem hasFullClass_count_ge {p s : Nat} {H : Nat → Bool}
    (hp : 2 ≤ p) (hs : s < p)
    (htr : IsAPTransversal p (p * (p - 1) + s) H)
    (hfc : HasFullClass p (p * (p - 1) + s) H) :
    p - 1 + s ≤ countIcc (p * (p - 1) + s) H := by
  obtain ⟨u, hu1, hup, hCu⟩ := hfc
  -- Partition `[1, p*(p-1) + s]` by residue `r ∈ [1, p]` (`r = 1 .. p`):
  -- Class `u` has `p` elements if `u ≤ s`, else `p - 1` elements (all in `H`).
  -- Every long class `r ∈ {1, ..., s}` is a `p`-AP of step `p` inside `[1, p*(p-1)+s]`,
  -- so it MUST contain at least 1 hit in `H`!
  -- Sum over all `r ∈ [0, p)` (where residue `r` represents `r + 1`):
  let classCount (r : Nat) : Nat :=
    listSum (List.range (p * (p - 1) + s)) (fun i => if (i + 1) % p == (r + 1) % p && H (i + 1) then 1 else 0)
  have hsum_eq : countIcc (p * (p - 1) + s) H = listSum (List.range p) classCount := by
    unfold countIcc classCount
    rw [listSum_range_swap]
    apply listSum_congr; intro i _
    cases hH : H (i + 1) with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      symm; rw [listSum_const, Nat.mul_zero]
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      have hmod_lt : (i + 1) % p < p := Nat.mod_lt _ (by omega)
      -- Unique `r < p` with `(r + 1) % p = (i + 1) % p`!
      let r0 := if (i + 1) % p = 0 then p - 1 else (i + 1) % p - 1
      have hr0_lt : r0 < p := by dsimp [r0]; split <;> omega
      have huniq : ∀ r < p, ((i + 1) % p == (r + 1) % p) = (r0 == r) := by
        intro r hr
        by_cases heq : r0 = r
        · subst heq; simp only [beq_self_eq_true]
          have hmod_eq : (r0 + 1) % p = (i + 1) % p := by
            dsimp only [r0]; split
            · rename_i h0; rw [show p - 1 + 1 = p by omega, Nat.mod_self, h0]
            · rename_i hne; rw [show (i + 1) % p - 1 + 1 = (i + 1) % p by omega, Nat.mod_eq_of_lt hmod_lt]
          simp [hmod_eq]
        · have hne1 : (r0 == r) = false := beq_false_of_ne heq
          have hne2 : ((i + 1) % p == (r + 1) % p) = false := beq_false_of_ne (by
            intro h; apply heq; dsimp only [r0]
            by_cases hrm : r + 1 = p
            · rw [hrm, Nat.mod_self] at h; rw [h]; simp; omega
            · have hlt : r + 1 < p := by omega
              rw [Nat.mod_eq_of_lt hlt] at h; rw [h]; split <;> omega)
          rw [hne1, hne2]
      have hcon : listSum (List.range p) (fun r => if ((i + 1) % p == (r + 1) % p) = true then 1 else 0) =
          listSum (List.range p) (fun r => if r0 == r then 1 else 0) :=
        listSum_congr (fun r hr => by rw [huniq r (List.mem_range.mp hr)])
      rw [hcon]
      exact (listSum_range_beq_left p r0 hr0_lt).symm
  -- Lower bound each `classCount r`!
  have hlong_ge1 : ∀ r, r < s → 1 ≤ classCount r := by
    intro r hr
    have hap : r + 1 + (p - 1) * p ≤ p * (p - 1) + s := by rw [Nat.mul_comm (p - 1) p]; omega
    obtain ⟨i, hi, hHi⟩ := htr (r + 1) p (by omega) (by omega) hap
    let x := r + 1 + i * p
    have hx_lt : x - 1 < p * (p - 1) + s := by
      have h1 : i * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_comm (p - 1) p] at h1; dsimp [x]; omega
    have hmem : x - 1 ∈ List.range (p * (p - 1) + s) := List.mem_range.mpr hx_lt
    have hge := listSum_ge_of_mem (f := fun j => if (j + 1) % p == (r + 1) % p && H (j + 1) then 1 else 0) hmem
    have hx1 : x - 1 + 1 = x := by dsimp [x]; omega
    have hmod : x % p = (r + 1) % p := by dsimp [x]; rw [Nat.add_mul_mod_self_right]
    rw [hx1, hmod, hHi] at hge; simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at hge; exact hge
  -- Exact count of class `u - 1`: `p` if `u ≤ s`, else `p - 1`!
  have hu_cnt : (if u ≤ s then p else p - 1) ≤ classCount (u - 1) := by
    let k := if u ≤ s then p else p - 1
    -- Every `u + q * p` for `q < k` lies in `[1, p*(p-1) + s]` and has `H (u + q * p) = true`!
    have hsub : ∀ q < k, u + q * p ≤ p * (p - 1) + s := by
      intro q hq; dsimp only [k] at hq
      split at hq
      · have h1 : q * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_comm (p - 1) p] at h1; omega
      · have h1 : (q + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul, Nat.mul_comm (p - 1) p] at h1; omega
    -- Count hits in `[1, p*(p-1)+s]` restricted to the `p-1` blocks plus tail!
    have hge_blocks : ∀ n, n ≤ k → n ≤ listSum (List.range (u + (n - 1) * p))
        (fun i => if (i + 1) % p == (u - 1 + 1) % p && H (i + 1) then 1 else 0) := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        cases m with
        | zero =>
          simp only [Nat.zero_add, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hmem : u - 1 ∈ List.range u := List.mem_range.mpr (by omega)
          have h1 := listSum_ge_of_mem (f := fun i => if (i + 1) % p == (u - 1 + 1) % p && H (i + 1) then 1 else 0) hmem
          have hHu : H u = true := hCu u hu1 (by have := hsub 0 (by omega); omega) rfl
          have hu_eq : u - 1 + 1 = u := by omega
          have h1' : (if (u % p == u % p && H u) = true then 1 else 0) ≤
              listSum (List.range u) (fun i => if ((i + 1) % p == (u - 1 + 1) % p && H (i + 1)) = true then 1 else 0) := by
            simpa [hu_eq] using h1
          rw [hHu] at h1'; simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at h1'; exact h1'
        | succ m' =>
          have hprev := ih (by omega)
          have heq_len : u + (m' + 1) * p = (u + m' * p) + p := by rw [Nat.succ_mul]; omega
          rw [show m' + 1 + 1 - 1 = m' + 1 by omega, heq_len, listSum_range_add]
          have hnew_pos : 1 ≤ listSum (List.range p) (fun i =>
              if (u + m' * p + i + 1) % p == (u - 1 + 1) % p && H (u + m' * p + i + 1) then 1 else 0) := by
            have hmem : p - 1 ∈ List.range p := List.mem_range.mpr (by omega)
            have h1 := listSum_ge_of_mem (f := fun i => if (u + m' * p + i + 1) % p == (u - 1 + 1) % p && H (u + m' * p + i + 1) then 1 else 0) hmem
            have hx_eq : u + m' * p + (p - 1) + 1 = u + (m' + 1) * p := by rw [Nat.succ_mul]; omega
            have hle_x : u + (m' + 1) * p ≤ p * (p - 1) + s := hsub (m' + 1) (by omega)
            have hHx : H (u + (m' + 1) * p) = true := hCu _ (by omega) hle_x (by rw [Nat.add_mul_mod_self_right])
            have hu_eq : u - 1 + 1 = u := by omega
            have h1' : (if ((u + (m' + 1) * p) % p == u % p && H (u + (m' + 1) * p)) = true then 1 else 0) ≤
                listSum (List.range p) (fun i => if ((u + m' * p + i + 1) % p == (u - 1 + 1) % p && H (u + m' * p + i + 1)) = true then 1 else 0) := by
              simpa [hx_eq, hu_eq] using h1
            rw [Nat.add_mul_mod_self_right, hHx] at h1'; simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at h1'; exact h1'
          have hm'_eq : m' + 1 - 1 = m' := by omega
          rw [hm'_eq] at hprev; omega
    have hkm : u + (k - 1) * p ≤ p * (p - 1) + s := hsub (k - 1) (by dsimp [k]; split <;> omega)
    have hmono : ∀ a b, a ≤ b →
        listSum (List.range a) (fun i => if (i + 1) % p == (u - 1 + 1) % p && H (i + 1) then 1 else 0) ≤
        listSum (List.range b) (fun i => if (i + 1) % p == (u - 1 + 1) % p && H (i + 1) then 1 else 0) := by
      intro a b hab
      rw [show b = a + (b - a) by omega, listSum_range_add]; omega
    exact Nat.le_trans (hge_blocks k (Nat.le_refl k)) (hmono _ _ hkm)
  -- Sum the lower bounds across `r ∈ [0, p)`!
  rw [hsum_eq]
  have hlow : listSum (List.range p) (fun r =>
      if r == u - 1 then (if u ≤ s then p else p - 1)
      else if r < s then 1 else 0) ≤ listSum (List.range p) classCount :=
    listSum_le_congr (fun r hr => by
      by_cases heq : r = u - 1
      · subst heq; simp [hu_cnt]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hlt; exact hlong_ge1 r hlt
        · exact Nat.zero_le _)
  have hsum_low : listSum (List.range p) (fun r =>
      if r == u - 1 then (if u ≤ s then p else p - 1)
      else if r < s then 1 else 0) = p - 1 + s := by
    have hsplit : ∀ n a, a < n →
        listSum (List.range n) (fun r => if r == a then (if u ≤ s then p else p - 1) else if r < s then 1 else 0) =
        (if u ≤ s then p else p - 1) + listSum (List.range n) (fun r => if r == a then 0 else if r < s then 1 else 0) := by
      intro n a ha
      have hadd := listSum_add (List.range n) (fun r => if r == a then (if u ≤ s then p else p - 1) else 0)
        (fun r => if r == a then 0 else if r < s then 1 else 0)
      have hcon : listSum (List.range n) (fun r => if r == a then (if u ≤ s then p else p - 1) else if r < s then 1 else 0) =
          listSum (List.range n) (fun r => (if r == a then (if u ≤ s then p else p - 1) else 0) +
            (if r == a then 0 else if r < s then 1 else 0)) :=
        listSum_congr (fun r _ => by cases (r == a) <;> simp)
      rw [hcon, hadd]
      congr 1
      exact listSum_range_beq_val n a (if u ≤ s then p else p - 1) ha
    rw [hsplit p (u - 1) (by omega)]
    have hrest : listSum (List.range p) (fun r => if r == u - 1 then 0 else if r < s then 1 else 0) =
        if u ≤ s then s - 1 else s := by
      have htot : listSum (List.range p) (fun r => if r < s then 1 else 0) = s := by
        rw [show p = s + (p - s) by omega, listSum_range_add]
        have h1 : listSum (List.range s) (fun r => if r < s then 1 else 0) = s := by
          rw [listSum_congr (g := fun _ => 1) (fun r hr => by have := List.mem_range.mp hr; simp [this]),
              listSum_const, List.length_range, Nat.mul_one]
        have h2 : listSum (List.range (p - s)) (fun i => if s + i < s then 1 else 0) = 0 := by
          rw [listSum_congr (g := fun _ => 0) (fun i _ => by simp [show ¬(s + i < s) by omega]),
              listSum_const, Nat.mul_zero]
        omega
      have hsub : listSum (List.range p) (fun r => if r == u - 1 then 0 else if r < s then 1 else 0) +
          listSum (List.range p) (fun r => if r == u - 1 then (if r < s then 1 else 0) else 0) = s := by
        rw [← listSum_add]
        have hc := listSum_congr (l := List.range p)
          (f := fun r => (if r == u - 1 then 0 else if r < s then 1 else 0) +
            (if r == u - 1 then (if r < s then 1 else 0) else 0))
          (g := fun r => if r < s then 1 else 0)
          (fun r _ => by cases (r == u - 1) <;> simp)
        rw [hc, htot]
      have hpt : listSum (List.range p) (fun r => if r == u - 1 then (if r < s then 1 else 0) else 0) =
          if u ≤ s then 1 else 0 := by
        have hcon : listSum (List.range p) (fun r => if (r == u - 1) = true then (if r < s then 1 else 0) else 0) =
            listSum (List.range p) (fun r => if (r == u - 1) = true then (if u - 1 < s then 1 else 0) else 0) :=
          listSum_congr (fun r _ => by
            by_cases h : r = u - 1
            · subst h; simp
            · simp [beq_false_of_ne h])
        rw [hcon, listSum_range_beq_val p (u - 1) (if u - 1 < s then 1 else 0) (by omega)]
        by_cases hus : u ≤ s
        · have : u - 1 < s := by omega
          simp [hus, this]
        · have : ¬ (u - 1 < s) := by omega
          simp [hus, this]
      rw [hpt] at hsub
      by_cases hus : u ≤ s <;> simp [hus] at hsub ⊢ <;> omega
    rw [hrest]
    by_cases hus : u ≤ s <;> simp [hus] <;> omega
  omega

end MRST
