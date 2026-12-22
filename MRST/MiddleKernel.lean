/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pure zero-Mathlib, zero-`native_decide` bitmask-rejection engine (`MRST.MiddleKernel`)
for intermediate primes `p ∈ {11, 13, 17, 19}`:
  1. Complete singleton-word trie (`words`) proved complete against `checkSinglesComplete`.
  2. Packed big-Nat bitmask rejector (`fastReject`) proved sound against `checkCert`.
  3. Algebraic `maxRun ≤ 8` pattern guard (`guardMaxRun8`) proved sound for `p ∈ {17, 19}`
     via `no_transversal_ge9_run_17_19` (cutting `p = 17` from 153 to 61 patterns and
     `p = 19` from 190 to 45 patterns).
-/
module

public import MRST.MainTheorem
public import MRST.SmallPrimesCore

@[expose] public section

namespace MRST.MiddleKernel

/-! ### Part 1: Complete Singleton-Word Trie -/

def consistent (p u i x y : Nat) : Bool :=
  decide (y ≤ x) && decide ((x - y) % i = 0) &&
  (List.range (u + 1)).all (fun d =>
    if !(decide (i < d ∧ d ≤ u)) then true
    else decide ((i * p + y - x) % d ≠ 0))

def extendible (p u x : Nat) (w : List Nat) : Bool :=
  (List.range w.length).all (fun i => consistent p u (i + 1) x (w.getD i 0))

def generate (p u : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (generate p u n).flatMap (fun w =>
      ((List.range p).filter (fun i => extendible p u (i + 1) w)).map (fun i => (i + 1) :: w))

def words (p u : Nat) : List (List Nat) := generate p u u

private theorem generated {p u : Nat} (w : List Nat)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ p)
    (hc : ∀ i j, i < j → j < w.length →
      consistent p u (j - i) (w.getD i 0) (w.getD j 0) = true) :
    w ∈ generate p u w.length := by
  induction w with
  | nil => simp [generate]
  | cons x w ih =>
    have hx := hb x (by simp)
    have ha : w ∈ generate p u w.length := by
      apply ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
      intro i j hi hj
      have h := hc (i + 1) (j + 1) (by omega) (by simp [hj])
      simpa [List.getD] using h
    rw [List.length_cons, generate]
    apply List.mem_flatMap.mpr
    refine ⟨w, ha, List.mem_map.mpr ⟨x - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,
      by simp [Nat.sub_add_cancel hx.1]⟩⟩
    rw [Nat.sub_add_cancel hx.1, extendible, List.all_eq_true]
    intro i hi
    have h := hc 0 (i + 1) (by omega) (by simp [List.mem_range.mp hi])
    simpa [List.getD] using h

theorem allWords {p : Nat} (w : List Nat)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ p)
    (hv : isLocalValidWord p w = true) :
    w ∈ words p w.length := by
  apply generated w hb
  intro i j hlt hj
  unfold isLocalValidWord at hv
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp hv i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr hj)
  simpa only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, consistent] using h

theorem words_complete (p u : Nat) :
    checkSinglesComplete p u (words p u) = true := by
  unfold checkSinglesComplete
  suffices aux : ∀ m n (acc : List Nat), m ≤ p → acc.length + n = u →
      (∀ x ∈ acc, 1 ≤ x ∧ x ≤ p) →
      allNoninc m n acc (fun w => !isLocalValidWord p w || (words p u).contains w) = true by
    exact aux p u [] (by omega) (by simp) (by simp)
  intro m n
  induction n generalizing m with
  | zero =>
    intro acc _ ha hb
    simp only [allNoninc]
    cases hv : isLocalValidWord p acc.reverse
    · simp
    have hc := allWords _ (by simpa using hb) hv
    have le : acc.reverse.length = u := by simp; omega
    rw [le] at hc
    simp [hc]
  | succ n ih =>
    intro acc hm ha hb
    rw [allNoninc, List.all_eq_true]
    intro i hi
    have hi' := List.mem_range.mp hi
    apply ih (i + 1) ((i + 1) :: acc) (by omega) (by simp; omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb x hx'

/-! ### Part 2: Packed Big-Nat Bitmask Rejector & Soundness -/

def bits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a ||| bits f as

def cut (p : Nat) : Nat := p * (p - 1) + 3

def edges (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun d =>
    (List.range (cut k - (k - 1) * (d + 1))).map fun i => (i + 1, d + 1)

/-- Compact stride `384` suffices for all `p ≤ 19` (`cut 19 = 345 < 384`),
    making big-Nat bitmasks 25% tighter than stride 512 while keeping all proofs identical! -/
def idx (e : Nat × Nat) : Nat := 384 * e.2 + e.1

def goalMask (k : Nat) : Nat := bits (fun e => 2 ^ idx e) (edges k)

def stencil (k : Nat) : Nat :=
  bits (fun d => bits (fun j => 2 ^ (384 * (d + 1) - j * (d + 1))) (List.range k)) (List.range k)

def mark (k x : Nat) : Nat := stencil k <<< x
def hit (k : Nat) (xs : List Nat) : Nat := bits (mark k) xs
def area (k : Nat) (iv : Nat × Nat) : Nat := hit k ((List.range (iv.2 + 1 - iv.1)).map (iv.1 + ·))
def later (k : Nat) (parts : List Part) : Nat := bits (area k) (parts.map (partInterval k))

def input (k : Nat) : List Part → List (Nat × List Nat)
  | [] => []
  | pt :: ps => (later k ps, (partOpts k (words k) pt).map (hit k)) :: input k ps

def batchInput (p t : Nat) (ws : Nat → List (List Nat)) :
    List Part → List (Nat × List Nat)
  | [] => []
  | pt :: ps =>
    let pack := bits (fun j => t <<< j)
    let region := fun iv : Nat × Nat => pack ((List.range (iv.2 + 1 - iv.1)).map (iv.1 + ·))
    (bits region (ps.map (partInterval p)), (partOpts p ws pt).map pack) :: batchInput p t ws ps

theorem batch_correct (p : Nat) (ps : List Part) :
    batchInput p (stencil p) (words p) ps = input p ps := by
  induction ps with
  | nil => rfl
  | cons pt ps ih => rw [batchInput, input, ih]; rfl

def reject (goal : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], _ => false
  | (other, opts) :: ps, active =>
    opts.all (fun mask => (((active ||| mask ||| other) &&& goal) != goal) ||
      reject goal ps (active ||| mask))

def residual (g u : Nat) : Nat := g ^^^ (g &&& u)

theorem residual_correct (g a b m : Nat) :
    (residual g (a ||| b) &&& m = residual g (a ||| b)) ↔
    (((a ||| m ||| b) &&& g) = g) := by
  rw [Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq]
  apply forall_congr'
  intro i
  simp only [residual, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
  cases g.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> decide

def fastReject (g : Nat) : List (Nat × List Nat) → Nat → Bool
  | [], _ => false
  | (other, opts) :: ps, a =>
    let todo := residual g (a ||| other)
    opts.all (fun m => ((todo &&& m) != todo) || fastReject g ps (a ||| m))

theorem fast_correct (g : Nat) (ps : List (Nat × List Nat)) (a : Nat) :
    fastReject g ps a = reject g ps a := by
  induction ps generalizing a with
  | nil => rfl
  | cons pt ps ih =>
    obtain ⟨b, opts⟩ := pt
    rw [fastReject, reject]
    apply congrArg (fun f => opts.all f)
    funext m
    simp only [ih]
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne, residual_correct]

private theorem bits_iff {α : Type} {f : α → Nat} {xs : List α} {n : Nat} :
    (bits f xs).testBit n = true ↔ ∃ x ∈ xs, (f x).testBit n = true := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => simp [bits, Nat.testBit_or, ih]

private theorem legal {k : Nat} {e : Nat × Nat} (he : e ∈ edges k) :
    edgeInRange k (cut k) e.1 e.2 = true ∧ e.2 ≤ k := by
  obtain ⟨j, hk, h⟩ := List.mem_flatMap.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_range] at hi hk
  simp only [edgeInRange, decide_eq_true_eq]
  omega

private theorem marked {k : Nat} (hkmax : k ≤ 384) {e : Nat × Nat} (he : e ∈ edges k) {x : Nat}
    (hx : x ∈ edgePoints k e.1 e.2) : (mark k x).testBit (idx e) = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := List.mem_range.mp hj
  have hd := (legal he).2
  have hpos : 1 ≤ e.2 := (of_decide_eq_true (legal he).1).1
  have hjd := Nat.mul_le_mul_right e.2 (show j ≤ 384 by omega)
  rw [mark, Nat.testBit_shiftLeft, Bool.and_eq_true]
  have hlt : idx e ≥ e.1 + j * e.2 := by unfold idx; omega
  refine ⟨decide_eq_true hlt, ?_⟩
  apply bits_iff.mpr
  refine ⟨e.2 - 1, List.mem_range.mpr (by omega), bits_iff.mpr ⟨j, hj, ?_⟩⟩
  simp only [show e.2 - 1 + 1 = e.2 by omega, Nat.testBit_two_pow, idx, decide_eq_true_eq]
  omega

private theorem available {k : Nat} {ps : List Part} {x : Nat}
    (h : inIntervals (ps.map (partInterval k)) x = true) {n : Nat}
    (hm : (mark k x).testBit n = true) : (later k ps).testBit n = true := by
  obtain ⟨iv, hi, hx⟩ := List.any_eq_true.mp h
  have h' := of_decide_eq_true hx
  apply bits_iff.mpr
  refine ⟨iv, hi, bits_iff.mpr ⟨x, ?_, hm⟩⟩
  exact List.mem_map.mpr ⟨x - iv.1, List.mem_range.mpr (by omega), by omega⟩

private def mandatory (k : Nat) (chosen : List Nat) (ps : List Part) : List (Nat × Nat) :=
  (edges k).filter (fun e => edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2)

private theorem covered {k : Nat} (hkmax : k ≤ 384) {chosen opt : List Nat} {ps : List Part} {acc : Nat}
    (hacc : ∀ x ∈ chosen, ∀ n, (mark k x).testBit n = true → acc.testBit n = true)
    (ho : (mandatory k chosen ps).all (fun e => edgeHitBy k e.1 e.2 opt) = true) :
    ((acc ||| hit k opt ||| later k ps) &&& goalMask k) = goalMask k := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  cases hg : (goalMask k).testBit n with
  | false => simp
  | true =>
    obtain ⟨e, he, hn⟩ := bits_iff.mp hg
    have hn' := of_decide_eq_true (show decide (idx e = n) = true from
      (Nat.testBit_two_pow.symm ▸ hn))
    subst n
    by_cases hm : edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2 = true
    · have h := List.all_eq_true.mp ho e (List.mem_filter.mpr ⟨he, hm⟩)
      obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp h
      have hbit : (hit k opt).testBit (idx e) = true :=
        bits_iff.mpr ⟨x, List.contains_iff_mem.mp hc, marked hkmax he hx⟩
      simp [hbit]
    · apply Classical.byContradiction
      intro h
      apply hm
      apply List.all_eq_true.mpr
      intro x hx
      have hbit := marked hkmax he hx
      cases hc : chosen.contains x
      · cases hi : inIntervals (ps.map (partInterval k)) x
        · rfl
        · simp [available hi hbit] at h
      · simp [hacc x (List.contains_iff_mem.mp hc) _ hbit] at h

private theorem assemble {k : Nat} {ps : List Part} {chosen : List Nat} {opts : List (List Nat)}
    (h : ∀ opt ∈ opts, ∃ c, checkCert k (cut k) (words k) ps (opt ++ chosen) c = true) :
    ∃ cs, checkKids k (cut k) (words k) ps chosen opts cs = true := by
  induction opts with
  | nil => exact ⟨[], rfl⟩
  | cons opt opts ih =>
    obtain ⟨c, hc⟩ := h opt (List.mem_cons_self ..)
    obtain ⟨cs, hcs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨c :: cs, ?_⟩
    rw [checkKids, hc, hcs]
    rfl

theorem realize {k : Nat} (hkmax : k ≤ 384) {parts : List Part} {acc : Nat} {chosen : List Nat}
    (hacc : ∀ x ∈ chosen, ∀ n, (mark k x).testBit n = true → acc.testBit n = true)
    (h : reject (goalMask k) (input k parts) acc = true) :
    ∃ c, checkCert k (cut k) (words k) parts chosen c = true := by
  induction parts generalizing chosen acc with
  | nil => simp [input, reject] at h
  | cons pt ps ih =>
    rw [input, reject] at h
    let m := mandatory k chosen ps
    let opts := (partOpts k (words k) pt).filter (fun opt => m.all (fun e => edgeHitBy k e.1 e.2 opt))
    have hm : m.all (fun e => edgeInRange k (cut k) e.1 e.2 &&
        edgeMissed k chosen (ps.map (partInterval k)) e.1 e.2) = true := by
      apply List.all_eq_true.mpr
      intro e he
      have t := List.mem_filter.mp he
      exact (Bool.and_eq_true _ _).mpr ⟨(legal t.1).1, t.2⟩
    have ok : ∀ opt ∈ opts, ∃ c, checkCert k (cut k) (words k) ps (opt ++ chosen) c = true := by
      intro opt hopt
      have ho := List.mem_filter.mp hopt
      have z := List.all_eq_true.mp h (hit k opt) (List.mem_map.mpr ⟨opt, ho.1, rfl⟩)
      rw [covered hkmax hacc ho.2] at z
      have zz : reject (goalMask k) (input k ps) (acc ||| hit k opt) = true := by simpa using z
      apply ih _ zz
      intro x hx n hb
      rw [Nat.testBit_or]
      rcases List.mem_append.mp hx with hx | hx
      · have t : (hit k opt).testBit n = true := bits_iff.mpr ⟨x, hx, hb⟩
        simp [t]
      · simp [hacc x hx n hb]
    obtain ⟨cs, hcs⟩ := assemble ok
    refine ⟨.step m cs, ?_⟩
    rw [checkCert]
    exact (Bool.and_eq_true _ _).mpr ⟨hm, hcs⟩

theorem proofOfFastReject {k : Nat} (hkmax : k ≤ 384) {parts : List Part}
    (h : fastReject (goalMask k) (batchInput k (stencil k) (words k) parts) 0 = true) :
    ∃ c, checkCert k (cut k) (words k) parts [] c = true := by
  rw [batch_correct, fast_correct] at h
  exact realize hkmax (by simp) h

/-! ### Part 3: Pattern Entrypoints (Full for `p = 11, 13` and `maxRun ≤ 8` for `p = 17, 19`) -/

def testPatternFast (p x y : Nat) (ps : List Part) : Bool :=
  validPattern p x y ps && fastReject (goalMask p) (batchInput p (stencil p) (words p) ps) 0

theorem certOfTestFast {p x y : Nat} (hpmax : p ≤ 384) {ps : List Part}
    (h : testPatternFast p x y ps = true) :
    ∃ parts cert, validPattern p x y parts = true ∧
      checkCert p (p * (p - 1) + 3) (words p) parts [] cert = true := by
  obtain ⟨hvp, hrej⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨c, hc⟩ := proofOfFastReject hpmax hrej
  exact ⟨ps, c, hvp, hc⟩

/-- Batch checker computing `stencil p`, `goalMask p`, and `words p` ONCE per shard. -/
def checkBatch (p : Nat) (cases : List (Nat × Nat × List Part)) : Bool :=
  let t := stencil p
  let g := goalMask p
  let ws := words p
  cases.all (fun c => validPattern p c.1 c.2.1 c.2.2 && fastReject g (batchInput p t ws c.2.2) 0)

theorem certOfCheckBatch {p : Nat} (hpmax : p ≤ 384) {cases : List (Nat × Nat × List Part)}
    (h : checkBatch p cases = true) {x y : Nat} {ps : List Part}
    (hmem : (x, y, ps) ∈ cases) :
    ∃ parts cert, validPattern p x y parts = true ∧
      checkCert p (p * (p - 1) + 3) (words p) parts [] cert = true := by
  have h1 := List.all_eq_true.mp h (x, y, ps) hmem
  exact certOfTestFast hpmax h1

/-- Algebraic `maxRun ≤ 8` pattern guard for `p ∈ {17, 19}`:
    retains ONLY the 61 patterns (`p = 17`) and 45 patterns (`p = 19`) with no singleton run of length `≥ 9`. -/
def guardMaxRun8 (p x y : Nat) : Bool :=
  decide (x ≤ 8 ∧ (x = y ∨ y - x - 1 ≤ 8) ∧ p - 2 - y ≤ 8)

theorem exclude_17_19_maxRun8 {p : Nat} (hp : IsPrimeNat p) (hp1719 : p = 17 ∨ p = 19)
    (hcerts : ∀ x y, x ≤ y → y < p → guardMaxRun8 p x y = true →
      ∃ parts cert, validPattern p x y parts = true ∧
        checkCert p (p * (p - 1) + 3) (words p) parts [] cert = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H := by
  have hp5 : 5 ≤ p := by rcases hp1719 with rfl | rfl <;> omega
  refine exclude_small_prime_from_certs_guarded hp5 (words p) (fun u _ _ => words_complete p u)
    (guardMaxRun8 p) ?_ hcerts
  intro H x y htr hcnt hxy hy_lt hblk
  have hsize : countIcc (p * (p - 1) + 3) H ≤ p + 1 := by omega
  unfold guardMaxRun8
  rw [decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- Prove `x ≤ 8` (else blocks `0 .. 8` are a singleton run of length 9!)
    by_cases hx8 : x ≤ 8
    · exact hx8
    · exfalso
      exact no_transversal_ge9_run_17_19 hp hp1719 htr hsize (st := 0) (ln := 9)
        (by rcases hp1719 with rfl | rfl <;> omega) (Nat.le_refl 9) (fun i hi => by
          rw [Nat.zero_add, hblk i (by rcases hp1719 with rfl | rfl <;> omega)]
          unfold expectedOcc
          have h1 : i < p - 1 := by rcases hp1719 with rfl | rfl <;> omega
          have h2 : (i == x) = false := beq_false_of_ne (by omega)
          have h3 : (i == y) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3])
  · -- Prove `x = y ∨ y - x - 1 ≤ 8` (else blocks `x + 1 .. x + 9` are a singleton run of length 9!)
    by_cases heq : x = y
    · exact Or.inl heq
    · right
      by_cases hmid : y - x - 1 ≤ 8
      · exact hmid
      · exfalso
        exact no_transversal_ge9_run_17_19 hp hp1719 htr hsize (st := x + 1) (ln := 9)
          (by omega) (Nat.le_refl 9) (fun i hi => by
            rw [hblk (x + 1 + i) (by omega)]
            unfold expectedOcc
            have h1 : x + 1 + i < p - 1 := by omega
            have h2 : (x + 1 + i == x) = false := beq_false_of_ne (by omega)
            have h3 : (x + 1 + i == y) = false := beq_false_of_ne (by omega)
            simp [h1, h2, h3])
  · -- Prove `p - 2 - y ≤ 8` (else blocks `y + 1 .. y + 9` are a singleton run of length 9!)
    by_cases htail : p - 2 - y ≤ 8
    · exact htail
    · exfalso
      exact no_transversal_ge9_run_17_19 hp hp1719 htr hsize (st := y + 1) (ln := 9)
        (by omega) (Nat.le_refl 9) (fun i hi => by
          rw [hblk (y + 1 + i) (by omega)]
          unfold expectedOcc
          have h1 : y + 1 + i < p - 1 := by omega
          have h2 : (y + 1 + i == x) = false := beq_false_of_ne (by omega)
          have h3 : (y + 1 + i == y) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3])

def coversAll (p : Nat) (cases : List (Nat × Nat × List Part)) : Bool :=
  (List.range p).all (fun x =>
    (List.range p).all (fun y =>
      decide (y < x) || cases.any (fun c => c.1 == x && c.2.1 == y)))

def coversMaxRun8 (p : Nat) (cases : List (Nat × Nat × List Part)) : Bool :=
  (List.range p).all (fun x =>
    (List.range p).all (fun y =>
      decide (y < x) || !guardMaxRun8 p x y || cases.any (fun c => c.1 == x && c.2.1 == y)))

theorem upper_from_batches_all {p : Nat} (hp5 : 5 ≤ p) (hpmax : p ≤ 384)
    (batches : List (List (Nat × Nat × List Part)))
    (hcov : coversAll p batches.flatten = true)
    (hok : ∀ b ∈ batches, checkBatch p b = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H := by
  refine exclude_small_prime_from_certs hp5 (words p) (fun u _ _ => words_complete p u) ?_
  intro x y hxy hy
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov x (List.mem_range.mpr (by omega)))
    y (List.mem_range.mpr hy)
  simp only [show ¬(y < x) by omega, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨c, hcmem, hcx, hcy⟩ := h1
  obtain ⟨b, hbmem, hcb⟩ := List.mem_flatten.mp hcmem
  have hc_eq : c = (x, y, c.2.2) := by
    rcases c with ⟨a, b1, ps⟩; dsimp only at hcx hcy; rw [hcx, hcy]
  rw [hc_eq] at hcb
  exact certOfCheckBatch hpmax (hok b hbmem) hcb

theorem upper_from_batches_maxRun8 {p : Nat} (hp : IsPrimeNat p) (hp1719 : p = 17 ∨ p = 19)
    (batches : List (List (Nat × Nat × List Part)))
    (hcov : coversMaxRun8 p batches.flatten = true)
    (hok : ∀ b ∈ batches, checkBatch p b = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H := by
  have hpmax : p ≤ 384 := by rcases hp1719 with rfl | rfl <;> omega
  refine exclude_17_19_maxRun8 hp hp1719 ?_
  intro x y hxy hy hg
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov x (List.mem_range.mpr (by omega)))
    y (List.mem_range.mpr hy)
  simp only [show ¬(y < x) by omega, decide_false, hg, Bool.not_true, Bool.false_or,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨c, hcmem, hcx, hcy⟩ := h1
  obtain ⟨b, hbmem, hcb⟩ := List.mem_flatten.mp hcmem
  have hc_eq : c = (x, y, c.2.2) := by
    rcases c with ⟨a, b1, ps⟩; dsimp only at hcx hcy; rw [hcx, hcy]
  rw [hc_eq] at hcb
  exact certOfCheckBatch hpmax (hok b hbmem) hcb

end MRST.MiddleKernel
