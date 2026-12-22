/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 5 (`05_MRST_AllPrime_ZeroMathlib`):
Soundness engine for pure-kernel `BlockCert` refutations of small primes (`p = 5, 7`):
  - `validPattern`: checks a partition of blocks `{0, ..., p - 1}` matches occupancy `(x, y)`.
  - `checkSinglesComplete`: exhaustively verifies every `singleton_run_local`-valid
    nonincreasing word of length `u` over `{1, ..., p}` lies in `singlesFn u`.
  - `checkCert`: fast interval-based recursive refutation checker (zero bitmasks, zero division).
  - `exclude_small_prime_from_certs`: proves `∀ H, IsAPTransversal p (p*(p-1)+3) H → p + 2 ≤ countIcc (p*(p-1)+3) H`.
-/
module

public import MRST.RunRigidity

@[expose] public section

namespace MRST

/-- A part `(st, ln, b)` in the block partition of `[1, p*(p-1) + 3]`:
    - If `b = 1` and `st < p - 1`: a run of `ln` consecutive singleton full blocks `[st, st + ln)`.
    - Otherwise: single block `st` (`ln = 1`) with `b` hits (`st = p - 1` is the 3-element tail). -/
abbrev Part := Nat × Nat × Nat

inductive BlockCert
  | dead (a d : Nat)
  | step (mand : List (Nat × Nat)) (kids : List BlockCert)
  deriving Repr

/-- Exact site interval `[lo, hi]` covered by a part. -/
def partInterval (p : Nat) (pt : Part) : Nat × Nat :=
  let (st, ln, b) := pt
  if b == 1 && decide (st < p - 1) then (st * p + 1, (st + ln) * p)
  else (st * p + 1, st * p + (if st == p - 1 then 3 else p))

/-- Structural-recursion generator of all strictly increasing `k`-element subsets of `[lo, lo + len - 1]`
    (zero `WellFounded.fix`, enabling fast kernel reduction in `by decide`). -/
def chooseKGo : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | len + 1, lo, k + 1 =>
    (chooseKGo len (lo + 1) k).map (fun rest => lo :: rest) ++
    chooseKGo len (lo + 1) (k + 1)

/-- All strictly increasing `k`-element subsets of `[lo, hi]`. -/
def chooseK (lo hi k : Nat) : List (List Nat) :=
  chooseKGo (hi + 1 - lo) lo k

/-- Helper for `wordToSites` with explicit parameters. -/
def wordToSitesGo (p st j : Nat) : List Nat → List Nat
  | [] => []
  | f :: fs => ((st + j) * p + f) :: wordToSitesGo p st (j + 1) fs

/-- Map an offset word `w` starting at block `st` to its concrete site list. -/
def wordToSites (p st : Nat) (w : List Nat) : List Nat :=
  wordToSitesGo p st 0 w

/-- All candidate hit-lists for a single part. -/
def partOpts (p : Nat) (singlesFn : Nat → List (List Nat)) (pt : Part) : List (List Nat) :=
  let (st, ln, b) := pt
  if b == 1 && decide (st < p - 1) then
    (singlesFn ln).map (wordToSites p st)
  else
    chooseK (st * p + 1) (st * p + (if st == p - 1 then 3 else p)) b

/-- Local validity of a singleton-run offset word `w` (necessary by `singleton_run_local`). -/
def isLocalValidWord (p : Nat) (w : List Nat) : Bool :=
  let u := w.length
  (List.range u).all (fun j =>
    (List.range u).all (fun i =>
      if !(decide (j < i)) then true
      else
        let fi := w.getD i 0
        let fj := w.getD j 0
        decide (fi ≤ fj) &&
        decide ((fj - fi) % (i - j) = 0) &&
        (List.range (u + 1)).all (fun d =>
          if !(decide (i - j < d ∧ d ≤ u)) then true
          else decide (((i - j) * p + fi - fj) % d ≠ 0))))

/-- Exhaustive universal check over all nonincreasing lists of length `len` with entries in `[1, maxVal]`. -/
def allNoninc (maxVal : Nat) : Nat → List Nat → (List Nat → Bool) → Bool
  | 0, acc, pred => pred acc.reverse
  | len + 1, acc, pred =>
    (List.range maxVal).all (fun v0 =>
      let v := v0 + 1
      allNoninc v len (v :: acc) pred)

/-- Verify that every `isLocalValidWord`-satisfying nonincreasing word of length `u` over `[1, p]`
    is contained in `ws`. -/
def checkSinglesComplete (p u : Nat) (ws : List (List Nat)) : Bool :=
  allNoninc p u [] (fun w => !isLocalValidWord p w || ws.contains w)

/-- Expected hit count in block `k < p` for surplus pair `(x, y)` (`0 ≤ x ≤ y < p`). -/
def expectedOcc (p x y k : Nat) : Nat :=
  (if k < p - 1 then 1 else 0) + (if k == x then 1 else 0) + (if k == y then 1 else 0)

/-- Verify `parts` covers every occupied block `k < p` (and only occupied blocks) with matching occupancy. -/
def validPattern (p x y : Nat) (parts : List Part) : Bool :=
  parts.all (fun pt =>
    let (st, ln, b) := pt
    if b == 1 && decide (st < p - 1) then
      decide (1 ≤ ln ∧ st + ln ≤ p - 1) &&
      (List.range ln).all (fun j => decide (expectedOcc p x y (st + j) = 1))
    else
      decide (st < p ∧ ln = 1 ∧ 1 ≤ b ∧ expectedOcc p x y st = b)) &&
  (List.range p).all (fun k =>
    if expectedOcc p x y k == 0 then true
    else parts.any (fun pt =>
      let (st, ln, b) := pt
      if b == 1 && decide (st < p - 1) then decide (st ≤ k ∧ k < st + ln)
      else decide (st = k)))

/-- Fast interval-based edge/certificate checker (zero bitmasks, zero division). -/
def edgeInRange (p N a d : Nat) : Bool :=
  decide (1 ≤ d ∧ 1 ≤ a ∧ a + (p - 1) * d ≤ N)

def edgePoints (p a d : Nat) : List Nat :=
  (List.range p).map (fun i => a + i * d)

def inIntervals (ivs : List (Nat × Nat)) (x : Nat) : Bool :=
  ivs.any (fun r => decide (r.1 ≤ x ∧ x ≤ r.2))

def edgeMissed (p : Nat) (chosen : List Nat) (ivs : List (Nat × Nat)) (a d : Nat) : Bool :=
  (edgePoints p a d).all (fun x => !chosen.contains x && !inIntervals ivs x)

def edgeHitBy (p a d : Nat) (opt : List Nat) : Bool :=
  (edgePoints p a d).any (fun x => opt.contains x)

mutual
def checkCert (p N : Nat) (singlesFn : Nat → List (List Nat)) :
    List Part → List Nat → BlockCert → Bool
  | parts, chosen, .dead a d =>
    edgeInRange p N a d && edgeMissed p chosen (parts.map (partInterval p)) a d
  | [], _, .step _ _ => false
  | pt :: rest, chosen, .step mand kids =>
    let restIvs := rest.map (partInterval p)
    mand.all (fun e => edgeInRange p N e.1 e.2 && edgeMissed p chosen restIvs e.1 e.2) &&
    let alive := (partOpts p singlesFn pt).filter (fun opt =>
      mand.all (fun e => edgeHitBy p e.1 e.2 opt))
    checkKids p N singlesFn rest chosen alive kids

def checkKids (p N : Nat) (singlesFn : Nat → List (List Nat))
    (rest : List Part) (chosen : List Nat) : List (List Nat) → List BlockCert → Bool
  | [], [] => true
  | opt :: opts, c :: cs =>
    checkCert p N singlesFn rest (opt ++ chosen) c &&
    checkKids p N singlesFn rest chosen opts cs
  | _, _ => false
end

/-! ### Soundness Proofs -/

private theorem allNoninc_sound {pred : List Nat → Bool} :
    ∀ (len maxVal : Nat) (acc : List Nat),
      allNoninc maxVal len acc pred = true →
      ∀ tail : List Nat,
        tail.length = len →
        (∀ x ∈ tail, 1 ≤ x ∧ x ≤ maxVal) →
        tail.Pairwise (· ≥ ·) →
        pred (acc.reverse ++ tail) = true := by
  intro len
  induction len with
  | zero =>
    intro maxVal acc h tail hlen _ _
    cases tail with
    | nil => simpa [allNoninc] using h
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro maxVal acc h tail hlen hbd hpw
    cases tail with
    | nil => simp at hlen
    | cons v vs =>
      have hv_bd := hbd v (List.mem_cons_self ..)
      have hv_step := List.all_eq_true.mp h (v - 1) (List.mem_range.mpr (by omega))
      rw [show v - 1 + 1 = v by omega] at hv_step
      obtain ⟨hv_ge, hvs_pw⟩ := List.pairwise_cons.mp hpw
      have hrec := ih v (v :: acc) hv_step vs (by simp at hlen; omega)
        (fun x hx => ⟨(hbd x (List.mem_cons_of_mem v hx)).1, hv_ge x hx⟩) hvs_pw
      simpa [List.reverse_cons, List.append_assoc] using hrec

theorem checkSinglesComplete_sound {p u : Nat} {ws : List (List Nat)}
    (hok : checkSinglesComplete p u ws = true)
    (w : List Nat) (hlen : w.length = u)
    (hbd : ∀ x ∈ w, 1 ≤ x ∧ x ≤ p)
    (hpw : w.Pairwise (· ≥ ·))
    (hval : isLocalValidWord p w = true) :
    w ∈ ws := by
  have h := allNoninc_sound u p [] hok w hlen hbd hpw
  simp only [List.reverse_nil, List.nil_append, hval, Bool.not_true, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

private theorem chooseKGo_mem :
    ∀ (len lo k : Nat) (l : List Nat),
      l.length = k → l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x < lo + len) →
      l ∈ chooseKGo len lo k := by
  intro len; induction len with
  | zero =>
    intro lo k l hlen _ hbd
    cases k with
    | zero =>
      cases l with
      | nil => simp [chooseKGo]
      | cons _ _ => simp at hlen
    | succ k' =>
      cases l with
      | nil => simp at hlen
      | cons a _ => have := hbd a (List.mem_cons_self ..); omega
  | succ len' ih =>
    intro lo k l hlen hpw hbd
    cases k with
    | zero =>
      cases l with
      | nil => simp [chooseKGo]
      | cons _ _ => simp at hlen
    | succ k' =>
      cases l with
      | nil => simp at hlen
      | cons a as =>
        have ha_bd := hbd a (List.mem_cons_self ..)
        unfold chooseKGo; simp only [List.mem_append, List.mem_map]
        by_cases ha_eq : a = lo
        · subst ha_eq
          left
          obtain ⟨ha_lt, has_pw⟩ := List.pairwise_cons.mp hpw
          refine ⟨as, ih (a + 1) k' as (by simp at hlen; omega) has_pw (fun x hx => ?_), rfl⟩
          have hx1 := ha_lt x hx
          have hx2 := (hbd x (List.mem_cons_of_mem a hx)).2
          exact ⟨by omega, by omega⟩
        · right
          refine ih (lo + 1) (k' + 1) (a :: as) hlen hpw (fun x hx => ?_)
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact ⟨by omega, by omega⟩
          · obtain ⟨ha_lt, _⟩ := List.pairwise_cons.mp hpw
            have hx1 := ha_lt x hxs
            have hx2 := (hbd x hx).2
            exact ⟨by omega, by omega⟩

private theorem chooseK_mem {lo hi k : Nat} :
    ∀ (l : List Nat), l.length = k → l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) →
      l ∈ chooseK lo hi k := by
  intro l hlen hpw hbd
  exact chooseKGo_mem (hi + 1 - lo) lo k l hlen hpw (fun x hx => by have := hbd x hx; omega)

/-- Canonical ascending list of hits of `H` in `[lo, hi]`. -/
def segHits (H : Nat → Bool) (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).filterMap (fun i => if H (lo + i) then some (lo + i) else none)

private theorem segHits_spec (H : Nat → Bool) (lo hi : Nat) (hle : lo ≤ hi + 1) :
    (∀ x, x ∈ segHits H lo hi ↔ lo ≤ x ∧ x ≤ hi ∧ H x = true) ∧
    (segHits H lo hi).length = countSeg lo (hi + 1 - lo) H ∧
    (segHits H lo hi).Pairwise (· < ·) := by
  have hmem : ∀ x, x ∈ segHits H lo hi ↔ lo ≤ x ∧ x ≤ hi ∧ H x = true := by
    intro x; unfold segHits; rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi_r, hi_eq⟩
      have hilt := List.mem_range.mp hi_r
      cases hH : H (lo + i) with
      | false => simp [hH] at hi_eq
      | true => simp [hH] at hi_eq; subst hi_eq; exact ⟨by omega, by omega, hH⟩
    · rintro ⟨h1, h2, hH⟩
      refine ⟨x - lo, List.mem_range.mpr (by omega), ?_⟩
      have heq : lo + (x - lo) = x := by omega
      rw [heq, hH]; rfl
  have hlen : (segHits H lo hi).length = countSeg lo (hi + 1 - lo) H := by
    unfold segHits countSeg
    have aux : ∀ (l : List Nat),
        (l.filterMap (fun i => if H (lo + i) then some (lo + i) else none)).length =
        listSum l (fun i => if H (lo + i) = true then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => rw [List.filterMap_cons, listSum_cons]; cases H (lo + a) <;> simp [ih] <;> omega
    exact aux (List.range (hi + 1 - lo))
  have hpw : (segHits H lo hi).Pairwise (· < ·) := by
    have hr_pw : ∀ n, (List.range n).Pairwise (· < ·) := by
      intro n; induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.pairwise_append]
        exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => by simp at hb; subst hb; exact List.mem_range.mp ha⟩
    have hf_pw : ∀ (l : List Nat), l.Pairwise (· < ·) →
        (l.filterMap (fun i => if H (lo + i) then some (lo + i) else none)).Pairwise (· < ·) := by
      intro l h; induction l with
      | nil => simp
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp h
        rw [List.filterMap_cons]
        cases H (lo + a) with
        | false => exact ih has
        | true =>
          apply List.pairwise_cons.mpr
          refine ⟨fun y hy => ?_, ih has⟩
          obtain ⟨b, hb_m, hb_eq⟩ := List.mem_filterMap.mp hy
          cases hHb : H (lo + b) with
          | false => simp [hHb] at hb_eq
          | true => simp [hHb] at hb_eq; subst hb_eq; have := ha b hb_m; omega
    exact hf_pw _ (hr_pw _)
  exact ⟨hmem, hlen, hpw⟩

/-- Main soundness lemma for `checkCert`: structural induction on `BlockCert`. -/
private theorem checkCert_sound {p N : Nat} {singlesFn : Nat → List (List Nat)}
    {H : Nat → Bool} (htr : IsAPTransversal p N H) :
    ∀ (cert : BlockCert) (parts : List Part) (chosen : List Nat),
      checkCert p N singlesFn parts chosen cert = true →
      (∀ x, 1 ≤ x → x ≤ N → H x = true →
        x ∈ chosen ∨ inIntervals (parts.map (partInterval p)) x = true) →
      (∀ pt ∈ parts, ∃ opt ∈ partOpts p singlesFn pt,
        ∀ x, (partInterval p pt).1 ≤ x → x ≤ (partInterval p pt).2 → H x = true → x ∈ opt) →
      False := by
  intro cert
  -- Structural recursion via `BlockCert.rec` (handling nested `List BlockCert` cleanly!)
  let motive1 (c : BlockCert) : Prop :=
    ∀ (parts : List Part) (chosen : List Nat),
      checkCert p N singlesFn parts chosen c = true →
      (∀ x, 1 ≤ x → x ≤ N → H x = true →
        x ∈ chosen ∨ inIntervals (parts.map (partInterval p)) x = true) →
      (∀ pt ∈ parts, ∃ opt ∈ partOpts p singlesFn pt,
        ∀ x, (partInterval p pt).1 ≤ x → x ≤ (partInterval p pt).2 → H x = true → x ∈ opt) →
      False
  let motive2 (cs : List BlockCert) : Prop :=
    ∀ (rest : List Part) (chosen : List Nat) (opts : List (List Nat)) (optH : List Nat),
      checkKids p N singlesFn rest chosen opts cs = true →
      optH ∈ opts →
      (∀ x, 1 ≤ x → x ≤ N → H x = true →
        x ∈ optH ++ chosen ∨ inIntervals (rest.map (partInterval p)) x = true) →
      (∀ pt ∈ rest, ∃ opt ∈ partOpts p singlesFn pt,
        ∀ x, (partInterval p pt).1 ≤ x → x ≤ (partInterval p pt).2 → H x = true → x ∈ opt) →
      False
  have hrec : motive1 cert := by
    refine @BlockCert.rec motive1 motive2 ?_ ?_ ?_ ?_ cert
    · -- `.dead a d`
      intro a d parts chosen hok hcov _
      simp only [checkCert, Bool.and_eq_true] at hok
      obtain ⟨hd1, ha1, hle⟩ := of_decide_eq_true hok.1
      obtain ⟨i, hi, hHi⟩ := htr a d hd1 ha1 hle
      have hx_in : a + i * d ∈ edgePoints p a d := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      have hmiss := List.all_eq_true.mp hok.2 (a + i * d) hx_in
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
      have hx_le : a + i * d ≤ N := by
        have : i * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega); omega
      rcases hcov (a + i * d) (by omega) hx_le hHi with hch | hiv
      · rw [List.contains_iff_mem.mpr hch] at hmiss; cases hmiss.1
      · rw [hiv] at hmiss; cases hmiss.2
    · -- `.step mand kids`
      intro mand kids ihKids parts chosen hok hcov hopts
      cases parts with
      | nil => simp [checkCert] at hok
      | cons pt rest =>
        simp only [checkCert, Bool.and_eq_true] at hok
        obtain ⟨optH, hoptH_mem, hoptH_cov⟩ := hopts pt (List.mem_cons_self ..)
        -- Show `optH` hits every mandatory edge `(a, d) ∈ mand`!
        have hoptH_alive : optH ∈ (partOpts p singlesFn pt).filter (fun opt => mand.all (fun e => edgeHitBy p e.1 e.2 opt)) := by
          apply List.mem_filter.mpr
          refine ⟨hoptH_mem, ?_⟩
          rw [List.all_eq_true]; intro e he
          have he_ok := List.all_eq_true.mp hok.1 e he
          simp only [Bool.and_eq_true] at he_ok
          obtain ⟨hd1, ha1, hle⟩ := of_decide_eq_true he_ok.1
          obtain ⟨i, hi, hHi⟩ := htr e.1 e.2 hd1 ha1 hle
          have hx_in : e.1 + i * e.2 ∈ edgePoints p e.1 e.2 := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          have hmiss := List.all_eq_true.mp he_ok.2 (e.1 + i * e.2) hx_in
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmiss
          have hx_le : e.1 + i * e.2 ≤ N := by
            have : i * e.2 ≤ (p - 1) * e.2 := Nat.mul_le_mul_right e.2 (by omega); omega
          rcases hcov (e.1 + i * e.2) (by omega) hx_le hHi with hch | hiv
          · rw [List.contains_iff_mem.mpr hch] at hmiss; cases hmiss.1
          · unfold inIntervals at hiv
            rw [List.map_cons, List.any_cons] at hiv
            rcases (Bool.or_eq_true _ _).mp hiv with hpt_iv | hrest_iv
            · have ⟨hlo, hhi⟩ := of_decide_eq_true hpt_iv
              have hmem_opt := hoptH_cov (e.1 + i * e.2) hlo hhi hHi
              exact List.any_eq_true.mpr ⟨e.1 + i * e.2, hx_in, List.contains_iff_mem.mpr hmem_opt⟩
            · rw [show inIntervals (rest.map (partInterval p)) (e.1 + i * e.2) = true from hrest_iv] at hmiss
              cases hmiss.2
        -- Invoke `ihKids` with updated coverage invariant!
        apply ihKids rest chosen _ optH hok.2 hoptH_alive
        · intro x hx1 hxN hHx
          rcases hcov x hx1 hxN hHx with hch | hiv
          · exact Or.inl (List.mem_append.mpr (Or.inr hch))
          · unfold inIntervals at hiv
            rw [List.map_cons, List.any_cons] at hiv
            rcases (Bool.or_eq_true _ _).mp hiv with hpt_iv | hrest_iv
            · have ⟨hlo, hhi⟩ := of_decide_eq_true hpt_iv
              exact Or.inl (List.mem_append.mpr (Or.inl (hoptH_cov x hlo hhi hHx)))
            · exact Or.inr hrest_iv
        · exact fun q hq => hopts q (List.mem_cons_of_mem pt hq)
    · -- `[]`
      intro rest chosen opts optH hok hmem _ _
      cases opts with
      | nil => cases hmem
      | cons _ _ => simp [checkKids] at hok
    · -- `c :: cs`
      intro c cs ihc ihcs rest chosen opts optH hok hmem hcov hopts
      cases opts with
      | nil => cases hmem
      | cons opt opts' =>
        simp only [checkKids, Bool.and_eq_true] at hok
        rcases List.mem_cons.mp hmem with hopt_eq | hmem'
        · subst optH; exact ihc rest (opt ++ chosen) hok.1 hcov hopts
        · exact ihcs rest chosen opts' optH hok.2 hmem' hcov hopts
  exact hrec

/-- Any transversal of size `≤ K` on `[1, N]` (`K ≤ N`) extends to a transversal of EXACT size `K`. -/
theorem extend_transversal_exact {p N K : Nat} {H : Nat → Bool}
    (htr : IsAPTransversal p N H) (hle : countIcc N H ≤ K) (hKN : K ≤ N) :
    ∃ H' : Nat → Bool, IsAPTransversal p N H' ∧ countIcc N H' = K := by
  suffices h : ∀ d : Nat, ∀ F : Nat → Bool, IsAPTransversal p N F → countIcc N F + d = K →
      ∃ H', IsAPTransversal p N H' ∧ countIcc N H' = K by
    exact h (K - countIcc N H) H htr (by omega)
  intro d
  induction d with
  | zero => intro F hF hc; exact ⟨F, hF, by omega⟩
  | succ m ih =>
    intro F hF hc
    have hcomp := countIcc_compl_add N F
    have hpos : 0 < countIcc N (fun x => !F x) := by omega
    obtain ⟨i, hi_r, hi_pos⟩ := exists_of_listSum_pos hpos
    have hi_lt := List.mem_range.mp hi_r
    have hFf : F (i + 1) = false := by cases hq : F (i + 1) <;> simp_all
    let F1 : Nat → Bool := fun x => F x || decide (x = i + 1)
    have htr1 : IsAPTransversal p N F1 := fun a step hs ha hle' => by
      obtain ⟨j, hj, hFj⟩ := hF a step hs ha hle'
      exact ⟨j, hj, by simp [F1, hFj]⟩
    have hcnt1 : countIcc N F1 = countIcc N F + 1 := by
      unfold countIcc F1
      have hsplit : listSum (List.range N) (fun j => if (F (j + 1) || decide (j + 1 = i + 1)) = true then 1 else 0) =
          listSum (List.range N) (fun j => (if F (j + 1) = true then 1 else 0) + (if j == i then 1 else 0)) :=
        listSum_congr (fun j _ => by
          by_cases hji : j = i
          · subst hji; simp [hFf]
          · simp [beq_false_of_ne hji, hji])
      rw [hsplit, listSum_add]
      congr 1
      exact listSum_range_beq_val N i 1 hi_lt
    exact ih F1 htr1 (by omega)

/-- Extract exact surplus pair `(x, y)` (`0 ≤ x ≤ y < p`) from a list of `p` nonnegative surplus counts summing to 2. -/
private theorem surplus_sum_two_pair {p : Nat} (s : Nat → Nat)
    (hsum : listSum (List.range p) s = 2) :
    ∃ x y : Nat, x ≤ y ∧ y < p ∧ ∀ k < p, s k = (if k == x then 1 else 0) + (if k == y then 1 else 0) := by
  -- Find first `x < p` with `s x > 0`!
  obtain ⟨x, hx_m, hx_pos⟩ := exists_of_listSum_pos (show 0 < listSum (List.range p) s by omega)
  have hx_lt := List.mem_range.mp hx_m
  let s' : Nat → Nat := fun k => if k == x then s k - 1 else s k
  have hsum' : listSum (List.range p) s' = 1 := by
    have hadd : listSum (List.range p) (fun k => s' k + (if k == x then 1 else 0)) = listSum (List.range p) s :=
      listSum_congr (fun k _ => by
        by_cases hkx : k = x
        · subst hkx; simp only [s', beq_self_eq_true, ↓reduceIte]; omega
        · simp only [s', beq_false_of_ne hkx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero])
    rw [listSum_add] at hadd
    have hpt : listSum (List.range p) (fun k => if k == x then 1 else 0) = 1 :=
      listSum_range_beq_val p x 1 hx_lt
    omega
  obtain ⟨y, hy_m, hy_pos⟩ := exists_of_listSum_pos (show 0 < listSum (List.range p) s' by omega)
  have hy_lt := List.mem_range.mp hy_m
  have hs'_eq : ∀ k < p, s' k = if k == y then 1 else 0 := by
    intro k hk
    by_cases hky : k = y
    · subst hky; simp only [beq_self_eq_true, ↓reduceIte]
      have hle := listSum_ge_of_mem (f := s') (List.mem_range.mpr hy_lt)
      omega
    · simp only [beq_false_of_ne hky, Bool.false_eq_true, ↓reduceIte]
      have h2 := listSum_ge_two_of_ne List.nodup_range (List.mem_range.mpr hk) (List.mem_range.mpr hy_lt) hky (f := s')
      omega
  have hs_eq : ∀ k < p, s k = (if k == x then 1 else 0) + (if k == y then 1 else 0) := by
    intro k hk
    have h1 := hs'_eq k hk
    by_cases hkx : k = x
    · subst hkx; simp only [s', beq_self_eq_true, ↓reduceIte] at h1 ⊢; omega
    · simp only [s', beq_false_of_ne hkx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1 ⊢; exact h1
  by_cases hxy : x ≤ y
  · exact ⟨x, y, hxy, hy_lt, hs_eq⟩
  · exact ⟨y, x, by omega, hx_lt, fun k hk => by rw [hs_eq k hk, Nat.add_comm]⟩

/-- Guarded master exclusion theorem for small/middle primes:
    only requires certificates on `(x, y)` pairs satisfying `guard x y = true`, provided `hguard`
    rules out all remaining surplus patterns `(x, y)` (e.g., `maxRun ≥ 9` for `p ∈ {17, 19}`). -/
theorem exclude_small_prime_from_certs_guarded {p : Nat} (hp : 5 ≤ p)
    (singlesFn : Nat → List (List Nat))
    (hsing_comp : ∀ u, 1 ≤ u → u < p → checkSinglesComplete p u (singlesFn u) = true)
    (guard : Nat → Nat → Bool)
    (hguard : ∀ (H : Nat → Bool) (x y : Nat),
      IsAPTransversal p (p * (p - 1) + 3) H → countIcc (p * (p - 1) + 3) H = p + 1 →
      x ≤ y → y < p → (∀ k < p - 1, blockCount H p 0 k = expectedOcc p x y k) →
      guard x y = true)
    (hcerts : ∀ x y, x ≤ y → y < p → guard x y = true →
      ∃ parts cert, validPattern p x y parts = true ∧
        checkCert p (p * (p - 1) + 3) singlesFn parts [] cert = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H := by
  intro H0 htr0
  by_cases hge : p + 2 ≤ countIcc (p * (p - 1) + 3) H0
  · exact hge
  · exfalso
    let N := p * (p - 1) + 3
    have hKN : p + 1 ≤ N := by
      have h4 : 4 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_comm (p - 1) p] at h4
      dsimp [N]; omega
    have hcnt0 : countIcc N H0 ≤ p + 1 := by dsimp [N]; omega
    obtain ⟨H, htr, hcnt⟩ := extend_transversal_exact htr0 hcnt0 hKN
    -- Compute per-block hit counts `occ k` (`0 ≤ k < p - 1`: full blocks; `k = p - 1`: 3-element tail).
    let occ (k : Nat) : Nat := if k < p - 1 then blockCount H p 0 k else countSeg (p * (p - 1) + 1) 3 H
    have hocc_ge : ∀ k < p - 1, 1 ≤ occ k := fun k hk => by
      simp only [occ, hk, ↓reduceIte]
      exact blockCount_ge_one (by omega) htr (by
        have : (k + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_comm (p - 1) p] at this; omega)
    have hocc_sum : listSum (List.range p) occ = p + 1 := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv => lhs; rw [hp_eq]
      rw [listSum_range_succ]
      have hfull : listSum (List.range (p - 1)) occ = blocksSum H p 0 0 (p - 1) := by
        unfold blocksSum; exact listSum_congr (fun k hk => by simp [occ, List.mem_range.mp hk])
      rw [hfull, blocksSum_eq_countSeg]
      have htail : occ (p - 1) = countSeg (p * (p - 1) + 1) 3 H := by simp [occ]
      rw [htail, ← hcnt, countIcc_eq_countSeg, countSeg_add]
      have h1 : 0 + 1 + 0 * p = 1 := by omega
      have h2 : (p - 1) * p = p * (p - 1) := Nat.mul_comm _ _
      have h3 : 1 + p * (p - 1) = p * (p - 1) + 1 := by omega
      rw [h1, h2, h3]
    let surp (k : Nat) : Nat := if k < p - 1 then occ k - 1 else occ k
    have hsurp_sum : listSum (List.range p) surp = 2 := by
      have hadd : listSum (List.range p) (fun k => surp k + (if k < p - 1 then 1 else 0)) = listSum (List.range p) occ :=
        listSum_congr (fun k hk => by
          by_cases h : k < p - 1
          · have := hocc_ge k h; simp [surp, h]; omega
          · simp [surp, h])
      rw [listSum_add] at hadd
      have hones : listSum (List.range p) (fun k => if k < p - 1 then 1 else 0) = p - 1 := by
        rw [show p = (p - 1) + 1 by omega, listSum_range_succ]
        have h1 : listSum (List.range (p - 1)) (fun k => if k < p - 1 then 1 else 0) = p - 1 := by
          rw [listSum_congr (g := fun _ => 1) (fun k hk => by simp [List.mem_range.mp hk]), listSum_const, List.length_range, Nat.mul_one]
        simp [h1]
      omega
    obtain ⟨x, y, hxy, hy_lt, hsurp_eq⟩ := surplus_sum_two_pair surp hsurp_sum
    have hocc_eq : ∀ k < p, occ k = expectedOcc p x y k := by
      intro k hk
      have hs := hsurp_eq k hk
      unfold expectedOcc
      by_cases h : k < p - 1
      · have := hocc_ge k h; simp [surp, h] at hs ⊢; omega
      · simp [surp, h] at hs ⊢; omega
    have hguard_xy : guard x y = true :=
      hguard H x y htr hcnt hxy hy_lt (fun k hk => by
        have h1 := hocc_eq k (by omega)
        simpa [occ, hk] using h1)
    obtain ⟨parts, cert, hvp, hchk⟩ := hcerts x y hxy hy_lt hguard_xy
    have ⟨hvp1, hvp2⟩ := (Bool.and_eq_true _ _).mp hvp
    apply checkCert_sound htr cert parts [] hchk
    · -- Coverage invariant: every hit `z ∈ [1, N]` lies in some part's interval!
      intro z hz1 hzN hHz
      right
      -- Determine which block `k < p` contains `z`!
      let k := if z ≤ p * (p - 1) then (z - 1) / p else p - 1
      have hk_lt : k < p := by
        dsimp [k]; split
        · rename_i hle
          have h1 : z - 1 < (p - 1) * p := by rw [Nat.mul_comm]; omega
          have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1); omega
        · omega
      have hocc_pos : 1 ≤ occ k := by
        dsimp only [occ, k]
        split
        · rename_i hle
          have hk1 : (z - 1) / p < p - 1 := by
            have h1 : z - 1 < (p - 1) * p := by rw [Nat.mul_comm]; omega
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have h1 := hocc_ge ((z - 1) / p) hk1
          simp only [occ, hk1, ↓reduceIte] at h1 ⊢; exact h1
        · rename_i hgt
          simp only [Nat.lt_irrefl, ↓reduceIte]
          unfold countSeg
          have hmem : z - (p * (p - 1) + 1) ∈ List.range 3 := List.mem_range.mpr (by omega)
          have h1 := listSum_ge_of_mem (f := fun i => if H (p * (p - 1) + 1 + i) = true then 1 else 0) hmem
          rw [show p * (p - 1) + 1 + (z - (p * (p - 1) + 1)) = z by omega, hHz] at h1; simp at h1; exact h1
      have hcov_k := List.all_eq_true.mp hvp2 k (List.mem_range.mpr hk_lt)
      have hne0 : (expectedOcc p x y k == 0) = false := beq_false_of_ne (by rw [← hocc_eq k hk_lt]; omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hcov_k
      obtain ⟨pt, hpt_m, hpt_k⟩ := hcov_k
      rcases pt with ⟨st, ln, b⟩
      unfold inIntervals; rw [List.any_eq_true]
      refine ⟨partInterval p (st, ln, b), List.mem_map.mpr ⟨(st, ln, b), hpt_m, rfl⟩, ?_⟩
      -- Prove `z` lies in `partInterval p (st, ln, b)`!
      unfold partInterval
      by_cases hsb : (b == 1 && decide (st < p - 1)) = true
      · simp only [hsb, ↓reduceIte, decide_eq_true_eq] at hpt_k ⊢
        have hle_m : z ≤ p * (p - 1) := by
          by_cases hm : z ≤ p * (p - 1)
          · exact hm
          · exfalso
            have hk_eq : k = p - 1 := by dsimp [k]; simp [hm]
            have hvp_pt := List.all_eq_true.mp hvp1 (st, ln, b) hpt_m
            simp only [hsb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hvp_pt
            omega
        have hk_eq : k = (z - 1) / p := by dsimp [k]; simp [hle_m]
        have hdiv := Nat.div_add_mod (z - 1) p
        have hmod := Nat.mod_lt (z - 1) (by omega : 0 < p)
        have h1 : st * p ≤ k * p := Nat.mul_le_mul_right p hpt_k.1
        have h2 : (k + 1) * p ≤ (st + ln) * p := Nat.mul_le_mul_right p hpt_k.2
        rw [Nat.succ_mul] at h2; rw [← hk_eq, Nat.mul_comm p k] at hdiv; omega
      · have hsb_f : (b == 1 && decide (st < p - 1)) = false := Bool.eq_false_iff.mpr hsb
        simp only [hsb_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpt_k ⊢
        subst st
        dsimp only [k]
        by_cases hm : z ≤ p * (p - 1)
        · simp only [hm, ↓reduceIte]
          have hq_lt : (z - 1) / p < p - 1 := by
            have h1 : z - 1 < (p - 1) * p := by rw [Nat.mul_comm]; omega
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
          have hne_p : ((z - 1) / p == p - 1) = false := beq_false_of_ne (by omega)
          simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
          have hdiv := Nat.div_add_mod (z - 1) p
          have hmod := Nat.mod_lt (z - 1) (by omega : 0 < p)
          rw [Nat.mul_comm] at hdiv; omega
        · simp only [hm, ↓reduceIte, beq_self_eq_true]
          rw [Nat.mul_comm (p - 1) p]; omega
    · -- Part-options invariant: for every `pt ∈ parts`, `H`'s hit-list on `pt` lies in `partOpts`!
      intro pt hpt_m
      have hvp_pt := List.all_eq_true.mp hvp1 pt hpt_m
      rcases pt with ⟨st, ln, b⟩
      by_cases hsb : (b == 1 && decide (st < p - 1)) = true
      · simp only [hsb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hvp_pt
        have hsing_run : ∀ j < ln, blockCount H p 0 (st + j) = 1 := by
          intro j hj
          have h1 := of_decide_eq_true (List.all_eq_true.mp hvp_pt.2 j (List.mem_range.mpr hj))
          have h2 := hocc_eq (st + j) (by omega)
          simp only [occ, show st + j < p - 1 by omega, ↓reduceIte] at h2; omega
        have hN_run : 0 + (st + ln) * p ≤ N := by
          have : (st + ln) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hvp_pt.1.2
          rw [Nat.mul_comm (p - 1) p] at this; dsimp [N]; omega
        have ⟨hdec, hdist, hdvd⟩ := singleton_run_local (by omega) htr hN_run hsing_run
        let w : List Nat := (List.range ln).map (fun j => uniqueOffset H p 0 (st + j))
        have hw_mem : w ∈ singlesFn ln := by
          apply checkSinglesComplete_sound (hsing_comp ln hvp_pt.1.1 (by omega)) w (by simp [w])
          · intro f hf; obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hf
            have hsp := uniqueOffset_spec (hsing_run j (List.mem_range.mp hj_r))
            exact ⟨hsp.1, hsp.2.1⟩
          · -- Pairwise `≥` from `hdec`!
            have aux_pw : ∀ n, n ≤ ln → ((List.range n).map (fun j => uniqueOffset H p 0 (st + j))).Pairwise (· ≥ ·) := by
              intro n hn; induction n with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
                refine ⟨ihm (by omega), List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp ha
                simp at hb; subst hb
                exact hdec j m (by have := List.mem_range.mp hj_r; omega) (by omega)
            exact aux_pw ln (Nat.le_refl _)
          · -- `isLocalValidWord p w = true` from `hdec, hdist, hdvd`!
            unfold isLocalValidWord
            have hwlen : w.length = ln := by simp [w]
            rw [hwlen, List.all_eq_true]; intro j hj_r
            have hj_lt := List.mem_range.mp hj_r
            rw [List.all_eq_true]; intro i hi_r
            have hi_lt := List.mem_range.mp hi_r
            by_cases hji : j < i
            · simp only [hji, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
              have hget : ∀ k < ln, w.getD k 0 = uniqueOffset H p 0 (st + k) := by
                intro k hk; unfold List.getD; simp [w, hk]
              rw [hget i hi_lt, hget j hj_lt]
              have hfle := hdec j i (by omega) hi_lt
              have hdvd_ji := hdvd j i hji hi_lt
              refine ⟨⟨hfle, Nat.mod_eq_zero_of_dvd hdvd_ji⟩, ?_⟩
              rw [List.all_eq_true]; intro d hd_r
              by_cases hd_rng : i - j < d ∧ d ≤ ln
              · simp only [hd_rng, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
                intro hmod0
                let a0 := if j + d ≤ ln then j else ln - d
                have ha0_le : a0 + d ≤ ln := by dsimp [a0]; split <;> omega
                have hj_in : a0 ≤ j ∧ i < a0 + d := by dsimp [a0]; split <;> omega
                have hgap : (0 + (st + i) * p + uniqueOffset H p 0 (st + i)) =
                    (0 + (st + j) * p + uniqueOffset H p 0 (st + j)) + ((i - j) * p + uniqueOffset H p 0 (st + i) - uniqueOffset H p 0 (st + j)) := by
                  have h1 : (st + i) * p = (st + j) * p + (i - j) * p := by
                    rw [show st + i = (st + j) + (i - j) by omega, Nat.add_mul]
                  have h2 : uniqueOffset H p 0 (st + j) ≤ p := (uniqueOffset_spec (hsing_run j hj_lt)).2.1
                  have h3 : p ≤ (i - j) * p := Nat.le_mul_of_pos_left p (by omega)
                  omega
                have hmod_eq : (0 + (st + (a0 + (j - a0))) * p + uniqueOffset H p 0 (st + (a0 + (j - a0)))) % d =
                    (0 + (st + (a0 + (i - a0))) * p + uniqueOffset H p 0 (st + (a0 + (i - a0)))) % d := by
                  rw [show a0 + (j - a0) = j by omega, show a0 + (i - a0) = i by omega, hgap]
                  conv => rhs; rw [Nat.add_mod, hmod0, Nat.add_zero, Nat.mod_mod]
                have := hdist a0 d (by omega) ha0_le (j - a0) (i - a0) (by omega) (by omega) hmod_eq
                omega
              · simp [hd_rng]
            · simp [hji]
        refine ⟨wordToSites p st w, ?_, ?_⟩
        · unfold partOpts; simp only [hsb, ↓reduceIte]
          exact List.mem_map.mpr ⟨w, hw_mem, rfl⟩
        · intro z hlo hhi hHz
          unfold partInterval at hlo hhi; simp only [hsb, ↓reduceIte] at hlo hhi
          let delta := z - (st * p + 1)
          have hdelta_lt : delta < ln * p := by
            have : (st + ln) * p = st * p + ln * p := Nat.add_mul st ln p
            dsimp [delta]; omega
          let j := delta / p
          let r0 := delta % p
          have hj_lt : j < ln := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdelta_lt)
          have hr0_lt : r0 < p := Nat.mod_lt delta (by omega)
          have hz_eq : z = 0 + (st + j) * p + (r0 + 1) := by
            have hdiv := Nat.div_add_mod delta p; rw [Nat.mul_comm] at hdiv
            have hmul : (st + j) * p = st * p + j * p := Nat.add_mul st j p
            dsimp only [delta, j, r0] at hdiv hmul ⊢; omega
          have hsp := uniqueOffset_spec (hsing_run j hj_lt)
          have hr_eq : r0 + 1 = uniqueOffset H p 0 (st + j) := hsp.2.2.2 (r0 + 1) (by omega) (by omega) (hz_eq ▸ hHz)
          have hz_form : z = (st + j) * p + uniqueOffset H p 0 (st + j) := by rw [hz_eq, hr_eq, Nat.zero_add]
          rw [hz_form]
          -- Show `(st + j) * p + uniqueOffset H p 0 (st + j) ∈ wordToSites p st w`!
          have hgo_mem : ∀ (base : Nat) (l : List Nat) (k : Nat) (hk : k < l.length),
              (st + (base + k)) * p + l[k]'hk ∈ wordToSitesGo p st base l := by
            intro base l; induction l generalizing base with
            | nil => intro k hk; simp at hk
            | cons a as ih =>
              intro k hk; unfold wordToSitesGo
              cases k with
              | zero => simp
              | succ k' =>
                apply List.mem_cons_of_mem
                have := ih (base + 1) k' (by simp at hk; omega)
                rwa [show base + 1 + k' = base + (k' + 1) by omega] at this
          have h1 := hgo_mem 0 w j (by simp [w, hj_lt])
          simpa [wordToSites, w] using h1
      · -- Multi-hit full block or tail block: `segHits H lo hi ∈ chooseK lo hi b`!
        have hsb_f : (b == 1 && decide (st < p - 1)) = false := Bool.eq_false_iff.mpr hsb
        simp only [hsb_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hvp_pt
        let lo := st * p + 1
        let hi := st * p + (if st == p - 1 then 3 else p)
        have hsp := segHits_spec H lo hi (by dsimp [lo, hi]; split <;> omega)
        have hlen_b : (segHits H lo hi).length = b := by
          rw [hsp.2.1]
          have hocc_st := hocc_eq st hvp_pt.1
          rw [hvp_pt.2.2.2] at hocc_st
          by_cases hst_tail : st = p - 1
          · subst hst_tail
            simp only [lo, hi, beq_self_eq_true, ↓reduceIte, Nat.mul_comm (p - 1) p]
            have h3 : p * (p - 1) + 3 + 1 - (p * (p - 1) + 1) = 3 := by omega
            rw [h3]
            simpa [occ] using hocc_st
          · have hst_lt : st < p - 1 := by omega
            have hne : (st == p - 1) = false := beq_false_of_ne hst_tail
            simp only [lo, hi, hne, Bool.false_eq_true, ↓reduceIte, show st * p + p + 1 - (st * p + 1) = p by omega]
            simp only [occ, hst_lt, ↓reduceIte] at hocc_st
            simpa [blockCount, Nat.zero_add, Nat.add_comm 1 (st * p)] using hocc_st
        refine ⟨segHits H lo hi, ?_, ?_⟩
        · unfold partOpts; simp only [hsb_f, Bool.false_eq_true, ↓reduceIte]
          exact chooseK_mem (segHits H lo hi) hlen_b hsp.2.2 (fun z hz => ⟨(hsp.1 z).mp hz |>.1, (hsp.1 z).mp hz |>.2.1⟩)
        · intro z hlo hhi hHz
          unfold partInterval at hlo hhi; simp only [hsb_f, Bool.false_eq_true, ↓reduceIte] at hlo hhi
          exact (hsp.1 z).mpr ⟨hlo, hhi, hHz⟩

/-- Master exclusion theorem for small primes (`p = 5` and `p = 7`):
    connects `all_patterns_p*_ok` and `singlesLit*_complete` directly to
    `∀ H, IsAPTransversal p (p*(p-1)+3) H → p + 2 ≤ countIcc (p*(p-1)+3) H`. -/
theorem exclude_small_prime_from_certs {p : Nat} (hp : 5 ≤ p)
    (singlesFn : Nat → List (List Nat))
    (hsing_comp : ∀ u, 1 ≤ u → u < p → checkSinglesComplete p u (singlesFn u) = true)
    (hcerts : ∀ x y, x ≤ y → y < p →
      ∃ parts cert, validPattern p x y parts = true ∧
        checkCert p (p * (p - 1) + 3) singlesFn parts [] cert = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p * (p - 1) + 3) H → p + 2 ≤ countIcc (p * (p - 1) + 3) H :=
  exclude_small_prime_from_certs_guarded hp singlesFn hsing_comp (fun _ _ => true)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun x y hxy hy _ => hcerts x y hxy hy)

end MRST
