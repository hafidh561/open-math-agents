import OMAReductions.R_WrittenOnTheWallII_GraphConjecture61_conjecture61_R1
import Mathlib

-- Step H2 of the reduction WrittenOnTheWallII.GraphConjecture61.conjecture61.R1.
--
-- H2 is Written on the Wall II conjecture 61 restricted to connected graphs with diameter at
-- least four whose independence number is close to the residue. It is proved here by quoting a
-- complete proof of conjecture 61, which is NOT the work of the submitter:
--
--   Source: https://github.com/Sann2810/wowii61-lean
--   File: Wowii61/Main.lean at commit 594ca9419e2b4293c2ce54ca7093e12550666527
--   Authors: as credited in that repository (owner Sann2810; its README says the proof was
--   found and formalised by an AI system on 25 and 26 November 2026).
--   Licence: Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0
--   Used here under the terms of that licence.
--
-- Changes made to the source file: the first five lines (the module header, the import of
-- Wowii61.Defs and the public section line) are replaced by the two import lines above, so
-- that the proof runs against the pinned Formal Conjectures definitions of residue and
-- largestInducedForestSize. Everything inside the namespaces Graffiti61 and Graffiti61.HH is
-- otherwise unchanged. Only the final theorem OMA.solution is new; it discards the two extra
-- hypotheses of H2 and applies Graffiti61.conjecture61.
--
-- The argument of the source: mark the adjacent pairs at positions (0,1), (3,4), ... of a
-- diametral geodesic. For a vertex set U inducing a perfect matching there is an independent
-- set S outside U with residue at most |S| + ceil(|U minus N(S)| / 2), shown by re-pairing the
-- matching in deletion order and deleting maximum-degree vertices. Dropping the smaller parity
-- class of the marked neighbours of S leaves an induced forest of the required order.

/-! Threshold sums for comparison of Havel--Hakimi reductions. -/

namespace Graffiti61.HH
open SimpleGraph

def q17 (t : ℕ) (l : List ℕ) : ℕ := (l.map (· - t)).sum
def q39 (t : ℕ) (l : List ℕ) : ℕ := l.countP (t < ·)

theorem q47 (t : ℕ) (l : List ℕ) :
    q17 t l = q17 (t+1) l + q39 t l := by
  induction l with
  | nil => simp [q17, q39]
  | cons x xs ih =>
    simp only [q17, List.map_cons, List.sum_cons, q39, List.countP_cons] at *
    split <;> rename_i h <;> simp_all <;> omega

theorem q69 {a b : List ℕ} (t : ℕ) (h : a.Perm b) :
    q17 t a = q17 t b := (h.map _).sum_eq

theorem q38 (t : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ t) : q39 t l = 0 := by
  simpa [q39, List.countP_eq_zero] using h

theorem q23 (t r : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    q17 t (((l.take r).map (·-1)) ++ l.drop r) + min r (q39 t l) = q17 t l := by
  induction r generalizing l with
  | zero => simp [q17]
  | succ r ih =>
    cases l with
    | nil => simp [q17, q39]
    | cons x xs =>
      obtain ⟨hall,hxs⟩ := List.pairwise_cons.mp hl
      have step := ih xs hxs
      by_cases h : t < x
      · simp [q17, q39, h, Nat.succ_min_succ] at step ⊢
        omega
      · have az := q38 t xs (fun z hz => le_trans (hall z hz) (by omega))
        simp only [q39] at az
        simp [q17, q39, h, az] at step ⊢
        omega

theorem hh_threshold (d t : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    q17 t (havelHakimiStep (d :: l)) + min d (q39 t l) = q17 t l := by
  rw [havelHakimiStep, List.splitAt_eq]
  rw [q69 _ (List.mergeSort_perm _ _)]
  exact q23 t d l hl


abbrev q2 := Multiset ℕ
def q20 (a : q2) (t : ℕ) := (a.map (·-t)).sum
def q8 (a : q2) (t : ℕ) := a.countP (t < ·)
def q9 (r : ℕ) (a : q2) : q2 :=
  let l := a.sort (· ≥ ·)
  (((l.take r).map (·-1) ++ l.drop r : List ℕ) : Multiset ℕ)

@[simp] theorem q3 (x : ℕ) (a : q2) (t : ℕ) :
    q20 (x ::ₘ a) t = x-t + q20 a t := by simp [q20]
@[simp] theorem q64 (l : List ℕ) (t : ℕ) : q20 (↑l) t = q17 t l := rfl

theorem q4 (a : q2) (t : ℕ) :
    q20 a t = q20 a (t+1) + q8 a t := by
  induction a using Quotient.inductionOn with
  | _ l => exact q47 t l

@[simp] theorem q77 (r : ℕ) (a : q2) : (q9 r a).card = a.card := by
  simp [q9]; omega

theorem q10 (r : ℕ) (a : q2) (t : ℕ) :
    q20 (q9 r a) t = max (q20 a t - r) (q20 a (t+1)) := by
  let l := a.sort (· ≥ ·)
  have hl : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hs : (↑l : q2) = a := Multiset.sort_eq _ _
  have hh := q23 t r l hl
  have ht := q47 t l
  rw [←hs, q64, q64]
  have he : q20 (q9 r (↑l)) t = q17 t (((l.take r).map (·-1)) ++ l.drop r) := by
    rw [hs]; rfl
  rw [he]
  omega

def q83 (a b : q2) : Prop := ∀ t, q20 a t ≤ q20 b t

theorem q75 {a b : q2} (h : q83 a b) (r : ℕ) : q83 (q9 r a) (q9 r b) := by
  intro t
  simp only [q10]
  exact max_le_max (Nat.sub_le_sub_right (h t) _) (h _)

theorem q15 (a : q2) (t : ℕ) :
    q8 a t = q8 a (t+1) + a.count (t+1) := by
  induction a using Multiset.induction_on with
  | empty => simp [q8]
  | cons x a ih =>
    simp only [q8,Multiset.countP_cons,Multiset.count_cons] at *
    split_ifs <;> omega

theorem q22 (a : q2) : a.card = q8 a 0 + a.count 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [q8]
  | cons x a ih =>
    simp only [q8,Multiset.countP_cons,Multiset.count_cons,Multiset.card_cons] at *
    split_ifs <;> omega

theorem q40 {a b : q2} (hc : a.card = b.card) (h : ∀ t, q20 a t = q20 b t) :
    a = b := by
  have cnt (t : ℕ) : q8 a t = q8 b t := by
    have := q4 a t
    have := q4 b t
    have := h t
    have := h (t+1)
    omega
  apply Multiset.ext.mpr
  intro t
  cases t with
  | zero => have := q22 a; have := q22 b; have := cnt 0; omega
  | succ t => have := q15 a t; have := q15 b t; have := cnt t
              have := cnt (t+1); omega

theorem q25 (p q : ℕ) (a : q2) (t : ℕ) :
    q20 (q9 p (q9 q a)) t =
    max (max (q20 a t - (p+q)) (q20 a (t+1) - min p q)) (q20 a (t+2)) := by
  simp only [q10, show t+1+1 = t+2 by omega]
  by_cases pq : p ≤ q <;> simp [pq, le_of_not_ge] <;> omega

theorem q76 (p q : ℕ) (a : q2) :
    q9 p (q9 q a) = q9 q (q9 p a) := by
  apply q40 (by simp)
  intro t
  rw [q25, q25, Nat.add_comm p q, min_comm p q]

def q60 (b : q2) : ℕ := (b.map fun x => x*x).sum
@[simp] theorem q48 (x : ℕ) (a : q2) : q60 (x ::ₘ a) = x*x + q60 a := by
  simp [q60]

theorem q12 {a : q2} {t : ℕ} (h : ∀ x ∈ a, x ≤ t) : q20 a t = 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [q20]
  | cons x a ih =>
    rw [q3, Nat.sub_eq_zero_of_le (h _ (by simp)), zero_add]
    exact ih fun y hy => h _ (by simp [hy])

theorem q59 (a : q2) (t : ℕ) (h : a.sum ≤ t) : q20 a t = 0 :=
  by
  apply q12
  intro x hx
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hx
  simp at h
  omega

/-- Reduce weak excess comparison to the elementary operations that raise one
degree or transfer a unit from the smaller of two entries to the larger. -/
theorem q52 {a b : q2} (hc : a.card = b.card) (hw : q83 a b)
    (P : q2 → Prop) (init : P b)
    (down : ∀ x s, (x ::ₘ s).card = a.card → P ((x+1) ::ₘ s) → P (x ::ₘ s))
    (smooth : ∀ x y s, x ≤ y → (x ::ₘ y ::ₘ s).card = a.card →
      P ((y+1) ::ₘ x ::ₘ s) → P (y ::ₘ (x+1) ::ₘ s)) : P a := by
  classical
  induction H : q60 b using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases eq : ∀ t, q20 a t = q20 b t
    · rwa [q40 hc eq]
    have gap : ∃ t, q20 a t < q20 b t := by
      push Not at eq
      obtain ⟨t,ht⟩ := eq
      exact ⟨t,lt_of_le_of_ne (hw _) ht⟩
    let l := Nat.find gap
    have atL : q20 a l < q20 b l := Nat.find_spec gap
    have before (t) (ht : t < l) : q20 a t = q20 b t :=
      le_antisymm (hw t) (not_lt.mp (Nat.find_min gap ht))
    have close : ∃ j, q20 a (l+j) = q20 b (l+j) := by
      use a.sum+b.sum
      rw [q59 a _ (by omega), q59 b _ (by omega)]
    let r := l + Nat.find close
    have atR : q20 a r = q20 b r := Nat.find_spec close
    have lr : l < r := by
      have hle : l ≤ r := Nat.le_add_right _ _
      by_contra! bad
      have hh : r = l := by omega
      rw [hh] at atR
      omega
    have interval (t : ℕ) (ht : l ≤ t) (ht' : t < r) : q20 a t < q20 b t := by
      have hj : t-l < Nat.find close := by dsimp [r] at ht'; omega
      have neq := Nat.find_min close hj
      rw [Nat.add_sub_of_le ht] at neq
      exact lt_of_le_of_ne (hw t) neq
    have hasR : r ∈ b := by
      have aa := q4 a (r-1)
      have bb := q4 b (r-1)
      have c := interval (r-1) (by omega) (by omega)
      have ha := q4 a r
      have hb := q4 b r
      have next := hw (r+1)
      have ca := q15 a (r-1)
      have cb := q15 b (r-1)
      have er : r-1+1 = r := by omega
      rw [er] at aa bb ca cb
      exact Multiset.count_pos.mp (by omega)
    obtain ⟨s,bs⟩ := Multiset.exists_cons_of_mem hasR
    cases l0 : l with
    | zero =>
      let c := (r-1) ::ₘ s
      have wc : q83 a c := by
        intro t
        have wt := hw t
        rw [bs,q3] at wt
        dsimp [c]; rw [q3]
        by_cases tr : t < r
        · have it := interval t (by omega) tr
          rw [bs,q3] at it
          omega
        · omega
      have Hc : q60 c < n := by simp only [c,←H,bs,q48]; nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
      apply ih _ Hc (b := c) (by simpa [c,bs] using hc) wc _ rfl
      apply down (r-1) s (by simpa [bs] using hc.symm)
      simpa [show r-1+1 = r by omega, ←bs] using init
    | succ k =>
      have hk : k ∈ b := by
        have aa := q4 a k
        have bb := q4 b k
        have c := before k (by omega)
        rw [l0] at atL
        cases k with
        | zero =>
          have ca := q22 a; have cb := q22 b
          exact Multiset.count_pos.mp (by omega)
        | succ j =>
          have pr := before j (by omega)
          have da := q4 a j; have db := q4 b j
          have ca := q15 a j; have cb := q15 b j
          exact Multiset.count_pos.mp (by omega)
      have ks : k ∈ s := by
        rw [bs,Multiset.mem_cons] at hk
        exact hk.resolve_left (by omega)
      obtain ⟨u,su⟩ := Multiset.exists_cons_of_mem ks
      let c := (r-1) ::ₘ (k+1) ::ₘ u
      have wc : q83 a c := by
        intro t
        have wt := hw t
        rw [bs,su,q3,q3] at wt
        dsimp [c]; rw [q3,q3]
        by_cases inside : l ≤ t ∧ t < r
        · have it := interval t inside.1 inside.2
          rw [bs,su,q3,q3] at it
          omega
        · omega
      have Hc : q60 c < n := by
        simp only [c,←H,bs,su,q48]
        nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega), show k+2 ≤ r by omega]
      apply ih _ Hc (b := c) (by simpa [c,bs,su] using hc) wc _ rfl
      apply smooth k (r-1) u (by omega) (by simpa [bs,su] using hc.symm)
      simpa [show r-1+1 = r by omega, ←su, ←bs] using init

def q14 (a : q2) (x : ℕ) := ∀ y ∈ a, y ≤ x

def q86 : List ℕ → ℕ
  | [] => 0
  | h :: l => (h-1) + q86 (havelHakimiStep (h :: l))
termination_by a => a.length
decreasing_by rw [havelHakimiStep_length_cons]; simp

def F (a : q2) := q86 (a.sort (· ≥ ·))

theorem q19 (k : ℕ) (d : q2) (hk : q14 d k) :
    F (k ::ₘ d) = k-1 + F (q9 k d) := by
  rw [F,Multiset.sort_cons k d (· ≥ ·) hk,q86]
  simp only [F,q9,havelHakimiStep,List.splitAt_eq,Multiset.coe_sort]

theorem q13 (a : q2) (k : ℕ) : q14 a k ↔ q20 a k = 0 := by
  refine ⟨q12,?_⟩
  intro h y hy
  obtain ⟨d,rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [q3] at h
  omega

theorem q5 (a : q2) (k r : ℕ) (h : q14 a k) : q14 (q9 r a) k := by
  apply (q13 _ _).mpr
  have h1 := (q13 _ _).mp h
  have h2 := q4 a k
  rw [q10]; omega

theorem q65 (a : q2) {x y : ℕ} (h : x ≤ y) : q8 a y ≤ q8 a x := by
  induction a using Multiset.induction_on with
  | empty => simp [q8]
  | cons v a ih =>
    simp only [q8, Multiset.countP_cons] at *
    split_ifs <;> omega

theorem q33 (a : q2) (w r : ℕ) (h : r ≤ a.countP (w ≤ ·)) :
    q9 r (w ::ₘ a) = w ::ₘ q9 r a := by
  apply q40 (by simp)
  intro t
  simp only [q10,q3]
  by_cases ht : t < w
  · have hn : r ≤ q8 a t := by
      refine h.trans ?_
      change a.countP (w ≤ ·) ≤ a.countP (t < ·)
      clear h
      induction a using Multiset.induction_on with
      | empty => simp
      | cons x a ih => simp only [Multiset.countP_cons]; split_ifs <;> omega
    have ha := q4 a t
    omega
  · omega

theorem q45 (a : q2) (w r : ℕ) (h : q8 a w < r) :
    q9 r (w ::ₘ a) = (w-1) ::ₘ q9 (r-1) a := by
  apply q40 (by simp)
  intro t
  simp only [q10,q3]
  by_cases ht : t < w
  · omega
  · have hh := q65 a (show w ≤ t by omega)
    have ha := q4 a t
    omega

theorem q1 {a : q2} {x y : ℕ} :
    q14 (x ::ₘ a) y ↔ x ≤ y ∧ q14 a y := by simp [q14]

theorem q16 (d : q2) (w r : ℕ) (h : q14 d w)
    (hb : d.countP (w ≤ ·) ≤ r) : q14 (q9 r d) (w-1) := by
  by_cases z : w = 0
  · simpa [z] using q5 d w r h
  apply (q13 _ _).mpr
  have hp := (q13 _ _).mp h
  have hs := q4 d (w-1)
  have he : w-1+1=w := by omega
  rw [he] at hs
  have hh : q8 d (w-1) = d.countP (w ≤ ·) := by
    unfold q8
    congr 1
    funext x
    exact propext (by omega)
  rw [q10,he]
  omega

/-- If a second deletion can use the displayed vertex, commute its quota
on the other degrees past that of the first vertex. -/
theorem q24 (k w e : ℕ) (d : q2)
    (h1 : q14 (w ::ₘ d) k) (h2 : q14 (q9 (k-e) d) (w-e))
    (h3 : q14 (q9 (w-e) d) (k-e))
    (h4 : q9 k (w ::ₘ d) = (w-e) ::ₘ q9 (k-e) d)
    (he : e ≤ 1) (hw : 2 ≤ w) :
    F (k ::ₘ w ::ₘ d) = w-1 + F ((k-e) ::ₘ q9 (w-e) d) := by
  rw [q19 _ _ h1,h4,q19 _ _ h2,q19 _ _ h3,q76]
  have hkw := (q1.mp h1).1
  omega

def q71 (k w : ℕ) (d : q2) := if k ≤ d.countP (w ≤ ·) then 0 else 1

theorem q41 (k w : ℕ) (d : q2) (hk : w ≤ k) (hw : 2 ≤ w) (hd : q14 d w) :
    F (k ::ₘ w ::ₘ d) =
      w-1 + F ((k-q71 k w d) ::ₘ q9 (w-q71 k w d) d) := by
  have up : q14 (w ::ₘ d) k := q1.mpr ⟨hk, fun y hy => (hd _ hy).trans hk⟩
  unfold q71
  split <;> rename_i h
  · simp only [Nat.sub_zero]
    apply q24 k w 0 d up (q5 _ _ _ hd) (q5 d k w (fun y hy => (hd _ hy).trans hk)) (q33 _ _ _ h) (by decide) hw
  · have hn : q8 d w = 0 := by
      have := (q13 _ _).mp hd; have := q4 d w; omega
    have ht := q16 d w (k-1) hd (by omega)
    have hr : q14 (q9 (w-1) d) (k-1) := by
      by_cases eq : w=k
      · subst k; exact ht
      · exact fun y hy => le_trans (q5 d w (w-1) hd _ hy) (by omega)
    exact q24 k w 1 d up ht hr (q45 _ _ _ (by omega)) (by decide) hw

theorem q26 (s : q2) (hs : s ≠ 0) :
    ∃ k d, s = k ::ₘ d ∧ q14 d k := by
  let k := s.toFinset.max' (by simpa using hs)
  have hk : k ∈ s := by simpa [k] using s.toFinset.max'_mem (by simpa using hs)
  obtain ⟨d,hd⟩ := Multiset.exists_cons_of_mem hk
  refine ⟨k,d,hd,fun y hy => Finset.le_max' _ _ ?_⟩
  exact Multiset.mem_toFinset.mpr (hd ▸ Multiset.mem_cons_of_mem hy)

theorem q21 (s : q2) (h : q14 s 1) : F s = 0 := by
  induction H : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases z : s = 0
    · simp [z,F,q86]
    obtain ⟨k,d,rfl,hd⟩ := q26 s z
    have hk := q1.mp h
    rw [q19 k d hd,ih _ (by simp [←H]) _ (q5 _ _ _ hk.2) rfl]
    omega

def q78 (n : ℕ) : Prop := ∀ a b : q2, a.card < n → a.card = b.card → q83 a b → F a ≤ F b

theorem q36 {n k : ℕ} (ih : q78 n) (d d' : q2)
    (hc : d.card < n) (size : d.card = d'.card)
    (hu : q14 d k) (hu' : q14 d' k) (hw : q83 d d') :
    F (k ::ₘ d) ≤ F (k ::ₘ d') := by
  rw [q19 _ _ hu,q19 _ _ hu']
  exact Nat.add_le_add_left (ih _ _ (by simpa) (by simpa) (q75 hw k)) _

theorem q55 {a b : q2} (h : ∀ t, q20 a t ≤ q20 b t + 1) (r t : ℕ) :
    q20 (q9 r a) t ≤ q20 (q9 r b) t + 1 := by
  have := h t
  have := h (t+1)
  rw [q10,q10]
  omega

theorem q37 (a : q2) {t w : ℕ} (ht : t < w) :
    a.countP (w ≤ ·) ≤ q8 a t := by
  unfold q8
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih => simp only [Multiset.countP_cons]; split_ifs <;> omega

theorem q30 {n k w : ℕ} (ih : q78 n) (d d' : q2) (hk : w ≤ k)
    (size : d.card = d'.card) (sm : d.card+1 < n)
    (hu : q14 d w) (hu' : q14 d' w) (loss : ∀ t, q20 d t ≤ q20 d' t + 1) :
    F (k ::ₘ w ::ₘ d) ≤ F ((k+1) ::ₘ w ::ₘ d') := by
  have top : q14 (w ::ₘ d) k := q1.mpr ⟨hk, fun y hy => (hu y hy).trans hk⟩
  have top' : q14 (w ::ₘ d') (k+1) := q1.mpr ⟨show w ≤ k+1 by omega, fun y hy => (hu' y hy).trans (by omega)⟩
  by_cases small : w ≤ 1
  · rw [q19 _ _ top, q21 _ (q5 _ _ _ (q1.mpr ⟨small, fun y hy => (hu y hy).trans small⟩)),q19 _ _ top']
    omega
  rw [q41 _ _ _ hk (by omega) hu,q41 _ _ _ (by omega) (by omega) hu']
  apply Nat.add_le_add_left
  apply ih
  · simpa
  · simpa
  intro t
  rw [q3,q3,q10,q10]
  have gap := loss t
  have gap' := loss (t+1)
  have wt := q4 d t
  have wzero (z) (hz : w ≤ z) : q20 d z = 0 := q12 fun x hx => (hu x hx).trans hz
  have enough := @q37 d t w
  unfold q71
  split <;> rename_i h <;> split <;> rename_i h'
  all_goals by_cases ht : t < w
  all_goals first | have := enough ht; omega | have := wzero t (by omega); have := wzero (t+1) (by omega); omega

theorem q70 (k : ℕ) : F {k} = k-1 := by
  change F (k ::ₘ 0) = _
  rw [q19 _ _ (by simp [q14])]
  simp [q9,F,q86]

theorem q80 (x : ℕ) (d : q2) : q83 (x ::ₘ d) ((x+1) ::ₘ d) := by
  intro t; simp only [q3]; omega

theorem q72 (x y : ℕ) (d : q2) (h : x ≤ y) :
    q83 (y ::ₘ (x+1) ::ₘ d) ((y+1) ::ₘ x ::ₘ d) := by
  intro t; simp only [q3]; omega

theorem q89 {n : ℕ} (ih : q78 n) (x : ℕ) (s : q2) (sz : (x ::ₘ s).card = n) :
    F (x ::ₘ s) ≤ F ((x+1) ::ₘ s) := by
  by_cases z : s = 0
  · subst s; simpa only [Multiset.cons_zero,q70] using (show x-1 ≤ x+1-1 by omega)
  obtain ⟨w,d,rfl,hd⟩ := q26 s z
  by_cases h : w ≤ x
  · exact q30 ih d d h rfl (by simp_all; omega) hd hd (by omega)
  · rw [Multiset.cons_swap x,Multiset.cons_swap (x+1)]
    apply q36 ih _ _ (by simp_all; omega) (by simp)
      (q1.mpr ⟨by omega,hd⟩) (q1.mpr ⟨by omega, hd⟩) (q80 _ _)

theorem q51 {n x y : ℕ} (ih : q78 n) (d : q2) (hxy : x < y)
    (hu : q14 d x) (hc : d.card + 1 < n) :
    F (y ::ₘ (x+1) ::ₘ d) ≤ F ((y+1) ::ₘ x ::ₘ d) := by
  have o : q14 ((x+1) ::ₘ d) y := q1.mpr ⟨by omega, fun z hz => (hu _ hz).trans (by omega)⟩
  have o' : q14 (x ::ₘ d) (y+1) := q1.mpr ⟨by omega, fun z hz => (hu _ hz).trans (by omega)⟩
  have count0 : q8 d (x+1) = 0 := by
    have hz := q12 (a := d) (t := x+1) (fun z hz => (hu _ hz).trans (by omega))
    have := q4 d (x+1); omega
  have hit := q45 d (x+1) y (by omega)
  rw [show x+1-1=x by omega] at hit
  have old : F (y ::ₘ (x+1) ::ₘ d) = y-1 + (x-1 + F (q9 x (q9 (y-1) d))) := by
    rw [q19 _ _ o,hit,q19 _ _ (q5 d x (y-1) hu)]
  by_cases small : x ≤ 1
  · rw [old,q19 _ _ o',q21 _ (q5 _ _ _ (q5 d 1 (y-1) (fun z hz => (hu _ hz).trans small)))]
    omega
  by_cases spare : y+1 ≤ d.countP (x ≤ ·)
  · have hx : x ∈ d := by
      by_contra nh
      have hn : d.countP (x ≤ ·) = 0 := by
        apply Multiset.countP_eq_zero.mpr
        intro z hz hzx
        have eq : z=x := le_antisymm (hu _ hz) hzx
        exact nh (eq ▸ hz)
      omega
    obtain ⟨e,de⟩ := Multiset.exists_cons_of_mem hx
    subst d
    have he := (q1.mp hu).2
    rw [Multiset.cons_swap (x+1) x]
    have count : y ≤ ((x+1) ::ₘ e).countP (x ≤ ·) := by
      simpa [Multiset.countP_cons] using Nat.le_of_succ_le spare
    have tailold : q14 (q9 y ((x+1) ::ₘ e)) x := by
      have hh : ((x+1) ::ₘ e).countP (x+1 ≤ ·) ≤ y := by
        have hz : e.countP (x+1 ≤ ·) = 0 := by
          apply Multiset.countP_eq_zero.mpr
          intro z hz; have := he _ hz; omega
        rw [Multiset.countP_cons, hz]; simp only [le_refl, if_true, zero_add]; omega
      simpa using q16 ((x+1) ::ₘ e) (x+1) y
        (q1.mpr ⟨le_rfl, fun z hz => (he _ hz).trans (by omega)⟩) hh
    have upold : q14 (x ::ₘ (x+1) ::ₘ e) y :=
      q1.mpr ⟨by omega, q1.mpr ⟨by omega, fun z hz => (he _ hz).trans (by omega)⟩⟩
    have hs1 := q24 y x 0 ((x+1) ::ₘ e) upold tailold
      (q5 _ _ _ (q1.mp upold).2) (q33 _ _ _ count) (by decide) (by omega)
    have hs2 := q24 (y+1) x 0 (x ::ₘ e) o'
      (q5 _ _ _ hu) (q5 _ _ _ (q1.mp o').2)
      (q33 _ _ _ spare) (by decide) (by omega)
    simp only [Nat.sub_zero] at hs1 hs2
    rw [hs1,hs2]
    apply Nat.add_le_add_left
    apply ih
    · simpa using hc
    · simp
    · intro t
      have hgap (t) : q20 ((x+1) ::ₘ e) t ≤ q20 (x ::ₘ e) t + 1 := by
        simp only [q3]; omega
      have gap := q55 hgap x t
      by_cases yt : t < y
      · simp only [q3]; omega
      · have hzero := q12 (a := q9 x ((x+1) ::ₘ e)) (t := t)
            (fun z hz => (q5 _ _ _ (q1.mp upold).2 z hz).trans (by omega))
        simp only [q3]; omega
  · have hd0 : q8 d x = 0 := by
      have := (q13 d x).mp hu; have := q4 d x; omega
    have hx := q45 d x (y+1) (by omega)
    simp only [Nat.add_sub_cancel] at hx
    have residual := q16 d x y hu (by omega)
    rw [old,q19 _ _ o',hx,q19 _ _ residual]
    have comp : F (q9 x (q9 (y-1) d)) ≤ F (q9 (x-1) (q9 y d)) := by
      apply ih
      · simp; omega
      · simp
      · intro t
        rw [q25,q25]
        have e : x+(y-1)=x-1+y := by omega
        rw [e]
        have mn : min x (y-1)=x := Nat.min_eq_left (by omega)
        have mn' : min (x-1) y=x-1 := Nat.min_eq_left (by omega)
        rw [mn,mn']; omega
    omega

theorem q79 {n : ℕ} (ih : q78 n) (x y : ℕ) (s : q2) (hxy : x ≤ y)
    (sz : (x ::ₘ y ::ₘ s).card = n) :
    F (y ::ₘ (x+1) ::ₘ s) ≤ F ((y+1) ::ₘ x ::ₘ s) := by
  by_cases eq : x=y
  · subst y; rw [Multiset.cons_swap x (x+1)]
  have sz' : s.card+1 < n := by simp at sz; omega
  by_cases z : s=0
  · apply q51 ih _ (by omega) _ sz'
    simp [z,q14]
  obtain ⟨w,d,rfl,hd⟩ := q26 s z
  by_cases top : y < w
  · have a : y ::ₘ (x+1) ::ₘ w ::ₘ d = w ::ₘ y ::ₘ (x+1) ::ₘ d := by rw [Multiset.cons_swap (x+1) w, Multiset.cons_swap y w]
    have b : (y+1) ::ₘ x ::ₘ w ::ₘ d = w ::ₘ (y+1) ::ₘ x ::ₘ d := by rw [Multiset.cons_swap x w, Multiset.cons_swap (y+1) w]
    rw [a,b]
    apply q36 ih _ _ (by simpa using sz') (by simp)
    · exact q1.mpr ⟨by omega,q1.mpr ⟨by omega,hd⟩⟩
    · exact q1.mpr ⟨by omega,q1.mpr ⟨by omega,hd⟩⟩
    · exact q72 _ _ _ hxy
  by_cases mid : x < w
  · rw [Multiset.cons_swap (x+1) w,Multiset.cons_swap x w]
    apply q30 ih _ _ (by omega) (by simp) (by simpa using sz')
      (q1.mpr ⟨by omega,hd⟩) (q1.mpr ⟨by omega,hd⟩)
    intro t; simp only [q3]; omega
  · exact q51 ih _ (by omega) (q1.mpr ⟨by omega,fun z hz => (hd _ hz).trans (by omega)⟩) sz'

theorem q87 {a b : q2} (hc : a.card = b.card) (h : q83 a b) : F a ≤ F b := by
  induction sz : a.card using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have short : q78 n := fun x y hx he hw => ih x.card hx he hw rfl
    apply q52 hc h (fun s => F s ≤ F b) le_rfl
    · intro x s he hF
      exact (q89 short x s (he.trans sz)).trans hF
    · intro x y s hxy he hF
      exact (q79 short x y s hxy (he.trans sz)).trans hF


def q11 (a : q2) : ℤ := 2*(a.card : ℤ) + 2*(F a : ℤ) - (a.sum : ℤ)

theorem q85 (a : q2) : q20 a 0 = a.sum := by simp [q20]

theorem q54 (k : ℕ) (d u : q2) (hk : q14 d k) (pos : 0 < k)
    (hc : u.card = d.card) (hs : u.sum + k = d.sum) (hd : q83 (q9 k d) u) :
    q11 (k ::ₘ d) ≤ q11 u := by
  have hf := q87 (a := q9 k d) (b := u) (by simpa using hc.symm) hd
  simp only [q11,q19 k d hk,Multiset.card_cons,Multiset.sum_cons]
  omega

theorem q31 (a : q2) :
    2*(residueAux (a.sort (· ≥ ·)) : ℤ) ≤ q11 a := by
  induction hsize : a.card using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases z : a = 0
    · simp [z,q11,F,q86,residueAux]
    obtain ⟨k,d,rfl,hd⟩ := q26 a z
    rw [Multiset.sort_cons k d (· ≥ ·) hd]
    cases k with
    | zero =>
      have hs := q12 hd
      rw [q85] at hs
      simp only [residueAux,q11,Multiset.card_cons,Multiset.sum_cons,zero_add,
        Multiset.length_sort,hs]
      omega
    | succ k =>
      rw [residueAux] <;> try omega
      have he : havelHakimiStep ((k+1) :: d.sort (· ≥ ·)) =
          (q9 (k+1) d).sort (· ≥ ·) := by simp [havelHakimiStep,q9,List.splitAt_eq]
      rw [he]
      have hi := ih _ (by simp [←hsize] : (q9 (k+1) d).card < n) (q9 (k+1) d) rfl
      have loss := q10 (k+1) d 0
      simp only [q85] at loss
      have le : d.sum ≤ (q9 (k+1) d).sum + (k+1) := by omega
      simp only [q11,q19 (k+1) d hd,Multiset.card_cons,Multiset.sum_cons,q77] at *
      omega

theorem q44 (a : q2) (h : q14 a 1) :
    q11 a = 2*(a.card : ℤ) - (a.sum : ℤ) := by simp [q11,q21 _ h]

variable {V : Type*} [DecidableEq V]

def q90 (A : Finset V) (f : V → ℕ) : q2 := A.val.map f

omit [DecidableEq V] in
@[simp] theorem q84 (A : Finset V) (f : V → ℕ) : (q90 A f).card = A.card := by
  simp [q90]
omit [DecidableEq V] in
theorem q67 (A : Finset V) (f : V → ℕ) : (q90 A f).sum = ∑ x ∈ A, f x := rfl
omit [DecidableEq V] in
theorem q61 (A : Finset V) (f : V → ℕ) (t : ℕ) :
    q20 (q90 A f) t = ∑ x ∈ A, (f x - t) := by
  unfold q20 q90
  rw [Multiset.map_map]; rfl

theorem q73 (A : Finset V) (f : V → ℕ) (x : V) (hx : x ∉ A) :
    q90 (insert x A) f = f x ::ₘ q90 A f := by simp [q90, Finset.insert_val_of_notMem hx]

omit [DecidableEq V] in
theorem q63 (A : Finset V) (f : V → ℕ) (k : ℕ) (h : ∀ x ∈ A, f x ≤ k) :
    q14 (q90 A f) k := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact h x hx

theorem q28 (A N : Finset V) (sub : N ⊆ A) :
    (∑ x ∈ A, if x ∈ N then 1 else 0) = N.card := by
  simp [Finset.inter_eq_right.mpr sub]

theorem q32 (A N : Finset V) (f g : V → ℕ) (x : V)
    (hx : x ∉ A) (sub : N ⊆ A) (deg : f x = N.card) (pos : 0 < f x)
    (highest : ∀ y ∈ A, f y ≤ f x)
    (dec : ∀ y ∈ A, f y = g y + (if y ∈ N then 1 else 0)) :
    q11 (q90 (insert x A) f) ≤ q11 (q90 A g) := by
  rw [q73 _ _ _ hx]
  apply q54 (f x) _ _ (q63 _ _ _ highest) pos (by simp)
  · rw [q67,q67,deg,←q28 A N sub,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y hy => (dec y hy).symm)
  · intro t
    rw [q10,q61,q61,q61]
    apply max_le
    · apply Nat.sub_le_of_le_add
      rw [deg,←q28 A N sub,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y hy
      rw [dec y hy]; split <;> omega
    · apply Finset.sum_le_sum
      intro y hy
      rw [dec y hy]; split <;> omega


end Graffiti61.HH

/- Geodesic markers and the induced forest for conjecture 61. -/

open SimpleGraph
namespace Graffiti61

variable {V : Type*}

theorem q18 (G : SimpleGraph V) (leaf : V → Prop)
    (hL : ∀ x, leaf x → ∀ y z, G.Adj x y → G.Adj x z → y = z)
    (hM : ∀ x y z, ¬leaf x → ¬leaf y → ¬leaf z → G.Adj x y → G.Adj x z → y = z) :
    G.IsAcyclic := by
  intro x p hp
  let C := p.toSubgraph.spanningCoe
  have cycles : C.IsCycles := hp.isCycles_spanningCoe_toSubgraph
  have incl {a b : V} (h : C.Adj a b) : G.Adj a b := p.toSubgraph.adj_sub h
  have core {a b : V} (h : C.Adj a b) : ¬leaf a := by
    intro ha
    obtain ⟨c, hne, hc⟩ := cycles.other_adj_of_adj h
    exact hne (hL a ha b c (incl h) (incl hc))
  have hxy : C.Adj x p.snd := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨z, hne, hxz⟩ := cycles.other_adj_of_adj hxy
  exact hne (hM _ _ _ (core hxy) (core hxy.symm) (core hxz.symm) (incl hxy) (incl hxz))

theorem q57 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {s : Finset V} (hs : (G.induce (s : Set V)).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize := by
  unfold largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨s, hs, rfl⟩

theorem q56 {G : SimpleGraph V} (h : G.Connected) {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have h1 := G.dist_le (p.take i)
  have h2 := G.dist_le (p.drop i)
  rw [Walk.take_length, Nat.min_eq_left hi] at h1
  rw [Walk.drop_length] at h2
  have h3 := h.dist_triangle (u := a) (v := p.getVert i) (w := b)
  omega

theorem q7 {G : SimpleGraph V} (h : G.Connected) (a : V)
    {x y : V} (hxy : G.Adj x y) : G.dist a x ≤ G.dist a y + 1 := by
  have ht := h.dist_triangle (u := a) (v := y) (w := x)
  simpa [dist_eq_one_iff_adj.mpr hxy.symm] using ht


variable [Fintype V] [DecidableEq V]

/-- The markers in each side are three levels apart. -/
structure q50 (G : SimpleGraph V) (m : ℕ) where
  left : Finset V
  right : Finset V
  left_card : left.card = m
  right_card : right.card = m
  apart : Disjoint left right
  match_one : ∀ x ∈ left ∪ right, ∃ y ∈ left ∪ right, G.Adj x y ∧
    ∀ z ∈ left ∪ right, G.Adj x z → z = y
  sparse_left : ∀ x y z, y ∈ left → z ∈ left → G.Adj x y → G.Adj x z → y = z
  sparse_right : ∀ x y z, y ∈ right → z ∈ right → G.Adj x y → G.Adj x z → y = z

omit [Fintype V] in
theorem q62 (G : SimpleGraph V) [Nonempty V] (h : G.Connected) :
    Nonempty (q50 G ((G.diam+2)/3)) := by
  classical
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  let m := (G.diam+2)/3
  let v (t : ℕ) (i : Fin m) := p.getVert (3*i.val+t)
  have lim (t : ℕ) (ht : t ≤ 1) (i : Fin m) : 3*i.val+t ≤ p.length := by
    have := i.isLt
    dsimp [m] at this
    omega
  have lev (t : ℕ) (ht : t ≤ 1) (i : Fin m) : G.dist a (v t i) = 3*i.val+t :=
    q56 h p hp _ (lim t ht i)
  let side (t : ℕ) := Finset.univ.image (v t)
  have inside {x : V} {t : ℕ} : x ∈ side t ↔ ∃ i, v t i = x := by simp [side]
  have size (t : ℕ) (ht : t ≤ 1) : (side t).card = m := by
    have inj : Function.Injective (v t) := by
      intro i j hij
      have := congrArg (G.dist a) hij
      rw [lev t ht i,lev t ht j] at this
      exact Fin.ext (by omega)
    simp [side, Finset.card_image_of_injective _ inj]
  have sparse (t : ℕ) (ht : t ≤ 1) (x y z : V) (hy : y ∈ side t)
      (hz : z ∈ side t) (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
    obtain ⟨i,rfl⟩ := inside.mp hy
    obtain ⟨j,rfl⟩ := inside.mp hz
    have h1 := q7 h a hxy.symm
    have h2 := q7 h a hxz
    have h3 := q7 h a hxz.symm
    have h4 := q7 h a hxy
    rw [lev t ht i] at h1 h4
    rw [lev t ht j] at h2 h3
    exact congrArg (v t) (Fin.ext (by omega))
  refine ⟨side 0, side 1, size 0 (by decide), size 1 (by decide), ?_, ?_,
    sparse 0 (by decide), sparse 1 (by decide)⟩
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,rfl⟩ := inside.mp hx
    obtain ⟨j,he⟩ := inside.mp hy
    have eq := congrArg (G.dist a) he
    rw [lev 0 (by decide),lev 1 (by decide)] at eq
    omega
  · have pair (i : Fin m) : G.Adj (v 0 i) (v 1 i) := by
      exact p.adj_getVert_succ (by have := lim 1 (by decide) i; omega)
    have same {t s : ℕ} (ht : t ≤ 1) (hs : s ≤ 1) (i j : Fin m)
        (hj : G.Adj (v t i) (v s j)) : i = j ∧ t ≠ s := by
      have h1 := q7 h a hj
      have h2 := q7 h a hj.symm
      rw [lev t ht,lev s hs] at h1 h2
      have e : i = j := Fin.ext (by omega)
      exact ⟨e,fun hts => hj.ne (by rw [e,hts])⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hr
    · obtain ⟨i,rfl⟩ := inside.mp hl
      refine ⟨v 1 i,Finset.mem_union_right _ (inside.mpr ⟨i,rfl⟩),pair i,?_⟩
      intro z hz hAdj
      rcases Finset.mem_union.mp hz with l | r
      · obtain ⟨j,rfl⟩ := inside.mp l
        exact ((same (by decide) (by decide) i j hAdj).2 rfl).elim
      · obtain ⟨j,rfl⟩ := inside.mp r
        rw [(same (by decide) (by decide) i j hAdj).1]
    · obtain ⟨i,rfl⟩ := inside.mp hr
      refine ⟨v 0 i,Finset.mem_union_left _ (inside.mpr ⟨i,rfl⟩),(pair i).symm,?_⟩
      intro z hz hAdj
      rcases Finset.mem_union.mp hz with l | r
      · obtain ⟨j,rfl⟩ := inside.mp l
        rw [(same (by decide) (by decide) i j hAdj).1]
      · obtain ⟨j,rfl⟩ := inside.mp r
        exact ((same (by decide) (by decide) i j hAdj).2 rfl).elim


/-- Output of the maximum-degree deletion argument on a marked matching. -/
structure q27 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) where
  stable : Finset V
  free : Finset V
  outside : Disjoint stable U
  sub : free ⊆ U
  indep : ∀ x ∈ stable, ∀ y ∈ stable, ¬G.Adj x y
  noEdge : ∀ x ∈ stable, ∀ y ∈ free, ¬G.Adj x y
  bound : G.residue ≤ stable.card + (free.card + 1)/2

theorem q46 {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (M : q50 G m)
    (C : q27 G (M.left ∪ M.right)) (A : Finset V) (hA : A ⊆ M.left ∪ M.right)
    (sparse : ∀ x y z, y ∈ A → z ∈ A → G.Adj x y → G.Adj x z → y = z) :
    C.stable.card + (A ∪ C.free).card ≤ G.largestInducedForestSize := by
  classical
  let K := A ∪ C.free
  have sub : K ⊆ M.left ∪ M.right := Finset.union_subset hA C.sub
  have disj : Disjoint C.stable K := C.outside.mono_right sub
  rw [← Finset.card_union_of_disjoint disj]
  apply q57
  apply q18 _ (fun x => x.val ∈ C.stable)
  · intro x hx y z hxy hxz
    have memA (w : ↥(↑(C.stable ∪ K) : Set V))
        (hw : (G.induce (↑(C.stable ∪ K) : Set V)).Adj x w) : w.val ∈ A := by
      have e : G.Adj x.val w.val := hw
      have hwmem := Finset.mem_union.mp w.prop
      rcases hwmem with hs | hk
      · exact (C.indep x hx w hs e).elim
      · exact (Finset.mem_union.mp hk).resolve_right fun hf => C.noEdge x hx w hf e
    exact Subtype.ext (sparse x y z (memA y hxy) (memA z hxz) hxy hxz)
  · intro x y z hx hy hz hxy hxz
    have memU (w : ↥(↑(C.stable ∪ K) : Set V)) (hw : w.val ∉ C.stable) :
        w.val ∈ M.left ∪ M.right := sub ((Finset.mem_union.mp w.prop).resolve_left hw)
    obtain ⟨b,_,_,hb⟩ := M.match_one x (memU x hx)
    exact Subtype.ext ((hb y (memU y hy) hxy).trans (hb z (memU z hz) hxz).symm)

theorem q29 {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (M : q50 G m) (C : q27 G (M.left ∪ M.right)) :
    G.residue + m ≤ G.largestInducedForestSize := by
  classical
  have hl := q46 M C M.left Finset.subset_union_left M.sparse_left
  have hr := q46 M C M.right Finset.subset_union_right M.sparse_right
  have il := Finset.card_union_add_card_inter M.left C.free
  have ir := Finset.card_union_add_card_inter M.right C.free
  have partition : (M.left ∩ C.free) ∪ (M.right ∩ C.free) = C.free := by
    ext v
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hv
      have h := Finset.mem_union.mp (C.sub hv)
      tauto
  have hd : Disjoint (M.left ∩ C.free) (M.right ∩ C.free) :=
    M.apart.mono Finset.inter_subset_left Finset.inter_subset_left
  have hp := Finset.card_union_of_disjoint hd
  rw [partition] at hp
  have := C.bound
  rw [M.left_card] at il
  rw [M.right_card] at ir
  omega

theorem q74 {d r f : ℕ} (h : r+(d+2)/3 ≤ f) :
    (r : ℝ) + ⌈(d : ℝ) / 3⌉ ≤ (f : ℝ) := by
  have hc : ⌈(d : ℝ) / 3⌉ ≤ (((d+2)/3 : ℕ) : ℤ) := by
    apply Int.ceil_le.mpr
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    have hn : d ≤ ((d+2)/3)*3 := by omega
    exact_mod_cast hn
  have hr : ((⌈(d : ℝ) / 3⌉ : ℤ) : ℝ) ≤ (((d+2)/3 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hc
  have hf : (r : ℝ) + (((d+2)/3 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast h
  linarith

theorem q68 {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (h : G.Connected)
    (cert : ∀ m (M : q50 G m), Nonempty (q27 G (M.left ∪ M.right))) :
    (G.residue : ℝ) + ⌈(G.diam : ℝ)/3⌉ ≤ (G.largestInducedForestSize : ℝ) := by
  obtain ⟨M⟩ := q62 G h
  obtain ⟨C⟩ := cert _ M
  exact q74 (q29 M C)

end Graffiti61

/- Replay of maximum-degree deletions for the weighted matching bound. -/
namespace Graffiti61
open SimpleGraph HH
variable {V : Type*} [DecidableEq V]
variable (F : SimpleGraph V) [DecidableRel F.Adj]

def q66 (A : Finset V) (v : V) := (A.filter (F.Adj v)).card
def q6 (A M : Finset V) (v : V) := q66 F A v + if v ∈ M then 1 else 0
def q91 (A M : Finset V) := q11 (q90 A (q6 F A M))

theorem q81 {A M A' M' : Finset V} (h : A=A')
    (same : ∀ v ∈ A, v ∈ M ↔ v ∈ M') : q91 F A M = q91 F A' M' := by
  subst A'
  unfold q91 q90
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  simp [q6,same x hx]

theorem q49 (A : Finset V) {x : V} (hx : x ∉ A) (v : V) :
    q66 F (insert x A) v = q66 F A v + (if F.Adj v x then 1 else 0) := by
  by_cases e : F.Adj v x <;> simp [q66, Finset.filter_insert, hx,e]

theorem q58 {A A' M M' : Finset V} (ha : A ⊆ A') (hm : M ⊆ M') (v : V) :
    q6 F A M v ≤ q6 F A' M' v := by
  have hb := Finset.card_le_card (Finset.filter_subset_filter (F.Adj v) ha)
  unfold q6 q66
  have imp := @hm v
  split_ifs <;> first | omega | tauto

theorem q43 (A M K : Finset V) {x : V} (hx : x ∉ A)
    (sub : K ⊆ A) (marked : K ⊆ M) (off : ∀ y ∈ K, ¬F.Adj x y)
    (size : K.card = if x ∈ M then 1 else 0)
    (pos : 0 < q6 F (insert x A) M x)
    (top : ∀ y ∈ A, q6 F (insert x A) M y ≤ q6 F (insert x A) M x) :
    q91 F (insert x A) M ≤ q91 F A (M \ K) := by
  classical
  let N := A.filter (F.Adj x)
  have disj : Disjoint N K := Finset.disjoint_left.mpr fun v hn hk =>
    off v hk (Finset.mem_filter.mp hn).2
  refine q32 A (N ∪ K) _ _ x hx
    (Finset.union_subset (Finset.filter_subset _ _) sub) ?_ pos top ?_
  · simp [q6,Finset.card_union_of_disjoint disj,size,N,q66,Finset.filter_insert]
  · intro y hy
    rw [q6,q6,q49 F A hx]
    have hN : y ∈ N ↔ F.Adj x y := by simp [N,hy]
    have hO := off y
    have hM := @marked y
    simp only [Finset.mem_union, hN, Finset.mem_sdiff, F.adj_comm y x]
    split_ifs <;> first | omega | tauto

private theorem q82 {H K : Finset V} {x : V} (choose : x ∈ H ∨ H = ∅)
    (sep : Disjoint K H) (par : K.card = H.card % 2) :
    ∃ C : Finset V, C ⊆ K ∪ H.erase x ∧ C.card = (if x ∈ H then 1 else 0) ∧
      (K \ C).card = ((H.erase x) \ C).card % 2 := by
  classical
  by_cases hx : x ∈ H
  · have hcard := Finset.card_erase_of_mem hx
    by_cases many : (H.erase x).Nonempty
    · obtain ⟨w,hw⟩ := many
      have wk : w ∉ K := fun hk => Finset.disjoint_left.mp sep hk (Finset.mem_of_mem_erase hw)
      refine ⟨{w},by simpa using Or.inr hw, by simp [hx],?_⟩
      simp only [Finset.sdiff_singleton_eq_erase,Finset.erase_eq_of_notMem wk,
        Finset.card_erase_of_mem hw]
      have := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp many
      have one : H.card = 1 := by rw [he] at hcard; have := Finset.card_pos.mpr ⟨x,hx⟩; simp at hcard; omega
      have pos : K.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w,hw⟩ := pos
      refine ⟨{w},by simpa using Or.inl hw, by simp [hx],?_⟩
      simp [he,Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem hw,par,one]
  · have he := choose.resolve_left hx
    subst H
    exact ⟨∅,by simp,by simp,by simpa using par⟩

theorem q88 (A B P K H : Finset V) (q : ℕ) (qpos : 0 < q)
    (ab : Disjoint A B) (ps : P ⊆ A) (ks : K ⊆ A) (pk : Disjoint P K) (hs : H ⊆ B)
    (par : K.card = H.card % 2)
    (ind : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y)
    (noK : ∀ x ∈ B, ∀ y ∈ K, ¬ F.Adj x y)
    (same : ∀ x ∈ B, q66 F (A ∪ B) x = q)
    (top : ∀ y ∈ A, q6 F (A ∪ B) (P ∪ K) y ≤ q) :
    q91 F (A ∪ B) ((P ∪ K) ∪ H) ≤ q91 F A P := by
  classical
  induction sz : B.card using Nat.strong_induction_on generalizing B K H with
  | h n ih =>
    by_cases empty : B=∅
    · subst B
      have hz : H=∅ := Finset.subset_empty.mp hs
      have kz : K=∅ := by simpa [hz] using par
      simp [hz,kz]
    have ch : ∃ x ∈ B, x ∈ H ∨ H=∅ := by
      by_cases hz : H=∅
      · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        exact ⟨x,hx,Or.inr hz⟩
      · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
        exact ⟨x,hs hx,Or.inl hx⟩
    obtain ⟨x,hx,hch⟩ := ch
    have kH : Disjoint K H := ab.mono ks hs
    obtain ⟨C,csub,csize,cpar⟩ := q82 hch kH par
    let b := B.erase x
    let a := A ∪ b
    let M := (P ∪ K) ∪ H
    have xa : x ∉ A := fun h => Finset.disjoint_left.mp ab h hx
    have xnew : x ∉ a := by simp [a,b,xa]
    have eq : insert x a = A ∪ B := by ext z; simp [a,b]; grind
    have xm : x ∈ M ↔ x ∈ H := by
      simp [M,show x ∉ P from fun h => xa (ps h),show x ∉ K from fun h => xa (ks h)]
    have live (z) (hz : z ∈ a) : z ∈ A ∨ z ∈ B := by
      have := Finset.mem_union.mp hz
      exact this.imp_right Finset.mem_of_mem_erase
    have csA : C ⊆ a := by
      intro z hz
      rcases Finset.mem_union.mp (csub hz) with hk|hh
      · exact Finset.mem_union_left _ (ks hk)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1,hs (Finset.mem_of_mem_erase hh)⟩)
    have csM : C ⊆ M := by
      intro z hz
      rcases Finset.mem_union.mp (csub hz) with hk|hh
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hh)
    have cno : ∀ z ∈ C, ¬F.Adj x z := by
      intro z hz
      rcases Finset.mem_union.mp (csub hz) with hk|hh
      · exact noK x hx z hk
      · exact ind x hx z (hs (Finset.mem_of_mem_erase hh))
    have valx : q6 F (insert x a) M x = q + (if x ∈ H then 1 else 0) := by
      rw [q6,eq,same x hx,if_congr xm rfl rfl]
    have maxx (z) (hz : z ∈ a) : q6 F (insert x a) M z ≤ q6 F (insert x a) M x := by
      rw [valx,eq]
      rcases live z hz with az|bz
      · have zH : z ∉ H := fun h => Finset.disjoint_left.mp ab az (hs h)
        simpa [q6,M,zH] using (show q6 F (A ∪ B) (P ∪ K) z ≤ q+(if x ∈ H then 1 else 0) from (top z az).trans (by omega))
      · have zb : z ∉ A := fun h => Finset.disjoint_left.mp ab h bz
        have np : z ∉ P := fun h => zb (ps h)
        have nk : z ∉ K := fun h => zb (ks h)
        rw [q6,same z bz]
        simp only [M,Finset.mem_union,np,nk,false_or]
        rcases hch with xH|e
        · simp [xH]; split <;> omega
        · simp [e]
    have first := q43 F a M C xnew csA csM cno (by simpa [xm] using csize)
      (by rw [valx]; omega) maxx
    rw [eq] at first
    have anew : a ⊆ A ∪ B := by intro z hz; exact Finset.mem_union.mpr (live z hz)
    have same' (z) (hz : z ∈ b) : q66 F (A ∪ b) z = q := by
      have bz := Finset.mem_of_mem_erase hz
      have no := ind z bz x hx
      have hv := q49 F a xnew z
      rw [eq,same z bz,if_neg no] at hv
      exact (by simpa [a] using hv.symm)
    have top' (z) (hz : z ∈ A) : q6 F (A ∪ b) (P ∪ (K \ C)) z ≤ q :=
      (q58 F anew (Finset.union_subset_union Finset.Subset.rfl Finset.sdiff_subset) z).trans (top z hz)
    have recur :=  ih b.card (by dsimp [b]; rw [Finset.card_erase_of_mem hx,←sz]; have := Finset.card_pos.mpr ⟨x,hx⟩; omega)
      b (K \ C) (H.erase x \ C) (ab.mono_right (Finset.erase_subset _ _))
      (fun _ h => ks (Finset.mem_sdiff.mp h).1) (pk.mono_right Finset.sdiff_subset)
      (fun _ h => (Finset.erase_subset_erase x hs) (Finset.mem_sdiff.mp h).1) cpar
      (fun z hz w hw => ind z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw))
      (fun z hz w hw => noK z (Finset.mem_of_mem_erase hz) w (Finset.mem_sdiff.mp hw).1)
      same' top' rfl
    have changeMarks : q91 F a (M \ C) = q91 F (A ∪ b) ((P ∪ (K \ C)) ∪ (H.erase x \ C)) := by
      apply q81 _ rfl
      intro z hz
      have ne : z ≠ x := fun zEq => xnew (zEq ▸ hz)
      have pC : z ∈ P → z ∉ C := by
        intro hp hC
        rcases Finset.mem_union.mp (csub hC) with hk|hh
        · exact Finset.disjoint_left.mp pk hp hk
        · exact Finset.disjoint_left.mp ab (ps hp) (hs (Finset.mem_of_mem_erase hh))
      simp only [M,Finset.mem_sdiff,Finset.mem_union,Finset.mem_erase]
      tauto
    exact first.trans (changeMarks ▸ recur)

structure q35 (U A : Finset V) where
  missing : Finset V
  S : Finset V
  T : Finset V
  missSub : missing ⊆ A ∩ U
  missSize : missing.card = (A ∩ U).card % 2
  sSub : S ⊆ A \ U
  tSub : T ⊆ A ∩ U
  indep : ∀ x ∈ S, ∀ y ∈ S, ¬F.Adj x y
  apart : ∀ x ∈ S, ∀ y ∈ T, ¬F.Adj x y
  bound : q91 F A ((A ∩ U) \ missing) ≤ 2*(S.card : ℤ) + 2*(((T.card+1)/2 : ℕ) : ℤ)

private theorem q42 (U A : Finset V) (no : ∀ x ∈ A, ∀ y ∈ A, ¬F.Adj x y) :
    Nonempty (q35 F U A) := by
  classical
  let T := A ∩ U
  let S := A \ U
  obtain ⟨K,hK,sz⟩ := Finset.exists_subset_card_eq (show T.card % 2 ≤ T.card by omega)
  refine ⟨⟨K,S,T,hK,sz,Finset.Subset.rfl,Finset.Subset.rfl,?_,?_,?_⟩⟩
  · intro x hx y hy; exact no _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1
  · intro x hx y hy; exact no _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_inter.mp hy).1
  let M := T \ K
  change q11 (q90 A (q6 F A M)) ≤ _
  have bz (x) (hx : x ∈ A) : q66 F A x = 0 := by
    simp [q66,Finset.filter_eq_empty_iff]
    exact fun y hy => no x hx y hy
  have sc (x) (hx : x ∈ A) : q6 F A M x = (if x ∈ M then 1 else 0) := by simp [q6,bz x hx]
  have small := q63 A (q6 F A M) 1 (fun x hx => by rw [sc x hx]; split <;> omega)
  have su : (q90 A (q6 F A M)).sum = M.card := by
    rw [q67,←q28 A M (fun _ hv => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1)]
    exact Finset.sum_congr rfl sc
  have partition : S ∪ T = A := by ext z; simp [S,T]; tauto
  have sep : Disjoint S T := Finset.disjoint_left.mpr (by intro z hz ht; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp ht).2)
  have cp := Finset.card_union_of_disjoint sep
  rw [partition] at cp
  have ck := Finset.card_sdiff_add_card_eq_card hK
  rw [q44 _ small,q84,su]
  dsimp [M]
  omega

theorem q53 (U A : Finset V) (markInd : ∀ x ∈ U, ∀ y ∈ U, ¬F.Adj x y) :
    Nonempty (q35 F U A) := by
  classical
  induction sz : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases stop : ∀ x ∈ A, ∀ y ∈ A, ¬F.Adj x y
    · exact q42 F U A stop
    push Not at stop
    obtain ⟨i,hi,j,hj,hij⟩ := stop
    have outside : ∃ z ∈ A, z ∉ U ∧ 0 < q66 F A z := by
      have ii : 0 < q66 F A i := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hij⟩⟩
      have jj : 0 < q66 F A j := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hij.symm⟩⟩
      by_cases iu : i ∈ U
      · exact ⟨j,hj,fun ju => markInd i iu j ju hij,jj⟩
      · exact ⟨i,hi,iu,ii⟩
    obtain ⟨z,hz,zu,zpos⟩ := outside
    let rank := fun v => 2*q6 F A U v + (if v ∈ U then 0 else 1)
    obtain ⟨x,hx,highest⟩ := A.exists_max_image rank ⟨i,hi⟩
    have top (y) (hy : y ∈ A) : q6 F A U y ≤ q6 F A U x := by
      have h := highest y hy
      dsimp [rank] at h
      split_ifs at h <;> omega
    by_cases member : x ∈ U
    · let q := q66 F A x
      let B := A.filter (fun y => y ∈ U ∧ q6 F A U y = q+1)
      let D := A \ B
      have xm : x ∈ B := Finset.mem_filter.mpr ⟨hx,member,by simp [q6,q,member]⟩
      have bs : B ⊆ A := Finset.filter_subset _ _
      have bu : B ⊆ U := fun y hy => (Finset.mem_filter.mp hy).2.1
      have ds : D ⊆ A := Finset.sdiff_subset
      have ab : Disjoint D B := Finset.sdiff_disjoint
      have eqA : D ∪ B = A := Finset.sdiff_union_of_subset bs
      have dsmall : D.card < n := by
        have cd := Finset.card_sdiff_add_card_eq_card bs
        have bp := Finset.card_pos.mpr ⟨x,xm⟩
        dsimp [D]; omega
      obtain ⟨R⟩ := ih D.card dsmall D rfl
      let W := D ∩ U
      let K := R.missing
      let P := W \ K
      have ks : K ⊆ W := R.missSub
      have allstubs : P ∪ K = W := Finset.sdiff_union_of_subset ks
      have qpos : 0 < q := by
        have h := highest z hz
        simp [rank,q6,zu,member] at h
        dsimp [q]; omega
      have bpos := Finset.card_pos.mpr ⟨x,xm⟩
      obtain ⟨I,isB,isz⟩ := Finset.exists_subset_card_eq (show (A ∩ U).card % 2 ≤ B.card by omega)
      let H := B \ I
      have wb : W ∪ B = A ∩ U := by
        ext v
        have h1 := @bs v
        have h2 := @bu v
        simp only [W,D,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
        tauto
      have sep := ab.mono_left (show W ⊆ D from Finset.inter_subset_left)
      have total := Finset.card_union_of_disjoint sep
      rw [wb] at total
      have ps : P ⊆ D := fun _ hp => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
      have kd : K ⊆ D := fun _ hk => (Finset.mem_inter.mp (ks hk)).1
      have ku : K ⊆ U := fun _ hk => (Finset.mem_inter.mp (ks hk)).2
      have par : K.card = H.card % 2 := by
        have ci := Finset.card_sdiff_add_card_eq_card isB
        have ck : K.card = W.card%2 := R.missSize
        dsimp [H]; omega
      have same (v) (hv : v ∈ B) : q66 F (D ∪ B) v=q := by
        have val := (Finset.mem_filter.mp hv).2.2
        simpa [eqA,q6,bu hv] using val
      have topD (v) (hv : v ∈ D) : q6 F (D ∪ B) (P ∪ K) v ≤ q := by
        rw [eqA,allstubs]
        have es : q6 F A W v = q6 F A U v := by simp [q6,W,hv]
        rw [es]
        have va := ds hv
        have ub := top v va
        have notB := (Finset.mem_sdiff.mp hv).2
        have nmem : ¬(v ∈ U ∧ q6 F A U v=q+1) := fun h => notB (Finset.mem_filter.mpr ⟨va,h⟩)
        have sv : q6 F A U x = q+1 := by simp [q6,q,member]
        rw [sv] at ub
        by_cases vu : v ∈ U
        · have ne : q6 F A U v ≠ q+1 := fun e => nmem ⟨vu,e⟩
          omega
        · have h := highest v va
          simp [rank,vu,member,sv] at h
          omega
      have roll := q88 F D B P K H q qpos ab ps kd Finset.sdiff_disjoint Finset.sdiff_subset par
        (fun v hv w hw => markInd _ (bu hv) _ (bu hw))
        (fun v hv w hw => markInd _ (bu hv) _ (ku hw)) same topD
      have marks : (P ∪ K) ∪ H = (A ∩ U) \ I := by
        rw [allstubs,←wb]
        ext v
        have nt : v ∈ W → v ∉ I := fun h g => Finset.disjoint_left.mp sep h (isB g)
        simp only [H,Finset.mem_union,Finset.mem_sdiff]; tauto
      rw [eqA,marks] at roll
      refine ⟨⟨I,R.S,R.T,fun v hv => Finset.mem_inter.mpr ⟨bs (isB hv),bu (isB hv)⟩,isz,
        fun v hv => ?_,fun v hv => ?_,R.indep,R.apart,roll.trans R.bound⟩⟩
      · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp (R.sSub hv)
        exact Finset.mem_sdiff.mpr ⟨ds ha,hb⟩
      · obtain ⟨ha,hb⟩ := Finset.mem_inter.mp (R.tSub hv)
        exact Finset.mem_inter.mpr ⟨ds ha,hb⟩
    · let D := A.erase x
      have ds : D ⊆ A := Finset.erase_subset _ _
      have dsmall : D.card < n := by dsimp [D]; rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x,hx⟩; omega
      obtain ⟨R⟩ := ih D.card dsmall D rfl
      have eq : insert x D = A := Finset.insert_erase hx
      have nx : x ∉ D := Finset.notMem_erase _ _
      have mu : D ∩ U = A ∩ U := by ext v; simp [D]; grind
      let M := (A ∩ U) \ R.missing
      have nm : x ∉ M := by simp [M,member]
      have scorex : q6 F A M x = q6 F A U x := by simp [q6,nm,member]
      have zbound := top z hz
      have pos : 0 < q6 F (insert x D) M x := by
        rw [eq,scorex]; exact lt_of_lt_of_le (by simpa [q6,zu] using zpos) zbound
      have hiD (v) (hv : v ∈ D) : q6 F (insert x D) M v ≤ q6 F (insert x D) M x := by
        rw [eq,scorex]
        exact (q58 F (Finset.Subset.rfl) (fun w hw => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2) v).trans (top v (ds hv))
      have roll := q43 F D M ∅ nx (by simp) (by simp) (by simp) (by simp [nm]) pos hiD
      rw [eq,Finset.sdiff_empty] at roll
      have rb := R.bound
      rw [mu] at rb
      refine ⟨⟨R.missing,R.S,R.T,mu ▸ R.missSub,by rw [←mu]; exact R.missSize,
        fun v hv => ?_,fun v hv => ?_,R.indep,R.apart,roll.trans rb⟩⟩
      · obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp (R.sSub hv)
        exact Finset.mem_sdiff.mpr ⟨ds ha,hb⟩
      · exact mu ▸ R.tSub hv

variable [Fintype V]

theorem q34 {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (M : q50 G m) : Nonempty (q27 G (M.left ∪ M.right)) := by
  classical
  let U := M.left ∪ M.right
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ U ∨ y ∉ U)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have ind : ∀ x ∈ U, ∀ y ∈ U, ¬F.Adj x y := by
    intro x hx y hy h
    exact h.2.elim (fun nx => nx hx) (fun ny => ny hy)
  obtain ⟨R⟩ := q53 F U Finset.univ ind
  have usize : U.card = m+m := by simp only [U,Finset.card_union_of_disjoint M.apart,M.left_card,M.right_card]
  have miss : R.missing = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [R.missSize, Finset.univ_inter,usize]
    omega
  have same_deg (v : V) : G.degree v = q6 F Finset.univ U v := by
    rw [SimpleGraph.degree,q6,q66]
    by_cases vu : v ∈ U
    · obtain ⟨w,hw,vw,uniq⟩ := M.match_one v vu
      let D := Finset.univ.filter (F.Adj v)
      have eq : G.neighborFinset v = insert w D := by
        ext z
        simp only [mem_neighborFinset,Finset.mem_insert, D,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro vz
          by_cases zu : z ∈ U
          · exact Or.inl (uniq z zu vz)
          · exact Or.inr ⟨vz,Or.inr zu⟩
        · rintro (rfl|h)
          · exact vw
          · exact h.1
      have wn : w ∉ D := by
        intro e
        exact ind v vu w hw (Finset.mem_filter.mp e).2
      rw [eq,Finset.card_insert_of_notMem wn,if_pos vu]
    · have eq : G.neighborFinset v = Finset.univ.filter (F.Adj v) := by
        ext z
        simp [F,vu]
      rw [eq,if_neg vu,Nat.add_zero]
  have bound := q31 (q90 Finset.univ (fun v => G.degree v))
  change 2*(G.residue : ℤ) ≤ q11 (q90 Finset.univ (fun v => G.degree v)) at bound
  have eqF : (fun v => G.degree v) = q6 F Finset.univ U := funext same_deg
  rw [eqF] at bound
  have rb := R.bound
  rw [Finset.univ_inter,miss,Finset.sdiff_empty] at rb
  have total := bound.trans rb
  have outside : ∀ x ∈ R.S, x ∉ U := fun x hx => (Finset.mem_sdiff.mp (R.sSub hx)).2
  refine ⟨⟨R.S,R.T,Finset.disjoint_left.mpr outside,
    fun x hx => (Finset.mem_inter.mp (R.tSub hx)).2,?_,?_,by omega⟩⟩
  · intro x hx y hy hxy
    exact R.indep x hx y hy ⟨hxy,Or.inl (outside x hx)⟩
  · intro x hx y hy hxy
    exact R.apart x hx y hy ⟨hxy,Or.inl (outside x hx)⟩

/-- Graffiti.pc, Written on the Wall II #61. -/
theorem conjecture61 {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] (G : SimpleGraph X) [DecidableRel G.Adj] (h : G.Connected) :
    (residue G : ℝ) + ⌈(G.diam : ℝ)/3⌉ ≤ (G.largestInducedForestSize : ℝ) :=
  q68 h (fun _ M => q34 M)

end Graffiti61

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture61_conjecture61_R1.H2 := by
  intro V _ _ _ G _ hc _ _
  exact Graffiti61.conjecture61 G hc
