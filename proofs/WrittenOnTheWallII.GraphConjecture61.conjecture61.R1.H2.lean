import OMAReductions.R_WrittenOnTheWallII_GraphConjecture61_conjecture61_R1
import Mathlib
open Finset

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

def excess (t : ℕ) (l : List ℕ) : ℕ := (l.map (· - t)).sum
def above (t : ℕ) (l : List ℕ) : ℕ := l.countP (t < ·)

theorem excess_succ (t : ℕ) (l : List ℕ) :
    excess t l = excess (t+1) l + above t l := by
  induction l with
  | nil => simp [excess, above]
  | cons x xs ih =>
    simp only [excess, List.map_cons, List.sum_cons, above, List.countP_cons] at *
    split <;> rename_i h <;> simp_all <;> omega

theorem excess_perm {a b : List ℕ} (t : ℕ) (h : a.Perm b) :
    excess t a = excess t b := (h.map _).sum_eq

theorem above_zero_of_le (t : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ t) : above t l = 0 := by
  simpa [above, List.countP_eq_zero] using h

theorem dec_prefix_excess (t r : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    excess t (((l.take r).map (·-1)) ++ l.drop r) + min r (above t l) = excess t l := by
  induction r generalizing l with
  | zero => simp [excess]
  | succ r ih =>
    cases l with
    | nil => simp [excess, above]
    | cons x xs =>
      obtain ⟨hall,hxs⟩ := List.pairwise_cons.mp hl
      have step := ih xs hxs
      by_cases h : t < x
      · simp [excess, above, h, Nat.succ_min_succ] at step ⊢
        omega
      · have az := above_zero_of_le t xs (fun z hz => le_trans (hall z hz) (by omega))
        simp only [above] at az
        simp [excess, above, h, az] at step ⊢
        omega

theorem hh_threshold (d t : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    excess t (havelHakimiStep (d :: l)) + min d (above t l) = excess t l := by
  rw [havelHakimiStep, List.splitAt_eq]
  rw [excess_perm _ (List.mergeSort_perm _ _)]
  exact dec_prefix_excess t d l hl


abbrev q101 := Multiset ℕ
def prof (a : q101) (t : ℕ) := (a.map (·-t)).sum
def q106 (a : q101) (t : ℕ) := a.countP (t < ·)
def q107 (r : ℕ) (a : q101) : q101 :=
  let l := a.sort (· ≥ ·)
  (((l.take r).map (·-1) ++ l.drop r : List ℕ) : Multiset ℕ)

@[simp] theorem prof_cons (x : ℕ) (a : q101) (t : ℕ) :
    prof (x ::ₘ a) t = x-t + prof a t := by simp [prof]
@[simp] theorem prof_list (l : List ℕ) (t : ℕ) : prof (↑l) t = excess t l := rfl

theorem q102 (a : q101) (t : ℕ) :
    prof a t = prof a (t+1) + q106 a t := by
  induction a using Quotient.inductionOn with
  | _ l => exact excess_succ t l

@[simp] theorem card_lower (r : ℕ) (a : q101) : (q107 r a).card = a.card := by
  simp [q107]; omega

theorem q108 (r : ℕ) (a : q101) (t : ℕ) :
    prof (q107 r a) t = max (prof a t - r) (prof a (t+1)) := by
  let l := a.sort (· ≥ ·)
  have hl : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hs : (↑l : q101) = a := Multiset.sort_eq _ _
  have hh := dec_prefix_excess t r l hl
  have ht := excess_succ t l
  rw [←hs, prof_list, prof_list]
  have he : prof (q107 r (↑l)) t = excess t (((l.take r).map (·-1)) ++ l.drop r) := by
    rw [hs]; rfl
  rw [he]
  omega

def Weak (a b : q101) : Prop := ∀ t, prof a t ≤ prof b t

theorem lower_weak {a b : q101} (h : Weak a b) (r : ℕ) : Weak (q107 r a) (q107 r b) := by
  intro t
  simp only [q108]
  exact max_le_max (Nat.sub_le_sub_right (h t) _) (h _)

theorem countGt_prev (a : q101) (t : ℕ) :
    q106 a t = q106 a (t+1) + a.count (t+1) := by
  induction a using Multiset.induction_on with
  | empty => simp [q106]
  | cons x a ih =>
    simp only [q106,Multiset.countP_cons,Multiset.count_cons] at *
    split_ifs <;> omega

theorem countGt_zero (a : q101) : a.card = q106 a 0 + a.count 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [q106]
  | cons x a ih =>
    simp only [q106,Multiset.countP_cons,Multiset.count_cons,Multiset.card_cons] at *
    split_ifs <;> omega

theorem ext_prof {a b : q101} (hc : a.card = b.card) (h : ∀ t, prof a t = prof b t) :
    a = b := by
  have cnt (t : ℕ) : q106 a t = q106 b t := by
    have := q102 a t
    have := q102 b t
    have := h t
    have := h (t+1)
    omega
  apply Multiset.ext.mpr
  intro t
  cases t with
  | zero => have := countGt_zero a; have := countGt_zero b; have := cnt 0; omega
  | succ t => have := countGt_prev a t; have := countGt_prev b t; have := cnt t
              have := cnt (t+1); omega

theorem lower_twice (p q : ℕ) (a : q101) (t : ℕ) :
    prof (q107 p (q107 q a)) t =
    max (max (prof a t - (p+q)) (prof a (t+1) - min p q)) (prof a (t+2)) := by
  simp only [q108, show t+1+1 = t+2 by omega]
  by_cases pq : p ≤ q <;> simp [pq, le_of_not_ge] <;> omega

theorem lower_comm (p q : ℕ) (a : q101) :
    q107 p (q107 q a) = q107 q (q107 p a) := by
  apply ext_prof (by simp)
  intro t
  rw [lower_twice, lower_twice, Nat.add_comm p q, min_comm p q]

def energy (b : q101) : ℕ := (b.map fun x => x*x).sum
@[simp] theorem energy_cons (x : ℕ) (a : q101) : energy (x ::ₘ a) = x*x + energy a := by
  simp [energy]

theorem q110 {a : q101} {t : ℕ} (h : ∀ x ∈ a, x ≤ t) : prof a t = 0 := by
  induction a using Multiset.induction_on with
  | empty => simp [prof]
  | cons x a ih =>
    rw [prof_cons, Nat.sub_eq_zero_of_le (h _ (by simp)), zero_add]
    exact ih fun y hy => h _ (by simp [hy])

theorem prof_large (a : q101) (t : ℕ) (h : a.sum ≤ t) : prof a t = 0 :=
  by
  apply q110
  intro x hx
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hx
  simp at h
  omega

/-- Reduce weak excess comparison to the elementary operations that raise one
degree or transfer a unit from the smaller of two entries to the larger. -/
theorem weak_induction {a b : q101} (hc : a.card = b.card) (hw : Weak a b)
    (P : q101 → Prop) (init : P b)
    (down : ∀ x s, (x ::ₘ s).card = a.card → P ((x+1) ::ₘ s) → P (x ::ₘ s))
    (smooth : ∀ x y s, x ≤ y → (x ::ₘ y ::ₘ s).card = a.card →
      P ((y+1) ::ₘ x ::ₘ s) → P (y ::ₘ (x+1) ::ₘ s)) : P a := by
  classical
  induction H : energy b using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases eq : ∀ t, prof a t = prof b t
    · rwa [ext_prof hc eq]
    have gap : ∃ t, prof a t < prof b t := by
      push Not at eq
      obtain ⟨t,ht⟩ := eq
      exact ⟨t,lt_of_le_of_ne (hw _) ht⟩
    let l := Nat.find gap
    have atL : prof a l < prof b l := Nat.find_spec gap
    have before (t) (ht : t < l) : prof a t = prof b t :=
      le_antisymm (hw t) (not_lt.mp (Nat.find_min gap ht))
    have close : ∃ j, prof a (l+j) = prof b (l+j) := by
      use a.sum+b.sum
      rw [prof_large a _ (by omega), prof_large b _ (by omega)]
    let r := l + Nat.find close
    have atR : prof a r = prof b r := Nat.find_spec close
    have lr : l < r := by
      have hle : l ≤ r := Nat.le_add_right _ _
      by_contra! bad
      have hh : r = l := by omega
      rw [hh] at atR
      omega
    have interval (t : ℕ) (ht : l ≤ t) (ht' : t < r) : prof a t < prof b t := by
      have hj : t-l < Nat.find close := by dsimp [r] at ht'; omega
      have neq := Nat.find_min close hj
      rw [Nat.add_sub_of_le ht] at neq
      exact lt_of_le_of_ne (hw t) neq
    have hasR : r ∈ b := by
      have aa := q102 a (r-1)
      have bb := q102 b (r-1)
      have c := interval (r-1) (by omega) (by omega)
      have ha := q102 a r
      have hb := q102 b r
      have next := hw (r+1)
      have ca := countGt_prev a (r-1)
      have cb := countGt_prev b (r-1)
      have er : r-1+1 = r := by omega
      rw [er] at aa bb ca cb
      exact Multiset.count_pos.mp (by omega)
    obtain ⟨s,bs⟩ := Multiset.exists_cons_of_mem hasR
    cases l0 : l with
    | zero =>
      let c := (r-1) ::ₘ s
      have wc : Weak a c := by
        intro t
        have wt := hw t
        rw [bs,prof_cons] at wt
        dsimp [c]; rw [prof_cons]
        by_cases tr : t < r
        · have it := interval t (by omega) tr
          rw [bs,prof_cons] at it
          omega
        · omega
      have Hc : energy c < n := by simp only [c,←H,bs,energy_cons]; nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
      apply ih _ Hc (b := c) (by simpa [c,bs] using hc) wc _ rfl
      apply down (r-1) s (by simpa [bs] using hc.symm)
      simpa [show r-1+1 = r by omega, ←bs] using init
    | succ k =>
      have hk : k ∈ b := by
        have aa := q102 a k
        have bb := q102 b k
        have c := before k (by omega)
        rw [l0] at atL
        cases k with
        | zero =>
          have ca := countGt_zero a; have cb := countGt_zero b
          exact Multiset.count_pos.mp (by omega)
        | succ j =>
          have pr := before j (by omega)
          have da := q102 a j; have db := q102 b j
          have ca := countGt_prev a j; have cb := countGt_prev b j
          exact Multiset.count_pos.mp (by omega)
      have ks : k ∈ s := by
        rw [bs,Multiset.mem_cons] at hk
        exact hk.resolve_left (by omega)
      obtain ⟨u,su⟩ := Multiset.exists_cons_of_mem ks
      let c := (r-1) ::ₘ (k+1) ::ₘ u
      have wc : Weak a c := by
        intro t
        have wt := hw t
        rw [bs,su,prof_cons,prof_cons] at wt
        dsimp [c]; rw [prof_cons,prof_cons]
        by_cases inside : l ≤ t ∧ t < r
        · have it := interval t inside.1 inside.2
          rw [bs,su,prof_cons,prof_cons] at it
          omega
        · omega
      have Hc : energy c < n := by
        simp only [c,←H,bs,su,energy_cons]
        nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega), show k+2 ≤ r by omega]
      apply ih _ Hc (b := c) (by simpa [c,bs,su] using hc) wc _ rfl
      apply smooth k (r-1) u (by omega) (by simpa [bs,su] using hc.symm)
      simpa [show r-1+1 = r by omega, ←su, ←bs] using init

def q112 (a : q101) (x : ℕ) := ∀ y ∈ a, y ≤ x

def work : List ℕ → ℕ
  | [] => 0
  | h :: l => (h-1) + work (havelHakimiStep (h :: l))
termination_by a => a.length
decreasing_by rw [havelHakimiStep_length_cons]; simp

def F (a : q101) := work (a.sort (· ≥ ·))

theorem F_head (k : ℕ) (d : q101) (hk : q112 d k) :
    F (k ::ₘ d) = k-1 + F (q107 k d) := by
  rw [F,Multiset.sort_cons k d (· ≥ ·) hk,work]
  simp only [F,q107,havelHakimiStep,List.splitAt_eq,Multiset.coe_sort]

theorem q111 (a : q101) (k : ℕ) : q112 a k ↔ prof a k = 0 := by
  refine ⟨q110,?_⟩
  intro h y hy
  obtain ⟨d,rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [prof_cons] at h
  omega

theorem q103 (a : q101) (k r : ℕ) (h : q112 a k) : q112 (q107 r a) k := by
  apply (q111 _ _).mpr
  have h1 := (q111 _ _).mp h
  have h2 := q102 a k
  rw [q108]; omega

theorem countGt_anti (a : q101) {x y : ℕ} (h : x ≤ y) : q106 a y ≤ q106 a x := by
  induction a using Multiset.induction_on with
  | empty => simp [q106]
  | cons v a ih =>
    simp only [q106, Multiset.countP_cons] at *
    split_ifs <;> omega

theorem lower_spare (a : q101) (w r : ℕ) (h : r ≤ a.countP (w ≤ ·)) :
    q107 r (w ::ₘ a) = w ::ₘ q107 r a := by
  apply ext_prof (by simp)
  intro t
  simp only [q108,prof_cons]
  by_cases ht : t < w
  · have hn : r ≤ q106 a t := by
      refine h.trans ?_
      change a.countP (w ≤ ·) ≤ a.countP (t < ·)
      clear h
      induction a using Multiset.induction_on with
      | empty => simp
      | cons x a ih => simp only [Multiset.countP_cons]; split_ifs <;> omega
    have ha := q102 a t
    omega
  · omega

theorem lower_hit (a : q101) (w r : ℕ) (h : q106 a w < r) :
    q107 r (w ::ₘ a) = (w-1) ::ₘ q107 (r-1) a := by
  apply ext_prof (by simp)
  intro t
  simp only [q108,prof_cons]
  by_cases ht : t < w
  · omega
  · have hh := countGt_anti a (show w ≤ t by omega)
    have ha := q102 a t
    omega

theorem upper_cons_iff {a : q101} {x y : ℕ} :
    q112 (x ::ₘ a) y ↔ x ≤ y ∧ q112 a y := by simp [q112]

theorem upper_lower_tight (d : q101) (w r : ℕ) (h : q112 d w)
    (hb : d.countP (w ≤ ·) ≤ r) : q112 (q107 r d) (w-1) := by
  by_cases z : w = 0
  · simpa [z] using q103 d w r h
  apply (q111 _ _).mpr
  have hp := (q111 _ _).mp h
  have hs := q102 d (w-1)
  have he : w-1+1=w := by omega
  rw [he] at hs
  have hh : q106 d (w-1) = d.countP (w ≤ ·) := by
    unfold q106
    congr 1
    funext x
    exact propext (by omega)
  rw [q108,he]
  omega

/-- If a second deletion can use the displayed vertex, commute its quota
on the other degrees past that of the first vertex. -/
theorem undo_second (k w e : ℕ) (d : q101)
    (h1 : q112 (w ::ₘ d) k) (h2 : q112 (q107 (k-e) d) (w-e))
    (h3 : q112 (q107 (w-e) d) (k-e))
    (h4 : q107 k (w ::ₘ d) = (w-e) ::ₘ q107 (k-e) d)
    (he : e ≤ 1) (hw : 2 ≤ w) :
    F (k ::ₘ w ::ₘ d) = w-1 + F ((k-e) ::ₘ q107 (w-e) d) := by
  rw [F_head _ _ h1,h4,F_head _ _ h2,F_head _ _ h3,lower_comm]
  have hkw := (upper_cons_iff.mp h1).1
  omega

def paired (k w : ℕ) (d : q101) := if k ≤ d.countP (w ≤ ·) then 0 else 1

theorem undo_common (k w : ℕ) (d : q101) (hk : w ≤ k) (hw : 2 ≤ w) (hd : q112 d w) :
    F (k ::ₘ w ::ₘ d) =
      w-1 + F ((k-paired k w d) ::ₘ q107 (w-paired k w d) d) := by
  have up : q112 (w ::ₘ d) k := upper_cons_iff.mpr ⟨hk, fun y hy => (hd _ hy).trans hk⟩
  unfold paired
  split <;> rename_i h
  · simp only [Nat.sub_zero]
    apply undo_second k w 0 d up (q103 _ _ _ hd) (q103 d k w (fun y hy => (hd _ hy).trans hk)) (lower_spare _ _ _ h) (by decide) hw
  · have hn : q106 d w = 0 := by
      have := (q111 _ _).mp hd; have := q102 d w; omega
    have ht := upper_lower_tight d w (k-1) hd (by omega)
    have hr : q112 (q107 (w-1) d) (k-1) := by
      by_cases eq : w=k
      · subst k; exact ht
      · exact fun y hy => le_trans (q103 d w (w-1) hd _ hy) (by omega)
    exact undo_second k w 1 d up ht hr (lower_hit _ _ _ (by omega)) (by decide) hw

theorem exists_head (s : q101) (hs : s ≠ 0) :
    ∃ k d, s = k ::ₘ d ∧ q112 d k := by
  let k := s.toFinset.max' (by simpa using hs)
  have hk : k ∈ s := by simpa [k] using s.toFinset.max'_mem (by simpa using hs)
  obtain ⟨d,hd⟩ := Multiset.exists_cons_of_mem hk
  refine ⟨k,d,hd,fun y hy => le_max' _ _ ?_⟩
  exact Multiset.mem_toFinset.mpr (hd ▸ Multiset.mem_cons_of_mem hy)

theorem F_zero_of_small (s : q101) (h : q112 s 1) : F s = 0 := by
  induction H : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases z : s = 0
    · simp [z,F,work]
    obtain ⟨k,d,rfl,hd⟩ := exists_head s z
    have hk := upper_cons_iff.mp h
    rw [F_head k d hd,ih _ (by simp [←H]) _ (q103 _ _ _ hk.2) rfl]
    omega

def Short (n : ℕ) : Prop := ∀ a b : q101, a.card < n → a.card = b.card → Weak a b → F a ≤ F b

theorem F_common_max {n k : ℕ} (ih : Short n) (d d' : q101)
    (hc : d.card < n) (size : d.card = d'.card)
    (hu : q112 d k) (hu' : q112 d' k) (hw : Weak d d') :
    F (k ::ₘ d) ≤ F (k ::ₘ d') := by
  rw [F_head _ _ hu,F_head _ _ hu']
  exact Nat.add_le_add_left (ih _ _ (by simpa) (by simpa) (lower_weak hw k)) _

theorem lower_loss_one {a b : q101} (h : ∀ t, prof a t ≤ prof b t + 1) (r t : ℕ) :
    prof (q107 r a) t ≤ prof (q107 r b) t + 1 := by
  have := h t
  have := h (t+1)
  rw [q108,q108]
  omega

theorem count_atleast_le (a : q101) {t w : ℕ} (ht : t < w) :
    a.countP (w ≤ ·) ≤ q106 a t := by
  unfold q106
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih => simp only [Multiset.countP_cons]; split_ifs <;> omega

theorem F_common_second {n k w : ℕ} (ih : Short n) (d d' : q101) (hk : w ≤ k)
    (size : d.card = d'.card) (sm : d.card+1 < n)
    (hu : q112 d w) (hu' : q112 d' w) (loss : ∀ t, prof d t ≤ prof d' t + 1) :
    F (k ::ₘ w ::ₘ d) ≤ F ((k+1) ::ₘ w ::ₘ d') := by
  have top : q112 (w ::ₘ d) k := upper_cons_iff.mpr ⟨hk, fun y hy => (hu y hy).trans hk⟩
  have top' : q112 (w ::ₘ d') (k+1) := upper_cons_iff.mpr ⟨show w ≤ k+1 by omega, fun y hy => (hu' y hy).trans (by omega)⟩
  by_cases small : w ≤ 1
  · rw [F_head _ _ top, F_zero_of_small _ (q103 _ _ _ (upper_cons_iff.mpr ⟨small, fun y hy => (hu y hy).trans small⟩)),F_head _ _ top']
    omega
  rw [undo_common _ _ _ hk (by omega) hu,undo_common _ _ _ (by omega) (by omega) hu']
  apply Nat.add_le_add_left
  apply ih
  · simpa
  · simpa
  intro t
  rw [prof_cons,prof_cons,q108,q108]
  have gap := loss t
  have gap' := loss (t+1)
  have wt := q102 d t
  have wzero (z) (hz : w ≤ z) : prof d z = 0 := q110 fun x hx => (hu x hx).trans hz
  have enough := @count_atleast_le d t w
  unfold paired
  split <;> rename_i h <;> split <;> rename_i h'
  all_goals by_cases ht : t < w
  all_goals first | have := enough ht; omega | have := wzero t (by omega); have := wzero (t+1) (by omega); omega

theorem F_singleton (k : ℕ) : F {k} = k-1 := by
  change F (k ::ₘ 0) = _
  rw [F_head _ _ (by simp [q112])]
  simp [q107,F,work]

theorem weak_bump (x : ℕ) (d : q101) : Weak (x ::ₘ d) ((x+1) ::ₘ d) := by
  intro t; simp only [prof_cons]; omega

theorem weak_shift (x y : ℕ) (d : q101) (h : x ≤ y) :
    Weak (y ::ₘ (x+1) ::ₘ d) ((y+1) ::ₘ x ::ₘ d) := by
  intro t; simp only [prof_cons]; omega

theorem F_inc {n : ℕ} (ih : Short n) (x : ℕ) (s : q101) (sz : (x ::ₘ s).card = n) :
    F (x ::ₘ s) ≤ F ((x+1) ::ₘ s) := by
  by_cases z : s = 0
  · subst s; simpa only [Multiset.cons_zero,F_singleton] using (show x-1 ≤ x+1-1 by omega)
  obtain ⟨w,d,rfl,hd⟩ := exists_head s z
  by_cases h : w ≤ x
  · exact F_common_second ih d d h rfl (by simp_all; omega) hd hd (by omega)
  · rw [Multiset.cons_swap x,Multiset.cons_swap (x+1)]
    apply F_common_max ih _ _ (by simp_all; omega) (by simp)
      (upper_cons_iff.mpr ⟨by omega,hd⟩) (upper_cons_iff.mpr ⟨by omega, hd⟩) (weak_bump _ _)

theorem F_two_shift {n x y : ℕ} (ih : Short n) (d : q101) (hxy : x < y)
    (hu : q112 d x) (hc : d.card + 1 < n) :
    F (y ::ₘ (x+1) ::ₘ d) ≤ F ((y+1) ::ₘ x ::ₘ d) := by
  have o : q112 ((x+1) ::ₘ d) y := upper_cons_iff.mpr ⟨by omega, fun z hz => (hu _ hz).trans (by omega)⟩
  have o' : q112 (x ::ₘ d) (y+1) := upper_cons_iff.mpr ⟨by omega, fun z hz => (hu _ hz).trans (by omega)⟩
  have count0 : q106 d (x+1) = 0 := by
    have hz := q110 (a := d) (t := x+1) (fun z hz => (hu _ hz).trans (by omega))
    have := q102 d (x+1); omega
  have hit := lower_hit d (x+1) y (by omega)
  rw [show x+1-1=x by omega] at hit
  have old : F (y ::ₘ (x+1) ::ₘ d) = y-1 + (x-1 + F (q107 x (q107 (y-1) d))) := by
    rw [F_head _ _ o,hit,F_head _ _ (q103 d x (y-1) hu)]
  by_cases small : x ≤ 1
  · rw [old,F_head _ _ o',F_zero_of_small _ (q103 _ _ _ (q103 d 1 (y-1) (fun z hz => (hu _ hz).trans small)))]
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
    have he := (upper_cons_iff.mp hu).2
    rw [Multiset.cons_swap (x+1) x]
    have count : y ≤ ((x+1) ::ₘ e).countP (x ≤ ·) := by
      simpa [Multiset.countP_cons] using Nat.le_of_succ_le spare
    have tailold : q112 (q107 y ((x+1) ::ₘ e)) x := by
      have hh : ((x+1) ::ₘ e).countP (x+1 ≤ ·) ≤ y := by
        have hz : e.countP (x+1 ≤ ·) = 0 := by
          apply Multiset.countP_eq_zero.mpr
          intro z hz; have := he _ hz; omega
        rw [Multiset.countP_cons, hz]; simp only [le_refl, if_true, zero_add]; omega
      simpa using upper_lower_tight ((x+1) ::ₘ e) (x+1) y
        (upper_cons_iff.mpr ⟨le_rfl, fun z hz => (he _ hz).trans (by omega)⟩) hh
    have upold : q112 (x ::ₘ (x+1) ::ₘ e) y :=
      upper_cons_iff.mpr ⟨by omega, upper_cons_iff.mpr ⟨by omega, fun z hz => (he _ hz).trans (by omega)⟩⟩
    have hs1 := undo_second y x 0 ((x+1) ::ₘ e) upold tailold
      (q103 _ _ _ (upper_cons_iff.mp upold).2) (lower_spare _ _ _ count) (by decide) (by omega)
    have hs2 := undo_second (y+1) x 0 (x ::ₘ e) o'
      (q103 _ _ _ hu) (q103 _ _ _ (upper_cons_iff.mp o').2)
      (lower_spare _ _ _ spare) (by decide) (by omega)
    simp only [Nat.sub_zero] at hs1 hs2
    rw [hs1,hs2]
    apply Nat.add_le_add_left
    apply ih
    · simpa using hc
    · simp
    · intro t
      have hgap (t) : prof ((x+1) ::ₘ e) t ≤ prof (x ::ₘ e) t + 1 := by
        simp only [prof_cons]; omega
      have gap := lower_loss_one hgap x t
      by_cases yt : t < y
      · simp only [prof_cons]; omega
      · have hzero := q110 (a := q107 x ((x+1) ::ₘ e)) (t := t)
            (fun z hz => (q103 _ _ _ (upper_cons_iff.mp upold).2 z hz).trans (by omega))
        simp only [prof_cons]; omega
  · have hd0 : q106 d x = 0 := by
      have := (q111 d x).mp hu; have := q102 d x; omega
    have hx := lower_hit d x (y+1) (by omega)
    simp only [Nat.add_sub_cancel] at hx
    have residual := upper_lower_tight d x y hu (by omega)
    rw [old,F_head _ _ o',hx,F_head _ _ residual]
    have comp : F (q107 x (q107 (y-1) d)) ≤ F (q107 (x-1) (q107 y d)) := by
      apply ih
      · simp; omega
      · simp
      · intro t
        rw [lower_twice,lower_twice]
        have e : x+(y-1)=x-1+y := by omega
        rw [e]
        have mn : min x (y-1)=x := Nat.min_eq_left (by omega)
        have mn' : min (x-1) y=x-1 := Nat.min_eq_left (by omega)
        rw [mn,mn']; omega
    omega

theorem F_transfer {n : ℕ} (ih : Short n) (x y : ℕ) (s : q101) (hxy : x ≤ y)
    (sz : (x ::ₘ y ::ₘ s).card = n) :
    F (y ::ₘ (x+1) ::ₘ s) ≤ F ((y+1) ::ₘ x ::ₘ s) := by
  by_cases eq : x=y
  · subst y; rw [Multiset.cons_swap x (x+1)]
  have sz' : s.card+1 < n := by simp at sz; omega
  by_cases z : s=0
  · apply F_two_shift ih _ (by omega) _ sz'
    simp [z,q112]
  obtain ⟨w,d,rfl,hd⟩ := exists_head s z
  by_cases top : y < w
  · have a : y ::ₘ (x+1) ::ₘ w ::ₘ d = w ::ₘ y ::ₘ (x+1) ::ₘ d := by rw [Multiset.cons_swap (x+1) w, Multiset.cons_swap y w]
    have b : (y+1) ::ₘ x ::ₘ w ::ₘ d = w ::ₘ (y+1) ::ₘ x ::ₘ d := by rw [Multiset.cons_swap x w, Multiset.cons_swap (y+1) w]
    rw [a,b]
    apply F_common_max ih _ _ (by simpa using sz') (by simp)
    · exact upper_cons_iff.mpr ⟨by omega,upper_cons_iff.mpr ⟨by omega,hd⟩⟩
    · exact upper_cons_iff.mpr ⟨by omega,upper_cons_iff.mpr ⟨by omega,hd⟩⟩
    · exact weak_shift _ _ _ hxy
  by_cases mid : x < w
  · rw [Multiset.cons_swap (x+1) w,Multiset.cons_swap x w]
    apply F_common_second ih _ _ (by omega) (by simp) (by simpa using sz')
      (upper_cons_iff.mpr ⟨by omega,hd⟩) (upper_cons_iff.mpr ⟨by omega,hd⟩)
    intro t; simp only [prof_cons]; omega
  · exact F_two_shift ih _ (by omega) (upper_cons_iff.mpr ⟨by omega,fun z hz => (hd _ hz).trans (by omega)⟩) sz'

theorem F_weak {a b : q101} (hc : a.card = b.card) (h : Weak a b) : F a ≤ F b := by
  induction sz : a.card using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have short : Short n := fun x y hx he hw => ih x.card hx he hw rfl
    apply weak_induction hc h (fun s => F s ≤ F b) le_rfl
    · intro x s he hF
      exact (F_inc short x s (he.trans sz)).trans hF
    · intro x y s hxy he hF
      exact (F_transfer short x y s hxy (he.trans sz)).trans hF


def q109 (a : q101) : ℤ := 2*(a.card : ℤ) + 2*(F a : ℤ) - (a.sum : ℤ)

theorem prof_0 (a : q101) : prof a 0 = a.sum := by simp [prof]

theorem potential_step (k : ℕ) (d u : q101) (hk : q112 d k) (pos : 0 < k)
    (hc : u.card = d.card) (hs : u.sum + k = d.sum) (hd : Weak (q107 k d) u) :
    q109 (k ::ₘ d) ≤ q109 u := by
  have hf := F_weak (a := q107 k d) (b := u) (by simpa using hc.symm) hd
  simp only [q109,F_head k d hk,Multiset.card_cons,Multiset.sum_cons]
  omega

theorem residue_le_potential (a : q101) :
    2*(residueAux (a.sort (· ≥ ·)) : ℤ) ≤ q109 a := by
  induction hsize : a.card using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases z : a = 0
    · simp [z,q109,F,work,residueAux]
    obtain ⟨k,d,rfl,hd⟩ := exists_head a z
    rw [Multiset.sort_cons k d (· ≥ ·) hd]
    cases k with
    | zero =>
      have hs := q110 hd
      rw [prof_0] at hs
      simp only [residueAux,q109,Multiset.card_cons,Multiset.sum_cons,zero_add,
        Multiset.length_sort,hs]
      omega
    | succ k =>
      rw [residueAux] <;> try omega
      have he : havelHakimiStep ((k+1) :: d.sort (· ≥ ·)) =
          (q107 (k+1) d).sort (· ≥ ·) := by simp [havelHakimiStep,q107,List.splitAt_eq]
      rw [he]
      have hi := ih _ (by simp [←hsize] : (q107 (k+1) d).card < n) (q107 (k+1) d) rfl
      have loss := q108 (k+1) d 0
      simp only [prof_0] at loss
      have le : d.sum ≤ (q107 (k+1) d).sum + (k+1) := by omega
      simp only [q109,F_head (k+1) d hd,Multiset.card_cons,Multiset.sum_cons,card_lower] at *
      omega

theorem potential_small (a : q101) (h : q112 a 1) :
    q109 a = 2*(a.card : ℤ) - (a.sum : ℤ) := by simp [q109,F_zero_of_small _ h]

variable {V : Type*} [DecidableEq V]

def vec (A : Finset V) (f : V → ℕ) : q101 := A.val.map f

omit [DecidableEq V] in
@[simp] theorem card_vec (A : Finset V) (f : V → ℕ) : (vec A f).card = A.card := by
  simp [vec]
omit [DecidableEq V] in
theorem sum_vec (A : Finset V) (f : V → ℕ) : (vec A f).sum = ∑ x ∈ A, f x := rfl
omit [DecidableEq V] in
theorem prof_vec (A : Finset V) (f : V → ℕ) (t : ℕ) :
    prof (vec A f) t = ∑ x ∈ A, (f x - t) := by
  unfold prof vec
  rw [Multiset.map_map]; rfl

theorem vec_insert (A : Finset V) (f : V → ℕ) (x : V) (hx : x ∉ A) :
    vec (insert x A) f = f x ::ₘ vec A f := by simp [vec, insert_val_of_notMem hx]

omit [DecidableEq V] in
theorem upper_vec (A : Finset V) (f : V → ℕ) (k : ℕ) (h : ∀ x ∈ A, f x ≤ k) :
    q112 (vec A f) k := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact h x hx

theorem selected_sum (A N : Finset V) (sub : N ⊆ A) :
    (∑ x ∈ A, if x ∈ N then 1 else 0) = N.card := by
  simp [inter_eq_right.mpr sub]

theorem numerical_max_delete (A N : Finset V) (f g : V → ℕ) (x : V)
    (hx : x ∉ A) (sub : N ⊆ A) (deg : f x = N.card) (pos : 0 < f x)
    (highest : ∀ y ∈ A, f y ≤ f x)
    (dec : ∀ y ∈ A, f y = g y + (if y ∈ N then 1 else 0)) :
    q109 (vec (insert x A) f) ≤ q109 (vec A g) := by
  rw [vec_insert _ _ _ hx]
  apply potential_step (f x) _ _ (upper_vec _ _ _ highest) pos (by simp)
  · rw [sum_vec,sum_vec,deg,←selected_sum A N sub,←sum_add_distrib]
    exact sum_congr rfl (fun y hy => (dec y hy).symm)
  · intro t
    rw [q108,prof_vec,prof_vec,prof_vec]
    apply max_le
    · apply Nat.sub_le_of_le_add
      rw [deg,←selected_sum A N sub,←sum_add_distrib]
      apply sum_le_sum
      intro y hy
      rw [dec y hy]; split <;> omega
    · apply sum_le_sum
      intro y hy
      rw [dec y hy]; split <;> omega


end Graffiti61.HH

/- Geodesic markers and the induced forest for conjecture 61. -/

open SimpleGraph
namespace Graffiti61

variable {V : Type*}

theorem acyclic_of_leaves_and_matching (G : SimpleGraph V) (leaf : V → Prop)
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

theorem forest_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {s : Finset V} (hs : (G.induce (s : Set V)).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize := by
  unfold largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨s, hs, rfl⟩

theorem geodesic_level {G : SimpleGraph V} (h : G.Connected) {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have h1 := G.dist_le (p.take i)
  have h2 := G.dist_le (p.drop i)
  rw [Walk.take_length, Nat.min_eq_left hi] at h1
  rw [Walk.drop_length] at h2
  have h3 := h.dist_triangle (u := a) (v := p.getVert i) (w := b)
  omega

theorem q105 {G : SimpleGraph V} (h : G.Connected) (a : V)
    {x y : V} (hxy : G.Adj x y) : G.dist a x ≤ G.dist a y + 1 := by
  have ht := h.dist_triangle (u := a) (v := y) (w := x)
  simpa [dist_eq_one_iff_adj.mpr hxy.symm] using ht


variable [Fintype V] [DecidableEq V]

/-- The markers in each side are three levels apart. -/
structure Markers (G : SimpleGraph V) (m : ℕ) where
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
theorem markers_exist (G : SimpleGraph V) [Nonempty V] (h : G.Connected) :
    Nonempty (Markers G ((G.diam+2)/3)) := by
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
    geodesic_level h p hp _ (lim t ht i)
  let side (t : ℕ) := univ.image (v t)
  have inside {x : V} {t : ℕ} : x ∈ side t ↔ ∃ i, v t i = x := by simp [side]
  have size (t : ℕ) (ht : t ≤ 1) : (side t).card = m := by
    have inj : Function.Injective (v t) := by
      intro i j hij
      have := congrArg (G.dist a) hij
      rw [lev t ht i,lev t ht j] at this
      exact Fin.ext (by omega)
    simp [side, card_image_of_injective _ inj]
  have sparse (t : ℕ) (ht : t ≤ 1) (x y z : V) (hy : y ∈ side t)
      (hz : z ∈ side t) (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
    obtain ⟨i,rfl⟩ := inside.mp hy
    obtain ⟨j,rfl⟩ := inside.mp hz
    have h1 := q105 h a hxy.symm
    have h2 := q105 h a hxz
    have h3 := q105 h a hxz.symm
    have h4 := q105 h a hxy
    rw [lev t ht i] at h1 h4
    rw [lev t ht j] at h2 h3
    exact congrArg (v t) (Fin.ext (by omega))
  refine ⟨side 0, side 1, size 0 (by decide), size 1 (by decide), ?_, ?_,
    sparse 0 (by decide), sparse 1 (by decide)⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,rfl⟩ := inside.mp hx
    obtain ⟨j,he⟩ := inside.mp hy
    have eq := congrArg (G.dist a) he
    rw [lev 0 (by decide),lev 1 (by decide)] at eq
    omega
  · have pair (i : Fin m) : G.Adj (v 0 i) (v 1 i) := by
      exact p.adj_getVert_succ (by have := lim 1 (by decide) i; omega)
    have same {t s : ℕ} (ht : t ≤ 1) (hs : s ≤ 1) (i j : Fin m)
        (hj : G.Adj (v t i) (v s j)) : i = j ∧ t ≠ s := by
      have h1 := q105 h a hj
      have h2 := q105 h a hj.symm
      rw [lev t ht,lev s hs] at h1 h2
      have e : i = j := Fin.ext (by omega)
      exact ⟨e,fun hts => hj.ne (by rw [e,hts])⟩
    intro x hx
    rcases mem_union.mp hx with hl | hr
    · obtain ⟨i,rfl⟩ := inside.mp hl
      refine ⟨v 1 i,mem_union_right _ (inside.mpr ⟨i,rfl⟩),pair i,?_⟩
      intro z hz hAdj
      rcases mem_union.mp hz with l | r
      · obtain ⟨j,rfl⟩ := inside.mp l
        exact ((same (by decide) (by decide) i j hAdj).2 rfl).elim
      · obtain ⟨j,rfl⟩ := inside.mp r
        rw [(same (by decide) (by decide) i j hAdj).1]
    · obtain ⟨i,rfl⟩ := inside.mp hr
      refine ⟨v 0 i,mem_union_left _ (inside.mpr ⟨i,rfl⟩),(pair i).symm,?_⟩
      intro z hz hAdj
      rcases mem_union.mp hz with l | r
      · obtain ⟨j,rfl⟩ := inside.mp l
        rw [(same (by decide) (by decide) i j hAdj).1]
      · obtain ⟨j,rfl⟩ := inside.mp r
        exact ((same (by decide) (by decide) i j hAdj).2 rfl).elim


/-- Output of the maximum-degree deletion argument on a marked matching. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) where
  stable : Finset V
  free : Finset V
  outside : Disjoint stable U
  sub : free ⊆ U
  indep : ∀ x ∈ stable, ∀ y ∈ stable, ¬G.Adj x y
  noEdge : ∀ x ∈ stable, ∀ y ∈ free, ¬G.Adj x y
  bound : G.residue ≤ stable.card + (free.card + 1)/2

theorem forest_side {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (M : Markers G m)
    (C : Certificate G (M.left ∪ M.right)) (A : Finset V) (hA : A ⊆ M.left ∪ M.right)
    (sparse : ∀ x y z, y ∈ A → z ∈ A → G.Adj x y → G.Adj x z → y = z) :
    C.stable.card + (A ∪ C.free).card ≤ G.largestInducedForestSize := by
  classical
  let K := A ∪ C.free
  have sub : K ⊆ M.left ∪ M.right := union_subset hA C.sub
  have disj : Disjoint C.stable K := C.outside.mono_right sub
  rw [← card_union_of_disjoint disj]
  apply forest_card_le
  apply acyclic_of_leaves_and_matching _ (fun x => x.val ∈ C.stable)
  · intro x hx y z hxy hxz
    have memA (w : ↥(↑(C.stable ∪ K) : Set V))
        (hw : (G.induce (↑(C.stable ∪ K) : Set V)).Adj x w) : w.val ∈ A := by
      have e : G.Adj x.val w.val := hw
      have hwmem := mem_union.mp w.prop
      rcases hwmem with hs | hk
      · exact (C.indep x hx w hs e).elim
      · exact (mem_union.mp hk).resolve_right fun hf => C.noEdge x hx w hf e
    exact Subtype.ext (sparse x y z (memA y hxy) (memA z hxz) hxy hxz)
  · intro x y z hx hy hz hxy hxz
    have memU (w : ↥(↑(C.stable ∪ K) : Set V)) (hw : w.val ∉ C.stable) :
        w.val ∈ M.left ∪ M.right := sub ((mem_union.mp w.prop).resolve_left hw)
    obtain ⟨b,_,_,hb⟩ := M.match_one x (memU x hx)
    exact Subtype.ext ((hb y (memU y hy) hxy).trans (hb z (memU z hz) hxz).symm)

theorem forest_of_certificate {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (M : Markers G m) (C : Certificate G (M.left ∪ M.right)) :
    G.residue + m ≤ G.largestInducedForestSize := by
  classical
  have hl := forest_side M C M.left subset_union_left M.sparse_left
  have hr := forest_side M C M.right subset_union_right M.sparse_right
  have il := card_union_add_card_inter M.left C.free
  have ir := card_union_add_card_inter M.right C.free
  have partition : (M.left ∩ C.free) ∪ (M.right ∩ C.free) = C.free := by
    ext v
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro hv
      have h := mem_union.mp (C.sub hv)
      tauto
  have hd : Disjoint (M.left ∩ C.free) (M.right ∩ C.free) :=
    M.apart.mono inter_subset_left inter_subset_left
  have hp := card_union_of_disjoint hd
  rw [partition] at hp
  have := C.bound
  rw [M.left_card] at il
  rw [M.right_card] at ir
  omega

theorem real_bound {d r f : ℕ} (h : r+(d+2)/3 ≤ f) :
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

theorem reduction61 {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (h : G.Connected)
    (cert : ∀ m (M : Markers G m), Nonempty (Certificate G (M.left ∪ M.right))) :
    (G.residue : ℝ) + ⌈(G.diam : ℝ)/3⌉ ≤ (G.largestInducedForestSize : ℝ) := by
  obtain ⟨M⟩ := markers_exist G h
  obtain ⟨C⟩ := cert _ M
  exact real_bound (forest_of_certificate M C)

end Graffiti61

/- Replay of maximum-degree deletions for the weighted matching bound. -/
namespace Graffiti61
open SimpleGraph HH
variable {V : Type*} [DecidableEq V]
variable (F : SimpleGraph V) [DecidableRel F.Adj]

def base (A : Finset V) (v : V) := (A.filter (F.Adj v)).card
def q104 (A M : Finset V) (v : V) := base F A v + if v ∈ M then 1 else 0
def phi (A M : Finset V) := q109 (vec A (q104 F A M))

theorem phi_congr {A M A' M' : Finset V} (h : A=A')
    (same : ∀ v ∈ A, v ∈ M ↔ v ∈ M') : phi F A M = phi F A' M' := by
  subst A'
  unfold phi vec
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  simp [q104,same x hx]

theorem base_insert (A : Finset V) {x : V} (hx : x ∉ A) (v : V) :
    base F (insert x A) v = base F A v + (if F.Adj v x then 1 else 0) := by
  by_cases e : F.Adj v x <;> simp [base, filter_insert, hx,e]

theorem score_mono {A A' M M' : Finset V} (ha : A ⊆ A') (hm : M ⊆ M') (v : V) :
    q104 F A M v ≤ q104 F A' M' v := by
  have hb := card_le_card (filter_subset_filter (F.Adj v) ha)
  unfold q104 base
  have imp := @hm v
  split_ifs <;> first | omega | tauto

theorem replay_step (A M K : Finset V) {x : V} (hx : x ∉ A)
    (sub : K ⊆ A) (marked : K ⊆ M) (off : ∀ y ∈ K, ¬F.Adj x y)
    (size : K.card = if x ∈ M then 1 else 0)
    (pos : 0 < q104 F (insert x A) M x)
    (top : ∀ y ∈ A, q104 F (insert x A) M y ≤ q104 F (insert x A) M x) :
    phi F (insert x A) M ≤ phi F A (M \ K) := by
  classical
  let N := A.filter (F.Adj x)
  have disj : Disjoint N K := disjoint_left.mpr fun v hn hk =>
    off v hk (mem_filter.mp hn).2
  refine numerical_max_delete A (N ∪ K) _ _ x hx
    (union_subset (filter_subset _ _) sub) ?_ pos top ?_
  · simp [q104,card_union_of_disjoint disj,size,N,base,filter_insert]
  · intro y hy
    rw [q104,q104,base_insert F A hx]
    have hN : y ∈ N ↔ F.Adj x y := by simp [N,hy]
    have hO := off y
    have hM := @marked y
    simp only [mem_union, hN, mem_sdiff, F.adj_comm y x]
    split_ifs <;> first | omega | tauto

private theorem companion {H K : Finset V} {x : V} (choose : x ∈ H ∨ H = ∅)
    (sep : Disjoint K H) (par : K.card = H.card % 2) :
    ∃ C : Finset V, C ⊆ K ∪ H.erase x ∧ C.card = (if x ∈ H then 1 else 0) ∧
      (K \ C).card = ((H.erase x) \ C).card % 2 := by
  classical
  by_cases hx : x ∈ H
  · have hcard := card_erase_of_mem hx
    by_cases many : (H.erase x).Nonempty
    · obtain ⟨w,hw⟩ := many
      have wk : w ∉ K := fun hk => disjoint_left.mp sep hk (mem_of_mem_erase hw)
      refine ⟨{w},by simpa using Or.inr hw, by simp [hx],?_⟩
      simp only [sdiff_singleton_eq_erase,erase_eq_of_notMem wk,
        card_erase_of_mem hw]
      have := card_pos.mpr ⟨w,hw⟩
      omega
    · have he := not_nonempty_iff_eq_empty.mp many
      have one : H.card = 1 := by rw [he] at hcard; have := card_pos.mpr ⟨x,hx⟩; simp at hcard; omega
      have pos : K.Nonempty := card_pos.mp (by omega)
      obtain ⟨w,hw⟩ := pos
      refine ⟨{w},by simpa using Or.inl hw, by simp [hx],?_⟩
      simp [he,sdiff_singleton_eq_erase,card_erase_of_mem hw,par,one]
  · have he := choose.resolve_left hx
    subst H
    exact ⟨∅,by simp,by simp,by simpa using par⟩

theorem batch (A B P K H : Finset V) (q : ℕ) (qpos : 0 < q)
    (ab : Disjoint A B) (ps : P ⊆ A) (ks : K ⊆ A) (pk : Disjoint P K) (hs : H ⊆ B)
    (par : K.card = H.card % 2)
    (ind : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y)
    (noK : ∀ x ∈ B, ∀ y ∈ K, ¬ F.Adj x y)
    (same : ∀ x ∈ B, base F (A ∪ B) x = q)
    (top : ∀ y ∈ A, q104 F (A ∪ B) (P ∪ K) y ≤ q) :
    phi F (A ∪ B) ((P ∪ K) ∪ H) ≤ phi F A P := by
  classical
  induction sz : B.card using Nat.strong_induction_on generalizing B K H with
  | h n ih =>
    by_cases empty : B=∅
    · subst B
      have hz : H=∅ := subset_empty.mp hs
      have kz : K=∅ := by simpa [hz] using par
      simp [hz,kz]
    have ch : ∃ x ∈ B, x ∈ H ∨ H=∅ := by
      by_cases hz : H=∅
      · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
        exact ⟨x,hx,Or.inr hz⟩
      · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hz
        exact ⟨x,hs hx,Or.inl hx⟩
    obtain ⟨x,hx,hch⟩ := ch
    have kH : Disjoint K H := ab.mono ks hs
    obtain ⟨C,csub,csize,cpar⟩ := companion hch kH par
    let b := B.erase x
    let a := A ∪ b
    let M := (P ∪ K) ∪ H
    have xa : x ∉ A := fun h => disjoint_left.mp ab h hx
    have xnew : x ∉ a := by simp [a,b,xa]
    have eq : insert x a = A ∪ B := by ext z; simp [a,b]; grind
    have xm : x ∈ M ↔ x ∈ H := by
      simp [M,show x ∉ P from fun h => xa (ps h),show x ∉ K from fun h => xa (ks h)]
    have live (z) (hz : z ∈ a) : z ∈ A ∨ z ∈ B := by
      have := mem_union.mp hz
      exact this.imp_right mem_of_mem_erase
    have csA : C ⊆ a := by
      intro z hz
      rcases mem_union.mp (csub hz) with hk|hh
      · exact mem_union_left _ (ks hk)
      · exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hh).1,hs (mem_of_mem_erase hh)⟩)
    have csM : C ⊆ M := by
      intro z hz
      rcases mem_union.mp (csub hz) with hk|hh
      · exact mem_union_left _ (mem_union_right _ hk)
      · exact mem_union_right _ (mem_of_mem_erase hh)
    have cno : ∀ z ∈ C, ¬F.Adj x z := by
      intro z hz
      rcases mem_union.mp (csub hz) with hk|hh
      · exact noK x hx z hk
      · exact ind x hx z (hs (mem_of_mem_erase hh))
    have valx : q104 F (insert x a) M x = q + (if x ∈ H then 1 else 0) := by
      rw [q104,eq,same x hx,if_congr xm rfl rfl]
    have maxx (z) (hz : z ∈ a) : q104 F (insert x a) M z ≤ q104 F (insert x a) M x := by
      rw [valx,eq]
      rcases live z hz with az|bz
      · have zH : z ∉ H := fun h => disjoint_left.mp ab az (hs h)
        simpa [q104,M,zH] using (show q104 F (A ∪ B) (P ∪ K) z ≤ q+(if x ∈ H then 1 else 0) from (top z az).trans (by omega))
      · have zb : z ∉ A := fun h => disjoint_left.mp ab h bz
        have np : z ∉ P := fun h => zb (ps h)
        have nk : z ∉ K := fun h => zb (ks h)
        rw [q104,same z bz]
        simp only [M,mem_union,np,nk,false_or]
        rcases hch with xH|e
        · simp [xH]; split <;> omega
        · simp [e]
    have first := replay_step F a M C xnew csA csM cno (by simpa [xm] using csize)
      (by rw [valx]; omega) maxx
    rw [eq] at first
    have anew : a ⊆ A ∪ B := by intro z hz; exact mem_union.mpr (live z hz)
    have same' (z) (hz : z ∈ b) : base F (A ∪ b) z = q := by
      have bz := mem_of_mem_erase hz
      have no := ind z bz x hx
      have hv := base_insert F a xnew z
      rw [eq,same z bz,if_neg no] at hv
      exact (by simpa [a] using hv.symm)
    have top' (z) (hz : z ∈ A) : q104 F (A ∪ b) (P ∪ (K \ C)) z ≤ q :=
      (score_mono F anew (union_subset_union Subset.rfl sdiff_subset) z).trans (top z hz)
    have recur :=  ih b.card (by dsimp [b]; rw [card_erase_of_mem hx,←sz]; have := card_pos.mpr ⟨x,hx⟩; omega)
      b (K \ C) (H.erase x \ C) (ab.mono_right (erase_subset _ _))
      (fun _ h => ks (mem_sdiff.mp h).1) (pk.mono_right sdiff_subset)
      (fun _ h => (erase_subset_erase x hs) (mem_sdiff.mp h).1) cpar
      (fun z hz w hw => ind z (mem_of_mem_erase hz) w (mem_of_mem_erase hw))
      (fun z hz w hw => noK z (mem_of_mem_erase hz) w (mem_sdiff.mp hw).1)
      same' top' rfl
    have changeMarks : phi F a (M \ C) = phi F (A ∪ b) ((P ∪ (K \ C)) ∪ (H.erase x \ C)) := by
      apply phi_congr _ rfl
      intro z hz
      have ne : z ≠ x := fun zEq => xnew (zEq ▸ hz)
      have pC : z ∈ P → z ∉ C := by
        intro hp hC
        rcases mem_union.mp (csub hC) with hk|hh
        · exact disjoint_left.mp pk hp hk
        · exact disjoint_left.mp ab (ps hp) (hs (mem_of_mem_erase hh))
      simp only [M,mem_sdiff,mem_union,mem_erase]
      tauto
    exact first.trans (changeMarks ▸ recur)

structure VirtualResult (U A : Finset V) where
  missing : Finset V
  S : Finset V
  T : Finset V
  missSub : missing ⊆ A ∩ U
  missSize : missing.card = (A ∩ U).card % 2
  sSub : S ⊆ A \ U
  tSub : T ⊆ A ∩ U
  indep : ∀ x ∈ S, ∀ y ∈ S, ¬F.Adj x y
  apart : ∀ x ∈ S, ∀ y ∈ T, ¬F.Adj x y
  bound : phi F A ((A ∩ U) \ missing) ≤ 2*(S.card : ℤ) + 2*(((T.card+1)/2 : ℕ) : ℤ)

private theorem terminal_result (U A : Finset V) (no : ∀ x ∈ A, ∀ y ∈ A, ¬F.Adj x y) :
    Nonempty (VirtualResult F U A) := by
  classical
  let T := A ∩ U
  let S := A \ U
  obtain ⟨K,hK,sz⟩ := exists_subset_card_eq (show T.card % 2 ≤ T.card by omega)
  refine ⟨⟨K,S,T,hK,sz,Subset.rfl,Subset.rfl,?_,?_,?_⟩⟩
  · intro x hx y hy; exact no _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1
  · intro x hx y hy; exact no _ (mem_sdiff.mp hx).1 _ (mem_inter.mp hy).1
  let M := T \ K
  change q109 (vec A (q104 F A M)) ≤ _
  have bz (x) (hx : x ∈ A) : base F A x = 0 := by
    simp [base,filter_eq_empty_iff]
    exact fun y hy => no x hx y hy
  have sc (x) (hx : x ∈ A) : q104 F A M x = (if x ∈ M then 1 else 0) := by simp [q104,bz x hx]
  have small := upper_vec A (q104 F A M) 1 (fun x hx => by rw [sc x hx]; split <;> omega)
  have su : (vec A (q104 F A M)).sum = M.card := by
    rw [sum_vec,←selected_sum A M (fun _ hv => (mem_inter.mp (mem_sdiff.mp hv).1).1)]
    exact sum_congr rfl sc
  have partition : S ∪ T = A := by ext z; simp [S,T]; tauto
  have sep : Disjoint S T := disjoint_left.mpr (by intro z hz ht; exact (mem_sdiff.mp hz).2 (mem_inter.mp ht).2)
  have cp := card_union_of_disjoint sep
  rw [partition] at cp
  have ck := card_sdiff_add_card_eq_card hK
  rw [potential_small _ small,card_vec,su]
  dsimp [M]
  omega

theorem virtual_result (U A : Finset V) (markInd : ∀ x ∈ U, ∀ y ∈ U, ¬F.Adj x y) :
    Nonempty (VirtualResult F U A) := by
  classical
  induction sz : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases stop : ∀ x ∈ A, ∀ y ∈ A, ¬F.Adj x y
    · exact terminal_result F U A stop
    push Not at stop
    obtain ⟨i,hi,j,hj,hij⟩ := stop
    have outside : ∃ z ∈ A, z ∉ U ∧ 0 < base F A z := by
      have ii : 0 < base F A i := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩
      have jj : 0 < base F A j := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hij.symm⟩⟩
      by_cases iu : i ∈ U
      · exact ⟨j,hj,fun ju => markInd i iu j ju hij,jj⟩
      · exact ⟨i,hi,iu,ii⟩
    obtain ⟨z,hz,zu,zpos⟩ := outside
    let rank := fun v => 2*q104 F A U v + (if v ∈ U then 0 else 1)
    obtain ⟨x,hx,highest⟩ := A.exists_max_image rank ⟨i,hi⟩
    have top (y) (hy : y ∈ A) : q104 F A U y ≤ q104 F A U x := by
      have h := highest y hy
      dsimp [rank] at h
      split_ifs at h <;> omega
    by_cases member : x ∈ U
    · let q := base F A x
      let B := A.filter (fun y => y ∈ U ∧ q104 F A U y = q+1)
      let D := A \ B
      have xm : x ∈ B := mem_filter.mpr ⟨hx,member,by simp [q104,q,member]⟩
      have bs : B ⊆ A := filter_subset _ _
      have bu : B ⊆ U := fun y hy => (mem_filter.mp hy).2.1
      have ds : D ⊆ A := sdiff_subset
      have ab : Disjoint D B := sdiff_disjoint
      have eqA : D ∪ B = A := sdiff_union_of_subset bs
      have dsmall : D.card < n := by
        have cd := card_sdiff_add_card_eq_card bs
        have bp := card_pos.mpr ⟨x,xm⟩
        dsimp [D]; omega
      obtain ⟨R⟩ := ih D.card dsmall D rfl
      let W := D ∩ U
      let K := R.missing
      let P := W \ K
      have ks : K ⊆ W := R.missSub
      have allstubs : P ∪ K = W := sdiff_union_of_subset ks
      have qpos : 0 < q := by
        have h := highest z hz
        simp [rank,q104,zu,member] at h
        dsimp [q]; omega
      have bpos := card_pos.mpr ⟨x,xm⟩
      obtain ⟨I,isB,isz⟩ := exists_subset_card_eq (show (A ∩ U).card % 2 ≤ B.card by omega)
      let H := B \ I
      have wb : W ∪ B = A ∩ U := by
        ext v
        have h1 := @bs v
        have h2 := @bu v
        simp only [W,D,mem_union,mem_inter,mem_sdiff]
        tauto
      have sep := ab.mono_left (show W ⊆ D from inter_subset_left)
      have total := card_union_of_disjoint sep
      rw [wb] at total
      have ps : P ⊆ D := fun _ hp => (mem_inter.mp (mem_sdiff.mp hp).1).1
      have kd : K ⊆ D := fun _ hk => (mem_inter.mp (ks hk)).1
      have ku : K ⊆ U := fun _ hk => (mem_inter.mp (ks hk)).2
      have par : K.card = H.card % 2 := by
        have ci := card_sdiff_add_card_eq_card isB
        have ck : K.card = W.card%2 := R.missSize
        dsimp [H]; omega
      have same (v) (hv : v ∈ B) : base F (D ∪ B) v=q := by
        have val := (mem_filter.mp hv).2.2
        simpa [eqA,q104,bu hv] using val
      have topD (v) (hv : v ∈ D) : q104 F (D ∪ B) (P ∪ K) v ≤ q := by
        rw [eqA,allstubs]
        have es : q104 F A W v = q104 F A U v := by simp [q104,W,hv]
        rw [es]
        have va := ds hv
        have ub := top v va
        have notB := (mem_sdiff.mp hv).2
        have nmem : ¬(v ∈ U ∧ q104 F A U v=q+1) := fun h => notB (mem_filter.mpr ⟨va,h⟩)
        have sv : q104 F A U x = q+1 := by simp [q104,q,member]
        rw [sv] at ub
        by_cases vu : v ∈ U
        · have ne : q104 F A U v ≠ q+1 := fun e => nmem ⟨vu,e⟩
          omega
        · have h := highest v va
          simp [rank,vu,member,sv] at h
          omega
      have roll := batch F D B P K H q qpos ab ps kd sdiff_disjoint sdiff_subset par
        (fun v hv w hw => markInd _ (bu hv) _ (bu hw))
        (fun v hv w hw => markInd _ (bu hv) _ (ku hw)) same topD
      have marks : (P ∪ K) ∪ H = (A ∩ U) \ I := by
        rw [allstubs,←wb]
        ext v
        have nt : v ∈ W → v ∉ I := fun h g => disjoint_left.mp sep h (isB g)
        simp only [H,mem_union,mem_sdiff]; tauto
      rw [eqA,marks] at roll
      refine ⟨⟨I,R.S,R.T,fun v hv => mem_inter.mpr ⟨bs (isB hv),bu (isB hv)⟩,isz,
        fun v hv => ?_,fun v hv => ?_,R.indep,R.apart,roll.trans R.bound⟩⟩
      · obtain ⟨ha,hb⟩ := mem_sdiff.mp (R.sSub hv)
        exact mem_sdiff.mpr ⟨ds ha,hb⟩
      · obtain ⟨ha,hb⟩ := mem_inter.mp (R.tSub hv)
        exact mem_inter.mpr ⟨ds ha,hb⟩
    · let D := A.erase x
      have ds : D ⊆ A := erase_subset _ _
      have dsmall : D.card < n := by dsimp [D]; rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega
      obtain ⟨R⟩ := ih D.card dsmall D rfl
      have eq : insert x D = A := insert_erase hx
      have nx : x ∉ D := notMem_erase _ _
      have mu : D ∩ U = A ∩ U := by ext v; simp [D]; grind
      let M := (A ∩ U) \ R.missing
      have nm : x ∉ M := by simp [M,member]
      have scorex : q104 F A M x = q104 F A U x := by simp [q104,nm,member]
      have zbound := top z hz
      have pos : 0 < q104 F (insert x D) M x := by
        rw [eq,scorex]; exact lt_of_lt_of_le (by simpa [q104,zu] using zpos) zbound
      have hiD (v) (hv : v ∈ D) : q104 F (insert x D) M v ≤ q104 F (insert x D) M x := by
        rw [eq,scorex]
        exact (score_mono F (Subset.rfl) (fun w hw => (mem_inter.mp (mem_sdiff.mp hw).1).2) v).trans (top v (ds hv))
      have roll := replay_step F D M ∅ nx (by simp) (by simp) (by simp) (by simp [nm]) pos hiD
      rw [eq,sdiff_empty] at roll
      have rb := R.bound
      rw [mu] at rb
      refine ⟨⟨R.missing,R.S,R.T,mu ▸ R.missSub,by rw [←mu]; exact R.missSize,
        fun v hv => ?_,fun v hv => ?_,R.indep,R.apart,roll.trans rb⟩⟩
      · obtain ⟨ha,hb⟩ := mem_sdiff.mp (R.sSub hv)
        exact mem_sdiff.mpr ⟨ds ha,hb⟩
      · exact mu ▸ R.tSub hv

variable [Fintype V]

theorem marked_certificate {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (M : Markers G m) : Nonempty (Certificate G (M.left ∪ M.right)) := by
  classical
  let U := M.left ∪ M.right
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ U ∨ y ∉ U)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have ind : ∀ x ∈ U, ∀ y ∈ U, ¬F.Adj x y := by
    intro x hx y hy h
    exact h.2.elim (fun nx => nx hx) (fun ny => ny hy)
  obtain ⟨R⟩ := virtual_result F U univ ind
  have usize : U.card = m+m := by simp only [U,card_union_of_disjoint M.apart,M.left_card,M.right_card]
  have miss : R.missing = ∅ := by
    apply card_eq_zero.mp
    rw [R.missSize, univ_inter,usize]
    omega
  have same_deg (v : V) : G.degree v = q104 F univ U v := by
    rw [SimpleGraph.degree,q104,base]
    by_cases vu : v ∈ U
    · obtain ⟨w,hw,vw,uniq⟩ := M.match_one v vu
      let D := univ.filter (F.Adj v)
      have eq : G.neighborFinset v = insert w D := by
        ext z
        simp only [mem_neighborFinset,mem_insert, D,mem_filter,mem_univ,true_and]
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
        exact ind v vu w hw (mem_filter.mp e).2
      rw [eq,card_insert_of_notMem wn,if_pos vu]
    · have eq : G.neighborFinset v = univ.filter (F.Adj v) := by
        ext z
        simp [F,vu]
      rw [eq,if_neg vu,Nat.add_zero]
  have bound := residue_le_potential (vec univ (fun v => G.degree v))
  change 2*(G.residue : ℤ) ≤ q109 (vec univ (fun v => G.degree v)) at bound
  have eqF : (fun v => G.degree v) = q104 F univ U := funext same_deg
  rw [eqF] at bound
  have rb := R.bound
  rw [univ_inter,miss,sdiff_empty] at rb
  have total := bound.trans rb
  have outside : ∀ x ∈ R.S, x ∉ U := fun x hx => (mem_sdiff.mp (R.sSub hx)).2
  refine ⟨⟨R.S,R.T,disjoint_left.mpr outside,
    fun x hx => (mem_inter.mp (R.tSub hx)).2,?_,?_,by omega⟩⟩
  · intro x hx y hy hxy
    exact R.indep x hx y hy ⟨hxy,Or.inl (outside x hx)⟩
  · intro x hx y hy hxy
    exact R.apart x hx y hy ⟨hxy,Or.inl (outside x hx)⟩

/-- Graffiti.pc, Written on the Wall II #61. -/
theorem conjecture61 {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] (G : SimpleGraph X) [DecidableRel G.Adj] (h : G.Connected) :
    (residue G : ℝ) + ⌈(G.diam : ℝ)/3⌉ ≤ (G.largestInducedForestSize : ℝ) :=
  reduction61 h (fun _ M => marked_certificate M)

end Graffiti61

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture61_conjecture61_R1.H2 := by
  intro V _ _ _ G _ hc _ _
  exact Graffiti61.conjecture61 G hc
