import OMAStatements.S_mo_427165

/-!
Countable families of clopen tests are coded by points of a Cantor space. Over
each code, compact refinements in the Hilbert cube give an uncountable fibre
on which each row of that code separates only finitely many classes. A
preconnected subset lies in one fibre and then in one branch at every level.

The finite-cube argument adapts Mario Ullrich’s proof of Tucker’s lemma and
the cube form of Borsuk–Ulam using the Kuhn triangulation.

Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace OMA_Mo427165

section

open Finset
open scoped Pointwise

namespace GridSimplex

variable {n N : ℕ} {s : Finset (Fin n → ℤ)}

noncomputable def grid (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

@[simp]
theorem q42 {v : Fin n → ℤ} :
    v ∈ grid n N ↔ ∀ i, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]

theorem neg_mem_grid {v : Fin n → ℤ} (hv : v ∈ grid n N) : -v ∈ grid n N := by
  rw [q42] at hv ⊢
  intro i
  have := hv i
  simp only [Pi.neg_apply]
  omega

theorem zero_mem_grid : (0 : Fin n → ℤ) ∈ grid n N := by simp

def IsBoundary (N : ℕ) (v : Fin n → ℤ) : Prop := ∃ i, v i = (N : ℤ) ∨ v i = -(N : ℤ)

abbrev q17 (n : ℕ) := Fin n × Bool

def q16 (p : q17 n) : q17 n := (p.1, !p.2)

@[simp]
theorem q61 (p : q17 n) : q16 (q16 p) = p := by
  simp [q16]

@[simp]
theorem negLabel_fst (p : q17 n) : (q16 p).1 = p.1 := rfl

theorem mem_image_negLabel {t : Finset (q17 n)} {p : q17 n} :
    p ∈ t.image q16 ↔ q16 p ∈ t := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    rwa [q61]
  · intro h
    exact Finset.mem_image.2 ⟨q16 p, h, q61 p⟩

/-- A grid simplex is a nonempty coordinatewise chain in a lattice cube of side length one. -/
structure q2 (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop where

  nonempty : s.Nonempty

  subset_grid : s ⊆ grid n N

  chain : IsChain (· ≤ ·) (s : Set (Fin n → ℤ))

  sub_le_one : ∀ x ∈ s, ∀ y ∈ s, ∀ i, y i - x i ≤ 1

theorem q2.not_lt_zero_of_pos (hs : q2 N s) {x y : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) {i : Fin n} (hxi : 0 < x i) : ¬ y i < 0 := by
  intro hyi
  have h := hs.sub_le_one y hy x hx i
  omega

theorem q2.subset {t : Finset (Fin n → ℤ)} (hs : q2 N s) (hts : t ⊆ s)
    (ht : t.Nonempty) : q2 N t where
  nonempty := ht
  subset_grid := hts.trans hs.subset_grid
  chain := hs.chain.mono (by exact_mod_cast hts)
  sub_le_one x hx y hy i := hs.sub_le_one x (hts hx) y (hts hy) i

theorem isSimplex_singleton {v : Fin n → ℤ} (hv : v ∈ grid n N) :
    q2 N ({v} : Finset (Fin n → ℤ)) where
  nonempty := Finset.singleton_nonempty v
  subset_grid := Finset.singleton_subset_iff.2 hv
  chain := by
    rintro x hx y hy hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  sub_le_one := by
    intro x hx y hy i
    rw [Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    omega

def q5 (s : Finset (Fin n → ℤ)) : Finset (q17 n) :=
  Finset.univ.filter fun p => ∃ x ∈ s, if p.2 then 0 < x p.1 else x p.1 < 0

@[simp]
theorem q4 {i : Fin n} : (i, true) ∈ q5 s ↔ ∃ x ∈ s, 0 < x i := by
  simp [q5]

@[simp]
theorem q3 {i : Fin n} : (i, false) ∈ q5 s ↔ ∃ x ∈ s, x i < 0 := by
  simp [q5]

def q1 (s : Finset (Fin n → ℤ)) : Finset (Fin n) := (q5 s).image Prod.fst

@[simp]
theorem q37 {i : Fin n} : i ∈ q1 s ↔ ∃ x ∈ s, x i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
    obtain ⟨j, b⟩ := p
    simp only at hpi
    subst hpi
    cases b
    · obtain ⟨x, hx, hxj⟩ := q3.1 hp
      exact ⟨x, hx, by omega⟩
    · obtain ⟨x, hx, hxj⟩ := q4.1 hp
      exact ⟨x, hx, by omega⟩
  · rintro ⟨x, hx, hxi⟩
    rcases lt_or_gt_of_ne hxi with h | h
    · exact Finset.mem_image.2 ⟨(i, false), q3.2 ⟨x, hx, h⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨(i, true), q4.2 ⟨x, hx, h⟩, rfl⟩

theorem signs_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) : q5 t ⊆ q5 s := by
  rintro ⟨i, b⟩ hp
  cases b
  · obtain ⟨x, hx, hxi⟩ := q3.1 hp
    exact q3.2 ⟨x, hts hx, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := q4.1 hp
    exact q4.2 ⟨x, hts hx, hxi⟩

theorem q2.q63 (hs : q2 N s) {p : q17 n}
    (hp : p ∈ q5 s) : q16 p ∉ q5 s := by
  obtain ⟨i, b⟩ := p
  cases b
  · intro hq
    obtain ⟨x, hx, hxi⟩ := q3.1 hp
    obtain ⟨y, hy, hyi⟩ := q4.1 hq
    exact hs.not_lt_zero_of_pos hy hx hyi hxi
  · intro hq
    obtain ⟨x, hx, hxi⟩ := q4.1 hp
    obtain ⟨y, hy, hyi⟩ := q3.1 hq
    exact hs.not_lt_zero_of_pos hx hy hxi hyi

theorem q2.q24 (hs : q2 N s) :
    (q5 s).card = (q1 s).card := by
  refine (Finset.card_image_of_injOn ?_).symm
  rintro ⟨i, b⟩ hp ⟨j, c⟩ hq hij
  simp only at hij
  subst hij
  cases b <;> cases c
  · rfl
  · exact absurd hq (hs.q63 hp)
  · exact absurd hq (hs.q63 hp)
  · rfl

@[simp]
theorem q80 : q5 ({0} : Finset (Fin n → ℤ)) = ∅ := by
  ext p
  obtain ⟨i, c⟩ := p
  cases c
  · simp [q3]
  · simp [q4]

@[simp]
theorem q32 : q1 ({0} : Finset (Fin n → ℤ)) = ∅ := by
  rw [q1, q80, Finset.image_empty]

theorem eq_singleton_zero (hs : q2 N s) (h1 : s.card = 1)
    (hd : (q1 s).card = 0) : s = {0} := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
  have hzero : ∀ i, x i = 0 := by
    intro i
    by_contra hcon
    have hmem : i ∈ q1 ({x} : Finset (Fin n → ℤ)) :=
      q37.2 ⟨x, Finset.mem_singleton_self x, hcon⟩
    rw [Finset.card_eq_zero.1 hd] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  have : x = 0 := by
    ext i
    exact hzero i
  rw [this]

theorem q47 {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ a ∈ t, ∀ x ∈ t, a ≤ x := by
  obtain ⟨a, ha, hmin⟩ := t.exists_min_image (fun x => ∑ i, x i) ht
  refine ⟨a, ha, fun x hx => ?_⟩
  rcases eq_or_ne a x with rfl | hne
  · exact le_rfl
  · rcases hc ha hx hne with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (Ne.symm hne)
      have hlt : ∑ i, x i < ∑ i, a i :=
        Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) hj⟩
      exact absurd (hmin x hx) (not_le.2 hlt)

theorem q41 {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ b ∈ t, ∀ x ∈ t, x ≤ b := by
  obtain ⟨b, hb, hmax⟩ := t.exists_max_image (fun x => ∑ i, x i) ht
  refine ⟨b, hb, fun x hx => ?_⟩
  rcases eq_or_ne b x with rfl | hne
  · exact le_rfl
  · rcases hc hb hx hne with h | h
    · exfalso
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have hlt : ∑ i, b i < ∑ i, x i :=
        Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) hj⟩
      exact absurd (hmax x hx) (not_le.2 hlt)
    · exact h

theorem q2.exists_bot (hs : q2 N s) : ∃ a ∈ s, ∀ x ∈ s, a ≤ x :=
  q47 hs.nonempty hs.chain

theorem q2.exists_top (hs : q2 N s) : ∃ b ∈ s, ∀ x ∈ s, x ≤ b :=
  q41 hs.nonempty hs.chain

theorem mem_grid_of_le_of_le {u w v : Fin n → ℤ} (hu : u ∈ grid n N) (hv : v ∈ grid n N)
    (huw : u ≤ w) (hwv : w ≤ v) : w ∈ grid n N := by
  rw [q42] at hu hv ⊢
  intro i
  have h1 := hu i
  have h2 := hv i
  have h3 : u i ≤ w i := Pi.le_def.1 huw i
  have h4 : w i ≤ v i := Pi.le_def.1 hwv i
  omega

theorem q2.eq_or_eq_add_one (hs : q2 N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (i : Fin n) : x i = a i ∨ x i = a i + 1 := by
  have h1 : a i ≤ x i := hbot x hx i
  have h2 : x i - a i ≤ 1 := hs.sub_le_one a ha x hx i
  omega

def q6 (a x : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => a i < x i

@[simp]
theorem q30 {a x : Fin n → ℤ} {i : Fin n} : i ∈ q6 a x ↔ a i < x i := by
  simp [q6]

theorem q12 {a x y : Fin n → ℤ} (hxy : x ≤ y) : q6 a x ⊆ q6 a y := by
  intro i hi
  rw [q30] at hi ⊢
  exact lt_of_lt_of_le hi (hxy i)

theorem q69 {a w x : Fin n → ℤ} (hwa : w ≤ a) : q6 a x ⊆ q6 w x := by
  intro i hi
  rw [q30] at hi ⊢
  exact lt_of_le_of_lt (Pi.le_def.1 hwa i) hi

theorem q2.step_ssubset (hs : q2 N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (hne : x ≠ y) :
    q6 a x ⊂ q6 a y := by
  refine ⟨q12 hxy, fun hsub => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.1 hne
  have hlt : x j < y j := lt_of_le_of_ne (hxy j) hj
  have hax : a j ≤ x j := hbot x hx j
  have hxj : x j = a j := by
    rcases hs.eq_or_eq_add_one ha hbot hy j with h | h <;> omega
  have h1 : j ∉ q6 a x := by simp [hxj]
  have h2 : j ∈ q6 a y := by rw [q30, ← hxj]; exact hlt
  exact h1 (hsub h2)

theorem q13 {a x : Fin n → ℤ} (ha : a ∈ s) (hx : x ∈ s) :
    q6 a x ⊆ q1 s := by
  intro i hi
  rw [q30] at hi
  rw [q37]
  rcases lt_trichotomy (a i) 0 with h | h | h
  · exact ⟨a, ha, by omega⟩
  · exact ⟨x, hx, by omega⟩
  · exact ⟨a, ha, by omega⟩

theorem q2.q43 (hs : q2 N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (j : Fin n) :
    x j = a j + (if j ∈ q6 a x then 1 else 0) := by
  rcases hs.eq_or_eq_add_one ha hbot hx j with h | h
  · rw [if_neg (by simp [h]), h, add_zero]
  · rw [if_pos (by simp [h]), h]

def q48 (a x : Fin n → ℤ) : ℕ := (q6 a x).card

theorem q2.q34 (hs : q2 N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    q48 a x < q48 a y :=
  Finset.card_lt_card (hs.step_ssubset ha hbot hx hy hxy.le hxy.ne)

theorem q2.q72 (hs : q2 N s) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) : Set.InjOn (q48 a) s := by
  intro x hx y hy hxy
  by_contra hne
  rcases hs.chain hx hy hne with h | h
  · exact absurd hxy (hs.q34 ha hbot hx hy (lt_of_le_of_ne h hne)).ne
  · exact absurd hxy.symm
      (hs.q34 ha hbot hy hx (lt_of_le_of_ne h (Ne.symm hne))).ne

theorem q2.q36 (hs : q2 N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (h : q48 a x < q48 a y) :
    x < y := by
  rcases eq_or_ne x y with rfl | hne
  · exact absurd h (lt_irrefl _)
  rcases hs.chain hx hy hne with hle | hle
  · exact lt_of_le_of_ne hle hne
  · exact absurd (hs.q34 ha hbot hy hx (lt_of_le_of_ne hle (Ne.symm hne)))
      (by omega)

theorem q2.q15 (hs : q2 N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b) :
    s.card ≤ (q6 a b).card + 1 := by
  have himg : s.image (q48 a) ⊆ Finset.range ((q6 a b).card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (q12 (htop x hx))))
  calc s.card = (s.image (q48 a)).card :=
        (Finset.card_image_of_injOn (hs.q72 ha hbot)).symm
    _ ≤ (Finset.range ((q6 a b).card + 1)).card := Finset.card_le_card himg
    _ = (q6 a b).card + 1 := Finset.card_range _

theorem q2.q20 (hs : q2 N s) :
    s.card ≤ (q1 s).card + 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  exact (hs.q15 ha hbot htop).trans
    (Nat.succ_le_succ (Finset.card_le_card (q13 ha hb)))

theorem q2.q65 (hs : q2 N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q1 s).card + 1) : s.card = (q6 a b).card + 1 := by
  have h1 := hs.q15 ha hbot htop
  have h2 : (q6 a b).card ≤ (q1 s).card :=
    Finset.card_le_card (q13 ha hb)
  omega

theorem q2.image_rank (hs : q2 N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q6 a b).card + 1) :
    s.image (q48 a) = Finset.range ((q6 a b).card + 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (q12 (htop x hx))))
  · rw [Finset.card_range, Finset.card_image_of_injOn (hs.q72 ha hbot), hcard]

theorem q2.exists_rank_eq (hs : q2 N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q6 a b).card + 1) {r : ℕ} (hr : r ≤ (q6 a b).card) :
    ∃ z ∈ s, q48 a z = r := by
  have hmem : r ∈ s.image (q48 a) := by
    rw [hs.image_rank ha hbot htop hcard]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hr)
  obtain ⟨z, hz, hzr⟩ := Finset.mem_image.1 hmem
  exact ⟨z, hz, hzr⟩

theorem q2.rank_eq_succ (hs : q2 N s) {a b x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q6 a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) : q48 a y = q48 a x + 1 := by
  have hlt : q48 a x < q48 a y := hs.q34 ha hbot hx hy hxy
  by_contra hne
  have hle : q48 a x + 1 ≤ (q6 a b).card := by
    have hy' : q48 a y ≤ (q6 a b).card :=
      Finset.card_le_card (q12 (htop y hy))
    omega
  obtain ⟨z, hz, hzr⟩ := hs.exists_rank_eq ha hbot htop hcard hle
  exact hcons z hz ⟨hs.q36 ha hbot hx hz (by omega),
    hs.q36 ha hbot hz hy (by omega)⟩

theorem q2.exists_step_eq_insert (hs : q2 N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q6 a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i ∉ q6 a x, q6 a y = insert i (q6 a x) := by
  have hsub : q6 a x ⊆ q6 a y := q12 hxy.le
  have hcards : (q6 a x).card + 1 = (q6 a y).card :=
    (hs.rank_eq_succ ha hbot htop hcard hx hy hxy hcons).symm
  obtain ⟨i, hi, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hsub, hcards⟩
  exact ⟨i, hi, hins.symm⟩

theorem q2.q83 (hs : q2 N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q6 a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i, x i + 1 = y i ∧ ∀ j, j ≠ i → x j = y j := by
  obtain ⟨i, hi, hstep⟩ := hs.exists_step_eq_insert ha hbot htop hcard hx hy hxy hcons
  refine ⟨i, ?_, ?_⟩
  · rw [hs.q43 ha hbot hx i, hs.q43 ha hbot hy i, hstep]
    simp [hi]
  · intro j hj
    rw [hs.q43 ha hbot hx j, hs.q43 ha hbot hy j, hstep]
    simp [Finset.mem_insert, hj]

theorem q2.insert_vertex (hs : q2 N s) {w : Fin n → ℤ} (hw : w ∈ grid n N)
    (hcomp : ∀ z ∈ s, w ≤ z ∨ z ≤ w)
    (hspan : ∀ z ∈ s, ∀ i, z i - w i ≤ 1 ∧ w i - z i ≤ 1) :
    q2 N (insert w s) where
  nonempty := Finset.insert_nonempty _ _
  subset_grid := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact hw
    · exact hs.subset_grid hxs
  chain := by
    rintro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxs
    · rcases hy with rfl | hys
      · exact absurd rfl hne
      · exact hcomp y hys
    · rcases hy with rfl | hys
      · exact (hcomp x hxs).symm
      · exact hs.chain hxs hys hne
  sub_le_one := by
    intro x hx y hy i
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · rcases Finset.mem_insert.1 hy with rfl | hys
      · omega
      · exact (hspan y hys i).1
    · rcases Finset.mem_insert.1 hy with rfl | hys
      · exact (hspan x hxs i).2
      · exact hs.sub_le_one x hxs y hys i

theorem q54 {w a b : Fin n → ℤ}
    (hchain : IsChain (· ≤ ·) ((insert w s : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))
    (hws : w ∉ s) (ha : a ∈ s) (hb : b ∈ s) (h1 : ¬ w < a) (h2 : ¬ b < w) :
    ∃ x ∈ s, ∃ y ∈ s, x < w ∧ w < y ∧ ∀ z ∈ s, ¬(x < z ∧ z < y) := by
  classical
  have hsub : (s : Set (Fin n → ℤ)) ⊆ ((insert w s : Finset (Fin n → ℤ)) : Set _) := by
    intro z hz
    exact_mod_cast Finset.mem_insert_of_mem (by exact_mod_cast hz)
  have hchain' : IsChain (· ≤ ·) (s : Set (Fin n → ℤ)) := hchain.mono hsub
  have hmemw : w ∈ (insert w s : Finset (Fin n → ℤ)) := Finset.mem_insert_self _ _
  have hcomp : ∀ z ∈ s, z < w ∨ w < z := by
    intro z hz
    have hzw : z ≠ w := fun h => hws (h ▸ hz)
    rcases hchain (hsub (by exact_mod_cast hz)) (by exact_mod_cast hmemw) hzw with h | h
    · exact Or.inl (lt_of_le_of_ne h hzw)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hzw))

  have haw : a < w := by
    rcases hcomp a ha with h | h
    · exact h
    · exact absurd h h1
  have hwb : w < b := by
    rcases hcomp b hb with h | h
    · exact absurd h h2
    · exact h

  set L : Finset (Fin n → ℤ) := s.filter (fun z => z < w) with hL
  set R : Finset (Fin n → ℤ) := s.filter (fun z => w < z) with hR
  have hLs : L ⊆ s := Finset.filter_subset _ _
  have hRs : R ⊆ s := Finset.filter_subset _ _
  have hLne : L.Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, haw⟩⟩
  have hRne : R.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hwb⟩⟩
  obtain ⟨x, hxL, hxmax⟩ :=
    q41 hLne (hchain'.mono (by exact_mod_cast hLs))
  obtain ⟨y, hyR, hymin⟩ :=
    q47 hRne (hchain'.mono (by exact_mod_cast hRs))
  obtain ⟨hxs, hxw⟩ := Finset.mem_filter.1 hxL
  obtain ⟨hys, hwy⟩ := Finset.mem_filter.1 hyR
  refine ⟨x, hxs, y, hys, hxw, hwy, ?_⟩
  rintro z hz ⟨hxz, hzy⟩
  rcases hcomp z hz with h | h
  · exact absurd (lt_of_lt_of_le hxz (hxmax z (Finset.mem_filter.2 ⟨hz, h⟩))) (lt_irrefl x)
  · exact absurd (lt_of_lt_of_le hzy (hymin z (Finset.mem_filter.2 ⟨hz, h⟩))) (lt_irrefl z)

theorem q2.q52 {w a b : Fin n → ℤ}
    (ht : q2 N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hbw : b < w)
    (hcard : (insert w s).card = (q6 a w).card + 1) :
    ∃ i, b i + 1 = w i ∧ ∀ j, j ≠ i → b j = w j := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  refine ht.q83 (Finset.mem_insert_of_mem ha) hbot' htop' hcard
    (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hbw ?_
  rintro z hz ⟨hbz, hzw⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hzw (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hbz (htop z hzs)) (lt_irrefl b)

theorem q2.q53 {w a b : Fin n → ℤ}
    (ht : q2 N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hwa : w < a)
    (hcard : (insert w s).card = (q6 w b).card + 1) :
    ∃ i, w i + 1 = a i ∧ ∀ j, j ≠ i → w j = a j := by
  have hbot' : ∀ z ∈ insert w s, w ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans hwa.le (htop a ha)
    · exact htop z hzs
  refine ht.q83 (Finset.mem_insert_self _ _) hbot' htop' hcard
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) hwa ?_
  rintro z hz ⟨hwz, hza⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hwz (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hza (hbot z hzs)) (lt_irrefl z)

theorem q2.const_of_insert_bot {w a : Fin n → ℤ} {p : Fin n}
    (ht : q2 N (insert w s)) (hbot : ∀ z ∈ s, a ≤ z)
    (hwp : w p + 1 = a p) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : z p - w p ≤ 1 :=
    ht.sub_le_one w (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) p
  have h2 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  omega

theorem q2.const_of_insert_top {w b : Fin n → ℤ} {p : Fin n}
    (ht : q2 N (insert w s)) (htop : ∀ z ∈ s, z ≤ b)
    (hwp : b p + 1 = w p) : ∀ z ∈ s, z p = b p := by
  intro z hz
  have h1 : w p - z p ≤ 1 :=
    ht.sub_le_one z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_self _ _) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  omega

def q31 (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p + 1)

def q78 (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p - 1)

@[simp]
theorem q9 (x : Fin n → ℤ) (p : Fin n) : q31 x p p = x p + 1 := by
  simp [q31]

@[simp]
theorem q11 (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : q31 x p j = x j := by
  simp [q31, h]

@[simp]
theorem q14 (x : Fin n → ℤ) (p : Fin n) : q78 x p p = x p - 1 := by
  simp [q78]

@[simp]
theorem q19 (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : q78 x p j = x j := by
  simp [q78, h]

theorem le_raise (x : Fin n → ℤ) (p : Fin n) : x ≤ q31 x p := by
  refine Pi.le_def.2 fun j => ?_
  rcases eq_or_ne j p with rfl | h
  · simp
  · simp [h]

theorem raise_ne_raise {x : Fin n → ℤ} {p q : Fin n} (h : p ≠ q) : q31 x p ≠ q31 x q :=
  fun hcon => by simpa [h, q11 x h] using congrFun hcon p

def q21 (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop :=
  ∃ c, (∀ z ∈ s, z c = (N : ℤ)) ∨ ∀ z ∈ s, z c = -(N : ℤ)

theorem q21.neg (h : q21 N s) : q21 N (-s) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rcases hc with hc | hc
  · refine Or.inr fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]
  · refine Or.inl fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]

theorem q21.neg_ne (h : q21 N s) (hs : s.Nonempty) (hN : 0 < N) : -s ≠ s := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := hs
  intro hcon
  have hmem : -z ∈ s := hcon ▸ Finset.mem_neg.2 ⟨z, hz, rfl⟩
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  rcases hc with hc | hc
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega

theorem q2.insert_between (hs : q2 N s) {x y w : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) (hxw : x ≤ w) (hwy : w ≤ y) (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    q2 N (insert w s) := by
  refine hs.insert_vertex
    (mem_grid_of_le_of_le (hs.subset_grid hx) (hs.subset_grid hy) hxw hwy) ?_ ?_
  · intro z hz
    rcases eq_or_ne z x with rfl | hzx
    · exact Or.inr hxw
    rcases hs.chain hz hx hzx with h | h
    · exact Or.inr (h.trans hxw)
    · have hxz : x < z := lt_of_le_of_ne h (Ne.symm hzx)
      rcases eq_or_ne z y with rfl | hzy
      · exact Or.inl hwy
      rcases hs.chain hz hy hzy with h' | h'
      · exact absurd ⟨hxz, lt_of_le_of_ne h' hzy⟩ (hcons z hz)
      · exact Or.inl (hwy.trans h')
  · intro z hz i
    refine ⟨?_, ?_⟩
    · have h1 : x i ≤ w i := Pi.le_def.1 hxw i
      have h2 : z i - x i ≤ 1 := hs.sub_le_one x hx z hz i
      omega
    · have h1 : w i ≤ y i := Pi.le_def.1 hwy i
      have h2 : y i - z i ≤ 1 := hs.sub_le_one z hz y hy i
      omega

theorem q2.insert_lower (hs : q2 N s) {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z p = a p) (hgrid : -(N : ℤ) ≤ a p - 1) :
    q2 N (insert (q78 a p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [q42]
    intro i
    have hai := q42.1 (hs.subset_grid ha) i
    rcases eq_or_ne i p with rfl | hne
    · rw [q14]; omega
    · rw [q19 _ hne]; omega
  · intro z hz
    refine Or.inl (Pi.le_def.2 fun i => ?_)
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [q14]; omega
    · rw [q19 _ hne]; omega
  · intro z hz i
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    have h2 : z i - a i ≤ 1 := hs.sub_le_one a ha z hz i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [q14]; omega
    · rw [q19 _ hne]; omega

theorem q2.insert_raise (hs : q2 N s) {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z p = b p) (hgrid : b p + 1 ≤ (N : ℤ)) :
    q2 N (insert (q31 b p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [q42]
    intro i
    have hbi := q42.1 (hs.subset_grid hb) i
    rcases eq_or_ne i p with rfl | hne
    · rw [q9]; omega
    · rw [q11 _ hne]; omega
  · intro z hz
    refine Or.inr (Pi.le_def.2 fun i => ?_)
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [q9]; omega
    · rw [q11 _ hne]; omega
  · intro z hz i
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    have h2 : b i - z i ≤ 1 := hs.sub_le_one z hz b hb i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [q9]; omega
    · rw [q11 _ hne]; omega

theorem q49 {w : Fin n → ℤ}
    (h : ∀ i, (0 < w i → ∃ z ∈ s, 0 < z i) ∧ (w i < 0 → ∃ z ∈ s, z i < 0)) :
    q5 (insert w s) ⊆ q5 s := by
  rintro ⟨i, c⟩ hp
  cases c
  · obtain ⟨x, hx, hxi⟩ := q3.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact q3.2 ((h i).2 hxi)
    · exact q3.2 ⟨x, hxs, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := q4.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact q4.2 ((h i).1 hxi)
    · exact q4.2 ⟨x, hxs, hxi⟩

theorem q74 {x y w : Fin n → ℤ} (hx : x ∈ s) (hy : y ∈ s)
    (hxw : x ≤ w) (hwy : w ≤ y) : q5 (insert w s) ⊆ q5 s :=
  q49 fun i =>
    ⟨fun hpos => ⟨y, hy, lt_of_lt_of_le hpos (Pi.le_def.1 hwy i)⟩,
      fun hneg => ⟨x, hx, lt_of_le_of_lt (Pi.le_def.1 hxw i) hneg⟩⟩

theorem signs_insert_lower_subset {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hconst : ∀ z ∈ s, z p = a p) (hne : a p ≠ 0) :
    q5 (insert (q78 a p) s) ⊆ q5 s := by
  refine q49 fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [q14]
    exact ⟨fun h => ⟨a, ha, by omega⟩, fun h => ⟨a, ha, by omega⟩⟩
  · rw [q19 _ hne']
    exact ⟨fun h => ⟨a, ha, h⟩, fun h => ⟨a, ha, h⟩⟩

theorem signs_insert_raise_subset {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (hconst : ∀ z ∈ s, z p = b p) (hne : b p ≠ 0) :
    q5 (insert (q31 b p) s) ⊆ q5 s := by
  refine q49 fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [q9]
    exact ⟨fun h => ⟨b, hb, by omega⟩, fun h => ⟨b, hb, by omega⟩⟩
  · rw [q11 _ hne']
    exact ⟨fun h => ⟨b, hb, h⟩, fun h => ⟨b, hb, h⟩⟩

theorem q71 {a b : Fin n → ℤ} (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) {p : Fin n} (hp : p ∉ q6 a b) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  have h3 : ¬ a p < b p := by simpa [q30] using hp
  omega

theorem q2.not_lt_of_insert {w a b : Fin n → ℤ} (ht : q2 N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : (q1 (insert w s)).card ≤ (q6 a b).card) : ¬ w < a := by
  intro hwa
  obtain ⟨p, hp⟩ : ∃ p, w p < a p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hwa.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hwa.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (htop a ha) p
  by_cases hmem : p ∈ q6 a b
  · rw [q30] at hmem
    have := ht.sub_le_one w (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) p
    omega
  · have hsub : q6 a b ⊆ q6 w b := q69 hwa.le
    have hpw : p ∈ q6 w b := q30.2 (by omega)
    have h1 : (q6 w b).card ≤ (q1 (insert w s)).card :=
      Finset.card_le_card (q13 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hb))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega

theorem q2.not_gt_of_insert {w a b : Fin n → ℤ} (ht : q2 N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (hcard : (q1 (insert w s)).card ≤ (q6 a b).card) : ¬ b < w := by
  intro hbw
  obtain ⟨p, hp⟩ : ∃ p, b p < w p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hbw.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hbw.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (hbot b hb) p
  by_cases hmem : p ∈ q6 a b
  · rw [q30] at hmem
    have := ht.sub_le_one a (Finset.mem_insert_of_mem ha) w (Finset.mem_insert_self _ _) p
    omega
  · have hsub : q6 a b ⊆ q6 a w := q12 hbw.le
    have hpw : p ∈ q6 a w := q30.2 (by omega)
    have h1 : (q6 a w).card ≤ (q1 (insert w s)).card :=
      Finset.card_le_card (q13 (Finset.mem_insert_of_mem ha)
        (Finset.mem_insert_self _ _))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega

theorem q2.not_between_of_saturated {w a b : Fin n → ℤ}
    (ht : q2 N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hws : w ∉ s) (haw : a ≤ w) (hwb : w ≤ b)
    (hcard : s.card = (q6 a b).card + 1) : False := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact haw
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact hwb
    · exact htop z hzs
  have h := ht.q15 (Finset.mem_insert_of_mem ha) hbot' htop'
  rw [Finset.card_insert_of_notMem hws] at h
  omega

open scoped Classical in

noncomputable def q8 (N : ℕ) (s : Finset (Fin n → ℤ)) (t : Finset (q17 n)) :
    Finset (Fin n → ℤ) :=
  (grid n N).filter fun w => w ∉ s ∧ q2 N (insert w s) ∧ q5 (insert w s) ⊆ t

theorem q10 {t : Finset (q17 n)} {w : Fin n → ℤ} :
    w ∈ q8 N s t ↔ w ∉ s ∧ q2 N (insert w s) ∧ q5 (insert w s) ⊆ t := by
  classical
  rw [q8, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1.subset_grid (Finset.mem_insert_self _ _), h⟩⟩

theorem card_directions_insert_le {t : Finset (q17 n)} {w : Fin n → ℤ}
    (hw : w ∈ q8 N s t) : (q1 (insert w s)).card ≤ t.card := by
  obtain ⟨-, ht, hsub⟩ := q10.1 hw
  rw [← ht.q24]
  exact Finset.card_le_card hsub

theorem extensions_eq_empty (hs : q2 N s)
    (hcard : s.card = (q1 s).card + 1) : q8 N s (q5 s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hws, ht, -⟩ := q10.1 hw
  have h1 : (q1 (insert w s)).card ≤ (q5 s).card := card_directions_insert_le hw
  rw [hs.q24] at h1
  have h2 := ht.q20
  rw [Finset.card_insert_of_notMem hws] at h2
  omega

theorem q55 {j : Fin n} (hpos : ((j, true) : q17 n) ∉ q5 s)
    (hneg : ((j, false) : q17 n) ∉ q5 s) : ∀ z ∈ s, z j = 0 := by
  intro z hz
  rcases lt_trichotomy (z j) 0 with h | h | h
  · exact absurd (q3.2 ⟨z, hz, h⟩) hneg
  · exact h
  · exact absurd (q4.2 ⟨z, hz, h⟩) hpos

theorem q84 (hs : q2 N s) (hN : 0 < N)
    (hcard : s.card = (q1 s).card + 1) {b : Fin n → ℤ} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) {j : Fin n} (hpos : ((j, true) : q17 n) ∉ q5 s)
    (hneg : ((j, false) : q17 n) ∉ q5 s) :
    q8 N s (insert (j, true) (q5 s)) = {q31 b j} := by
  have hzero := q55 hpos hneg
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  have hbj : b j = 0 := hzero b hb
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hmem : q31 b j ∈ q8 N s (insert (j, true) (q5 s)) := by
    refine q10.2 ⟨?_, ?_, ?_⟩
    · intro hcon
      have h := hzero _ hcon
      rw [q9] at h
      omega
    · refine hs.insert_raise hb htop (fun z hz => by rw [hzero z hz, hbj]) ?_
      omega
    · rintro ⟨i, d⟩ hq
      by_cases hij : i = j
      · subst hij
        cases d
        · exfalso
          obtain ⟨z, hz, hzi⟩ := q3.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · rw [q9] at hzi; omega
          · rw [hzero z hzs] at hzi; omega
        · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        cases d
        · obtain ⟨z, hz, hzi⟩ := q3.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact q3.2 ⟨b, hb, by rwa [q11 _ hij] at hzi⟩
          · exact q3.2 ⟨z, hzs, hzi⟩
        · obtain ⟨z, hz, hzi⟩ := q4.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact q4.2 ⟨b, hb, by rwa [q11 _ hij] at hzi⟩
          · exact q4.2 ⟨z, hzs, hzi⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨hws, ht, hsub⟩ := q10.1 hw
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hdle : (q1 (insert w s)).card ≤ (q1 s).card + 1 := by
    rw [← ht.q24]
    calc (q5 (insert w s)).card ≤ (insert ((j, true) : q17 n) (q5 s)).card :=
          Finset.card_le_card hsub
      _ ≤ (q5 s).card + 1 := Finset.card_insert_le _ _
      _ = (q1 s).card + 1 := by rw [hs.q24]
  have hdge := ht.q20
  have hdeq : (q1 (insert w s)).card = (q1 s).card + 1 := by omega
  have hwj : 0 < w j := by
    rcases lt_trichotomy (w j) 0 with h | h | h
    · exfalso
      have hq : ((j, false) : q17 n) ∈ q5 (insert w s) :=
        q3.2 ⟨w, Finset.mem_insert_self _ _, h⟩
      rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
      · exact absurd heq (by simp)
      · exact hneg hq'
    · exfalso
      have hsub' : q5 (insert w s) ⊆ q5 s := by
        intro q hq
        rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
        · exfalso
          subst heq
          obtain ⟨z, hz, hzi⟩ := q4.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · omega
          · rw [hzero z hzs] at hzi; omega
        · exact hq'
      have hdsub : q1 (insert w s) ⊆ q1 s :=
        Finset.image_subset_image hsub'
      have := Finset.card_le_card hdsub
      omega
    · exact h
  have hbw : b < w := by
    have hne : b ≠ w := by
      intro hcon
      rw [← hcon] at hwj
      omega
    rcases ht.chain (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hne with h | h
    · exact lt_of_le_of_ne h hne
    · exact absurd (Pi.le_def.1 h j) (by omega)
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  have hstep : (insert w s).card = (q6 a w).card + 1 :=
    ht.q65 (Finset.mem_insert_of_mem ha) hbot'
      (Finset.mem_insert_self _ _) htop' (by omega)
  obtain ⟨i, hi1, hi2⟩ := ht.q52 ha hbot hb htop hbw hstep
  have hij : i = j := by
    by_contra hcon
    have h := hi2 j fun hjj => hcon hjj.symm
    omega
  subst hij
  refine funext fun j' => ?_
  rcases eq_or_ne j' i with rfl | hne
  · rw [q9]; omega
  · rw [q11 _ hne]; exact (hi2 j' hne).symm

theorem q85 (hs : q2 N s) (hN : 0 < N)
    (hcard : s.card = (q1 s).card + 1) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) {j : Fin n} (hpos : ((j, true) : q17 n) ∉ q5 s)
    (hneg : ((j, false) : q17 n) ∉ q5 s) :
    q8 N s (insert (j, false) (q5 s)) = {q78 a j} := by
  have hzero := q55 hpos hneg
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  have haj : a j = 0 := hzero a ha
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hmem : q78 a j ∈ q8 N s (insert (j, false) (q5 s)) := by
    refine q10.2 ⟨?_, ?_, ?_⟩
    · intro hcon
      have h := hzero _ hcon
      rw [q14] at h
      omega
    · refine hs.insert_lower ha hbot (fun z hz => by rw [hzero z hz, haj]) ?_
      omega
    · rintro ⟨i, d⟩ hq
      by_cases hij : i = j
      · subst hij
        cases d
        · exact Finset.mem_insert_self _ _
        · exfalso
          obtain ⟨z, hz, hzi⟩ := q4.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · rw [q14] at hzi; omega
          · rw [hzero z hzs] at hzi; omega
      · refine Finset.mem_insert_of_mem ?_
        cases d
        · obtain ⟨z, hz, hzi⟩ := q3.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact q3.2 ⟨a, ha, by rwa [q19 _ hij] at hzi⟩
          · exact q3.2 ⟨z, hzs, hzi⟩
        · obtain ⟨z, hz, hzi⟩ := q4.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact q4.2 ⟨a, ha, by rwa [q19 _ hij] at hzi⟩
          · exact q4.2 ⟨z, hzs, hzi⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨hws, ht, hsub⟩ := q10.1 hw
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hdle : (q1 (insert w s)).card ≤ (q1 s).card + 1 := by
    rw [← ht.q24]
    calc (q5 (insert w s)).card ≤ (insert ((j, false) : q17 n) (q5 s)).card :=
          Finset.card_le_card hsub
      _ ≤ (q5 s).card + 1 := Finset.card_insert_le _ _
      _ = (q1 s).card + 1 := by rw [hs.q24]
  have hdge := ht.q20
  have hdeq : (q1 (insert w s)).card = (q1 s).card + 1 := by omega
  have hwj : w j < 0 := by
    rcases lt_trichotomy (w j) 0 with h | h | h
    · exact h
    · exfalso
      have hsub' : q5 (insert w s) ⊆ q5 s := by
        intro q hq
        rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
        · exfalso
          subst heq
          obtain ⟨z, hz, hzi⟩ := q3.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · omega
          · rw [hzero z hzs] at hzi; omega
        · exact hq'
      have hdsub : q1 (insert w s) ⊆ q1 s :=
        Finset.image_subset_image hsub'
      have := Finset.card_le_card hdsub
      omega
    · exfalso
      have hq : ((j, true) : q17 n) ∈ q5 (insert w s) :=
        q4.2 ⟨w, Finset.mem_insert_self _ _, h⟩
      rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
      · exact absurd heq (by simp)
      · exact hpos hq'
  have hwa : w < a := by
    have hne : w ≠ a := by
      intro hcon
      rw [hcon] at hwj
      omega
    rcases ht.chain (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) hne with h | h
    · exact lt_of_le_of_ne h hne
    · exact absurd (Pi.le_def.1 h j) (by omega)
  have hbot' : ∀ z ∈ insert w s, w ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans hwa.le (hbot z hzs)
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans hwa.le (htop a ha)
    · exact htop z hzs
  have hstep : (insert w s).card = (q6 w b).card + 1 :=
    ht.q65 (Finset.mem_insert_self _ _) hbot'
      (Finset.mem_insert_of_mem hb) htop' (by omega)
  obtain ⟨i, hi1, hi2⟩ := ht.q53 ha hbot htop hwa hstep
  have hij : i = j := by
    by_contra hcon
    have h := hi2 j fun hjj => hcon hjj.symm
    omega
  subst hij
  refine funext fun j' => ?_
  rcases eq_or_ne j' i with rfl | hne
  · rw [q14]; omega
  · rw [q19 _ hne]; exact hi2 j' hne

theorem card_extensions_eq_one (hs : q2 N s) (hN : 0 < N)
    (hcard : s.card = (q1 s).card + 1) {l : q17 n} (hl : l ∉ q5 s)
    (hl' : q16 l ∉ q5 s) : (q8 N s (insert l (q5 s))).card = 1 := by
  obtain ⟨j, d⟩ := l
  have hpos : ((j, true) : q17 n) ∉ q5 s := by
    cases d
    · simpa [q16] using hl'
    · exact hl
  have hneg : ((j, false) : q17 n) ∉ q5 s := by
    cases d
    · exact hl
    · simpa [q16] using hl'
  cases d
  · obtain ⟨a, ha, hbot⟩ := hs.exists_bot
    rw [q85 hs hN hcard ha hbot hpos hneg, Finset.card_singleton]
  · obtain ⟨b, hb, htop⟩ := hs.exists_top
    rw [q84 hs hN hcard hb htop hpos hneg, Finset.card_singleton]

@[simp]
theorem rank_self (a : Fin n → ℤ) : q48 a a = 0 := by
  simp [q48, q6]

theorem q77 (hs : q2 N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q1 s).card) (hfull : (q6 a b).card = s.card) :
    (q8 N s (q5 s)).card = 2 := by
  classical

  have hrsub : s.image (q48 a) ⊆ Finset.range (s.card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    rw [← hfull]
    exact Finset.card_le_card (q12 (htop x hx))
  have hrcard : (s.image (q48 a)).card = s.card :=
    Finset.card_image_of_injOn (hs.q72 ha hbot)
  have hmiss : (Finset.range (s.card + 1) \ s.image (q48 a)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hrsub, Finset.card_range, hrcard]
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hmiss
  have hrmem : r ∈ Finset.range (s.card + 1) ∧ r ∉ s.image (q48 a) :=
    Finset.mem_sdiff.1 (by rw [hr]; exact Finset.mem_singleton_self r)
  have hrothers : ∀ c, c ≤ s.card → c ≠ r → ∃ z ∈ s, q48 a z = c := by
    intro c hc hcr
    have hcimg : c ∈ s.image (q48 a) := by
      by_contra hcon
      have hmem : c ∈ Finset.range (s.card + 1) \ s.image (q48 a) :=
        Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), hcon⟩
      rw [hr] at hmem
      exact hcr (Finset.mem_singleton.1 hmem)
    obtain ⟨z, hz, hzc⟩ := Finset.mem_image.1 hcimg
    exact ⟨z, hz, hzc⟩
  have hr0 : r ≠ 0 := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨a, ha, by rw [rank_self, h]⟩)
  have hrk : r ≠ s.card := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨b, hb, by rw [h]; exact hfull⟩)
  have hrlt : r < s.card := by
    have := Finset.mem_range.1 hrmem.1
    omega

  obtain ⟨x, hx, hxr⟩ := hrothers (r - 1) (by omega) (by omega)
  obtain ⟨y, hy, hyr⟩ := hrothers (r + 1) (by omega) (by omega)
  have hxy : x < y := hs.q36 ha hbot hx hy (by omega)
  have hcons : ∀ z ∈ s, ¬(x < z ∧ z < y) := by
    rintro z hz ⟨h1, h2⟩
    have h3 := hs.q34 ha hbot hx hz h1
    have h4 := hs.q34 ha hbot hz hy h2
    exact hrmem.2 (Finset.mem_image.2 ⟨z, hz, by omega⟩)

  have hstepsub : q6 a x ⊆ q6 a y := q12 hxy.le
  have hxc : (q6 a x).card = r - 1 := hxr
  have hyc : (q6 a y).card = r + 1 := hyr
  have hdiff : (q6 a y \ q6 a x).card = 2 := by
    rw [Finset.card_sdiff_of_subset hstepsub]
    omega
  obtain ⟨p, q, hpq, hpq2⟩ := Finset.card_eq_two.1 hdiff
  have hpmem : p ∈ q6 a y ∧ p ∉ q6 a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_self _ _)
  have hqmem : q ∈ q6 a y ∧ q ∉ q6 a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))

  have hcand : ∀ p', p' ∈ q6 a y → p' ∉ q6 a x →
      q31 x p' ∈ q8 N s (q5 s) ∧ q6 a (q31 x p') = insert p' (q6 a x) := by
    intro p' hp1 hp2
    have hxp : x p' = a p' := by
      have h := hs.q43 ha hbot hx p'
      rw [if_neg hp2] at h
      omega
    have hyp : y p' = a p' + 1 := by
      have h := hs.q43 ha hbot hy p'
      rw [if_pos hp1] at h
      omega
    have hle1 : x ≤ q31 x p' := le_raise x p'
    have hle2 : q31 x p' ≤ y := by
      refine Pi.le_def.2 fun j => ?_
      rcases eq_or_ne j p' with rfl | hne
      · rw [q9]; omega
      · rw [q11 _ hne]; exact Pi.le_def.1 hxy.le j
    have hstep' : q6 a (q31 x p') = insert p' (q6 a x) := by
      ext j
      rcases eq_or_ne j p' with rfl | hne
      · refine ⟨fun _ => Finset.mem_insert_self _ _, fun _ => ?_⟩
        rw [q30, q9]
        omega
      · rw [q30, q11 _ hne, Finset.mem_insert]
        simp only [hne, false_or, q30]
    refine ⟨q10.2 ⟨?_, hs.insert_between hx hy hle1 hle2 hcons,
      q74 hx hy hle1 hle2⟩, hstep'⟩
    intro hcon
    have hrank : q48 a (q31 x p') = r := by
      show (q6 a (q31 x p')).card = r
      rw [hstep', Finset.card_insert_of_notMem hp2]
      omega
    exact hrmem.2 (Finset.mem_image.2 ⟨_, hcon, hrank⟩)
  obtain ⟨hpext, -⟩ := hcand p hpmem.1 hpmem.2
  obtain ⟨hqext, -⟩ := hcand q hqmem.1 hqmem.2

  have hsetf : q8 N s (q5 s) = {q31 x p, q31 x q} := by
    refine Finset.Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨hws, ht, hsubs⟩ := q10.1 hw
      have hdle : (q1 (insert w s)).card ≤ (q6 a b).card := by
        rw [← ht.q24]
        calc (q5 (insert w s)).card ≤ (q5 s).card := Finset.card_le_card hsubs
          _ = (q1 s).card := hs.q24
          _ = (q6 a b).card := by omega
      obtain ⟨x', hx', y', hy', hx'w, hwy', hcons'⟩ :=
        q54 ht.chain hws ha hb (ht.not_lt_of_insert ha hb htop hdle)
          (ht.not_gt_of_insert ha hb hbot hdle)
      have hbot' : ∀ z ∈ insert w s, a ≤ z := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact le_trans (hbot x' hx') hx'w.le
        · exact hbot z hzs
      have htop' : ∀ z ∈ insert w s, z ≤ b := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact le_trans hwy'.le (htop y' hy')
        · exact htop z hzs

      have hrw : q48 a w = r := by
        have hwle : q48 a w ≤ s.card := by
          rw [← hfull]
          exact Finset.card_le_card (q12 (htop' w (Finset.mem_insert_self _ _)))
        by_contra hcon
        obtain ⟨z, hz, hzr⟩ := hrothers (q48 a w) hwle hcon
        have hwz : w = z := ht.q72 (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hz) hzr.symm
        exact hws (by rw [hwz]; exact hz)
      have h3 : r < q48 a y' := by
        rw [← hrw]
        exact ht.q34 (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy') hwy'
      have h1 : q48 a x' < r := by
        rw [← hrw]
        exact ht.q34 (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_of_mem hx') (Finset.mem_insert_self _ _) hx'w

      have hxx : x' = x := by
        by_contra hcon
        have h2 : q48 a x' ≠ r - 1 := fun h =>
          hcon (hs.q72 ha hbot hx' hx (by omega))
        obtain ⟨z, hz, hzr⟩ := hrothers (r - 1) (by omega) (by omega)
        exact hcons' z hz ⟨hs.q36 ha hbot hx' hz (by omega),
          hs.q36 ha hbot hz hy' (by omega)⟩
      have hyy : y' = y := by
        by_contra hcon
        have h2 : q48 a y' ≠ r + 1 := fun h =>
          hcon (hs.q72 ha hbot hy' hy (by omega))
        obtain ⟨z, hz, hzr⟩ := hrothers (r + 1) (by omega) (by omega)
        exact hcons' z hz ⟨hs.q36 ha hbot hx' hz (by omega),
          hs.q36 ha hbot hz hy' (by omega)⟩
      subst hxx
      subst hyy

      have hsub1 : q6 a x' ⊆ q6 a w := q12 hx'w.le
      have hsub2 : q6 a w ⊆ q6 a y' := q12 hwy'.le
      obtain ⟨i, hi1, hi2⟩ := Finset.exists_eq_insert_iff.2
        ⟨hsub1, show (q6 a x').card + 1 = (q6 a w).card by
          have : (q6 a w).card = r := hrw
          omega⟩
      have hiw : i ∈ q6 a w := by rw [← hi2]; exact Finset.mem_insert_self _ _
      have hi3 : i ∈ q6 a y' \ q6 a x' := Finset.mem_sdiff.2 ⟨hsub2 hiw, hi1⟩
      rw [hpq2] at hi3
      have hweq : w = q31 x' i := by
        refine funext fun j => ?_
        have hwj := ht.q43 (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) j
        have hxj := hs.q43 ha hbot hx' j
        rcases eq_or_ne j i with rfl | hne
        · rw [q9, hwj, hxj, if_pos hiw, if_neg hi1]
          omega
        · rw [q11 _ hne, hwj, hxj]
          have hiff : j ∈ q6 a w ↔ j ∈ q6 a x' := by
            rw [← hi2]
            simp only [Finset.mem_insert, hne, false_or]
          by_cases hj : j ∈ q6 a x'
          · rw [if_pos (hiff.2 hj), if_pos hj]
          · rw [if_neg fun h => hj (hiff.1 h), if_neg hj]
      rcases Finset.mem_insert.1 hi3 with rfl | hi4
      · rw [hweq]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hi4
        subst hi4
        rw [hweq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hpext
      · rw [Finset.mem_singleton] at hw'
        subst hw'
        exact hqext
  rw [hsetf, Finset.card_insert_of_notMem (by simpa using raise_ne_raise hpq),
    Finset.card_singleton]

theorem q64 {a b : Fin n → ℤ}
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q1 s).card) (hsat : s.card = (q6 a b).card + 1)
    (hsub : q6 a b ⊆ q1 s) :
    ∃ c, (∀ i, i ∈ q1 s → i ∉ q6 a b → i = c) ∧ (∀ z ∈ s, z c = a c) ∧
      a c ≠ 0 := by
  have hcs : (q1 s \ q6 a b).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hcd, hcstep⟩ : c ∈ q1 s ∧ c ∉ q6 a b :=
    Finset.mem_sdiff.1 (by rw [hc]; exact Finset.mem_singleton_self c)
  refine ⟨c, ?_, q71 hbot htop hcstep, ?_⟩
  · intro i hi1 hi2
    have hmem : i ∈ q1 s \ q6 a b := Finset.mem_sdiff.2 ⟨hi1, hi2⟩
    rw [hc] at hmem
    exact Finset.mem_singleton.1 hmem
  · obtain ⟨z, hz, hzc⟩ := q37.1 hcd
    rwa [q71 hbot htop hcstep z hz] at hzc

theorem q82 (hs : q2 N s) {a : Fin n → ℤ} {c : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z c = a c) (hne : a c ≠ 0)
    (hgrid : -(N : ℤ) ≤ a c - 1) : q78 a c ∈ q8 N s (q5 s) := by
  refine q10.2 ⟨?_, hs.insert_lower ha hbot hconst hgrid,
    signs_insert_lower_subset ha hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [q14] at h
  omega

theorem q81 (hs : q2 N s) {b : Fin n → ℤ} {c : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z c = b c) (hne : b c ≠ 0)
    (hgrid : b c + 1 ≤ (N : ℤ)) : q31 b c ∈ q8 N s (q5 s) := by
  refine q10.2 ⟨?_, hs.insert_raise hb htop hconst hgrid,
    signs_insert_raise_subset hb hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [q9] at h
  omega

theorem q38 (hs : q2 N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (q1 s).card) (hsat : s.card = (q6 a b).card + 1)
    {c : Fin n} (huniq : ∀ i, i ∈ q1 s → i ∉ q6 a b → i = c) :
    q8 N s (q5 s) ⊆ {q78 a c, q31 b c} := by
  intro w hw
  obtain ⟨hws, ht, hsubs⟩ := q10.1 hw
  have hdle : (q1 (insert w s)).card ≤ (q6 a b).card + 1 := by
    rw [← ht.q24]
    calc (q5 (insert w s)).card ≤ (q5 s).card := Finset.card_le_card hsubs
      _ = (q1 s).card := hs.q24
      _ = (q6 a b).card + 1 := by omega
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws

  have hpos : w < a ∨ b < w := by
    by_cases h1 : w < a
    · exact Or.inl h1
    by_cases h2 : b < w
    · exact Or.inr h2
    exfalso
    obtain ⟨x, hx, y, hy, hxw, hwy, -⟩ :=
      q54 ht.chain hws ha hb h1 h2
    exact ht.not_between_of_saturated ha hbot htop hws
      (le_trans (hbot x hx) hxw.le) (le_trans hwy.le (htop y hy)) hsat
  rcases hpos with hwa | hbw
  · have hbot' : ∀ z ∈ insert w s, w ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
    have htop' : ∀ z ∈ insert w s, z ≤ b := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans hwa.le (htop a ha)
      · exact htop z hzs
    have hstepw : (insert w s).card = (q6 w b).card + 1 := by
      have h1 : q6 a b ⊆ q6 w b := q69 hwa.le
      have h2 : (q6 w b).card ≤ (q1 (insert w s)).card :=
        Finset.card_le_card (q13 (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hb))
      have h3 := ht.q15 (Finset.mem_insert_self _ _) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.q53 ha hbot htop hwa hstepw
    have hconsti : ∀ z ∈ s, z i = a i := ht.const_of_insert_bot hbot hi1
    have hai : a i ≠ 0 := by
      intro h0
      have hmem : ((i, false) : q17 n) ∈ q5 (insert w s) :=
        q3.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := q3.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (q37.2 ⟨a, ha, hai⟩) ?_
      simp only [q30]
      have := hconsti b hb
      omega
    subst hic
    have hweq : w = q78 a i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [q14]; omega
      · rw [q19 _ hne]; exact hi2 j hne
    rw [hweq]
    exact Finset.mem_insert_self _ _
  · have hbot' : ∀ z ∈ insert w s, a ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans (hbot b hb) hbw.le
      · exact hbot z hzs
    have htop' : ∀ z ∈ insert w s, z ≤ w := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_trans (htop z hzs) hbw.le
    have hstepw : (insert w s).card = (q6 a w).card + 1 := by
      have h1 : q6 a b ⊆ q6 a w := q12 hbw.le
      have h2 : (q6 a w).card ≤ (q1 (insert w s)).card :=
        Finset.card_le_card (q13 (Finset.mem_insert_of_mem ha)
          (Finset.mem_insert_self _ _))
      have h3 := ht.q15 (Finset.mem_insert_of_mem ha) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.q52 ha hbot hb htop hbw hstepw
    have hconsti : ∀ z ∈ s, z i = b i := ht.const_of_insert_top htop hi1
    have hbi : b i ≠ 0 := by
      intro h0
      have hmem : ((i, true) : q17 n) ∈ q5 (insert w s) :=
        q4.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := q4.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (q37.2 ⟨b, hb, hbi⟩) ?_
      simp only [q30]
      have := hconsti a ha
      omega
    subst hic
    have hweq : w = q31 b i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [q9]; omega
      · rw [q11 _ hne]; exact (hi2 j hne).symm
    rw [hweq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem card_extensions_eq_two (hs : q2 N s)
    (hcard : s.card = (q1 s).card) (hext : ¬ q21 N s) :
    (q8 N s (q5 s)).card = 2 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  have hsub : q6 a b ⊆ q1 s := q13 ha hb
  have hle : s.card ≤ (q6 a b).card + 1 := hs.q15 ha hbot htop
  have hle2 : (q6 a b).card ≤ (q1 s).card := Finset.card_le_card hsub
  rcases eq_or_lt_of_le hle2 with heq | hlt
  · exact q77 hs ha hbot hb htop hcard (by omega)
  · have hsat : s.card = (q6 a b).card + 1 := by omega
    obtain ⟨c, huniq, hconst, hne⟩ :=
      q64 hbot htop hcard hsat hsub
    have hgrid := q42.1 (hs.subset_grid ha) c
    have hbc : b c = a c := hconst b hb
    have hcN : a c ≠ (N : ℤ) := fun h =>
      hext ⟨c, Or.inl fun z hz => by rw [hconst z hz, h]⟩
    have hcN' : a c ≠ -(N : ℤ) := fun h =>
      hext ⟨c, Or.inr fun z hz => by rw [hconst z hz, h]⟩
    have h1 : q78 a c ∈ q8 N s (q5 s) :=
      q82 hs ha hbot hconst hne (by omega)
    have h2 : q31 b c ∈ q8 N s (q5 s) :=
      q81 hs hb htop (fun z hz => by rw [hconst z hz, hbc]) (by omega)
        (by omega)
    have hset : q8 N s (q5 s) = {q78 a c, q31 b c} :=
      Finset.Subset.antisymm
        (q38 hs ha hbot hb htop hcard hsat huniq) (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · exact h1
          · rw [Finset.mem_singleton] at hw'
            subst hw'
            exact h2)
    have hne2 : q78 a c ∉ ({q31 b c} : Finset (Fin n → ℤ)) := by
      simp only [Finset.mem_singleton]
      intro hcon
      have h := congrFun hcon c
      rw [q14, q9, hbc] at h
      omega
    rw [hset, Finset.card_insert_of_notMem hne2, Finset.card_singleton]

theorem q50 (hs : q2 N s) (hN : 0 < N)
    (hcard : s.card = (q1 s).card) (hext : q21 N s) :
    (q8 N s (q5 s)).card = 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  obtain ⟨d, hd⟩ := hext
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsub : q6 a b ⊆ q1 s := q13 ha hb
  have hle : s.card ≤ (q6 a b).card + 1 := hs.q15 ha hbot htop
  have hle2 : (q6 a b).card ≤ (q1 s).card := Finset.card_le_card hsub
  have hda : a d = (N : ℤ) ∨ a d = -(N : ℤ) := by
    rcases hd with h | h
    · exact Or.inl (h a ha)
    · exact Or.inr (h a ha)
  have hdb : b d = a d := by
    rcases hd with h | h
    · rw [h a ha, h b hb]
    · rw [h a ha, h b hb]
  have hdd : d ∈ q1 s := q37.2 ⟨a, ha, by omega⟩
  have hds : d ∉ q6 a b := by
    simp only [q30]
    omega
  have hlt : (q6 a b).card < (q1 s).card :=
    lt_of_le_of_ne hle2 fun hcon => hds (by
      rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcon.symm)]
      exact hdd)
  have hsat : s.card = (q6 a b).card + 1 := by omega
  obtain ⟨c, huniq, hconst, hne⟩ := q64 hbot htop hcard hsat hsub
  have hdc : d = c := huniq d hdd hds
  subst hdc
  have hgrid := q42.1 (hs.subset_grid ha) d
  have hsubset := q38 hs ha hbot hb htop hcard hsat huniq
  rcases hda with hac | hac
  ·
    have h1 : q78 a d ∈ q8 N s (q5 s) :=
      q82 hs ha hbot hconst hne (by omega)
    have h2 : q31 b d ∉ q8 N s (q5 s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := q10.1 hcon
      have h := q42.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [q9] at h
      omega
    refine Finset.card_eq_one.2 ⟨q78 a d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · rw [heq]
        exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton] at heq
        subst heq
        exact absurd hw h2
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1
  ·
    have h1 : q31 b d ∈ q8 N s (q5 s) :=
      q81 hs hb htop (fun z hz => by rw [hconst z hz, hdb]) (by omega)
        (by omega)
    have h2 : q78 a d ∉ q8 N s (q5 s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := q10.1 hcon
      have h := q42.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [q14] at h
      omega
    refine Finset.card_eq_one.2 ⟨q31 b d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · subst heq
        exact absurd hw h2
      · rw [Finset.mem_singleton] at heq
        rw [heq]
        exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1

theorem q2.neg (hs : q2 N s) : q2 N (-s) where
  nonempty := hs.nonempty.neg
  subset_grid := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact neg_mem_grid (hs.subset_grid hy)
  chain := by
    rintro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := Finset.mem_neg.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_neg.1 hy
    have hne' : x' ≠ y' := fun h => hne (by rw [h])
    rcases hs.chain hx' hy' hne' with h | h
    · refine Or.inr (Pi.le_def.2 fun i => ?_)
      have := Pi.le_def.1 h i
      simp only [Pi.neg_apply]
      omega
    · refine Or.inl (Pi.le_def.2 fun i => ?_)
      have := Pi.le_def.1 h i
      simp only [Pi.neg_apply]
      omega
  sub_le_one := by
    intro x hx y hy i
    obtain ⟨x', hx', rfl⟩ := Finset.mem_neg.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_neg.1 hy
    have h1 := hs.sub_le_one x' hx' y' hy' i
    have h2 := hs.sub_le_one y' hy' x' hx' i
    simp only [Pi.neg_apply]
    omega

theorem mem_signs_neg {p : q17 n} : p ∈ q5 (-s) ↔ q16 p ∈ q5 s := by
  obtain ⟨i, b⟩ := p
  cases b
  · rw [q3]
    show (∃ x ∈ -s, x i < 0) ↔ (i, true) ∈ q5 s
    rw [q4]
    constructor
    · rintro ⟨x, hx, hxi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
      exact ⟨y, hy, by simpa using hxi⟩
    · rintro ⟨y, hy, hyi⟩
      exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, by simpa using hyi⟩
  · rw [q4]
    show (∃ x ∈ -s, 0 < x i) ↔ (i, false) ∈ q5 s
    rw [q3]
    constructor
    · rintro ⟨x, hx, hxi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
      exact ⟨y, hy, by simpa using hxi⟩
    · rintro ⟨y, hy, hyi⟩
      exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, by simpa using hyi⟩

theorem signs_neg (s : Finset (Fin n → ℤ)) : q5 (-s) = (q5 s).image q16 := by
  ext p
  rw [mem_signs_neg, mem_image_negLabel]

theorem directions_neg (s : Finset (Fin n → ℤ)) : q1 (-s) = q1 s := by
  rw [q1, q1, signs_neg, Finset.image_image]
  exact Finset.image_congr fun p _ => negLabel_fst p

end GridSimplex
end

section

/- Count incidences between simplices whose q5 occur among their vertex q7.
In the absence of opposite q7 the odd-degree simplices are the origin and
a family of boundary simplices paired by reflection. -/

private theorem even_card_of_involutive {α : Type*} [DecidableEq α] {B : Finset α} {f : α → α}
    (hmaps : ∀ x ∈ B, f x ∈ B) (hinv : ∀ x ∈ B, f (f x) = x) (hne : ∀ x ∈ B, f x ≠ x) :
    Even B.card := by
  suffices h : ∀ m : ℕ, ∀ C : Finset α, C.card ≤ m → (∀ x ∈ C, f x ∈ C) →
      (∀ x ∈ C, f (f x) = x) → (∀ x ∈ C, f x ≠ x) → Even C.card from
    h B.card B le_rfl hmaps hinv hne
  intro m
  induction m with
  | zero =>
    intro C hC _ _ _
    rw [Nat.le_zero.1 hC]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro C hC hmapsC hinvC hneC
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ C := hmapsC x hx
      have hxfx : x ≠ f x := fun h => hneC x hx h.symm
      have hfxe : f x ∈ C.erase x := Finset.mem_erase.2 ⟨fun h => hxfx h.symm, hfx⟩
      have hpair : ({x, f x} : Finset α) ⊆ C := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hx
        · rw [Finset.mem_singleton] at hy'
          subst hy'
          exact hfx
      have h2 : 2 ≤ C.card := by
        have h := Finset.card_le_card hpair
        rwa [Finset.card_insert_of_notMem (by simpa using hxfx), Finset.card_singleton] at h
      have hcard : C.card = ((C.erase x).erase (f x)).card + 2 := by
        rw [Finset.card_erase_of_mem hfxe, Finset.card_erase_of_mem hx]
        omega
      have hmapsD : ∀ y ∈ (C.erase x).erase (f x), f y ∈ (C.erase x).erase (f x) := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨fun h => hy2 ?_, fun h => hy1 ?_, hmapsC y hy3⟩
        · rw [← hinvC y hy3, h, hinvC x hx]
        · rw [← hinvC y hy3, h]
      have hsubD : (C.erase x).erase (f x) ⊆ C :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have := ih ((C.erase x).erase (f x)) (by omega) hmapsD
        (fun y hy => hinvC y (hsubD hy)) (fun y hy => hneC y (hsubD hy))
      rw [hcard]
      exact this.add even_two

open Finset
open scoped Pointwise

namespace GridSimplex

variable {n N : ℕ} {lam : (Fin n → ℤ) → q17 n} {s : Finset (Fin n → ℤ)}

def q7 (lam : (Fin n → ℤ) → q17 n) (s : Finset (Fin n → ℤ)) : Finset (q17 n) :=
  s.image lam

@[simp]
theorem q18 {p : q17 n} : p ∈ q7 lam s ↔ ∃ x ∈ s, lam x = p :=
  Finset.mem_image

theorem card_labels_le : (q7 lam s).card ≤ s.card := Finset.card_image_le

theorem labels_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) :
    q7 lam t ⊆ q7 lam s :=
  Finset.image_subset_image hts

theorem labels_neg_of_antipodal
    (h : ∀ x ∈ s, lam (-x) = q16 (lam x)) :
    q7 lam (-s) = (q7 lam s).image q16 := by
  ext p
  simp only [q18, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact ⟨lam y, ⟨y, hy, rfl⟩, (h y hy).symm ▸ rfl⟩
  · rintro ⟨q, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, h y hy⟩

structure q22 (N : ℕ) (lam : (Fin n → ℤ) → q17 n) (s : Finset (Fin n → ℤ)) :
    Prop where

  isSimplex : q2 N s

  signs_subset : q5 s ⊆ q7 lam s

theorem q22.card_directions_le (h : q22 N lam s) :
    (q1 s).card ≤ (q7 lam s).card := by
  rw [← h.isSimplex.q24]
  exact Finset.card_le_card h.signs_subset

theorem q22.shape (h : q22 N lam s) :
    (s.card = (q1 s).card + 1 ∧ (q7 lam s).card = (q1 s).card + 1) ∨
      (s.card = (q1 s).card + 1 ∧ (q7 lam s).card = (q1 s).card) ∨
      (s.card = (q1 s).card ∧ (q7 lam s).card = (q1 s).card) := by
  have h1 : (q1 s).card ≤ (q7 lam s).card := h.card_directions_le
  have h2 : (q7 lam s).card ≤ s.card := card_labels_le
  have h3 : s.card ≤ (q1 s).card + 1 := h.isSimplex.q20
  omega

structure IsDoor (N : ℕ) (lam : (Fin n → ℤ) → q17 n) (σ τ : Finset (Fin n → ℤ)) :
    Prop where

  isSimplex : q2 N τ

  subset : σ ⊆ τ

  card_succ : σ.card + 1 = τ.card

  nonempty : σ.Nonempty

  signs_subset : q5 τ ⊆ q7 lam σ

theorem IsDoor.happy_left {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    q22 N lam σ where
  isSimplex := h.isSimplex.subset h.subset h.nonempty
  signs_subset := (GridSimplex.signs_subset h.subset).trans h.signs_subset

theorem IsDoor.happy_right {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    q22 N lam τ where
  isSimplex := h.isSimplex
  signs_subset := h.signs_subset.trans (GridSimplex.labels_subset h.subset)

open scoped Classical in

noncomputable def q26 (N : ℕ) (lam : (Fin n → ℤ) → q17 n) :
    Finset (Finset (Fin n → ℤ)) :=
  (grid n N).powerset.filter (q22 N lam)

theorem q35 {N : ℕ} : s ∈ q26 N lam ↔ q22 N lam s := by
  classical
  rw [q26, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.isSimplex.subset_grid, h⟩⟩

open scoped Classical in

noncomputable def upDeg (N : ℕ) (lam : (Fin n → ℤ) → q17 n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  ((q26 N lam).filter (IsDoor N lam σ)).card

open scoped Classical in

noncomputable def q86 (N : ℕ) (lam : (Fin n → ℤ) → q17 n)
    (τ : Finset (Fin n → ℤ)) : ℕ :=
  ((q26 N lam).filter fun σ => IsDoor N lam σ τ).card

noncomputable def deg (N : ℕ) (lam : (Fin n → ℤ) → q17 n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  upDeg N lam σ + q86 N lam σ

theorem sum_upDeg_eq_sum_downDeg (N : ℕ) (lam : (Fin n → ℤ) → q17 n) :
    ∑ σ ∈ q26 N lam, upDeg N lam σ = ∑ τ ∈ q26 N lam, q86 N lam τ := by
  classical
  simp only [upDeg, q86, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem even_sum_deg (N : ℕ) (lam : (Fin n → ℤ) → q17 n) :
    Even (∑ σ ∈ q26 N lam, deg N lam σ) := by
  have hsplit : ∑ σ ∈ q26 N lam, deg N lam σ =
      (∑ σ ∈ q26 N lam, upDeg N lam σ) +
        ∑ σ ∈ q26 N lam, q86 N lam σ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => rfl
  rw [hsplit, ← sum_upDeg_eq_sum_downDeg]
  exact ⟨_, rfl⟩

theorem even_card_odd_deg (N : ℕ) (lam : (Fin n → ℤ) → q17 n) :
    Even ((q26 N lam).filter fun σ => Odd (deg N lam σ)).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd _).1 (even_sum_deg N lam)

theorem q62 (hcard : (q7 lam s).card = s.card) : Set.InjOn lam s := by
  refine Finset.injOn_of_card_image_eq ?_
  rw [← q7]
  exact hcard

theorem labels_erase_of_injOn (hinj : Set.InjOn lam s) {w : Fin n → ℤ} (hw : w ∈ s) :
    q7 lam (s.erase w) = (q7 lam s).erase (lam w) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := q18.1 hp
    obtain ⟨hxw, hxs⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2
      ⟨fun hcon => hxw (hinj hxs hw hcon), q18.2 ⟨x, hxs, rfl⟩⟩
  · intro hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp
    obtain ⟨x, hx, rfl⟩ := q18.1 hmem
    exact q18.2 ⟨x, Finset.mem_erase.2 ⟨fun hcon => hne (by rw [hcon]), hx⟩, rfl⟩

open scoped Classical in

theorem q25 (h : q22 N lam s) :
    upDeg N lam s = (q8 N s (q7 lam s)).card := by
  classical
  have hdoor : ∀ w ∈ q8 N s (q7 lam s), IsDoor N lam s (insert w s) := by
    intro w hw
    obtain ⟨hws, ht, hsub⟩ := q10.1 hw
    exact { isSimplex := ht
            subset := Finset.subset_insert _ _
            card_succ := (Finset.card_insert_of_notMem hws).symm
            nonempty := h.isSimplex.nonempty
            signs_subset := hsub }
  refine (Finset.card_nbij (fun w => insert w s) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun τ hτ => ?_)).symm
  · rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨q35.2 (hdoor w hw).happy_right, hdoor w hw⟩
  · rw [Finset.mem_coe, q10] at h₁
    have heq' : insert w₁ s = insert w₂ s := heq
    have hmem : w₁ ∈ insert w₂ s := by
      rw [← heq']
      exact Finset.mem_insert_self w₁ s
    rcases Finset.mem_insert.1 hmem with hcase | hcase
    · exact hcase
    · exact absurd hcase h₁.1
  · rw [Finset.mem_coe, Finset.mem_filter] at hτ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hτ.2.subset, hτ.2.card_succ⟩
    refine ⟨w, ?_, hins⟩
    rw [Finset.mem_coe, q10]
    refine ⟨hws, by rw [hins]; exact hτ.2.isSimplex, by rw [hins]; exact hτ.2.signs_subset⟩

open scoped Classical in

theorem q28 (hs : q2 N s) :
    q86 N lam s =
      (s.filter fun w => (s.erase w).Nonempty ∧ q5 s ⊆ q7 lam (s.erase w)).card := by
  classical
  refine (Finset.card_nbij (fun w => s.erase w) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun σ hσ => ?_)).symm
  · rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, hne, hsub⟩ := hw
    have hpos : 0 < s.card := Finset.card_pos.2 ⟨w, hws⟩
    have hd : IsDoor N lam (s.erase w) s :=
      { isSimplex := hs
        subset := Finset.erase_subset _ _
        card_succ := by rw [Finset.card_erase_of_mem hws]; omega
        nonempty := hne
        signs_subset := hsub }
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨q35.2 hd.happy_left, hd⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Finset.erase_injOn s h₁.1 h₂.1 heq
  · rw [Finset.mem_coe, Finset.mem_filter] at hσ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ.2.subset, hσ.2.card_succ⟩
    have hwmem : w ∈ s := by
      rw [← hins]
      exact Finset.mem_insert_self w σ
    have herase : s.erase w = σ := by rw [← hins, Finset.erase_insert hws]
    refine ⟨w, ?_, herase⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hwmem, by rw [herase]; exact hσ.2.nonempty, by rw [herase]; exact hσ.2.signs_subset⟩

def Separates (N : ℕ) (lam : (Fin n → ℤ) → q17 n) : Prop :=
  ∀ t : Finset (Fin n → ℤ), q2 N t → ∀ x ∈ t, ∀ y ∈ t, lam x ≠ q16 (lam y)

theorem Separates.negLabel_not_mem_labels (hsep : Separates N lam) (hs : q2 N s)
    {l : q17 n} (hl : l ∈ q7 lam s) : q16 l ∉ q7 lam s := by
  intro hcon
  obtain ⟨x, hx, rfl⟩ := q18.1 hl
  obtain ⟨y, hy, hy'⟩ := q18.1 hcon
  exact hsep s hs y hy x hx hy'

theorem q22.q39 (h : q22 N lam s)
    (hl : (q7 lam s).card = (q1 s).card) : q7 lam s = q5 s :=
  (Finset.eq_of_subset_of_card_le h.signs_subset
    (by rw [hl, h.isSimplex.q24])).symm

theorem q22.exists_extra_label (h : q22 N lam s)
    (hl : (q7 lam s).card = (q1 s).card + 1) :
    ∃ l, l ∉ q5 s ∧ q7 lam s = insert l (q5 s) := by
  classical
  have hsigns : (q5 s).card = (q1 s).card := h.isSimplex.q24
  have hcs : (q7 lam s \ q5 s).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.signs_subset]
    omega
  obtain ⟨l, hlset⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hlmem, hlnot⟩ : l ∈ q7 lam s ∧ l ∉ q5 s :=
    Finset.mem_sdiff.1 (by rw [hlset]; exact Finset.mem_singleton_self l)
  refine ⟨l, hlnot, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hlmem h.signs_subset) ?_).symm⟩
  rw [Finset.card_insert_of_notMem hlnot]
  omega

theorem q59 (hinj : Set.InjOn lam s) (hsub : q5 s ⊆ q7 lam s)
    {w : Fin n → ℤ} (hw : w ∈ s) :
    q5 s ⊆ q7 lam (s.erase w) ↔ lam w ∉ q5 s := by
  classical
  rw [labels_erase_of_injOn hinj hw]
  constructor
  · intro h hcon
    exact (Finset.mem_erase.1 (h hcon)).1 rfl
  · intro h q hq
    exact Finset.mem_erase.2 ⟨fun hcon => h (hcon ▸ hq), hsub hq⟩

theorem card_filter_lam_eq {l : q17 n} [DecidablePred fun w : Fin n → ℤ => lam w = l]
    (hinj : Set.InjOn lam s) (hl : l ∈ q7 lam s) :
    (s.filter fun w => lam w = l).card = 1 := by
  obtain ⟨x, hx, hxl⟩ := q18.1 hl
  refine Finset.card_eq_one.2 ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun hy => hinj hy.1 hx (by rw [hy.2, hxl]), fun hy => ⟨hy ▸ hx, hy ▸ hxl⟩⟩

theorem q40 (hsep : Separates N lam) (hN : 0 < N)
    (h : q22 N lam s) (hv : s.card = (q1 s).card + 1)
    (hl : (q7 lam s).card = (q1 s).card + 1) : upDeg N lam s = 1 := by
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  rw [q25 h, hlabels]
  refine card_extensions_eq_one h.isSimplex hN hv hlnot fun hcon => ?_
  have h1 : l ∈ q7 lam s := by
    rw [hlabels]
    exact Finset.mem_insert_self _ _
  exact hsep.negLabel_not_mem_labels h.isSimplex h1 (h.signs_subset hcon)

open scoped Classical in

theorem q76 (h : q22 N lam s)
    (hv : s.card = (q1 s).card + 1)
    (hl : (q7 lam s).card = (q1 s).card + 1) (h2 : 2 ≤ s.card) :
    q86 N lam s = 1 := by
  classical
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  have hinj : Set.InjOn lam s := q62 (by omega)
  rw [q28 h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ q5 s ⊆ q7 lam (s.erase w))
      = s.filter fun w => lam w = l := by
    refine Finset.filter_congr fun w hw => ?_
    have hne : (s.erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hw]
      omega
    rw [q59 hinj h.signs_subset hw]
    constructor
    · rintro ⟨-, hns⟩
      have hmem : lam w ∈ q7 lam s := q18.2 ⟨w, hw, rfl⟩
      rw [hlabels, Finset.mem_insert] at hmem
      rcases hmem with hcase | hcase
      · exact hcase
      · exact absurd hcase hns
    · intro heq
      exact ⟨hne, by rw [heq]; exact hlnot⟩
  rw [hfilter]
  exact card_filter_lam_eq hinj (by rw [hlabels]; exact Finset.mem_insert_self _ _)

open scoped Classical in

theorem q75 (hs : q2 N s) (h1 : s.card = 1) :
    q86 N lam s = 0 := by
  classical
  rw [q28 hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  have hpos := Finset.card_pos.2 hcon.1
  rw [Finset.card_erase_of_mem hw, h1] at hpos
  omega

theorem q68 (h : q22 N lam s)
    (hv : s.card = (q1 s).card + 1)
    (hl : (q7 lam s).card = (q1 s).card) : upDeg N lam s = 0 := by
  rw [q25 h, h.q39 hl, extensions_eq_empty h.isSimplex hv,
    Finset.card_empty]

open scoped Classical in

theorem q66 (h : q22 N lam s)
    (hv : s.card = (q1 s).card + 1)
    (hl : (q7 lam s).card = (q1 s).card) : q86 N lam s = 2 := by
  classical
  have hls : q7 lam s = q5 s := h.q39 hl
  have hlt : (q7 lam s).card < s.card := by omega
  obtain ⟨u, hu, v, hv', huv, huvl⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun x hx => q18.2 ⟨x, hx, rfl⟩)
  have hvu : v ∈ s.erase u := Finset.mem_erase.2 ⟨fun hc => huv hc.symm, hv'⟩
  have huv' : u ∈ s.erase v := Finset.mem_erase.2 ⟨huv, hu⟩

  have hlabels : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → lam x = lam y →
      q7 lam (s.erase x) = q7 lam s := by
    intro x hx y hy hxy hxyl
    refine Finset.Subset.antisymm (labels_subset (Finset.erase_subset _ _)) fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := q18.1 hq
    rcases eq_or_ne z x with rfl | hzx
    · exact q18.2 ⟨y, Finset.mem_erase.2 ⟨fun hc => hxy hc.symm, hy⟩, hxyl.symm⟩
    · exact q18.2 ⟨z, Finset.mem_erase.2 ⟨hzx, hz⟩, rfl⟩
  have hlu : q7 lam (s.erase u) = q7 lam s := hlabels u hu v hv' huv huvl
  have hlv : q7 lam (s.erase v) = q7 lam s :=
    hlabels v hv' u hu (fun hc => huv hc.symm) huvl.symm

  have hinj : Set.InjOn lam (s.erase u) := by
    refine q62 ?_
    rw [hlu, Finset.card_erase_of_mem hu]
    omega
  rw [q28 h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ q5 s ⊆ q7 lam (s.erase w))
      = {u, v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, -, hsub⟩

      have hmem : lam w ∈ q7 lam (s.erase w) := by
        rw [← hls] at hsub
        exact hsub (q18.2 ⟨w, hw, rfl⟩)
      obtain ⟨z, hz, hzl⟩ := q18.1 hmem
      obtain ⟨hzw, hzs⟩ := Finset.mem_erase.1 hz
      by_contra hcon
      have hwu : w ≠ u := fun hc => hcon (Or.inl hc)
      have hwv : w ≠ v := fun hc => hcon (Or.inr hc)
      rcases eq_or_ne z u with rfl | hzu
      · exact hwv (hinj (Finset.mem_erase.2 ⟨hwu, hw⟩) hvu (by rw [← hzl, huvl]))
      · exact hzw (hinj (Finset.mem_erase.2 ⟨hzu, hzs⟩) (Finset.mem_erase.2 ⟨hwu, hw⟩) hzl)
    · rintro (rfl | rfl)
      · exact ⟨hu, ⟨v, hvu⟩, by rw [hlu, hls]⟩
      · exact ⟨hv', ⟨u, huv'⟩, by rw [hlv, hls]⟩
  rw [hfilter, Finset.card_insert_of_notMem (by simpa using huv), Finset.card_singleton]

open scoped Classical in

theorem q46 (h : q22 N lam s)
    (hv : s.card = (q1 s).card)
    (hl : (q7 lam s).card = (q1 s).card) : q86 N lam s = 0 := by
  classical
  have hls : q7 lam s = q5 s := h.q39 hl
  have hinj : Set.InjOn lam s := q62 (by omega)
  rw [q28 h.isSimplex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  refine (q59 hinj h.signs_subset hw).1 hcon.2 ?_
  rw [← hls]
  exact q18.2 ⟨w, hw, rfl⟩

theorem upDeg_eq_two_of_card_eq (h : q22 N lam s) (hv : s.card = (q1 s).card)
    (hl : (q7 lam s).card = (q1 s).card) (hext : ¬ q21 N s) :
    upDeg N lam s = 2 := by
  rw [q25 h, h.q39 hl]
  exact card_extensions_eq_two h.isSimplex hv hext

theorem upDeg_eq_one_of_card_eq (hN : 0 < N) (h : q22 N lam s)
    (hv : s.card = (q1 s).card)
    (hl : (q7 lam s).card = (q1 s).card) (hext : q21 N s) :
    upDeg N lam s = 1 := by
  rw [q25 h, h.q39 hl]
  exact q50 h.isSimplex hN hv hext

theorem odd_deg_iff (hsep : Separates N lam) (hN : 0 < N) (h : q22 N lam s) :
    Odd (deg N lam s) ↔
      s = {0} ∨ (s.card = (q1 s).card ∧ q21 N s) := by
  by_cases hb : s.card = (q1 s).card
  ·
    have hl : (q7 lam s).card = (q1 s).card := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · omega
      · exact h2
    have hzero : s ≠ {0} := by
      intro hc
      rw [hc, Finset.card_singleton, q32, Finset.card_empty] at hb
      omega
    by_cases hext : q21 N s
    · simp only [deg, upDeg_eq_one_of_card_eq hN h hb hl hext,
        q46 h hb hl]
      exact ⟨fun _ => Or.inr ⟨hb, hext⟩, fun _ => by decide⟩
    · simp only [deg, upDeg_eq_two_of_card_eq h hb hl hext, q46 h hb hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | ⟨-, hc⟩)
        · exact absurd hc hzero
        · exact absurd hc hext
  ·
    have hv : s.card = (q1 s).card + 1 := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have hnotb : ¬(s.card = (q1 s).card ∧ q21 N s) := fun hc => hb hc.1
    rcases h.shape with ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨h1, -⟩
    ·
      by_cases h2 : 2 ≤ s.card
      · have hzero : s ≠ {0} := by
          intro hc
          rw [hc, Finset.card_singleton] at h2
          omega
        simp only [deg, q40 hsep hN h hv hl,
          q76 h hv hl h2]
        constructor
        · intro hodd
          exact absurd hodd (by decide)
        · rintro (hc | hc)
          · exact absurd hc hzero
          · exact absurd hc hnotb
      · have h1 : s.card = 1 := by omega
        have hzero : s = {0} := eq_singleton_zero h.isSimplex h1 (by omega)
        simp only [deg, q40 hsep hN h hv hl,
          q75 h.isSimplex h1]
        exact ⟨fun _ => Or.inl hzero, fun _ => by decide⟩
    ·
      have hzero : s ≠ {0} := by
        intro hc
        have hpos : 0 < (q7 lam s).card :=
          Finset.card_pos.2 (Finset.Nonempty.image h.isSimplex.nonempty lam)
        have hd : (q1 s).card = 0 := by
          rw [hc, q32, Finset.card_empty]
        omega
      simp only [deg, q68 h hv hl,
        q66 h hv hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | hc)
        · exact absurd hc hzero
        · exact absurd hc hnotb
    · omega

theorem tucker (hN : 0 < N) (lam : (Fin n → ℤ) → q17 n)
    (hlam : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = q16 (lam v)) :
    ∃ u ∈ grid n N, ∃ w ∈ grid n N, u ≤ w ∧ (∀ i, w i - u i ≤ 1) ∧
      lam u = q16 (lam w) := by
  classical
  by_contra hcon

  have hsep : Separates N lam := by
    intro t ht x hx y hy heq
    refine hcon ?_
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨x, ht.subset_grid hx, x, ht.subset_grid hx, le_rfl, fun i => by omega, heq⟩
    rcases ht.chain hx hy hne with hxy | hxy
    · exact ⟨x, ht.subset_grid hx, y, ht.subset_grid hy, hxy,
        fun i => ht.sub_le_one x hx y hy i, heq⟩
    · refine ⟨y, ht.subset_grid hy, x, ht.subset_grid hx, hxy,
        fun i => ht.sub_le_one y hy x hx i, ?_⟩
      rw [heq, q61]

  have hzerohappy : q22 N lam ({0} : Finset (Fin n → ℤ)) :=
    { isSimplex := isSimplex_singleton zero_mem_grid
      signs_subset := by
        rw [q80]
        exact Finset.empty_subset _ }
  have hzeromem : ({0} : Finset (Fin n → ℤ)) ∈ q26 N lam := q35.2 hzerohappy

  have hoddset : ((q26 N lam).filter fun t => Odd (deg N lam t)) =
      insert ({0} : Finset (Fin n → ℤ))
        ((q26 N lam).filter fun t => t.card = (q1 t).card ∧ q21 N t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht, hodd⟩
      rcases (odd_deg_iff hsep hN (q35.1 ht)).1 hodd with hc | hc
      · exact Or.inl hc
      · exact Or.inr ⟨ht, hc⟩
    · rintro (rfl | ⟨ht, hc⟩)
      · exact ⟨hzeromem, (odd_deg_iff hsep hN hzerohappy).2 (Or.inl rfl)⟩
      · exact ⟨ht, (odd_deg_iff hsep hN (q35.1 ht)).2 (Or.inr hc)⟩
  have hzeronot : ({0} : Finset (Fin n → ℤ)) ∉
      (q26 N lam).filter fun t => t.card = (q1 t).card ∧ q21 N t := by
    intro hmem
    have h := (Finset.mem_filter.1 hmem).2.1
    rw [Finset.card_singleton, q32, Finset.card_empty] at h
    omega

  have hBeven : Even ((q26 N lam).filter
      fun t => t.card = (q1 t).card ∧ q21 N t).card := by
    refine even_card_of_involutive (f := fun t => -t) (fun t ht => ?_)
      (fun t _ => neg_neg t) (fun t ht => ?_)
    · rw [Finset.mem_filter] at ht ⊢
      obtain ⟨ht1, ht2, ht3⟩ := ht
      have hh : q22 N lam t := q35.1 ht1
      have hbd : ∀ z ∈ t, lam (-z) = q16 (lam z) := by
        intro z hz
        obtain ⟨c, hc⟩ := ht3
        refine hlam z (hh.isSimplex.subset_grid hz) ⟨c, ?_⟩
        rcases hc with hc | hc
        · exact Or.inl (hc z hz)
        · exact Or.inr (hc z hz)
      refine ⟨q35.2 ⟨hh.isSimplex.neg, ?_⟩, ?_, ht3.neg⟩
      · rw [labels_neg_of_antipodal hbd, signs_neg]
        exact Finset.image_subset_image hh.signs_subset
      · rw [Finset.card_neg, directions_neg]
        exact ht2
    · rw [Finset.mem_filter] at ht
      exact ht.2.2.neg_ne (q35.1 ht.1).isSimplex.nonempty hN
  have heven := even_card_odd_deg N lam
  rw [hoddset, Finset.card_insert_of_notMem hzeronot] at heven
  obtain ⟨m, hm⟩ := heven
  obtain ⟨m', hm'⟩ := hBeven
  omega

end GridSimplex
end

section

open Metric

namespace CubeLabel

variable {n : ℕ}

open scoped Classical in

noncomputable def q58 (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ‖y‖ ≤ |y i|

theorem mem_maxCoords {y : Fin n → ℝ} {i : Fin n} : i ∈ q58 y ↔ ‖y‖ ≤ |y i| := by
  classical
  simp [q58]

theorem abs_eq_norm_of_mem {y : Fin n → ℝ} {i : Fin n} (hi : i ∈ q58 y) :
    |y i| = ‖y‖ :=
  le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (mem_maxCoords.1 hi)

theorem maxCoords_nonempty (hn : 0 < n) (y : Fin n → ℝ) : (q58 y).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |y i|)
      Finset.univ_nonempty
  refine ⟨j, mem_maxCoords.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)⟩
  simpa [Real.norm_eq_abs] using hj i (Finset.mem_univ i)

theorem maxCoords_neg (y : Fin n → ℝ) : q58 (-y) = q58 y := by
  classical
  ext i
  simp [mem_maxCoords]

open scoped Classical in

noncomputable def q57 (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  (q58 y).min' (maxCoords_nonempty hn y)

theorem maxIdx_mem (hn : 0 < n) (y : Fin n → ℝ) : q57 hn y ∈ q58 y :=
  Finset.min'_mem _ _

theorem abs_maxIdx (hn : 0 < n) (y : Fin n → ℝ) : |y (q57 hn y)| = ‖y‖ :=
  abs_eq_norm_of_mem (maxIdx_mem hn y)

theorem maxIdx_neg (hn : 0 < n) (y : Fin n → ℝ) : q57 hn (-y) = q57 hn y :=
  le_antisymm
    (Finset.min'_le _ _ (by rw [maxCoords_neg]; exact maxIdx_mem hn y))
    (Finset.min'_le _ _ (by rw [← maxCoords_neg]; exact maxIdx_mem hn (-y)))

noncomputable def label (hn : 0 < n) (y : Fin n → ℝ) : GridSimplex.q17 n :=
  (q57 hn y, if 0 < y (q57 hn y) then true else false)

theorem q70 (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, true)) : ‖y‖ ≤ y i := by
  have hi : q57 hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (q57 hn y) then true else false) = true := congrArg Prod.snd h
  have hpos : 0 < y (q57 hn y) := by
    by_contra hcon
    rw [if_neg hcon] at hs
    exact Bool.noConfusion hs
  rw [← hi, ← abs_maxIdx hn y, abs_of_pos hpos]

theorem q45 (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, false)) : y i ≤ -‖y‖ := by
  have hi : q57 hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (q57 hn y) then true else false) = false := congrArg Prod.snd h
  have hnpos : ¬ 0 < y (q57 hn y) := by
    intro hcon
    rw [if_pos hcon] at hs
    exact Bool.noConfusion hs
  have habs := abs_maxIdx hn y
  rw [abs_of_nonpos (not_lt.1 hnpos)] at habs
  rw [← hi]
  linarith

theorem label_neg (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    label hn (-y) = GridSimplex.q16 (label hn y) := by
  have hi := maxIdx_neg hn y
  have habs := abs_maxIdx hn y
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hne : y (q57 hn y) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    linarith
  simp only [label, GridSimplex.q16, hi]
  congr 1
  simp only [Pi.neg_apply]
  by_cases hpos : 0 < y (q57 hn y)
  · rw [if_pos hpos, if_neg (by linarith), Bool.not_true]
  · have hneg : y (q57 hn y) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    rw [if_neg hpos, if_pos (by linarith), Bool.not_false]

end CubeLabel

open GridSimplex in

theorem borsukUlam_cube {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g (closedBall 0 1))
    (hodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x) :
    ∃ x ∈ closedBall (0 : Fin n → ℝ) 1, g x = 0 := by
  by_contra hcon
  have hzero : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, g x ≠ 0 :=
    fun x hx h0 => hcon ⟨x, hx, h0⟩

  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall 0 1
  have hKne : (closedBall (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hg)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖g x₀‖ := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact norm_pos_iff.2 (hzero x₀ hx₀)
  have hlow : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ε ≤ ‖g x‖ := by
    intro x hx
    rw [hε]
    exact isMinOn_iff.1 hmin x hx

  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) (2 * ε)
      (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max M 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmesh : 1 / (N : ℝ) < δ := by
    have hMN : M ≤ N := by
      rw [hNdef]
      exact le_max_left M 1
    have h1 : (1 : ℝ) / δ < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hδpos] at h1
    rw [div_lt_iff₀ hNreal, mul_comm]
    exact h1

  obtain ⟨pt, hpt⟩ : ∃ pt : (Fin n → ℤ) → (Fin n → ℝ), ∀ v i, pt v i = (v i : ℝ) / N :=
    ⟨_, fun _ _ => rfl⟩
  have hptmem : ∀ v ∈ grid n N, pt v ∈ closedBall (0 : Fin n → ℝ) 1 := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, hpt, abs_div, abs_of_pos hNreal, div_le_one hNreal, abs_le]
    have h := (q42.1 hv) i
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

  have hnorm_one : ∀ v ∈ grid n N, IsBoundary N v → ‖pt v‖ = 1 := by
    intro v hv hb
    obtain ⟨c, hc⟩ := hb
    refine le_antisymm ?_ ?_
    · have h := hptmem v hv
      rwa [mem_closedBall, dist_zero_right] at h
    · have hvc : |((v c : ℤ) : ℝ)| = (N : ℝ) := by
        rcases hc with h | h <;> rw [h] <;> push_cast
        · exact abs_of_pos hNreal
        · rw [abs_neg]
          exact abs_of_pos hNreal
      have h1 : |pt v c| = 1 := by
        rw [hpt, abs_div, hvc, abs_of_pos hNreal, div_self (ne_of_gt hNreal)]
      calc (1 : ℝ) = |pt v c| := h1.symm
        _ ≤ ‖pt v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (pt v) c

  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : (Fin n → ℤ) → q17 n, ∀ v, lam v = CubeLabel.label hn (g (pt v)) :=
    ⟨_, fun _ => rfl⟩
  have hantip : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = q16 (lam v) := by
    intro v hv hb
    have hptneg : pt (-v) = -(pt v) := by
      funext i
      simp only [hpt, Pi.neg_apply]
      push_cast
      ring
    have hgneg : g (pt (-v)) = -(g (pt v)) := by
      rw [hptneg]
      exact hodd _ (hnorm_one v hv hb)
    rw [hlamdef, hlamdef, hgneg]
    exact CubeLabel.label_neg hn (hzero _ (hptmem v hv))

  obtain ⟨u, hu, w, hw, huw, hspan, hlab⟩ := tucker hNpos lam hantip
  obtain ⟨i, hidef⟩ : ∃ i, i = (lam w).1 := ⟨_, rfl⟩
  have hlw : lam w = (i, (lam w).2) := by rw [hidef]
  have hlu : lam u = (i, !(lam w).2) := by rw [hlab, q16, hidef]
  have hεu : ε ≤ ‖g (pt u)‖ := hlow _ (hptmem u hu)
  have hεw : ε ≤ ‖g (pt w)‖ := hlow _ (hptmem w hw)

  have hkey : 2 * ε ≤ |g (pt u) i - g (pt w) i| := by
    cases hb : (lam w).2
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, false) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, true) := by
        rw [← hlamdef u, hlu, hb, Bool.not_false]
      have h1 : g (pt w) i ≤ -‖g (pt w)‖ := CubeLabel.q45 hn hw'
      have h2 : ‖g (pt u)‖ ≤ g (pt u) i := CubeLabel.q70 hn hu'
      linarith [le_abs_self (g (pt u) i - g (pt w) i)]
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, true) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, false) := by
        rw [← hlamdef u, hlu, hb, Bool.not_true]
      have h1 : ‖g (pt w)‖ ≤ g (pt w) i := CubeLabel.q70 hn hw'
      have h2 : g (pt u) i ≤ -‖g (pt u)‖ := CubeLabel.q45 hn hu'
      linarith [neg_abs_le (g (pt u) i - g (pt w) i)]

  have hdistpt : dist (pt u) (pt w) < δ := by
    have hle : dist (pt u) (pt w) ≤ 1 / (N : ℝ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have h1 : u j ≤ w j := Pi.le_def.1 huw j
      have h2 : w j - u j ≤ 1 := hspan j
      have hr : |(u j : ℝ) - (w j : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor
        · have h3 : (w j : ℝ) - (u j : ℝ) ≤ 1 := by exact_mod_cast h2
          linarith
        · have h3 : (u j : ℝ) ≤ (w j : ℝ) := by exact_mod_cast h1
          linarith
      rw [Real.dist_eq, hpt, hpt, div_sub_div_same, abs_div, abs_of_pos hNreal]
      gcongr
    linarith
  have hdistlt : dist (g (pt u)) (g (pt w)) < 2 * ε :=
    hδ (pt u) (hptmem u hu) (pt w) (hptmem w hw) hdistpt
  have hdistge : 2 * ε ≤ dist (g (pt u)) (g (pt w)) := by
    refine le_trans hkey ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  linarith

end

open Set Metric
open scoped Topology

private abbrev Interval := Set.Icc (-1 : ℝ) 1
private abbrev q23 := ℕ → Interval

private def q67 (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_ne_zero (b : Bool) : q67 b ≠ 0 := by
  cases b <;> norm_num [q67]

/-- Prescribing the normal coordinate on each face forces a zero. The radial
extension across the outer half of the cube agrees with the identity on the boundary. -/
private theorem finite_cube_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f)
    (hface : ∀ x ∈ closedBall 0 1, ∀ i b, x i = q67 b → f x i = q67 b) :
    ∃ x ∈ closedBall (0 : Fin n → ℝ) 1, f x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩
  let r : (Fin n → ℝ) → ℝ := fun x => max 1 (2 * ‖x‖)
  let v : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (2 / r x) • x
  let t : (Fin n → ℝ) → ℝ := fun x => max 0 (2 * ‖x‖ - 1)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (1 - t x) • f (v x) + t x • v x
  have hr (x) : 0 < r x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : Continuous g := by
    have hr' : Continuous r := continuous_const.max (continuous_const.mul continuous_norm)
    have hv : Continuous v := (continuous_const.div hr' fun x => (hr x).ne').smul continuous_id
    have ht : Continuous t :=
      continuous_const.max ((continuous_const.mul continuous_norm).sub continuous_const)
    exact ((continuous_const.sub ht).smul (hf.comp hv)).add (ht.smul hv)
  have hnorm (x) : ‖v x‖ = 2 * ‖x‖ / r x := by
    rw [show v x = (2 / r x) • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  have hedge (x : Fin n → ℝ) (hx : ‖x‖ = 1) : g x = x := by
    have hrx : r x = 2 := by norm_num [r, hx]
    have htx : t x = 1 := by norm_num [t, hx]
    simp [g, v, hrx, htx]
  obtain ⟨x, hx, hg⟩ := borsukUlam_cube hn g hc.continuousOn (fun x hx => by
    rw [hedge x hx, hedge (-x) (by rwa [norm_neg])])
  have hv : v x ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, hnorm, div_le_one (hr x)]
    exact le_max_right _ _
  refine ⟨v x, hv, ?_⟩
  by_cases ht : 2 * ‖x‖ ≤ 1
  · simpa [g, t, max_eq_left (sub_nonpos.mpr ht)] using hg
  · have hy : ‖v x‖ = 1 := by
      rw [hnorm, show r x = 2 * ‖x‖ from max_eq_right (le_of_not_ge ht),
        div_self (by linarith : 2 * ‖x‖ ≠ 0)]
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v x i|)
    have habs : |v x i| = 1 := by
      refine le_antisymm ?_ ?_
      · simpa [Real.norm_eq_abs, hy] using norm_le_pi_norm (v x) i
      · rw [← hy]
        apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
        simpa [Real.norm_eq_abs] using hi
    have hs : ∃ b, v x i = q67 b := by
      rcases le_total 0 (v x i) with h | h
      · exact ⟨true, by simpa [q67, abs_of_nonneg h] using habs⟩
      · exact ⟨false, by simp only [q67, Bool.false_eq_true, if_false]; rw [abs_of_nonpos h] at habs; linarith⟩
    obtain ⟨b, hb⟩ := hs
    have hz : (1 - t x) * f (v x) i + t x * v x i = 0 := congrFun hg i
    rw [hface _ hv i b hb, hb] at hz
    exact (sign_ne_zero b (by linarith : q67 b = 0)).elim

private def face (i : ℕ) (b : Bool) : Set q23 := {x | (x i : ℝ) = q67 b}

private def q44 (i : ℕ) (f : C(q23, ℝ)) : Prop :=
  ∀ b x, x ∈ face i b → f x = q67 b

/-- A compact set is essential for a family of coordinates if every family of
continuous cuts between the corresponding opposite faces has a common zero in it. -/
private def essential (K : Set q23) (I : Set ℕ) : Prop :=
  ∀ f : ℕ → C(q23, ℝ), (∀ i ∈ I, q44 i (f i)) →
    ∃ x ∈ K, ∀ i ∈ I, f i x = 0

private def coord (i : ℕ) : C(q23, ℝ) :=
  ⟨fun x => (x i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

private theorem admissible_coord (i : ℕ) : q44 i (coord i) :=
  fun _ _ h => h

private theorem essential.nonempty {K I} (h : essential K I) : K.Nonempty :=
  let ⟨x, hx, _⟩ := h coord (fun i _ => admissible_coord i)
  ⟨x, hx⟩

private theorem isClosed_face (i : ℕ) (b : Bool) : IsClosed (face i b) :=
  isClosed_eq (coord i).continuous continuous_const

private theorem disjoint_faces (i : ℕ) (b : Bool) : Disjoint (face i b) (face i (!b)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have he : q67 b = q67 (!b) := hx.symm.trans hy
  cases b <;> norm_num [q67] at he

private theorem cube_finite_cuts (s : Finset ℕ) (f : ℕ → C(q23, ℝ))
    (hf : ∀ i ∈ s, q44 i (f i)) : ∃ x : q23, ∀ i ∈ s, f i x = 0 := by
  classical
  let e : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm
  let clamp : ℝ → Interval := fun x =>
    ⟨max (-1) (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let incl : (Fin (Fintype.card ↥s) → ℝ) → q23 :=
    fun x i => if hi : i ∈ s then clamp (x (e.symm ⟨i, hi⟩)) else clamp 0
  have hinc : Continuous incl := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa only [incl, dif_pos hi, Function.comp_def] using hclamp.comp (continuous_apply (e.symm ⟨i, hi⟩))
    · simpa only [incl, dif_neg hi] using
        (continuous_const : Continuous fun _ : Fin (Fintype.card ↥s) → ℝ => clamp 0)
  let F : (Fin (Fintype.card ↥s) → ℝ) → (Fin (Fintype.card ↥s) → ℝ) :=
    fun x j => f (e j) (incl x)
  have hc : Continuous F := continuous_pi fun j => (f (e j)).continuous.comp hinc
  have hb : ∀ x ∈ closedBall 0 1, ∀ i b, x i = q67 b → F x i = q67 b := by
    intro x _ i b hi
    apply hf _ (e i).2 b
    change ((incl x (e i) : Interval) : ℝ) = q67 b
    simp only [incl, dif_pos (e i).2, e.symm_apply_apply, clamp, hi]
    cases b <;> norm_num [q67]
  obtain ⟨x, _, hz⟩ := finite_cube_zero F hc hb
  refine ⟨incl x, fun i hi => ?_⟩
  have he := congrFun hz (e.symm ⟨i, hi⟩)
  simpa only [F, Equiv.apply_symm_apply, Pi.zero_apply] using he

private theorem essential_cube : essential (univ : Set q23) univ := by
  classical
  intro f hf
  let Z : ℕ → Set q23 := fun i => {x | f i x = 0}
  have hclosed (i) : IsClosed (Z i) := isClosed_eq (f i).continuous continuous_const
  have hne : (⋂ i, Z i).Nonempty := by
    apply CompactSpace.iInter_nonempty hclosed
    intro s
    obtain ⟨x, hx⟩ := cube_finite_cuts s f (fun i _ => hf i (mem_univ i))
    exact ⟨x, mem_iInter₂.mpr hx⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, mem_univ _, fun i _ => mem_iInter.mp hx i⟩

private def zeros (I : Set ℕ) (f : ℕ → C(q23, ℝ)) : Set q23 :=
  {x | ∀ i ∈ I, f i x = 0}

private theorem isClosed_zeros (I : Set ℕ) (f : ℕ → C(q23, ℝ)) :
    IsClosed (zeros I f) := by
  rw [show zeros I f = ⋂ i ∈ I, {x | f i x = 0} by ext; simp [zeros]]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (f i).continuous continuous_const

private theorem not_essential {K I} (h : ¬ essential K I) :
    ∃ f : ℕ → C(q23, ℝ), (∀ i ∈ I, q44 i (f i)) ∧ Disjoint K (zeros I f) := by
  classical
  by_contra! h'
  apply h
  intro f hf
  obtain ⟨x, hx, hz⟩ := Set.not_disjoint_iff.mp (h' f hf)
  exact ⟨x, hx, hz⟩

private theorem essential_antitone_inter {I : Set ℕ} (K : ℕ → Set q23)
    (hanti : Antitone K) (hclosed : ∀ n, IsClosed (K n))
    (hess : ∀ n, essential (K n) I) : essential (⋂ n, K n) I := by
  intro f hf
  let L : ℕ → Set q23 := fun n => K n ∩ zeros I f
  have hc : ∀ n, IsClosed (L n) := fun n => (hclosed n).inter (isClosed_zeros I f)
  have hn : ∀ n, (L n).Nonempty := fun n =>
    let ⟨x, hx, hz⟩ := hess n f hf
    ⟨x, hx, hz⟩
  have ha : Antitone L := fun i j h x hx => ⟨hanti h hx.1, hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    L (fun n => ha (Nat.le_succ n)) hn (hc 0).isCompact hc
  exact ⟨x, mem_iInter.mpr fun n => (mem_iInter.mp hx n).1, (mem_iInter.mp hx 0).2⟩

private theorem q87 {K L : Set q23} {I : Set ℕ}
    (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L) (h : essential (K ∪ L) I) :
    essential K I ∨ essential L I := by
  classical
  by_contra! hn
  obtain ⟨f, hf, hfd⟩ := not_essential hn.1
  obtain ⟨g, hg, hgd⟩ := not_essential hn.2
  obtain ⟨t, htK, htL, _⟩ := exists_continuous_zero_one_of_isClosed hK hL hd
  let blend (i : ℕ) : C(q23, ℝ) :=
    ⟨fun x => (1 - t x) * f i x + t x * g i x, by fun_prop⟩
  have hb (i) (hi : i ∈ I) : q44 i (blend i) := by
    intro b x hx
    change (1 - t x) * f i x + t x * g i x = q67 b
    rw [hf i hi b x hx, hg i hi b x hx]
    ring
  obtain ⟨x, hx, hz⟩ := h blend hb
  rcases hx with hx | hx
  · apply Set.disjoint_left.mp hfd hx
    intro i hi
    have hh := hz i hi
    change (1 - t x) * f i x + t x * g i x = 0 at hh
    simpa [htK hx] using hh
  · apply Set.disjoint_left.mp hgd hx
    intro i hi
    have hh := hz i hi
    change (1 - t x) * f i x + t x * g i x = 0 at hh
    simpa [htL hx] using hh

private theorem essential_face {K : Set q23} {I : Set ℕ}
    (hK : IsClosed K) (h : essential K I) {i : ℕ} (hi : i ∈ I) (b : Bool) :
    essential (K ∩ face i b) (I \ {i}) := by
  classical
  intro f hf
  by_contra! hnone
  let L := K ∩ zeros (I \ {i}) f
  have hL : IsClosed L := hK.inter (isClosed_zeros _ _)
  have hd : Disjoint (face i b) (L ∪ face i (!b)) := by
    rw [disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr ?_, disjoint_faces i b⟩
    intro x hxb hxL
    obtain ⟨j, hj, hj'⟩ := hnone x ⟨hxL.1, hxb⟩
    exact hj' (hxL.2 j hj)
  obtain ⟨t, ht0, ht1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_face i b) (hL.union (isClosed_face i (!b))) hd
  let g : C(q23, ℝ) :=
    ⟨fun x => q67 b + (q67 (!b) - q67 b) * t x, by fun_prop⟩
  have hg (x) (hx : x ∈ L ∪ face i (!b)) : g x = q67 (!b) := by
    change q67 b + (q67 (!b) - q67 b) * t x = _
    rw [show t x = 1 from ht1 hx]
    ring
  have hgadm : q44 i g := by
    intro a x hx
    by_cases hab : a = b
    · subst a
      change q67 b + (q67 (!b) - q67 b) * t x = _
      rw [show t x = 0 from ht0 hx, mul_zero, add_zero]
    · have ha : a = !b := by cases a <;> cases b <;> simp_all
      subst a
      exact hg x (Or.inr hx)
  let cuts := Function.update f i g
  have hc (j) (hj : j ∈ I) : q44 j (cuts j) := by
    by_cases hji : j = i
    · subst j
      simpa [cuts] using hgadm
    · simpa [cuts, hji] using hf j ⟨hj, hji⟩
  obtain ⟨x, hx, hz⟩ := h cuts hc
  have hxL : x ∈ L := by
    refine ⟨hx, fun j hj => ?_⟩
    simpa [cuts, show j ≠ i from hj.2] using hz j hj.1
  have hz' : g x = 0 := by simpa [cuts] using hz i hi
  exact sign_ne_zero (!b) ((hg x (Or.inl hxL)).symm.trans hz')

/-- Assign one infinite block of coordinates to each closed set and reserve one more.
Either a closed set retains essentiality on its block, or the cuts on all those
blocks avoid the closed sets and leave an essential set on the reserved block. -/
private theorem essential_closed_avoidance {K : Set q23} {I : Set ℕ}
    (hc : IsClosed K) (hi : I.Infinite) (he : essential K I)
    (F : ℕ → Set q23) (hF : ∀ m, IsClosed (F m)) :
    ∃ (L : Set q23) (J : Set ℕ), L ⊆ K ∧ IsClosed L ∧ J.Infinite ∧ essential L J ∧
      ((∃ m, L ⊆ F m) ∨ ∀ m, Disjoint L (F m)) := by
  classical
  let e : ℕ ↪ ℕ := (hi.natEmbedding I).trans (Function.Embedding.subtype _)
  have heI (j : ℕ) : e j ∈ I := (hi.natEmbedding I j).2
  let B (m : ℕ) : Set ℕ := range fun k => e (Nat.pair m k)
  have hB (m : ℕ) : (B m).Infinite := by
    exact infinite_range_of_injective fun a b hab =>
      (Nat.pair_eq_pair.mp (e.injective hab)).2
  have hBI (m : ℕ) : B m ⊆ I := by rintro _ ⟨k, rfl⟩; exact heI _
  have huniq {m n j : ℕ} (hm : j ∈ B m) (hn : j ∈ B n) : m = n := by
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    exact (Nat.pair_eq_pair.mp (e.injective (ha.trans hb.symm))).1
  by_cases h : ∃ m, essential (K ∩ F m) (B (m + 1))
  · obtain ⟨m, hm⟩ := h
    exact ⟨K ∩ F m, B (m + 1), inter_subset_left, hc.inter (hF m), hB _, hm,
      Or.inl ⟨m, inter_subset_right⟩⟩
  have hbad (m) : ¬ essential (K ∩ F m) (B (m + 1)) := fun hm => h ⟨m, hm⟩
  choose f hf hdisj using fun m => not_essential (hbad m)
  let L := K ∩ ⋂ m, zeros (B (m + 1)) (f m)
  refine ⟨L, B 0, inter_subset_left, hc.inter (isClosed_iInter fun m => isClosed_zeros _ _),
    hB 0, ?_, Or.inr ?_⟩
  · intro g hg
    let row : ℕ → ℕ → C(q23, ℝ) := Nat.rec g fun m _ => f m
    have hrow (m) (j) (hj : j ∈ B m) : q44 j (row m j) := by
      cases m with
      | zero => exact hg j hj
      | succ m => exact hf m j hj
    let cuts (j : ℕ) : C(q23, ℝ) :=
      if hmem : ∃ m, j ∈ B m then row hmem.choose j else coord j
    have hcuts {m j : ℕ} (hj : j ∈ B m) : cuts j = row m j := by
      have hh : ∃ n, j ∈ B n := ⟨m, hj⟩
      simp only [cuts, dif_pos hh, huniq hh.choose_spec hj]
    obtain ⟨x, hx, hz⟩ := he cuts (fun j _ => by
      dsimp [cuts]
      split
      · rename_i hmem
        exact hrow _ j hmem.choose_spec
      · exact admissible_coord j)
    have hz' (m j : ℕ) (hj : j ∈ B m) : row m j x = 0 := by
      rw [← hcuts hj]
      exact hz j (hBI m hj)
    exact ⟨x, ⟨hx, mem_iInter.mpr fun m j hj => hz' (m + 1) j hj⟩, hz' 0⟩
  · intro m
    exact Set.disjoint_left.mpr fun x hx hxF =>
      Set.disjoint_left.mp (hdisj m) ⟨hx.1, hxF⟩ (mem_iInter.mp hx.2 m)

private structure q27 (A : Type) [TopologicalSpace A] where
  left : Set A
  right : Set A
  open_left : IsOpen left
  open_right : IsOpen right
  disjoint : Disjoint left right

private def domain (P : ℕ → q27 q23) : Set q23 :=
  ⋂ m, (P m).left ∪ (P m).right

private def homogeneous (P : ℕ → q27 q23) (K : Set q23) : Prop :=
  ∀ x ∈ K ∩ domain P, ∀ y ∈ K ∩ domain P, ∀ m, x ∈ (P m).left ↔ y ∈ (P m).left

private theorem essential_choose_side {K : Set q23} {I : Set ℕ} (P : q27 q23)
    (hc : IsClosed K) (he : essential K I) (hK : K ⊆ P.left ∪ P.right) :
    ∃ L : Set q23, IsClosed L ∧ essential L I ∧ L ⊆ K ∧
      (L ⊆ P.left ∨ L ⊆ P.right) := by
  let U := K \ P.right
  let V := K \ P.left
  have hu : U ⊆ P.left := fun x hx => (hK hx.1).resolve_right hx.2
  have hv : V ⊆ P.right := fun x hx => (hK hx.1).resolve_left hx.2
  have hdr : Disjoint U V := Set.disjoint_left.mpr fun _ hx hy => hx.2 (hv hy)
  have heq : U ∪ V = K := by
    ext x; constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      rcases hK hx with hx' | hx'
      · exact Or.inl ⟨hx, Set.disjoint_left.mp P.disjoint hx'⟩
      · exact Or.inr ⟨hx, fun h => Set.disjoint_left.mp P.disjoint h hx'⟩
  have hU : IsClosed U := hc.inter P.open_right.isClosed_compl
  have hV : IsClosed V := hc.inter P.open_left.isClosed_compl
  rcases q87 hU hV hdr (heq.symm ▸ he) with h | h
  · exact ⟨U, hU, h, sdiff_subset, Or.inl hu⟩
  · exact ⟨V, hV, h, sdiff_subset, Or.inr hv⟩

/-- On a closed essential subset inside the domain, each open pair induces a
clopen partition, and one side retains essentiality on the full remaining family. -/
private theorem essential_homogeneous {K : Set q23} {I : Set ℕ}
    (hc : IsClosed K) (hi : I.Infinite) (he : essential K I) (P : ℕ → q27 q23) :
    ∃ (L : Set q23) (J : Set ℕ), L ⊆ K ∧ IsClosed L ∧ J.Infinite ∧ essential L J ∧
      homogeneous P L := by
  classical
  obtain ⟨L, J, hLK, hL, hJ, hE, hrest⟩ :=
    essential_closed_avoidance hc hi he (fun m => ((P m).left ∪ (P m).right)ᶜ)
      (fun m => ((P m).open_left.union (P m).open_right).isClosed_compl)
  rcases hrest with ⟨m, hm⟩ | hdom
  · refine ⟨L, J, hLK, hL, hJ, hE, fun x hx => ?_⟩
    exact (hm hx.1 (mem_iInter.mp hx.2 m)).elim
  have hsub : L ⊆ domain P := fun x hx =>
    mem_iInter.mpr fun m => not_not.mp (Set.disjoint_left.mp (hdom m) hx)
  let State := {T : Set q23 // IsClosed T ∧ essential T J ∧ T ⊆ domain P}
  have q6 (m : ℕ) (T : State) :
      ∃ (U : State), U.val ⊆ T.val ∧ (U.val ⊆ (P m).left ∨ U.val ⊆ (P m).right) := by
    obtain ⟨U, hUc, hUe, hUT, hUs⟩ := essential_choose_side (P m) T.2.1 T.2.2.1
      (fun x hx => mem_iInter.mp (T.2.2.2 hx) m)
    exact ⟨⟨U, hUc, hUe, hUT.trans T.2.2.2⟩, hUT, hUs⟩
  choose next hnext using q6
  let T : ℕ → State := Nat.rec ⟨L, hL, hE, hsub⟩ fun n t => next n t
  let S : ℕ → Set q23 := fun n => (T n).val
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => (hnext n (T n)).1
  refine ⟨⋂ n, S n, J, (iInter_subset S 0).trans hLK,
    isClosed_iInter fun n => (T n).2.1, hJ,
    essential_antitone_inter S hanti (fun n => (T n).2.1) (fun n => (T n).2.2.1),
    ?_⟩
  intro x hx y hy m
  have hxm := mem_iInter.mp hx.1 (m + 1)
  have hym := mem_iInter.mp hy.1 (m + 1)
  rcases (hnext m (T m)).2 with hl | hr
  · exact iff_of_true (hl hxm) (hl hym)
  · exact iff_of_false (fun hx => Set.disjoint_left.mp (P m).disjoint hx (hr hxm))
      (fun hy => Set.disjoint_left.mp (P m).disjoint hy (hr hym))

private abbrev q51 (A : Type) [TopologicalSpace A] := ℕ → ℕ → q27 A

private structure q29 where
  carrier : Set q23
  coords : Set ℕ
  closed : IsClosed carrier
  infinite : coords.Infinite
  essential : essential carrier coords

private structure Split (K : q29) (P : ℕ → q27 q23) where
  child : Bool → q29
  subset : ∀ b, (child b).carrier ⊆ K.carrier
  disjoint : Pairwise fun b c => Disjoint (child b).carrier (child c).carrier
  homogeneous : ∀ b, homogeneous P (child b).carrier

private theorem exists_split (K : q29) (P : ℕ → q27 q23) :
    Nonempty (Split K P) := by
  obtain ⟨L, J, hLK, hLc, hJi, hLe, hPh⟩ :=
    essential_homogeneous K.closed K.infinite K.essential P
  obtain ⟨i, hi⟩ := hJi.nonempty
  have hJ' : (J \ {i}).Infinite := hJi.sdiff (finite_singleton i)
  let child (b : Bool) : q29 :=
    ⟨L ∩ face i b, J \ {i}, hLc.inter (isClosed_face _ _), hJ', essential_face hLc hLe hi b⟩
  refine ⟨⟨child, fun _ => inter_subset_left.trans hLK, ?_, ?_⟩⟩
  · intro b c hbc
    have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact (disjoint_faces i b).mono inter_subset_right inter_subset_right
  · intro b x hx y hy m
    exact hPh x ⟨hx.1.1, hx.2⟩ y ⟨hy.1.1, hy.2⟩ m

private noncomputable def split (K : q29) (P : ℕ → q27 q23) : Split K P :=
  Classical.choice (exists_split K P)

/- At depth n, refine for the n-th row and take the two opposite faces of
one remaining coordinate. Each branch has a point by compactness. -/

private noncomputable def node (P : q51 q23) : List Bool → q29
  | [] => ⟨univ, univ, isClosed_univ, infinite_univ, essential_cube⟩
  | b :: l => (split (node P l) (P l.length)).child b

private def q60 (P : q51 q23) (l : List Bool) : Set q23 := (node P l).carrier

private theorem nodeSet_subset (P : q51 q23) (l : List Bool) (b : Bool) :
    q60 P (b :: l) ⊆ q60 P l :=
  (split (node P l) (P l.length)).subset b

private theorem nodeSet_disjoint (P : q51 q23) : CantorScheme.Disjoint (q60 P) :=
  fun l _ _ h => (split (node P l) (P l.length)).disjoint h

private theorem branch_nonempty (P : q51 q23) (a : ℕ → Bool) :
    (⋂ n, q60 P (PiNat.res a n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => nodeSet_subset P (PiNat.res a n) (a n))
    (fun n => (node P (PiNat.res a n)).essential.nonempty)
    (node P []).closed.isCompact (fun n => (node P (PiNat.res a n)).closed)

private noncomputable def q56 (P : q51 q23) (a : ℕ → Bool) : q23 :=
  (CantorScheme.inducedMap (q60 P)).2 ⟨a, branch_nonempty P a⟩

private theorem q79 (P : q51 q23) (a : ℕ → Bool) (n : ℕ) :
    q56 P a ∈ q60 P (PiNat.res a n) :=
  CantorScheme.map_mem ⟨a, branch_nonempty P a⟩ n

private theorem witness_injective (P : q51 q23) : Function.Injective (q56 P) :=
  fun _ _ h => congrArg Subtype.val ((nodeSet_disjoint P).map_injective h)

private theorem homogeneous_branch (P : q51 q23) (a : ℕ → Bool) (n : ℕ) :
    homogeneous (P n) (q60 P (PiNat.res a (n + 1))) := by
  have h : homogeneous (P (PiNat.res a n).length) (q60 P (PiNat.res a (n + 1))) :=
    (split (node P (PiNat.res a n)) (P (PiNat.res a n).length)).homogeneous (a n)
  rwa [PiNat.res_length] at h

private theorem witness_preconnected {P : q51 q23} {S : Set q23}
    (hS : IsPreconnected S) (hsub : S ⊆ range (q56 P)) : S.Subsingleton := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := hsub hx
  obtain ⟨b, rfl⟩ := hsub hy
  have hres : ∀ n c, q56 P c ∈ S → PiNat.res c n = PiNat.res a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro c hc
      have hres_c := ih c hc
      simp only [PiNat.res_succ, List.cons.injEq, hres_c, and_true]
      by_contra hne
      let L := q60 P (a n :: PiNat.res a n)
      let R := q60 P (c n :: PiNat.res a n)
      have hd : Disjoint L R := nodeSet_disjoint P _ (Ne.symm hne)
      have hcov : S ⊆ L ∪ R := by
        intro z hz
        obtain ⟨d, rfl⟩ := hsub hz
        have hmem := q79 P d (n + 1)
        rw [PiNat.res_succ, ih d hz] at hmem
        by_cases hd' : d n = a n
        · exact Or.inl (by simpa only [L, hd'] using hmem)
        · have hd'' : d n = c n := by
            cases ha : a n <;> cases hc' : c n <;> cases hdv : d n <;> simp_all
          exact Or.inr (by simpa only [R, hd''] using hmem)
      have hLa : q56 P a ∈ L := q79 P a (n + 1)
      have hRc : q56 P c ∈ R := by simpa only [PiNat.res_succ, hres_c] using q79 P c (n + 1)
      obtain ⟨_, _, hzL, hzR⟩ := isPreconnected_closed_iff.mp hS L R
        (node P _).closed (node P _).closed hcov ⟨_, hx, hLa⟩ ⟨_, hc, hRc⟩
      exact Set.disjoint_left.mp hd hzL hzR
  congr 1
  apply PiNat.res_injective
  funext n
  exact (hres n b hy).symm

/-- A piece separated by one row has at most one point per branch prefix
at the level where that row was imposed. -/
private theorem compatible_countable (P : q51 q23) (n : ℕ) (A : Set (ℕ → Bool))
    (hdom : ∀ a ∈ A, q56 P a ∈ domain (P n))
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ∃ m, q56 P a ∈ (P n m).left ∧ q56 P b ∈ (P n m).right) :
    A.Countable := by
  apply Set.countable_of_injective_of_countable_image
    (f := fun a => PiNat.res a (n + 1)) ?_ (Set.to_countable _)
  intro a ha b hb heq
  by_contra hab
  obtain ⟨m, hm, hm'⟩ := hsep a ha b hb hab
  have hmem : q56 P b ∈ q60 P (PiNat.res a (n + 1)) := by
    rw [show PiNat.res a (n + 1) = PiNat.res b (n + 1) from heq]
    exact q79 P b (n + 1)
  have he := homogeneous_branch P a n _ ⟨q79 P a (n + 1), hdom a ha⟩
    _ ⟨hmem, hdom b hb⟩ m
  exact Set.disjoint_left.mp (P n m).disjoint (he.mp hm) hm'

private theorem openPair_of_clopen {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] {e : A → B} (he : Topology.IsEmbedding e)
    {V : Set A} (hV : IsClopen V) :
    ∃ P : q27 B, (∀ a ∈ V, e a ∈ P.left) ∧ (∀ a ∈ Vᶜ, e a ∈ P.right) := by
  have hL : e ⁻¹' closure (e '' V) = V :=
    (he.closure_eq_preimage_closure_image V).symm.trans hV.isClosed.closure_eq
  have hR : e ⁻¹' closure (e '' Vᶜ) = Vᶜ :=
    (he.closure_eq_preimage_closure_image Vᶜ).symm.trans hV.isOpen.isClosed_compl.closure_eq
  have hdL : Disjoint (closure (e '' V)) (e '' Vᶜ) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨a, ha, rfl⟩
    exact ha (hL ▸ h)
  have hdR : Disjoint (e '' V) (closure (e '' Vᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ h
    exact (hR ▸ h : a ∈ Vᶜ) ha
  obtain ⟨U, W, hU, hW, hUV, hWV, hd⟩ := separatedNhds_iff_disjoint.mpr
    (completely_normal hdL hdR)
  refine ⟨⟨U, W, hU, hW, hd⟩, ?_, ?_⟩
  · intro a ha
    exact hUV (mem_image_of_mem _ ha)
  · intro a ha
    exact hWV (mem_image_of_mem _ ha)

/-- Countably many open pairs suffice by the Lindelöf property of the space
of ordered pairs of distinct points. -/
private theorem separating_tests {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SecondCountableTopology A] [CompletelyNormalSpace B] {e : A → B}
    (he : Topology.IsEmbedding e) (h : OMA.S_mo_427165.TotallyDisconnected A) :
    ∃ P : ℕ → q27 B, (∀ m a, e a ∈ (P m).left ∪ (P m).right) ∧
      ∀ a b, a ≠ b → ∃ m, e a ∈ (P m).left ∧ e b ∈ (P m).right := by
  classical
  let Test := {P : q27 B // ∀ a, e a ∈ P.left ∪ P.right}
  let : Nonempty Test :=
    ⟨⟨⟨univ, ∅, isOpen_univ, isOpen_empty, disjoint_empty _⟩, fun _ => Or.inl (mem_univ _)⟩⟩
  let cover (p : Test) : Set (A × A) :=
    (fun z => e z.1) ⁻¹' p.val.left ∩ (fun z => e z.2) ⁻¹' p.val.right
  have ho (p : Test) : IsOpen (cover p) :=
    (p.val.open_left.preimage (he.continuous.comp continuous_fst)).inter
      (p.val.open_right.preimage (he.continuous.comp continuous_snd))
  let D : Set (A × A) := {z | z.1 ≠ z.2}
  have hd : D ⊆ ⋃ p : Test, cover p := by
    intro z hz
    obtain ⟨V, hV, hza, hzb⟩ := h z.1 z.2 hz
    obtain ⟨p, hpL, hpR⟩ := openPair_of_clopen he hV
    have hp (a : A) : e a ∈ p.left ∪ p.right := by
      by_cases ha : a ∈ V
      · exact Or.inl (hpL a ha)
      · exact Or.inr (hpR a ha)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpL _ hza, hpR _ hzb⟩
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover cover ho hd
  refine ⟨fun n => (f n).val, fun n => (f n).property, fun a b hab => ?_⟩
  exact mem_iUnion.mp (hf (show (a, b) ∈ D from hab))

private abbrev Code := ℕ → ℕ → Bool → ℕ → Bool
private abbrev q33 := Code × q23

private def q27.side {A : Type} [TopologicalSpace A] (p : q27 A) (b : Bool) : Set A :=
  if b then p.left else p.right

private theorem q27.eq_of_sides {A : Type} [TopologicalSpace A] {p q : q27 A}
    (h : ∀ b, p.side b = q.side b) : p = q := by
  have hl : p.left = q.left := h true
  have hr : p.right = q.right := h false
  cases p
  cases q
  cases hl
  cases hr
  rfl

private theorem exists_encoding : Nonempty (q51 q33 ↪ Code) := by
  classical
  let basis := TopologicalSpace.countableBasis q33
  have hbasis : TopologicalSpace.IsTopologicalBasis basis :=
    TopologicalSpace.isBasis_countableBasis q33
  have hn : basis.Nonempty := by
    let x : q33 := (fun _ _ _ _ => false, fun _ => ⟨0, by norm_num, by norm_num⟩)
    obtain ⟨p, hp, _, _⟩ := hbasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨p, hp⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set q33, basis = range B :=
    (TopologicalSpace.countable_countableBasis q33).exists_eq_range hn
  let encode : q51 q33 → Code :=
    fun P n m b k => decide (B k ⊆ (P n m).side b)
  refine ⟨⟨encode, ?_⟩⟩
  intro P Q he
  funext n m
  apply q27.eq_of_sides
  intro b
  have hh (k : ℕ) : B k ⊆ (P n m).side b ↔ B k ⊆ (Q n m).side b := by
    have h := congrFun (congrFun (congrFun (congrFun he n) m) b) k
    change decide (B k ⊆ (P n m).side b) = decide (B k ⊆ (Q n m).side b) at h
    simpa using congrArg (· = true) h
  have hOpen (R : q51 q33) : IsOpen ((R n m).side b) := by
    cases b
    · exact (R n m).open_right
    · exact (R n m).open_left
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, hu, hxu, hus⟩ := hbasis.exists_subset_of_mem_open hx (hOpen P)
    rw [hB] at hu
    obtain ⟨k, rfl⟩ := hu
    exact (hh k).mp hus hxu
  · intro x hx
    obtain ⟨u, hu, hxu, hus⟩ := hbasis.exists_subset_of_mem_open hx (hOpen Q)
    rw [hB] at hu
    obtain ⟨k, rfl⟩ := hu
    exact (hh k).mpr hus hxu

private def fiberTests (z : Code) (P : q51 q33) : q51 q23 := fun n m =>
  ⟨(fun x => (z, x)) ⁻¹' (P n m).left, (fun x => (z, x)) ⁻¹' (P n m).right,
    (P n m).open_left.preimage (continuous_const.prodMk continuous_id),
    (P n m).open_right.preimage (continuous_const.prodMk continuous_id),
    (P n m).disjoint.preimage _⟩

private noncomputable def fiberPoint (enc : q51 q33 ↪ Code)
    (P : q51 q33) (a : ℕ → Bool) : q33 :=
  (enc P, q56 (fiberTests (enc P) P) a)

private def space (enc : q51 q33 ↪ Code) : Set q33 :=
  {z | ∃ P a, z = fiberPoint enc P a}

private theorem q73 (enc : q51 q33 ↪ Code) :
    OMA.S_mo_427165.HereditarilyDisconnected (space enc) := by
  intro S hS x hx y hy
  let fst : space enc → Code := fun z => z.val.1
  let snd : space enc → q23 := fun z => z.val.2
  have hfst := hS.image fst (continuous_fst.comp continuous_subtype_val).continuousOn
  have hsnd := hS.image snd (continuous_snd.comp continuous_subtype_val).continuousOn
  obtain ⟨P, a, hxP⟩ := x.property
  have hPx : fst x = enc P := congrArg Prod.fst hxP
  have hPeq (z : space enc) (hz : z ∈ S) : fst z = enc P :=
    (hfst.subsingleton (mem_image_of_mem fst hz) (mem_image_of_mem fst hx)).trans hPx
  have hfiber : snd '' S ⊆ range (q56 (fiberTests (enc P) P)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨Q, b, hzQ⟩ := z.property
    have hQ : Q = P := enc.injective ((congrArg Prod.fst hzQ).symm.trans (hPeq z hz))
    subst Q
    exact ⟨b, (congrArg Prod.snd hzQ).symm⟩
  have hft : fst x = fst y := hPx.trans (hPeq y hy).symm
  have hsd := witness_preconnected hsnd hfiber (mem_image_of_mem snd hx) (mem_image_of_mem snd hy)
  exact Subtype.ext (Prod.ext hft hsd)

private theorem countable_not_all_branches : ¬ (univ : Set (ℕ → Bool)).Countable := by
  intro hc
  have : Countable (ℕ → Bool) := countable_univ_iff.mp hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have h := congrFun hn n
  cases hb : f n n <;> simp [hb] at h

private theorem space_not_countable_cover (enc : q51 q33 ↪ Code) :
    ¬ ∃ A : ℕ → Set (space enc), (⋃ n, A n) = univ ∧
      ∀ n, OMA.S_mo_427165.TotallyDisconnected (A n) := by
  intro ⟨A, hA, htd⟩
  let inc (n : ℕ) : A n → q33 := fun a => a.val.val
  have he (n) : Topology.IsEmbedding (inc n) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  choose P hdom hsep using fun n => separating_tests (he n) (htd n)
  let q (a : ℕ → Bool) : space enc := ⟨fiberPoint enc P a, P, a, rfl⟩
  let B (n : ℕ) : Set (ℕ → Bool) := q ⁻¹' A n
  have hB (n : ℕ) : (B n).Countable := by
    apply compatible_countable (fiberTests (enc P) P) n (B n)
    · intro a ha
      exact mem_iInter.mpr fun m => hdom n m ⟨q a, ha⟩
    · intro a ha b hb hab
      have hne : (⟨q a, ha⟩ : A n) ≠ ⟨q b, hb⟩ := by
        intro heq
        have h := congrArg (fun z : A n => (inc n z).2) heq
        exact hab (witness_injective _ h)
      exact hsep n _ _ hne
  have hAll : (⋃ n, B n) = univ := by rw [← preimage_iUnion, hA, preimage_univ]
  exact countable_not_all_branches (hAll ▸ countable_iUnion hB)

end OMA_Mo427165

theorem OMA.solution : type_of% @OMA.S_mo_427165.main := by
  obtain ⟨enc⟩ := OMA_Mo427165.exists_encoding
  let X := ↥(OMA_Mo427165.space enc)
  exact ⟨X, inferInstance, inferInstance, inferInstance,
    OMA_Mo427165.q73 enc, OMA_Mo427165.space_not_countable_cover enc⟩
