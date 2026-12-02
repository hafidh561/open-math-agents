import OMAStatements.S_oeis_a381265
open Finset Nat

-- Problem: A381265: a(n) is the number of solid (3D) partitions of n with 2 layers and second
-- layer a plane partition of 3.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea. Plane partitions are their 3D diagrams (finite lower sets of cells in ℕ³), so
-- a(n) = sum over the six plane partitions L of 3 of #{D ⊢ n : L ⊆ D}. A diagram of size 3 has
-- every cell (i, j, k) with (i+1)(j+1)(k+1) <= 3, which leaves 7 cells and the six shapes: three
-- lines (along each axis) and three L's (two unit steps along two axes). Since D is a lower set:
-- * a line is contained in D iff its far end, e.g. (2, 0, 0), is in D; and (2, 0, 0) ∉ D means
--   at most two rows, so its count is A000219 - A000990. Swapping coordinates (which maps plane
--   partitions to plane partitions) gives the same count for the other two lines.
-- * an L, e.g. {(0,0,0), (1,0,0), (0,1,0)}, is contained in D iff (1,0,0), (0,1,0) ∈ D. By
--   inclusion-exclusion its count is A000219 - 2 A000041 + 1: the diagrams missing (1,0,0) are
--   the one-row plane partitions, i.e. partitions (bijection via column heights, using that a
--   multiset of positive integers is determined by the numbers of its elements >= t), and those
--   missing both cells are the single column. Coordinate swaps again give the other two L's.
-- Altogether a(n) = 3 (A000219 - A000990) + 3 (A000219 - 2 A000041 + 1).

namespace OMA.S_oeis_a381265

/-! ## Diagrams -/

section diag
variable {D : Finset (ℕ × ℕ × ℕ)}

lemma q0 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d i', i' + d = i → (i', j, k) ∈ D := by
  intro d
  induction d with
  | zero => intro i' hi; simpa [← hi] using h
  | succ d ih =>
    intro i' hi
    have := (hD _ (ih (i' + 1) (by omega))).1 (by simp)
    simpa using this

lemma q1 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d j', j' + d = j → (i, j', k) ∈ D := by
  intro d
  induction d with
  | zero => intro j' hj; simpa [← hj] using h
  | succ d ih =>
    intro j' hj
    have := (hD _ (ih (j' + 1) (by omega))).2.1 (by simp)
    simpa using this

lemma q2 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d k', k' + d = k → (i, j, k') ∈ D := by
  intro d
  induction d with
  | zero => intro k' hk; simpa [← hk] using h
  | succ d ih =>
    intro k' hk
    have := (hD _ (ih (k' + 1) (by omega))).2.2 (by simp)
    simpa using this

/-- A diagram is a lower set. -/
lemma q3 (hD : IsDiagram D) {i j k i' j' k' : ℕ} (h : (i, j, k) ∈ D) (hi : i' ≤ i)
    (hj : j' ≤ j) (hk : k' ≤ k) : (i', j', k') ∈ D :=
  q2 hD (q1 hD (q0 hD h (i - i') i' (by omega)) (j - j') j' (by omega))
    (k - k') k' (by omega)

lemma q4 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    (i + 1) * (j + 1) * (k + 1) ≤ D.card := by
  have hsub : range (i + 1) ×ˢ range (j + 1) ×ˢ range (k + 1) ⊆ D := by
    rintro ⟨x, y, z⟩ hc
    simp only [mem_product, mem_range] at hc
    exact q3 hD h (by omega) (by omega) (by omega)
  have := card_le_card hsub
  simpa [card_product, mul_assoc] using this

end diag

lemma q5 {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} :
    D ∈ PP n ↔ D ⊆ box n ∧ IsDiagram D ∧ D.card = n := by
  simp [PP]

/-! ## The six plane partitions of 3 -/

def S7 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2)}

def Li : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (2, 0, 0)}
def Lj : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 0), (0, 2, 0)}
def Lk : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 0, 1), (0, 0, 2)}
def q6 : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (0, 1, 0)}
def q7 : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (0, 0, 1)}
def q8 : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 0), (0, 0, 1)}

lemma q9 : S7.powerset.filter (fun D => IsDiagram D ∧ D.card = 3) =
    {Li, Lj, Lk, q6, q7, q8} := by
  decide

lemma q10 : PP 3 = {Li, Lj, Lk, q6, q7, q8} := by
  rw [← q9]
  ext D
  rw [q5, mem_filter, mem_powerset]
  constructor
  · rintro ⟨-, hD, hc⟩
    refine ⟨fun c hcD => ?_, hD, hc⟩
    obtain ⟨x, y, z⟩ := c
    have := q4 hD hcD
    rw [hc] at this
    have hx : x ≤ 2 := by
      have : x + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc x + 1 = (x + 1) * 1 * 1 := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    have hy : y ≤ 2 := by
      have : y + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc y + 1 = 1 * (y + 1) * 1 := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    have hz : z ≤ 2 := by
      have : z + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc z + 1 = 1 * 1 * (z + 1) := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all [S7]
  · rintro ⟨hS, hD, hc⟩
    refine ⟨fun c hcD => ?_, hD, hc⟩
    have := hS hcD
    simp only [S7, mem_insert, mem_singleton] at this
    simp only [box, mem_product, mem_range]
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp

/-! ## Swapping coordinates -/

def q11 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.2.1, c.1, c.2.2)
def q12 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.2.2, c.2.1, c.1)
def q13 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.1, c.2.2, c.2.1)

lemma q14 {σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ} (hσ : ∀ c, σ (σ c) = c)
    (D : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ) : c ∈ D.image σ ↔ σ c ∈ D := by
  rw [mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; rwa [hσ]
  · intro h; exact ⟨σ c, h, hσ c⟩

lemma q15 (c) : q11 (q11 c) = c := rfl
lemma q16 (c) : q12 (q12 c) = c := rfl
lemma q17 (c) : q13 (q13 c) = c := rfl

/-- A coordinate swap that maps diagrams to diagrams and boxes to boxes. -/
structure q18 (σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) : Prop where
  invol : ∀ c, σ (σ c) = c
  box : ∀ m c, c ∈ box m → σ c ∈ box m
  diag : ∀ D, IsDiagram D → IsDiagram (D.image σ)

lemma q19 : q18 q11 where
  invol := q15
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, q11, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [q14 q15] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [q14 q15, q11] at h1 h2 h3 ⊢
    exact ⟨h2, h1, h3⟩

lemma q20 : q18 q12 where
  invol := q16
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, q12, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [q14 q16] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [q14 q16, q12] at h1 h2 h3 ⊢
    exact ⟨h3, h2, h1⟩

lemma q21 : q18 q13 where
  invol := q17
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, q13, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [q14 q17] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [q14 q17, q13] at h1 h2 h3 ⊢
    exact ⟨h1, h3, h2⟩

lemma q18.q22 {σ} (hσ : q18 σ) {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hD : D ∈ PP n) : D.image σ ∈ PP n := by
  rw [q5] at hD ⊢
  obtain ⟨hb, hd, hc⟩ := hD
  refine ⟨fun c hc' => ?_, hσ.diag D hd, ?_⟩
  · rw [q14 hσ.invol] at hc'
    have := hσ.box n _ (hb hc')
    rwa [hσ.invol] at this
  · rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg σ h; rwa [hσ.invol, hσ.invol] at this), hc]

lemma q18.q23 {σ} (hσ : q18 σ) (D : Finset (ℕ × ℕ × ℕ)) :
    (D.image σ).image σ = D := by
  ext c; rw [q14 hσ.invol, q14 hσ.invol, hσ.invol]

/-- Counting plane partitions is invariant under swapping coordinates. -/
lemma q18.q24 {σ} (hσ : q18 σ) (n : ℕ) (Q : Finset (ℕ × ℕ × ℕ) → Prop)
    [DecidablePred Q] :
    ((PP n).filter Q).card = ((PP n).filter (fun D => Q (D.image σ))).card := by
  refine card_bij' (fun D _ => D.image σ) (fun D _ => D.image σ) ?_ ?_ ?_ ?_
  · intro D hD
    rw [mem_filter] at hD ⊢
    exact ⟨hσ.q22 hD.1, by rw [hσ.q23]; exact hD.2⟩
  · intro D hD
    rw [mem_filter] at hD ⊢
    exact ⟨hσ.q22 hD.1, hD.2⟩
  · intro D _; exact hσ.q23 D
  · intro D _; exact hσ.q23 D

/-! ## Containing a plane partition of 3 -/

lemma q25 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Li ⊆ D ↔ (2, 0, 0) ∈ D := by
  constructor
  · intro h; exact h (by simp [Li])
  · intro h c hc
    simp only [Li, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact q3 hD h (by omega) le_rfl le_rfl

lemma q26 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Lj ⊆ D ↔ (0, 2, 0) ∈ D := by
  constructor
  · intro h; exact h (by simp [Lj])
  · intro h c hc
    simp only [Lj, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact q3 hD h le_rfl (by omega) le_rfl

lemma q27 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Lk ⊆ D ↔ (0, 0, 2) ∈ D := by
  constructor
  · intro h; exact h (by simp [Lk])
  · intro h c hc
    simp only [Lk, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact q3 hD h le_rfl le_rfl (by omega)

lemma q28 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    q6 ⊆ D ↔ (1, 0, 0) ∈ D ∧ (0, 1, 0) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [q6]), h (by simp [q6])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [q6, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact q3 hD h1 (by omega) le_rfl le_rfl
    · exact h1
    · exact h2

lemma q29 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    q7 ⊆ D ↔ (1, 0, 0) ∈ D ∧ (0, 0, 1) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [q7]), h (by simp [q7])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [q7, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact q3 hD h1 (by omega) le_rfl le_rfl
    · exact h1
    · exact h2

lemma q30 {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    q8 ⊆ D ↔ (0, 1, 0) ∈ D ∧ (0, 0, 1) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [q8]), h (by simp [q8])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [q8, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact q3 hD h1 le_rfl (by omega) le_rfl
    · exact h1
    · exact h2

/-- `a n` as a sum over the six plane partitions of 3. -/
lemma q31 (n : ℕ) : a n = ∑ L ∈ PP 3, ((PP n).filter (fun D => L ⊆ D)).card := by
  rw [a, card_filter, sum_product_right]
  apply sum_congr rfl
  intro L _
  rw [card_filter]

lemma q32 (n : ℕ) (L : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ)
    (h : ∀ D, IsDiagram D → (L ⊆ D ↔ c ∈ D)) :
    ((PP n).filter (fun D => L ⊆ D)).card = ((PP n).filter (fun D => c ∈ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  exact h D (q5.1 hD).2.1

lemma q33 (n : ℕ) (L : Finset (ℕ × ℕ × ℕ)) (c c' : ℕ × ℕ × ℕ)
    (h : ∀ D, IsDiagram D → (L ⊆ D ↔ c ∈ D ∧ c' ∈ D)) :
    ((PP n).filter (fun D => L ⊆ D)).card = ((PP n).filter (fun D => c ∈ D ∧ c' ∈ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  exact h D (q5.1 hD).2.1

lemma q34 (n : ℕ) : A000990 n = ((PP n).filter (fun D => (2, 0, 0) ∉ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  have hd := (q5.1 hD).2.1
  constructor
  · intro h h2; have := h _ h2; simp at this
  · rintro h ⟨x, y, z⟩ hc
    by_contra hx
    exact h (q3 hd hc (by simp at hx ⊢; omega) (zero_le _) (zero_le _))

/-! ## Plane partitions with one row are partitions -/

/-- A q3-closed finite set of naturals is an initial segment. -/
lemma q35 (S : Finset ℕ) (hS : ∀ x ∈ S, ∀ y ≤ x, y ∈ S) (x : ℕ) : x ∈ S ↔ x < S.card := by
  constructor
  · intro hx
    have : range (x + 1) ⊆ S := fun y hy => hS x hx y (by simp at hy; omega)
    have := card_le_card this
    simp at this; omega
  · intro hx
    by_contra hn
    have : S ⊆ range x := by
      intro y hy
      rw [mem_range]
      by_contra hy'
      exact hn (hS y hy x (by omega))
    have := card_le_card this
    simp at this; omega

lemma q36 (x : ℕ) (s : Multiset ℕ) :
    s.countP (fun y => x ≤ y) = s.count x + s.countP (fun y => x + 1 ≤ y) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    by_cases h1 : x ≤ a <;> by_cases h2 : x + 1 ≤ a <;> by_cases h3 : x = a <;>
      simp [h1, h2, h3] <;> omega

/-- A multiset of positive naturals is determined by the counts of its elements `≥ t`. -/
lemma q37 (s t : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (h : ∀ u, 1 ≤ u → s.countP (fun y => u ≤ y) = t.countP (fun y => u ≤ y)) : s = t := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Multiset.count_eq_zero.2 (fun h0 => by have := hs 0 h0; omega),
      Multiset.count_eq_zero.2 (fun h0 => by have := ht 0 h0; omega)]
  · have h1 := q36 x s
    have h2 := q36 x t
    rw [h x hx, h (x + 1) (by omega)] at h1
    omega

lemma q38 (n : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ n) :
    ∑ k ∈ range n, s.countP (fun x => k < x) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons, sum_add_distrib, Multiset.sum_cons]
    rw [ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
    have ha : a ≤ n := hs a (Multiset.mem_cons_self a s)
    have : ∑ k ∈ range n, (if k < a then 1 else 0) = a := by
      rw [← card_filter]
      have : (range n).filter (fun k => k < a) = range a := by
        ext k; simp; omega
      rw [this, card_range]
    rw [this]; ring

section onerow
variable (n : ℕ)

/-- The plane partitions of `n` with at most one row. -/
def S1 : Finset (Finset (ℕ × ℕ × ℕ)) := (PP n).filter (fun D => (1, 0, 0) ∉ D)

lemma q39 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : ∀ c ∈ D, c.1 = 0 := by
  rw [S1, mem_filter, q5] at hD
  rintro ⟨x, y, z⟩ hc
  by_contra hx
  exact hD.2 (q3 hD.1.2.1 hc (by simp at hx ⊢; omega) (zero_le _) (zero_le _))

/-- The height of column `j`. -/
def ht (D : Finset (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ := ((range n).filter (fun k => (0, j, k) ∈ D)).card

lemma q40 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ PP n) (j k : ℕ) :
    (0, j, k) ∈ D ↔ k < ht n D j := by
  have hd := (q5.1 hD).2.1
  have hb := (q5.1 hD).1
  rw [ht, ← q35]
  · simp only [mem_filter, mem_range]
    constructor
    · intro h; have := hb h; simp [box] at this; exact ⟨by omega, h⟩
    · exact fun h => h.2
  · intro x hx y hy
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, q3 hd hx.2 le_rfl le_rfl hy⟩

/-- The number of cells at height `k`. -/
def q41 (D : Finset (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((range n).filter (fun j => (0, j, k) ∈ D)).card

lemma q42 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ PP n) (j k : ℕ) :
    (0, j, k) ∈ D ↔ j < q41 n D k := by
  have hd := (q5.1 hD).2.1
  have hb := (q5.1 hD).1
  rw [q41, ← q35]
  · simp only [mem_filter, mem_range]
    constructor
    · intro h; have := hb h; simp [box] at this; exact ⟨by omega, h⟩
    · exact fun h => h.2
  · intro x hx y hy
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, q3 hd hx.2 le_rfl hy le_rfl⟩

/-- A one-row diagram is the image of its cells `(j, k)`. -/
lemma q43 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) :
    D.card = ∑ j ∈ Finset.range n, ht n D j := by
  have hrow := q39 n hD
  have hb := (q5.1 (mem_filter.1 hD).1).1
  have e : D = ((range n ×ˢ range n).filter (fun p => (0, p.1, p.2) ∈ D)).image
      (fun p => (0, p.1, p.2)) := by
    ext ⟨x, y, z⟩
    simp only [mem_image, mem_filter, mem_product, mem_range,
      Prod.exists]
    constructor
    · intro h
      have h0 := hrow _ h
      have := hb h
      simp only [box, mem_product, mem_range] at this
      simp only at h0
      subst h0
      exact ⟨y, z, ⟨⟨this.2.1, this.2.2⟩, h⟩, rfl⟩
    · rintro ⟨a, b, ⟨-, h⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact h
  have hc := congrArg card e
  rw [hc, Finset.card_image_of_injective _ (fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), card_filter,
    sum_product]
  apply sum_congr rfl
  intro j _
  rw [ht, card_filter]

lemma q44 (s : Multiset ℕ) : (s.filter (fun x => 0 < x)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : 0 < a
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.sum_cons, Multiset.sum_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ h, Multiset.sum_cons, ih]; simp at h; simp [h]

/-- The partition of column heights. -/
def q45 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : Nat.Partition n where
  parts := ((range n).val.map (ht n D)).filter (fun x => 0 < x)
  parts_pos := fun h => (Multiset.mem_filter.1 h).2
  parts_sum := by
    rw [q44, ← sum_eq_multiset_sum, ← q43 n hD]
    exact (q5.1 (mem_filter.1 hD).1).2.2

lemma q46 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) (u : ℕ) (hu : 1 ≤ u) :
    (q45 n hD).parts.countP (fun y => u ≤ y) =
      ((range n).filter (fun j => (0, j, u - 1) ∈ D)).card := by
  have hP := (mem_filter.1 hD).1
  simp only [q45]
  rw [Multiset.countP_filter, Multiset.countP_map, ← filter_val, ← card_def]
  congr 1
  apply filter_congr
  intro j _
  rw [q40 n hP]
  omega

lemma q47 (s : Multiset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x) : s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    by_cases hp : p a
    · rw [if_pos hp, if_pos (h a hp)]; omega
    · rw [if_neg hp]; split_ifs <;> omega

lemma q48 (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) : Multiset.card s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have := h a (Multiset.mem_cons_self a s)
    have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    omega

/-- The one-row diagram of a partition: cell `(0, j, k)` when more than `j` parts exceed `k`. -/
def q49 (p : Nat.Partition n) : Finset (ℕ × ℕ × ℕ) :=
  (box n).filter (fun c => c.1 = 0 ∧ c.2.1 < p.parts.countP (fun x => c.2.2 < x))

lemma q50 (p : Nat.Partition n) : ∀ x ∈ p.parts, x ≤ n := fun x hx => by
  rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hx

lemma q51 (p : Nat.Partition n) (k : ℕ) : p.parts.countP (fun x => k < x) ≤ n := by
  calc p.parts.countP (fun x => k < x) ≤ Multiset.card p.parts := Multiset.countP_le_card _ _
    _ ≤ p.parts.sum := q48 _ (fun x hx => p.parts_pos hx)
    _ = n := p.parts_sum

lemma q52 (p : Nat.Partition n) (j k : ℕ) (hk : k < n) :
    (0, j, k) ∈ q49 n p ↔ j < p.parts.countP (fun x => k < x) := by
  simp only [q49, box, mem_filter, mem_product, mem_range, true_and]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨by omega, by have := q51 n p k; omega, hk⟩, h⟩

lemma q53 (p : Nat.Partition n) : q49 n p ∈ S1 n := by
  rw [S1, mem_filter, q5]
  refine ⟨⟨filter_subset _ _, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, z⟩ hc
    simp only [q49, box, mem_filter, mem_product, mem_range] at hc
    obtain ⟨⟨hx, hy, hz⟩, rfl, hlt⟩ := hc
    refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_, fun _ => ?_⟩
    · simp only [q49, box, mem_filter, mem_product, mem_range]
      exact ⟨⟨hx, by omega, hz⟩, by simp, by omega⟩
    · simp only [q49, box, mem_filter, mem_product, mem_range]
      refine ⟨⟨hx, hy, by omega⟩, by simp, lt_of_lt_of_le hlt ?_⟩
      exact q47 _ _ _ (fun x hx => by omega)
  · -- the number of cells
    have e : q49 n p = ((range n ×ˢ range n).filter
        (fun q => q.1 < p.parts.countP (fun x => q.2 < x))).image (fun q => (0, q.1, q.2)) := by
      ext ⟨x, y, z⟩
      simp only [q49, box, mem_image, mem_filter, mem_product,
        mem_range, Prod.exists]
      constructor
      · rintro ⟨⟨-, hy, hz⟩, hx, h⟩
        exact ⟨y, z, ⟨⟨hy, hz⟩, h⟩, by rw [show x = 0 from hx]⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨⟨by omega, ha, hb⟩, rfl, h⟩
    rw [e, Finset.card_image_of_injective _ (fun q r h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), card_filter,
      sum_product_right]
    have : ∀ k ∈ range n, (∑ j ∈ range n,
        if (j, k).1 < p.parts.countP (fun x => (j, k).2 < x) then 1 else 0) =
        p.parts.countP (fun x => k < x) := by
      intro k _
      rw [← card_filter]
      have : (range n).filter (fun j => j < p.parts.countP (fun x => k < x)) =
          range (p.parts.countP (fun x => k < x)) := by
        ext j; simp only [mem_filter, mem_range]
        have := q51 n p k; omega
      simp only
      rw [this, card_range]
    rw [sum_congr rfl this, q38 n p.parts (q50 n p), p.parts_sum]
  · simp [q49]

lemma q54 (p : Nat.Partition n) : q45 n (q53 n p) = p := by
  apply Nat.Partition.ext
  apply q37 _ _ (fun x hx => (q45 n (q53 n p)).parts_pos hx) (fun x hx => p.parts_pos hx)
  intro u hu
  rw [q46 n _ u hu]
  rcases lt_or_ge (u - 1) n with h | h
  · have : (range n).filter (fun j => (0, j, u - 1) ∈ q49 n p) =
        range (p.parts.countP (fun x => u - 1 < x)) := by
      ext j
      simp only [mem_filter, mem_range]
      rw [q52 n p j (u - 1) h]
      have := q51 n p (u - 1); omega
    rw [this, card_range]
    congr 1; funext x; apply propext; omega
  · have h0 : (range n).filter (fun j => (0, j, u - 1) ∈ q49 n p) = ∅ := by
      apply filter_false_of_mem
      intro j _ hj
      simp only [q49, box, mem_filter, mem_product, mem_range] at hj
      omega
    rw [h0, card_empty]
    symm
    rw [Multiset.countP_eq_zero]
    intro x hx hux
    have := q50 n p x hx
    omega

lemma q55 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : q49 n (q45 n hD) = D := by
  have hP := (mem_filter.1 hD).1
  have hb := (q5.1 hP).1
  have hrow := q39 n hD
  ext ⟨x, y, z⟩
  constructor
  · intro h
    have h' := h
    simp only [q49, box, mem_filter, mem_product, mem_range] at h'
    obtain ⟨⟨-, -, hz⟩, rfl, hlt⟩ := h'
    have e : (q45 n hD).parts.countP (fun x => z < x) =
        (q45 n hD).parts.countP (fun x => z + 1 ≤ x) := by
      congr 1
    rw [e, q46 n hD (z + 1) (by omega), show z + 1 - 1 = z by omega] at hlt
    rw [q42 n hP]
    exact hlt
  · intro h
    have h0 : x = 0 := hrow _ h
    subst h0
    have hbx := hb h
    simp only [box, mem_product, mem_range] at hbx
    rw [q52 n _ y z hbx.2.2]
    have e : (q45 n hD).parts.countP (fun x => z < x) =
        (q45 n hD).parts.countP (fun x => z + 1 ≤ x) := by
      congr 1
    rw [e, q46 n hD (z + 1) (by omega), show z + 1 - 1 = z by omega]
    exact (q42 n hP y z).1 h

lemma q56 : (S1 n).card = Fintype.card (Nat.Partition n) := by
  rw [← Finset.card_univ]
  refine card_bij' (fun D hD => q45 n hD) (fun p _ => q49 n p) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro p _; exact q53 n p
  · intro D hD; exact q55 n hD
  · intro p _; exact q54 n p

end onerow

/-! ## The single column -/

/-- The column of height `n`. -/
def q57 (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (box n).filter (fun c => c.1 = 0 ∧ c.2.1 = 0)

lemma q58 (n : ℕ) :
    ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card = 1 := by
  rw [card_eq_one]
  refine ⟨q57 n, ?_⟩
  ext D
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hP, h1, h2⟩
    have hd := (q5.1 hP).2.1
    have hb := (q5.1 hP).1
    have hS : D ∈ S1 n := mem_filter.2 ⟨hP, h1⟩
    have hrow := q39 n hS
    have hcol : ∀ c ∈ D, c.2.1 = 0 := by
      rintro ⟨x, y, z⟩ hc
      by_contra hy
      have h0 : x = 0 := hrow _ hc
      subst h0
      exact h2 (q3 hd hc le_rfl (by simp at hy ⊢; omega) (zero_le _))
    have hht : ht n D 0 = n := by
      have hc := q43 n hS
      rw [(q5.1 hP).2.2] at hc
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [ht]
      have hsum : ∑ j ∈ range n, ht n D j = ht n D 0 := by
        apply sum_eq_single 0
        · intro j _ hj
          rw [ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ hk
          exact hj (hcol _ hk)
        · intro h; exact absurd (mem_range.2 hn) h
      omega
    ext ⟨x, y, z⟩
    simp only [q57, box, mem_filter, mem_product, mem_range]
    constructor
    · intro h
      have := hb h
      simp only [box, mem_product, mem_range] at this
      exact ⟨this, hrow _ h, hcol _ h⟩
    · rintro ⟨⟨-, -, hz⟩, hx, hy⟩
      obtain rfl : x = 0 := hx
      obtain rfl : y = 0 := hy
      rw [q40 n hP, hht]
      exact hz
  · rintro rfl
    refine ⟨q5.2 ⟨filter_subset _ _, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, y, z⟩ hc
      simp only [q57, box, mem_filter, mem_product, mem_range] at hc
      obtain ⟨⟨hx, hy, hz⟩, rfl, rfl⟩ := hc
      refine ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      simp only [q57, box, mem_filter, mem_product, mem_range]
      exact ⟨⟨hx, hy, by omega⟩, trivial, trivial⟩
    · have e : q57 n = (range n).image (fun k => (0, 0, k)) := by
        ext ⟨x, y, z⟩
        simp only [q57, box, mem_filter, mem_product, mem_range,
          mem_image]
        constructor
        · rintro ⟨⟨-, -, hz⟩, hx, hy⟩
          exact ⟨z, hz, by rw [show x = 0 from hx, show y = 0 from hy]⟩
        · rintro ⟨k, hk, he⟩
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          refine ⟨⟨?_, ?_, hk⟩, rfl, rfl⟩ <;> omega
      rw [e, Finset.card_image_of_injective _ (fun a b h => by
        simp only [Prod.mk.injEq] at h; exact h.2.2), card_range]
    · simp [q57]
    · simp [q57]

/-! ## Inclusion-exclusion and the count -/

lemma q59 {α : Type*} (s : Finset α) (A B : α → Prop) [DecidablePred A]
    [DecidablePred B] :
    (s.filter (fun x => A x ∧ B x)).card + (s.filter (fun x => ¬ A x)).card +
      (s.filter (fun x => ¬ B x)).card = s.card + (s.filter (fun x => ¬ A x ∧ ¬ B x)).card := by
  rw [card_filter, card_filter, card_filter, card_filter,
    card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

lemma q60 {σ} (hσ : q18 σ) (n : ℕ) (Q Q' : Finset (ℕ × ℕ × ℕ) → Prop)
    [DecidablePred Q] [DecidablePred Q'] (h : ∀ D, Q (D.image σ) ↔ Q' D) :
    ((PP n).filter Q).card = ((PP n).filter Q').card := by
  rw [hσ.q24 n Q]
  apply congrArg card
  apply filter_congr
  intro D _
  exact h D

lemma q61 (n : ℕ) (c : ℕ × ℕ × ℕ) :
    ((PP n).filter (fun D => c ∈ D)).card + ((PP n).filter (fun D => c ∉ D)).card =
      A000219 n := by
  rw [A000219]
  exact card_filter_add_card_filter_not _

theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    (a n : ℤ) = 3 * (2 * (A000219 n : ℤ) - A000990 n - 2 * A000041 n + 1) := by
  intro n _
  have m12 := q14 q15
  have m13 := q14 q16
  have m23 := q14 q17
  -- the six terms
  have tLi := q32 n Li (2, 0, 0) (fun D hD => q25 hD)
  have tLj := q32 n Lj (0, 2, 0) (fun D hD => q26 hD)
  have tLk := q32 n Lk (0, 0, 2) (fun D hD => q27 hD)
  have tHij := q33 n q6 (1, 0, 0) (0, 1, 0) (fun D hD => q28 hD)
  have tHik := q33 n q7 (1, 0, 0) (0, 0, 1) (fun D hD => q29 hD)
  have tHjk := q33 n q8 (0, 1, 0) (0, 0, 1) (fun D hD => q30 hD)
  -- lines
  have l1 := q61 n (2, 0, 0)
  have l2 : ((PP n).filter (fun D => (0, 2, 0) ∈ D)).card =
      ((PP n).filter (fun D => (2, 0, 0) ∈ D)).card :=
    q60 q19 n _ _ (fun D => by rw [m12]; rfl)
  have l3 : ((PP n).filter (fun D => (0, 0, 2) ∈ D)).card =
      ((PP n).filter (fun D => (2, 0, 0) ∈ D)).card :=
    q60 q20 n _ _ (fun D => by rw [m13]; rfl)
  have h990 := q34 n
  -- one row
  have p1 : ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card = A000041 n := q56 n
  have p2 : ((PP n).filter (fun D => (0, 1, 0) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card :=
    q60 q19 n _ _ (fun D => by rw [m12]; rfl)
  have p3 : ((PP n).filter (fun D => (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card :=
    q60 q20 n _ _ (fun D => by rw [m13]; rfl)
  -- columns
  have c1 := q58 n
  have c2 : ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card :=
    q60 q21 n _ _ (fun D => by rw [m23, m23]; rfl)
  have c3 : ((PP n).filter (fun D => (0, 1, 0) ∉ D ∧ (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card :=
    q60 q20 n _ _ (fun D => by rw [m13, m13]; exact and_comm)
  have i1 := q59 (PP n) (fun D => (1, 0, 0) ∈ D) (fun D => (0, 1, 0) ∈ D)
  have i2 := q59 (PP n) (fun D => (1, 0, 0) ∈ D) (fun D => (0, 0, 1) ∈ D)
  have i3 := q59 (PP n) (fun D => (0, 1, 0) ∈ D) (fun D => (0, 0, 1) ∈ D)
  rw [A000219] at l1
  have ha : a n = ((PP n).filter (fun D => Li ⊆ D)).card + ((PP n).filter (fun D => Lj ⊆ D)).card
      + ((PP n).filter (fun D => Lk ⊆ D)).card + ((PP n).filter (fun D => q6 ⊆ D)).card
      + ((PP n).filter (fun D => q7 ⊆ D)).card + ((PP n).filter (fun D => q8 ⊆ D)).card := by
    rw [q31, q10, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    ring
  rw [ha, A000219]
  push_cast
  omega

end OMA.S_oeis_a381265

theorem OMA.solution : type_of% @OMA.S_oeis_a381265.main :=
  OMA.S_oeis_a381265.main_proof
