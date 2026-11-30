import OMAStatements.S_oeis_a254007

-- Problem: A254007: Cardinality of the set of equivalence classes of the set X_n of finite integer
-- sequences {x_1 = 0, x_2, ..., x_n} satisfying |x_k - x_{k+1}| = 1, where two such sequences are
-- deemed equivalent if they are permutations of each other.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea. Record a walk from 0 by its numbers of visits c_j, its numbers of crossings g_j of
-- the edges {j, j+1} and its endpoint e. Then 2 c_j = g_{j-1} + g_j + [j = 0] + [j = e]; the
-- crossings are positive exactly on [min, max) and odd exactly between 0 and e. Conversely every
-- such crossing profile comes from a walk (reduce an edge by 2 or drop an outer edge, recurse,
-- and insert an excursion v, w, v; the base case is the straight walk from 0 to e). Given e,
-- the visit counts determine the crossings; two endpoints of the same multiset differ by an even
-- number, and the larger one can be moved down by 2 exactly when g_{e-2} >= 2. So each multiset
-- has exactly one minimal profile, with g_{e-2} <= 1. The minimal profiles are the edge lists
-- A ++ B ++ C (A, C even parts, B odd parts) in four families, by the position of e: their
-- generating function is S2 = X Od ODl EV^2 + Od EV + (1 + Ev) ODl EV, where EV, ODl count
-- compositions into even and odd parts and Ev = X^2/(1-X^2), Od = X/(1-X^2). Hence
-- Sum a(n) x^n = 1 + x S2, which equals Radcliffe's rational function.

namespace OMA.S_oeis_a254007

/-! ## Walks, listed backwards -/

/-- Adjacent integers. -/
def q100 (a b : ℤ) : Prop := a = b + 1 ∨ b = a + 1

/-- Consecutive entries of the list are adjacent. -/
def Ch : List ℤ → Prop
  | a :: b :: l => q100 a b ∧ Ch (b :: l)
  | _ => True

/-- The last entry of the list is 0. -/
def L0 : List ℤ → Prop
  | [a] => a = 0
  | _ :: b :: l => L0 (b :: l)
  | [] => False

/-- The number of steps of the list `r` that cross the edge between `j` and `j + 1`. -/
def cross : List ℤ → ℤ → ℕ
  | a :: b :: l, j => (if min a b = j then 1 else 0) + cross (b :: l) j
  | _, _ => 0

/-- The relation between the numbers of visits `c`, the numbers of crossings `g` and the
endpoint `e` of a walk from 0. -/
def q78 (c g : ℤ → ℕ) (e : ℤ) : Prop :=
  ∀ j, 2 * c j = g (j - 1) + g j + (if j = 0 then 1 else 0) + (if j = e then 1 else 0)

lemma q4 (a b : ℤ) (l : List ℤ) (j : ℤ) :
    cross (a :: b :: l) j = (if min a b = j then 1 else 0) + cross (b :: l) j := rfl

lemma q17 (a j : ℤ) : cross [a] j = 0 := rfl

lemma q21 (a b : ℤ) (l : List ℤ) : Ch (a :: b :: l) ↔ q100 a b ∧ Ch (b :: l) := Iff.rfl

lemma q22 (a b : ℤ) (l : List ℤ) : L0 (a :: b :: l) ↔ L0 (b :: l) := Iff.rfl

lemma q42 (a b : ℤ) (h : q100 a b) : (min a b = a ∧ b = a + 1) ∨ (min a b = b ∧ a = b + 1) := by
  rcases h with h | h <;> subst h <;> simp

/-- The walk relation. -/
lemma q44 : ∀ (r : List ℤ) (e : ℤ), L0 (e :: r) → Ch (e :: r) →
    q78 (fun j => (e :: r).count j) (cross (e :: r)) e
  | [], e, h, _ => by
    simp only [L0] at h; subst h
    intro j
    simp only [q17, List.count_singleton']
    split_ifs <;> omega
  | b :: l, a, h, hc => by
    have ih := q44 l b h hc.2
    intro j
    have := ih j
    simp only [List.count_cons, q4, beq_iff_eq] at this ⊢
    rcases q42 a b hc.1 with ⟨hm, hb⟩ | ⟨hm, ha⟩
    · rw [hm]; subst hb; split_ifs at this ⊢ <;> omega
    · rw [hm]; subst ha; split_ifs at this ⊢ <;> omega

/-- A crossed edge has both its ends on the walk. -/
lemma q13 : ∀ (r : List ℤ) (j : ℤ), Ch r → 1 ≤ cross r j → j ∈ r ∧ j + 1 ∈ r
  | [], _, _, h => by simp [cross] at h
  | [a], _, _, h => by simp [cross] at h
  | a :: b :: l, j, hc, h => by
    rw [q4] at h
    by_cases hm : min a b = j
    · rcases q42 a b hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h2; rw [h1] at hm; subst hm; simp
      · subst h2; rw [h1] at hm; subst hm; simp
    · rw [if_neg hm, zero_add] at h
      obtain ⟨h1, h2⟩ := q13 (b :: l) j hc.2 h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- Every edge between two visited points is crossed. -/
lemma q9 : ∀ (r : List ℤ) (x y j : ℤ), Ch r → x ∈ r → y ∈ r →
    ((x ≤ j ∧ j < y) ∨ (y ≤ j ∧ j < x)) → 1 ≤ cross r j
  | [], _, _, _, _, hx, _, _ => by simp at hx
  | [a], x, y, j, _, hx, hy, h => by
    simp at hx hy; subst hx; subst hy; omega
  | a :: b :: l, x, y, j, hc, hx, hy, h => by
    rw [q4]
    have hm := q42 a b hc.1
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · omega
    · by_cases hm' : min x b = j
      · rw [if_pos hm']; omega
      · have := q9 (b :: l) b y j hc.2 List.mem_cons_self hy' (by omega)
        omega
    · by_cases hm' : min y b = j
      · rw [if_pos hm']; omega
      · have := q9 (b :: l) x b j hc.2 hx' List.mem_cons_self (by omega)
        omega
    · have := q9 (b :: l) x y j hc.2 hx' hy' h
      omega

/-- The total number of crossings is the number of steps. -/
lemma q37 : ∀ (r : List ℤ) (lo hi : ℤ), Ch r → (∀ x ∈ r, lo ≤ x ∧ x ≤ hi) →
    ∑ j ∈ Finset.Ico lo hi, cross r j = r.length - 1
  | [], _, _, _, _ => by simp [cross]
  | [a], _, _, _, _ => by simp [cross]
  | a :: b :: l, lo, hi, hc, hb => by
    simp only [q4, Finset.sum_add_distrib]
    rw [q37 (b :: l) lo hi hc.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    have ha := hb a List.mem_cons_self
    have hbb := hb b (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [Finset.sum_ite_eq]
    have : min a b ∈ Finset.Ico lo hi := by
      rw [Finset.mem_Ico]; rcases q42 a b hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [if_pos this]
    simp only [List.length_cons]
    omega

lemma q52 (s t : List ℤ) (v : ℤ) : Ch (s ++ v :: t) ↔ Ch (s ++ [v]) ∧ Ch (v :: t) := by
  induction s with
  | nil => simp [Ch]
  | cons a s ih =>
    cases s with
    | nil => simp [Ch]
    | cons b s =>
      simp only [List.cons_append, q21] at ih ⊢
      rw [ih]; tauto

lemma q53 (s t : List ℤ) (v : ℤ) : L0 (s ++ v :: t) ↔ L0 (v :: t) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases s with
    | nil => simp [L0]
    | cons b s => simp only [List.cons_append, q22] at ih ⊢; exact ih

/-- The crossings of `s ++ v :: t` split at `v`. -/
lemma q35 (s t : List ℤ) (v j : ℤ) :
    cross (s ++ v :: t) j = cross (s ++ [v]) j + cross (v :: t) j := by
  induction s with
  | nil => simp [cross]
  | cons a s ih =>
    cases s with
    | nil => simp [q4, q17]
    | cons b s =>
      simp only [List.cons_append, q4] at ih ⊢
      rw [ih]; ring

/-- Inserting an excursion `v, w, v` at a visit of `v`. -/
lemma q30 (e : ℤ) (r : List ℤ) (v w : ℤ) (hc : Ch (e :: r)) (hl : L0 (e :: r))
    (hv : v ∈ e :: r) (hvw : q100 v w) :
    ∃ r' : List ℤ, Ch (e :: r') ∧ L0 (e :: r') ∧
      ∀ j, cross (e :: r') j = cross (e :: r) j + if min v w = j then 2 else 0 := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hv
  have hwv : q100 w v := by rcases hvw with h | h <;> [right; left] <;> omega
  have key : ∃ r' : List ℤ, e :: r' = s ++ v :: w :: v :: t := by
    cases s with
    | nil => simp at hst; exact ⟨w :: v :: t, by simp [hst]⟩
    | cons x s => simp at hst; exact ⟨s ++ v :: w :: v :: t, by simp [hst]⟩
  obtain ⟨r', hr'⟩ := key
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [hr', q52]
    rw [hst, q52] at hc
    exact ⟨hc.1, hvw, hwv, hc.2⟩
  · rw [hr', q53]
    rw [hst, q53] at hl
    exact hl
  · intro j
    rw [hr', hst, q35 s (w :: v :: t) v j, q35 s t v j, q4,
      q4, min_comm w v]
    split_ifs <;> ring

/-! ## The straight walks from 0 -/

/-- The straight walk from 0 to `k`, backwards. -/
def q19 : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => ((k + 1 : ℕ) : ℤ) :: q19 k

/-- The straight walk from 0 to `-k`, backwards. -/
def q18 : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => -((k + 1 : ℕ) : ℤ) :: q18 k

lemma q39 : ∀ k : ℕ, ∃ t, q19 k = (k : ℤ) :: t ∧ L0 (q19 k) ∧ Ch (q19 k) ∧
    ∀ j, cross (q19 k) j = if 0 ≤ j ∧ j < k then 1 else 0
  | 0 => ⟨[], rfl, rfl, trivial, fun j => by
      simp only [q19, q17]; split_ifs <;> omega⟩
  | k + 1 => by
    obtain ⟨t, h1, h2, h3, h4⟩ := q39 k
    refine ⟨q19 k, rfl, ?_, ?_, fun j => ?_⟩
    · show L0 (((k + 1 : ℕ) : ℤ) :: q19 k); rw [h1, q22, ← h1]; exact h2
    · show Ch (((k + 1 : ℕ) : ℤ) :: q19 k)
      rw [h1, q21, ← h1]; exact ⟨Or.inl (by push_cast; ring), h3⟩
    · show cross (((k + 1 : ℕ) : ℤ) :: q19 k) j = _
      rw [h1, q4, ← h1, h4]
      push_cast
      split_ifs <;> simp_all <;> omega

lemma q40 : ∀ k : ℕ, ∃ t, q18 k = (-(k : ℤ)) :: t ∧ L0 (q18 k) ∧ Ch (q18 k) ∧
    ∀ j, cross (q18 k) j = if -(k : ℤ) ≤ j ∧ j < 0 then 1 else 0
  | 0 => ⟨[], by simp [q18], rfl, trivial, fun j => by
      simp only [q18, q17]; split_ifs <;> omega⟩
  | k + 1 => by
    obtain ⟨t, h1, h2, h3, h4⟩ := q40 k
    refine ⟨q18 k, rfl, ?_, ?_, fun j => ?_⟩
    · show L0 (-((k + 1 : ℕ) : ℤ) :: q18 k); rw [h1, q22, ← h1]; exact h2
    · show Ch (-((k + 1 : ℕ) : ℤ) :: q18 k)
      rw [h1, q21, ← h1]; exact ⟨Or.inr (by push_cast; ring), h3⟩
    · show cross (-((k + 1 : ℕ) : ℤ) :: q18 k) j = _
      rw [h1, q4, ← h1, h4]
      push_cast
      split_ifs <;> simp_all <;> omega

/-! ## Every valid crossing profile comes from a walk -/

lemma q25 : ∀ l : List ℤ, L0 l → (0 : ℤ) ∈ l
  | [], h => by simp [L0] at h
  | [a], h => by simp [L0] at h; simp [h]
  | _ :: b :: l, h => List.mem_cons_of_mem _ (q25 (b :: l) h)

lemma q87 (m M : ℤ) (h : m < M) : Finset.Ico m M = insert m (Finset.Ico (m + 1) M) := by
  ext x; simp; omega

lemma q54 (m M : ℤ) (h : m < M) :
    Finset.Ico m M = insert (M - 1) (Finset.Ico m (M - 1)) := by
  ext x; simp; omega

theorem q97 : ∀ (T : ℕ) (g : ℤ → ℕ) (e m M : ℤ),
    (∑ j ∈ Finset.Ico m M, g j) = T → m ≤ 0 → 0 ≤ M → m ≤ e → e ≤ M →
    (∀ j, 1 ≤ g j ↔ m ≤ j ∧ j < M) →
    (∀ j, m ≤ j → j < M → (Odd (g j) ↔ (min 0 e ≤ j ∧ j < max 0 e))) →
    ∃ r, L0 (e :: r) ∧ Ch (e :: r) ∧ ∀ j, cross (e :: r) j = g j := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro g e m M hT hm0 hM0 hme heM hsupp hpar
  by_cases ha : ∃ j, m ≤ j ∧ j < M ∧ 3 ≤ g j
  · -- reduce an edge crossed at least three times
    obtain ⟨j, hj1, hj2, hj3⟩ := ha
    set g' : ℤ → ℕ := fun i => if i = j then g j - 2 else g i with hg'
    have hgg : ∀ i, g i = g' i + if i = j then 2 else 0 := by
      intro i; simp only [hg']; split_ifs with h <;> [subst h; skip] <;> omega
    have hT' : (∑ i ∈ Finset.Ico m M, g' i) + 2 = T := by
      rw [← hT, Finset.sum_congr rfl (fun i _ => hgg i), Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp [hj1, hj2]
    obtain ⟨r, h1, h2, h3⟩ := ih _ (by omega) g' e m M rfl hm0 hM0 hme heM
      (fun i => by
        rw [← hsupp i]; simp only [hg']; split_ifs with h <;> [subst h; skip] <;> omega)
      (fun i hi1 hi2 => by
        rw [← hpar i hi1 hi2]; simp only [hg']; split_ifs with h
        · subst h
          obtain ⟨k, hk⟩ : ∃ k, g i = k + 2 := ⟨g i - 2, by omega⟩
          rw [hk, Nat.add_sub_cancel]
          constructor
          · intro ⟨a, ha⟩; exact ⟨a + 1, by omega⟩
          · intro ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
        · rfl)
    have hv : j ∈ e :: r := (q13 (e :: r) j h2 (by rw [h3]; simp [hg']; omega)).1
    obtain ⟨r', h1', h2', h3'⟩ := q30 e r j (j + 1) h2 h1 hv (Or.inr rfl)
    refine ⟨r', h2', h1', fun i => ?_⟩
    rw [h3', h3, hgg i]
    simp only [min_eq_left (le_add_of_nonneg_right zero_le_one)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · push Not at ha
    have hle : ∀ j, g j ≤ 2 := by
      intro j
      by_cases h : m ≤ j ∧ j < M
      · have := ha j h.1 h.2; omega
      · have : ¬ 1 ≤ g j := fun h' => h ((hsupp j).1 h'); omega
    by_cases hb : m < min 0 e
    · -- drop the leftmost edge
      have hmM : m < M := by omega
      have hgm : g m = 2 := by
        have h1 := (hsupp m).2 ⟨le_refl _, hmM⟩
        have h2 : ¬ Odd (g m) := fun h => by have := (hpar m le_rfl hmM).1 h; omega
        have h3 := hle m
        rw [Nat.not_odd_iff_even] at h2
        obtain ⟨k, hk⟩ := h2; omega
      set g' : ℤ → ℕ := fun i => if i = m then 0 else g i with hg'
      have hT' : (∑ i ∈ Finset.Ico (m + 1) M, g' i) + 2 = T := by
        rw [← hT, q87 m M hmM, Finset.sum_insert (by simp), hgm, add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hg']; rw [if_neg]; simp at hi; omega
      obtain ⟨r, h1, h2, h3⟩ := ih _ (by omega) g' e (m + 1) M rfl (by omega) hM0 (by omega) heM
        (fun i => by
          simp only [hg']; split_ifs with h
          · subst h; simp
          · rw [hsupp i]; omega)
        (fun i hi1 hi2 => by
          simp only [hg']; rw [if_neg (by omega)]; exact hpar i (by omega) hi2)
      have hv : m + 1 ∈ e :: r := by
        by_cases h : m + 1 < M
        · exact (q13 (e :: r) (m + 1) h2 (by
            rw [h3]; simp only [hg']; rw [if_neg (by omega)]; exact (hsupp _).2 ⟨by omega, h⟩)).1
        · have : m + 1 = 0 := by omega
          rw [this]; exact q25 _ h1
      obtain ⟨r', h1', h2', h3'⟩ := q30 e r (m + 1) m h2 h1 hv (Or.inl rfl)
      refine ⟨r', h2', h1', fun i => ?_⟩
      rw [h3', h3]
      simp only [hg', min_eq_right (le_add_of_nonneg_right zero_le_one)]
      by_cases h : i = m
      · subst h; simp [hgm]
      · simp [h, Ne.symm h]
    · have hm : m = min 0 e := by omega
      by_cases hc : max 0 e < M
      · -- drop the rightmost edge
        have hmM : m < M := by omega
        have hgM : g (M - 1) = 2 := by
          have h1 := (hsupp (M - 1)).2 ⟨by omega, by omega⟩
          have h2 : ¬ Odd (g (M - 1)) := fun h => by
            have := (hpar (M - 1) (by omega) (by omega)).1 h; omega
          have h3 := hle (M - 1)
          rw [Nat.not_odd_iff_even] at h2
          obtain ⟨k, hk⟩ := h2; omega
        set g' : ℤ → ℕ := fun i => if i = M - 1 then 0 else g i with hg'
        have hT' : (∑ i ∈ Finset.Ico m (M - 1), g' i) + 2 = T := by
          rw [← hT, q54 m M hmM, Finset.sum_insert (by simp), hgM, add_comm]
          congr 1
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [hg']; rw [if_neg]; simp at hi; omega
        obtain ⟨r, h1, h2, h3⟩ := ih _ (by omega) g' e m (M - 1) rfl hm0 (by omega) hme (by omega)
          (fun i => by
            simp only [hg']; split_ifs with h
            · subst h; simp
            · rw [hsupp i]; omega)
          (fun i hi1 hi2 => by
            simp only [hg']; rw [if_neg (by omega)]; exact hpar i hi1 (by omega))
        have hv : M - 1 ∈ e :: r := by
          by_cases h : m < M - 1
          · have := (q13 (e :: r) (M - 1 - 1) h2 (by
              rw [h3]; simp only [hg']; rw [if_neg (by omega)]
              exact (hsupp _).2 ⟨by omega, by omega⟩)).2
            simpa using this
          · have : M - 1 = 0 := by omega
            rw [this]; exact q25 _ h1
        obtain ⟨r', h1', h2', h3'⟩ := q30 e r (M - 1) M h2 h1 hv (Or.inr (by ring))
        refine ⟨r', h2', h1', fun i => ?_⟩
        rw [h3', h3]
        simp only [hg', min_eq_left (show M - 1 ≤ M by omega)]
        by_cases h : i = M - 1
        · subst h; simp [hgM]
        · simp [h, Ne.symm h]
      · -- the straight walk
        have hM : M = max 0 e := by omega
        have hg1 : ∀ j, g j = if min 0 e ≤ j ∧ j < max 0 e then 1 else 0 := by
          intro j
          split_ifs with h
          · have h1 := (hsupp j).2 ⟨by omega, by omega⟩
            have h2 := (hpar j (by omega) (by omega)).2 h
            have h3 := hle j
            obtain ⟨k, hk⟩ := h2; omega
          · have : ¬ 1 ≤ g j := fun h' => h (by have := (hsupp j).1 h'; omega)
            omega
        rcases le_or_gt 0 e with he | he
        · obtain ⟨t, h1, h2, h3, h4⟩ := q39 e.toNat
          rw [show ((e.toNat : ℕ) : ℤ) = e by omega] at h1 h4
          refine ⟨t, h1 ▸ h2, h1 ▸ h3, fun j => ?_⟩
          rw [← h1, h4, hg1]
          simp only [min_eq_left he, max_eq_right he]
        · obtain ⟨t, h1, h2, h3, h4⟩ := q40 (-e).toNat
          rw [show (((-e).toNat : ℕ) : ℤ) = -e by omega, neg_neg] at h1 h4
          refine ⟨t, h1 ▸ h2, h1 ▸ h3, fun j => ?_⟩
          rw [← h1, h4, hg1]
          simp only [min_eq_right he.le, max_eq_left he.le]

/-! ## Crossing profiles of a multiset -/

/-- A crossing profile: positive exactly on the edges `[m, M)`, with `m ≤ 0, e ≤ M`. -/
def q96 (g : ℤ → ℕ) (e m M : ℤ) : Prop :=
  m ≤ 0 ∧ 0 ≤ M ∧ m ≤ e ∧ e ≤ M ∧ ∀ j, 1 ≤ g j ↔ m ≤ j ∧ j < M

/-- Given the endpoint, the visit counts determine the crossings. -/
lemma q70 (c g g' : ℤ → ℕ) (e b : ℤ) (h : q78 c g e) (h' : q78 c g' e)
    (hb : ∀ j, j < b → g j = 0 ∧ g' j = 0) : g = g' := by
  have key : ∀ k : ℕ, g (b - 1 + k) = g' (b - 1 + k) := by
    intro k
    induction k with
    | zero => have := hb (b - 1) (by omega); simp [this.1, this.2]
    | succ k ih =>
      have h1 := h (b - 1 + ((k + 1 : ℕ) : ℤ))
      have h2 := h' (b - 1 + ((k + 1 : ℕ) : ℤ))
      rw [show b - 1 + ((k + 1 : ℕ) : ℤ) - 1 = b - 1 + k by push_cast; ring, ih] at h1
      rw [show b - 1 + ((k + 1 : ℕ) : ℤ) - 1 = b - 1 + k by push_cast; ring] at h2
      omega
  funext j
  by_cases hj : j < b
  · rw [(hb j hj).1, (hb j hj).2]
  · have := key (j - (b - 1)).toNat
    rwa [show b - 1 + ((j - (b - 1)).toNat : ℤ) = j by omega] at this

/-- The parity of the crossings: odd exactly between 0 and the endpoint. -/
lemma q71 (c g : ℤ → ℕ) (e m M : ℤ) (h : q78 c g e) (hv : q96 g e m M) :
    ∀ j, g j % 2 = if min 0 e ≤ j ∧ j < max 0 e then 1 else 0 := by
  obtain ⟨hm0, hM0, hme, heM, hs⟩ := hv
  have low : ∀ j, j < m → g j = 0 := fun j hj => by
    by_contra hne; have := (hs j).1 (by omega); omega
  have key : ∀ k : ℕ, g (m - 1 + k) % 2 = if min 0 e ≤ m - 1 + k ∧ m - 1 + k < max 0 e then 1 else 0 := by
    intro k
    induction k with
    | zero => rw [low _ (by omega)]; split_ifs <;> omega
    | succ k ih =>
      have h1 := h (m - 1 + ((k + 1 : ℕ) : ℤ))
      rw [show m - 1 + ((k + 1 : ℕ) : ℤ) - 1 = m - 1 + k by push_cast; ring] at h1
      push_cast at h1 ih ⊢
      split_ifs at h1 ih ⊢ <;> omega
  intro j
  by_cases hj : j < m
  · rw [low j hj]; split_ifs <;> omega
  · have := key (j - (m - 1)).toNat
    rwa [show m - 1 + ((j - (m - 1)).toNat : ℤ) = j by omega] at this

/-- The visit counts of a profile are positive exactly on `[m, M]`. -/
lemma q23 (c g : ℤ → ℕ) (e m M : ℤ) (h : q78 c g e) (hv : q96 g e m M) :
    ∀ j, 1 ≤ c j ↔ m ≤ j ∧ j ≤ M := by
  obtain ⟨hm0, hM0, hme, heM, hs⟩ := hv
  intro j
  have hj := h j
  have a1 := hs j
  have a2 := hs (j - 1)
  constructor
  · intro hc
    by_contra hn
    have : g j = 0 := by by_contra h'; have := a1.1 (by omega); omega
    have : g (j - 1) = 0 := by by_contra h'; have := a2.1 (by omega); omega
    split_ifs at hj <;> omega
  · intro hj'
    by_cases hjM : j < M
    · have := a1.2 ⟨hj'.1, hjM⟩; omega
    · by_cases hjm : m < j
      · have := a2.2 ⟨by omega, by omega⟩; omega
      · have : j = 0 := by omega
        subst this; simp at hj; omega

/-- Two endpoints of the same visit counts. -/
lemma q79 (c g g' : ℤ → ℕ) (e e' b B : ℤ) (h : q78 c g e) (h' : q78 c g' e') (hee : e < e')
    (hb : ∀ j, j < b → g j = 0 ∧ g' j = 0) (hB : ∀ j, B ≤ j → g j = 0 ∧ g' j = 0) :
    (∃ k : ℕ, e' = e + 2 * (k + 1)) ∧ g' (e' - 2) = g (e' - 2) + 1 := by
  set d : ℤ → ℤ := fun j => (g' j : ℤ) - g j with hd
  have hrec : ∀ j, d (j - 1) + d j = (if j = e then 1 else 0) - (if j = e' then 1 else 0) := by
    intro j; have h1 := h j; have h2 := h' j; simp only [hd]; split_ifs at h1 h2 ⊢ <;> omega
  have hlow : ∀ k : ℕ, b - 1 + k < e → d (b - 1 + k) = 0 := by
    intro k
    induction k with
    | zero => intro _; have := hb (b - 1) (by omega); simp [hd, this.1, this.2]
    | succ k ih =>
      intro hk
      have := hrec (b - 1 + ((k + 1 : ℕ) : ℤ))
      rw [show b - 1 + ((k + 1 : ℕ) : ℤ) - 1 = b - 1 + k by push_cast; ring,
        ih (by push_cast at hk ⊢; omega)] at this
      push_cast at this hk ⊢
      split_ifs at this <;> omega
  have hd0 : d (e - 1) = 0 := by
    by_cases hbe : b - 1 ≤ e - 1
    · have := hlow (e - 1 - (b - 1)).toNat (by omega)
      rwa [show b - 1 + ((e - 1 - (b - 1)).toNat : ℤ) = e - 1 by omega] at this
    · have := hb (e - 1) (by omega); simp [hd, this.1, this.2]
  have hmid : ∀ k : ℕ, e + k < e' → d (e + k) = (-1) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have := hrec e
      simp only [Nat.cast_zero, add_zero, pow_zero] at this ⊢
      rw [hd0] at this; split_ifs at this <;> omega
    | succ k ih =>
      intro hk
      have := hrec (e + ((k + 1 : ℕ) : ℤ))
      rw [show e + ((k + 1 : ℕ) : ℤ) - 1 = e + k by push_cast; ring,
        ih (by push_cast at hk ⊢; omega)] at this
      rw [pow_succ]
      push_cast at this hk ⊢
      split_ifs at this <;> omega
  have hhigh : ∀ k : ℕ, d (e' + k) = (-1) ^ k * d e' := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrec (e' + ((k + 1 : ℕ) : ℤ))
      rw [show e' + ((k + 1 : ℕ) : ℤ) - 1 = e' + k by push_cast; ring, ih] at this
      rw [pow_succ]
      push_cast at this ⊢
      split_ifs at this <;> first | omega | linarith
  set n0 := (e' - 1 - e).toNat with hn0
  have hlast : d (e' - 1) = (-1) ^ n0 := by
    have := hmid n0 (by omega)
    rwa [show e + (n0 : ℤ) = e' - 1 by omega] at this
  have hde' : d e' = -(-1) ^ n0 - 1 := by
    have := hrec e'
    rw [hlast, if_neg (by omega), if_pos rfl] at this
    linarith
  have hzero : d e' = 0 := by
    by_contra hne
    have hk := hhigh ((B - e').toNat + 1)
    have := hB (e' + ((B - e').toNat + 1 : ℕ)) (by push_cast; omega)
    have hz : d (e' + (((B - e').toNat + 1 : ℕ) : ℤ)) = 0 := by
      simp only [hd]; rw [this.1, this.2]; simp
    rw [hz] at hk
    rcases neg_one_pow_eq_or ℤ ((B - e').toNat + 1) with h1 | h1 <;> rw [h1] at hk <;>
      [exact hne (by linarith); exact hne (by linarith)]
  have hodd : Odd n0 := by
    rw [hzero] at hde'
    rcases Nat.even_or_odd n0 with h1 | h1
    · rw [h1.neg_one_pow] at hde'; omega
    · exact h1
  obtain ⟨k, hk⟩ := hodd
  refine ⟨⟨k, by omega⟩, ?_⟩
  have := hmid (2 * k) (by omega)
  rw [show e + ((2 * k : ℕ) : ℤ) = e' - 2 by push_cast; omega, pow_mul] at this
  simp only [hd] at this
  norm_num at this
  omega

/-- Moving the endpoint down by two. -/
lemma q86 (c g : ℤ → ℕ) (e : ℤ) (h : q78 c g e) (h1 : 1 ≤ g (e - 2)) :
    q78 c (fun i => if i = e - 2 then g i - 1 else if i = e - 1 then g i + 1 else g i) (e - 2) := by
  intro j
  have hj := h j
  simp only
  split_ifs at hj ⊢ <;> first | omega | (subst_vars; omega) | skip
  all_goals (simp_all; omega)

/-- Every profile shifts down to a minimal one with the same visit counts and total. -/
lemma q72 (c : ℤ → ℕ) (m M : ℤ) : ∀ (K : ℕ) (g : ℤ → ℕ) (e : ℤ), (e - m).toNat = K →
    q78 c g e → q96 g e m M →
    ∃ g' e', q78 c g' e' ∧ q96 g' e' m M ∧ g' (e' - 2) ≤ 1 ∧
      ∑ j ∈ Finset.Ico m M, g' j = ∑ j ∈ Finset.Ico m M, g j := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro g e hK h hv
  by_cases hmin : g (e - 2) ≤ 1
  · exact ⟨g, e, h, hv, hmin, rfl⟩
  · obtain ⟨hm0, hM0, hme, heM, hs⟩ := hv
    have hr := (hs (e - 2)).1 (by omega)
    obtain ⟨g', e', h1, h2, h3, h4⟩ :=
      ih (e - 2 - m).toNat (by omega) _ (e - 2) rfl (q86 c g e h (by omega)) (by
        refine ⟨hm0, hM0, by omega, by omega, fun j => ?_⟩
        simp only
        split_ifs with h1 h2
        · subst h1; constructor <;> intro _ <;> omega
        · subst h2; constructor
          · intro _; omega
          · intro _; omega
        · exact hs j)
    refine ⟨g', e', h1, h2, h3, ?_⟩
    rw [h4]
    have key : ∀ i, (if i = e - 2 then g i - 1 else if i = e - 1 then g i + 1 else g i) +
        (if i = e - 2 then 1 else 0) = g i + (if i = e - 1 then 1 else 0) := by
      intro i
      by_cases h1 : i = e - 2
      · subst h1; rw [if_pos rfl, if_pos rfl, if_neg (by omega)]; omega
      · by_cases h2 : i = e - 1
        · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl]
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    have hsum := Finset.sum_congr (s₁ := Finset.Ico m M) rfl (fun i _ => key i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (by simp; omega), if_pos (by simp; omega)] at hsum
    omega

/-- The minimal profile is unique. -/
lemma q73 (c g g' : ℤ → ℕ) (e e' m M m' M' : ℤ) (h : q78 c g e) (hv : q96 g e m M)
    (hmin : g (e - 2) ≤ 1) (h' : q78 c g' e') (hv' : q96 g' e' m' M') (hmin' : g' (e' - 2) ≤ 1) :
    e = e' ∧ g = g' := by
  have s1 := q23 c g e m M h hv
  have s2 := q23 c g' e' m' M' h' hv'
  have hmm : m = m' := by
    have a := (s1 m).2 ⟨le_rfl, by have := hv.2.2.2.1; have := hv.2.2.1; omega⟩
    have b := (s2 m').2 ⟨le_rfl, by have := hv'.2.2.2.1; have := hv'.2.2.1; omega⟩
    have := (s2 m).1 a; have := (s1 m').1 b; omega
  have hMM : M = M' := by
    have a := (s1 M).2 ⟨by have := hv.2.2.2.1; have := hv.2.2.1; omega, le_rfl⟩
    have b := (s2 M').2 ⟨by have := hv'.2.2.2.1; have := hv'.2.2.1; omega, le_rfl⟩
    have := (s2 M).1 a; have := (s1 M').1 b; omega
  subst hmm hMM
  have hb : ∀ j, j < m → g j = 0 ∧ g' j = 0 := fun j hj => by
    constructor
    · by_contra hn; have := (hv.2.2.2.2 j).1 (by omega); omega
    · by_contra hn; have := (hv'.2.2.2.2 j).1 (by omega); omega
  have hB : ∀ j, M ≤ j → g j = 0 ∧ g' j = 0 := fun j hj => by
    constructor
    · by_contra hn; have := (hv.2.2.2.2 j).1 (by omega); omega
    · by_contra hn; have := (hv'.2.2.2.2 j).1 (by omega); omega
  have hee : e = e' := by
    rcases lt_trichotomy e e' with hlt | heq | hgt
    · obtain ⟨⟨k, hk⟩, h2⟩ := q79 c g g' e e' m M h h' hlt hb hB
      have := (hv.2.2.2.2 (e' - 2)).2 ⟨by have := hv.2.2.1; omega, by have := hv'.2.2.2.1; omega⟩
      omega
    · exact heq
    · obtain ⟨⟨k, hk⟩, h2⟩ := q79 c g' g e' e m M h' h hgt
        (fun j hj => (hb j hj).symm) (fun j hj => (hB j hj).symm)
      have := (hv'.2.2.2.2 (e - 2)).2 ⟨by have := hv'.2.2.1; omega, by have := hv.2.2.2.1; omega⟩
      omega
  subst hee
  exact ⟨rfl, q70 c g g' e m h h' hb⟩

/-! ## Lists with prescribed parts -/

/-- The lists of positive parts satisfying `P` with sum `s`. -/
def parts (P : ℕ → Prop) [DecidablePred P] : ℕ → Finset (List ℕ)
  | s => if s = 0 then {[]} else
      (Finset.range s).attach.biUnion (fun k =>
        if P (s - k.1) then (parts P k.1).image (fun l => (s - k.1) :: l) else ∅)
decreasing_by exact Finset.mem_range.1 k.2

lemma q45 (P : ℕ → Prop) [DecidablePred P] : parts P 0 = {[]} := by
  rw [parts]; simp

lemma q7 (P : ℕ → Prop) [DecidablePred P] :
    ∀ (s : ℕ) (l : List ℕ), l ∈ parts P s ↔ (∀ a ∈ l, 1 ≤ a ∧ P a) ∧ l.sum = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro l
  rw [parts]
  split_ifs with hs
  · subst hs
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => rfl
      | cons a l => have := (h1 a List.mem_cons_self).1; simp at h2; omega
  · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨k, hk⟩, hmem⟩
      dsimp only at hmem
      have hk' := Finset.mem_range.1 hk
      split_ifs at hmem with hP
      · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hmem
        rw [ih k hk'] at hl'
        refine ⟨?_, by rw [List.sum_cons, hl'.2]; omega⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨by omega, hP⟩
        · exact hl'.1 a ha
      · simp at hmem
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h2; omega
      | cons a l =>
        have ha := h1 a List.mem_cons_self
        simp only [List.sum_cons] at h2
        refine ⟨⟨l.sum, Finset.mem_range.2 (by omega)⟩, ?_⟩
        simp only
        rw [if_pos (by rw [show s - l.sum = a by omega]; exact ha.2)]
        refine Finset.mem_image.2 ⟨l, (ih l.sum (by omega) l).2 ⟨fun b hb => h1 b
          (List.mem_cons_of_mem _ hb), rfl⟩, by rw [show s - l.sum = a by omega]⟩

lemma q74 (P : ℕ → Prop) [DecidablePred P] (s : ℕ) (hs : s ≠ 0) :
    (parts P s).card = ∑ k ∈ Finset.range s, if P (s - k) then (parts P k).card else 0 := by
  rw [parts, if_neg hs, Finset.card_biUnion]
  · rw [← Finset.sum_attach (Finset.range s)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs
    · exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    · rfl
  · intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    split_ifs at hl hl' <;> simp at hl hl'
    obtain ⟨l1, -, rfl⟩ := hl
    obtain ⟨l2, h2, h3⟩ := hl'
    have hk := Finset.mem_range.1 k.2
    have hk' := Finset.mem_range.1 k'.2
    have : s - k.1 = s - k'.1 := (List.cons.inj h3).1.symm
    exact hkk' (Subtype.ext (by omega))

open PowerSeries in
/-- The generating function of the lists with parts in `P`. -/
noncomputable def q88 (P : ℕ → Prop) [DecidablePred P] : PowerSeries ℚ :=
  mk fun s => ((parts P s).card : ℚ)

open PowerSeries in
/-- The indicator series of the allowed parts. -/
noncomputable def q69 (P : ℕ → Prop) [DecidablePred P] : PowerSeries ℚ :=
  mk fun a => if 1 ≤ a ∧ P a then 1 else 0

open PowerSeries in
lemma q89 (P : ℕ → Prop) [DecidablePred P] : q88 P * (1 - q69 P) = 1 := by
  ext s
  have key : coeff s (q88 P * q69 P) = if s = 0 then 0 else ((parts P s).card : ℚ) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    have h0 : ¬ (1 ≤ 0 ∧ P 0) := fun h => by omega
    simp only [q88, q69, coeff_mk, Nat.sub_self, h0, if_false, mul_zero, add_zero]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [if_neg hs, q74 P s hs]; push_cast
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_range.1 hk
      by_cases hP : P (s - k)
      · rw [if_pos ⟨by omega, hP⟩, if_pos hP]; ring
      · rw [if_neg (fun h => hP h.2), if_neg hP]; simp
  rw [mul_sub, mul_one, map_sub, key, coeff_one]
  simp only [q88, coeff_mk]
  split_ifs with hs
  · subst hs; simp [q45]
  · simp

/-! ## The four families of minimal profiles -/

/-- Lists of even parts. -/
noncomputable abbrev q20 := parts (fun a => Even a)
/-- Lists of odd parts. -/
noncomputable abbrev q116 := parts (fun a => Odd a)
/-- The empty list only. -/
def U (s : ℕ) : Finset (List ℕ) := if s = 0 then {[]} else ∅
/-- At most one even part. -/
def E1 (s : ℕ) : Finset (List ℕ) := if s = 0 then {[]} else if Even s then {[s]} else ∅
/-- Exactly one odd part. -/
def O1 (s : ℕ) : Finset (List ℕ) := if Odd s then {[s]} else ∅
/-- Nonempty lists of odd parts. -/
noncomputable def OP (s : ℕ) : Finset (List ℕ) := if s = 0 then ∅ else q116 s
/-- Lists of odd parts ending in `1, o`. -/
noncomputable def BL (s : ℕ) : Finset (List ℕ) :=
  if s = 0 then ∅ else
    (Finset.HasAntidiagonal.antidiagonal (s - 1)).biUnion
      (fun p => if Odd p.2 then (q116 p.1).image (fun B => B ++ [1, p.2]) else ∅)

/-- Triples of lists from three families, graded by total sum. -/
def q10 (F G H : ℕ → Finset (List ℕ)) (N : ℕ) :
    Finset ((_ : ℕ × ℕ) × (_ : ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) :=
  (Finset.HasAntidiagonal.antidiagonal N).sigma
    (fun p => (Finset.HasAntidiagonal.antidiagonal p.2).sigma (fun q => F p.1 ×ˢ (G q.1 ×ˢ H q.2)))

open PowerSeries in
/-- The generating function of a graded family of lists. -/
noncomputable def gf (F : ℕ → Finset (List ℕ)) : PowerSeries ℚ := mk fun s => ((F s).card : ℚ)

open PowerSeries in
lemma q26 (F G H : ℕ → Finset (List ℕ)) (N : ℕ) :
    ((q10 F G H N).card : ℚ) = coeff N (gf F * (gf G * gf H)) := by
  rw [q10, Finset.card_sigma, coeff_mul]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.card_sigma, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [gf, coeff_mk, Finset.card_product]
  push_cast; ring

/-- A profile: the list of crossings from the leftmost edge, the leftmost point and the
endpoint. -/
abbrev Pr := List ℕ × ℤ × ℤ

/-- Profiles ending at or right of 0. -/
def q8 (x : (_ : ℕ × ℕ) × (_ : ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) : Pr :=
  (x.2.2.1 ++ x.2.2.2.1 ++ x.2.2.2.2, -(x.2.2.1.length : ℤ), (x.2.2.2.1.length : ℤ))

/-- Profiles ending left of 0. -/
def q38 (x : (_ : ℕ × ℕ) × (_ : ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) : Pr :=
  (x.2.2.1 ++ x.2.2.2.1 ++ x.2.2.2.2, -((x.2.2.1.length + x.2.2.2.1.length : ℕ) : ℤ),
    -(x.2.2.2.1.length : ℤ))

/-- The minimal profiles with `N` crossings. -/
noncomputable def q12 (N : ℕ) : Finset Pr :=
  (q10 q20 BL q20 N).image q8 ∪ (q10 U O1 q20 N).image q8 ∪
    (q10 E1 U q20 N).image q8 ∪ (q10 E1 OP q20 N).image q38

/-! Membership in the families. -/

lemma q55 (s : ℕ) (l : List ℕ) : l ∈ U s ↔ l = [] ∧ s = 0 := by
  unfold U; split_ifs with h <;> simp [h]

lemma q31 (s : ℕ) (l : List ℕ) : l ∈ E1 s ↔ (l = [] ∧ s = 0) ∨ (l = [s] ∧ Even s ∧ s ≠ 0) := by
  unfold E1
  by_cases h : s = 0
  · simp [h]
  · by_cases h' : Even s
    · simp [h, h']
    · simp [h, h']

lemma q57 (s : ℕ) (l : List ℕ) : l ∈ O1 s ↔ l = [s] ∧ Odd s := by
  unfold O1; split_ifs with h <;> simp [h]

lemma q58 (s : ℕ) (l : List ℕ) : l ∈ OP s ↔ l ≠ [] ∧ (∀ a ∈ l, 1 ≤ a ∧ Odd a) ∧ l.sum = s := by
  unfold OP
  split_ifs with h
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h1, h2, h3⟩
    cases l with
    | nil => exact h1 rfl
    | cons a l => have := (h2 a List.mem_cons_self).1; simp at h3; omega
  · rw [q7]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨?_, h1, h2⟩; rintro rfl; simp at h2; omega
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

lemma q59 (s : ℕ) (l : List ℕ) : l ∈ BL s ↔
    ∃ B o, l = B ++ [1, o] ∧ (∀ a ∈ B, 1 ≤ a ∧ Odd a) ∧ Odd o ∧ B.sum + 1 + o = s := by
  unfold BL
  split_ifs with h
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro B o _ _ _ hs; omega
  · simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨b, o⟩, hbo, hl⟩
      split_ifs at hl with ho
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hl
        rw [q7] at hB
        exact ⟨B, o, rfl, hB.1, ho, by simp at hbo; omega⟩
      · simp at hl
    · rintro ⟨B, o, rfl, h1, h2, h3⟩
      refine ⟨⟨B.sum, o⟩, by simp; omega, ?_⟩
      simp only [if_pos h2]
      exact Finset.mem_image.2 ⟨B, (q7 _ _ _).2 ⟨h1, rfl⟩, rfl⟩

open PowerSeries in
lemma q51 (s : ℕ) :
    ((BL s).card : ℚ) = coeff s (X * (q88 (fun a => Odd a) * q69 (fun a => Odd a))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [BL]
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_mul, BL, if_neg (by omega), Nat.add_sub_cancel, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [q88, q69, coeff_mk]
      split_ifs with h1 h2 h2
      · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; ring
      · exact absurd h1 (fun h => h2 ⟨by obtain ⟨k, hk⟩ := h1; omega, h1⟩)
      · exact absurd h2.2 h1
      · simp
    · intro p hp p' hp' hpp'
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      split_ifs at hl hl' <;> simp at hl hl'
      obtain ⟨B, hB, rfl⟩ := hl
      obtain ⟨B', hB', h⟩ := hl'
      have h2 := List.append_inj' h (by simp)
      simp at h2
      obtain ⟨rfl, ho⟩ := h2
      rw [q7] at hB
      apply hpp'
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hp)
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hp')
      ext <;> omega

/-! ## Counting the minimal profiles -/

lemma q14 {s : ℕ} {l : List ℕ} (h : l ∈ q20 s) : l.sum = s := ((q7 _ s l).1 h).2
lemma sum_odL {s : ℕ} {l : List ℕ} (h : l ∈ q116 s) : l.sum = s := ((q7 _ s l).1 h).2
lemma q80 {s : ℕ} {l : List ℕ} (h : l ∈ U s) : l.sum = s := by
  obtain ⟨rfl, rfl⟩ := (q55 s l).1 h; rfl
lemma q60 {s : ℕ} {l : List ℕ} (h : l ∈ E1 s) : l.sum = s := by
  rcases (q31 s l).1 h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> simp
lemma q90 {s : ℕ} {l : List ℕ} (h : l ∈ O1 s) : l.sum = s := by
  obtain ⟨rfl, -⟩ := (q57 s l).1 h; simp
lemma q91 {s : ℕ} {l : List ℕ} (h : l ∈ OP s) : l.sum = s := ((q58 s l).1 h).2.2
lemma q92 {s : ℕ} {l : List ℕ} (h : l ∈ BL s) : l.sum = s := by
  obtain ⟨B, o, rfl, -, -, h⟩ := (q59 s l).1 h; simp; omega

lemma q11 {F G H : ℕ → Finset (List ℕ)} {N : ℕ} {x} (h : x ∈ q10 F G H N) :
    x.1.1 + x.1.2 = N ∧ x.2.1.1 + x.2.1.2 = x.1.2 ∧ x.2.2.1 ∈ F x.1.1 ∧ x.2.2.2.1 ∈ G x.2.1.1 ∧
      x.2.2.2.2 ∈ H x.2.1.2 := by
  simp only [q10, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
    Finset.mem_product] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma q93 {x y : (_ : ℕ × ℕ) × (_ : ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, l⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩, l'⟩ := y
  simp only at h1 h2 h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  subst h3; rfl

lemma q63 {F G H : ℕ → Finset (List ℕ)} {N : ℕ}
    (hF : ∀ s l, l ∈ F s → l.sum = s) (hG : ∀ s l, l ∈ G s → l.sum = s)
    (hH : ∀ s l, l ∈ H s → l.sum = s) {x y} (hx : x ∈ q10 F G H N) (hy : y ∈ q10 F G H N)
    (hA : x.2.2.1 = y.2.2.1) (hB : x.2.2.2.1 = y.2.2.2.1) (hC : x.2.2.2.2 = y.2.2.2.2) : x = y := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := q11 hx
  obtain ⟨b1, b2, b3, b4, b5⟩ := q11 hy
  have e1 := hF _ _ a3; have e2 := hG _ _ a4; have e3 := hH _ _ a5
  have f1 := hF _ _ b3; have f2 := hG _ _ b4; have f3 := hH _ _ b5
  rw [hA] at e1; rw [hB] at e2; rw [hC] at e3
  have q2 : x.2.1 = y.2.1 := Prod.ext (by omega) (by omega)
  have q1 : x.1 = y.1 := Prod.ext (by omega) (by omega)
  exact q93 q1 q2 (Prod.ext hA (Prod.ext hB hC))

lemma q64 {A B C A' B' C' : List ℕ} (h : A ++ B ++ C = A' ++ B' ++ C')
    (hA : A.length = A'.length) (hB : B.length = B'.length) : A = A' ∧ B = B' ∧ C = C' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hA, hB])
  obtain ⟨h3, h4⟩ := List.append_inj h1 hA
  exact ⟨h3, h4, h2⟩

lemma q32 {F G H : ℕ → Finset (List ℕ)} {N : ℕ}
    (hF : ∀ s l, l ∈ F s → l.sum = s) (hG : ∀ s l, l ∈ G s → l.sum = s)
    (hH : ∀ s l, l ∈ H s → l.sum = s) : Set.InjOn q8 (q10 F G H N : Set _) := by
  intro x hx y hy hxy
  simp only [q8, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2, h3⟩ := hxy
  obtain ⟨e1, e2, e3⟩ := q64 h1 (by omega) (by omega)
  exact q63 hF hG hH hx hy e1 e2 e3

lemma q75 {F G H : ℕ → Finset (List ℕ)} {N : ℕ}
    (hF : ∀ s l, l ∈ F s → l.sum = s) (hG : ∀ s l, l ∈ G s → l.sum = s)
    (hH : ∀ s l, l ∈ H s → l.sum = s) : Set.InjOn q38 (q10 F G H N : Set _) := by
  intro x hx y hy hxy
  simp only [q38, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2, h3⟩ := hxy
  obtain ⟨e1, e2, e3⟩ := q64 h1 (by omega) (by omega)
  exact q63 hF hG hH hx hy e1 e2 e3

lemma q103 {s : ℕ} {l : List ℕ} (h : l ∈ BL s) : 2 ≤ l.length := by
  obtain ⟨B, o, rfl, -⟩ := (q59 s l).1 h; simp

lemma q104 {N : ℕ} {p : Pr} (h : p ∈ (q10 q20 BL q20 N).image q8) : 2 ≤ p.2.2 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  have := q103 (q11 hx).2.2.2.1
  simp only [q8]; omega

lemma q105 {N : ℕ} {p : Pr} (h : p ∈ (q10 U O1 q20 N).image q8) : p.2.2 = 1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  have := ((q57 _ _).1 (q11 hx).2.2.2.1).1
  simp only [q8, this]; simp

lemma q110 {N : ℕ} {p : Pr} (h : p ∈ (q10 E1 U q20 N).image q8) : p.2.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  have := ((q55 _ _).1 (q11 hx).2.2.2.1).1
  simp only [q8, this]; simp

lemma q117 {N : ℕ} {p : Pr} (h : p ∈ (q10 E1 OP q20 N).image q38) : p.2.2 ≤ -1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  have := List.length_pos_iff.2 ((q58 _ _).1 (q11 hx).2.2.2.1).1
  simp only [q38]; omega

lemma q61 (N : ℕ) : (q12 N).card = (q10 q20 BL q20 N).card +
    (q10 U O1 q20 N).card + (q10 E1 U q20 N).card + (q10 E1 OP q20 N).card := by
  have d1 : Disjoint ((q10 q20 BL q20 N).image q8) ((q10 U O1 q20 N).image q8) :=
    Finset.disjoint_left.2 (fun p h0 h1 => by have := q104 h0; have := q105 h1; omega)
  have d2 : Disjoint ((q10 q20 BL q20 N).image q8 ∪ (q10 U O1 q20 N).image q8)
      ((q10 E1 U q20 N).image q8) :=
    Finset.disjoint_left.2 (fun p h01 h2 => by
      have := q110 h2
      rcases Finset.mem_union.1 h01 with h | h
      · have := q104 h; omega
      · have := q105 h; omega)
  have d3 : Disjoint ((q10 q20 BL q20 N).image q8 ∪ (q10 U O1 q20 N).image q8 ∪
      (q10 E1 U q20 N).image q8) ((q10 E1 OP q20 N).image q38) :=
    Finset.disjoint_left.2 (fun p h012 h3 => by
      have := q117 h3
      rcases Finset.mem_union.1 h012 with h | h
      · rcases Finset.mem_union.1 h with h | h
        · have := q104 h; omega
        · have := q105 h; omega
      · have := q110 h; omega)
  rw [q12, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injOn (q32 (fun _ _ => q14) (fun _ _ => q92)
      (fun _ _ => q14)),
    Finset.card_image_of_injOn (q32 (fun _ _ => q80) (fun _ _ => q90)
      (fun _ _ => q14)),
    Finset.card_image_of_injOn (q32 (fun _ _ => q60) (fun _ _ => q80)
      (fun _ _ => q14)),
    Finset.card_image_of_injOn (q75 (fun _ _ => q60) (fun _ _ => q91)
      (fun _ _ => q14))]

open PowerSeries

lemma q118 : gf U = 1 := by
  ext s; simp only [gf, coeff_mk, coeff_one, U]; split_ifs <;> simp

lemma q111 : gf E1 = 1 + q69 (fun a => Even a) := by
  ext s; simp only [gf, q69, coeff_mk, map_add, coeff_one, E1]
  by_cases h : s = 0
  · subst h; simp
  · by_cases h' : Even s
    · simp [h, h'] <;> omega
    · simp [h, h']

lemma q112 : gf O1 = q69 (fun a => Odd a) := by
  ext s; simp only [gf, q69, coeff_mk, O1]
  by_cases h : Odd s
  · rw [if_pos h, if_pos ⟨by obtain ⟨k, hk⟩ := h; omega, h⟩]; simp
  · rw [if_neg h, if_neg (fun h' => h h'.2)]; simp

lemma q113 : gf OP = q88 (fun a => Odd a) - 1 := by
  ext s; simp only [gf, q88, coeff_mk, map_sub, coeff_one, OP]
  by_cases h : s = 0
  · subst h; simp [q45]
  · simp [h]

lemma q114 : gf BL = X * (q88 (fun a => Odd a) * q69 (fun a => Odd a)) := by
  ext s; rw [gf, coeff_mk, q51]

lemma q94 : q69 (fun a => Even a) * (1 - X ^ 2) = X ^ 2 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow]
  simp only [q69, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases k with _ | _ | k
    · subst hk; simp
    · subst hk; norm_num
    · have h1 : (1 ≤ n ∧ Even n) := ⟨by omega, ⟨k + 2, hk⟩⟩
      have h2 : 2 ≤ n := by omega
      have h3 : (1 ≤ n - 2 ∧ Even (n - 2)) := ⟨by omega, ⟨k + 1, by omega⟩⟩
      rw [if_pos h1, if_pos h2, if_pos h3, if_neg (show ¬ n = 2 by omega)]; simp
  · have h1 : ¬ (1 ≤ n ∧ Even n) := fun h => by obtain ⟨j, hj⟩ := h.2; omega
    rw [if_neg h1, if_neg (show ¬ n = 2 by omega)]
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_neg (show ¬ (1 ≤ n - 2 ∧ Even (n - 2)) from
        fun h => by obtain ⟨j, hj⟩ := h.2; omega)]; simp
    · rw [if_neg h2]; simp

lemma q98 : q69 (fun a => Odd a) * (1 - X ^ 2) = X := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X]
  simp only [q69, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : ¬ (1 ≤ n ∧ Odd n) := fun h => by obtain ⟨j, hj⟩ := h.2; omega
    rw [if_neg h1]
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_neg (show ¬ (1 ≤ n - 2 ∧ Odd (n - 2)) from
        fun h => by obtain ⟨j, hj⟩ := h.2; omega), if_neg (show ¬ n = 1 by omega)]; simp
    · rw [if_neg h2, if_neg (show ¬ n = 1 by omega)]; simp
  · have h1 : 1 ≤ n ∧ Odd n := ⟨by omega, ⟨k, hk⟩⟩
    rw [if_pos h1]
    rcases k with _ | k
    · subst hk; simp
    · have h2 : 2 ≤ n := by omega
      rw [if_pos h2, if_pos (show 1 ≤ n - 2 ∧ Odd (n - 2) from ⟨by omega, ⟨k, by omega⟩⟩),
        if_neg (show ¬ n = 1 by omega)]; simp

/-- The generating function of the minimal profiles. -/
noncomputable def S2 : PowerSeries ℚ :=
  gf q20 * (gf BL * gf q20) + gf U * (gf O1 * gf q20) + gf E1 * (gf U * gf q20) +
    gf E1 * (gf OP * gf q20)

lemma q33 (N : ℕ) : ((q12 N).card : ℚ) = coeff N S2 := by
  rw [q61]; push_cast
  rw [q26, q26, q26, q26, S2]
  simp only [map_add]

lemma q65 : (1 - X - X ^ 2) * (1 - 2 * X ^ 2) ^ 2 * (1 + X * S2) =
    ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X - X ^ 2) : PowerSeries ℚ) := by
  set EV := q88 (fun a => Even a)
  set ODl := q88 (fun a => Odd a)
  set Ev := q69 (fun a => Even a)
  set Od := q69 (fun a => Odd a)
  have h1 : EV * (1 - Ev) = 1 := q89 _
  have h2 : ODl * (1 - Od) = 1 := q89 _
  have h3 : Ev * (1 - X ^ 2) = X ^ 2 := q94
  have h4 : Od * (1 - X ^ 2) = X := q98
  have ha : EV * (1 - 2 * X ^ 2) = 1 - X ^ 2 := by linear_combination (1 - X ^ 2) * h1 + EV * h3
  have hb : ODl * (1 - X - X ^ 2) = 1 - X ^ 2 := by linear_combination (1 - X ^ 2) * h2 + ODl * h4
  have hS : S2 = X * Od * ODl * EV ^ 2 + Od * EV + (1 + Ev) * ODl * EV := by
    rw [S2, q114, q118, q111, q112, q113, show gf q20 = EV from rfl]; ring
  rw [hS]
  linear_combination
    X * (X * Od * (EV * (1 - 2 * X ^ 2)) ^ 2 + (1 + Ev) * (1 - 2 * X ^ 2) * (EV * (1 - 2 * X ^ 2))) * hb +
    X * (X * Od * (1 - X ^ 2) * (EV * (1 - 2 * X ^ 2) + (1 - X ^ 2)) +
      Od * (1 - X - X ^ 2) * (1 - 2 * X ^ 2) + (1 + Ev) * (1 - 2 * X ^ 2) * (1 - X ^ 2)) * ha +
    X * (X * (1 - X ^ 2) ^ 2 + (1 - 2 * X ^ 2) * (1 - X - X ^ 2)) * h4 +
    X * (1 - 2 * X ^ 2) * (1 - X ^ 2) * h3

/-! ## Profiles as functions on the edges -/

/-- The crossings of a profile, as a function on the edges. -/
def q27 (p : Pr) (j : ℤ) : ℕ := if p.2.1 ≤ j then p.1.getD (j - p.2.1).toNat 0 else 0

/-- The values of `g` on the edges `[a, b)`. -/
def q3 (g : ℤ → ℕ) (a b : ℤ) : List ℕ :=
  (List.range (b - a).toNat).map (fun i : ℕ => g (a + (i : ℤ)))

lemma q5 (g : ℤ → ℕ) (a b : ℤ) : (q3 g a b).length = (b - a).toNat := by
  simp [q3]

lemma q41 (g : ℤ → ℕ) (a b : ℤ) (i : ℕ) (h : i < (b - a).toNat) :
    (q3 g a b).getD i 0 = g (a + i) := by
  rw [List.getD_eq_getElem _ _ (by rw [q5]; exact h)]
  simp [q3]

lemma q6 (g : ℤ → ℕ) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    q3 g a c = q3 g a b ++ q3 g b c := by
  apply List.ext_getElem
  · simp [q5]; omega
  · intro i h1 h2
    rw [List.getElem_append]
    simp only [q3, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    split_ifs with h
    · rfl
    · congr 1; omega

lemma q15 (g : ℤ → ℕ) (a : ℤ) : q3 g a (a + 1) = [g a] := by
  simp [q3]

lemma q24 (g : ℤ → ℕ) (a : ℤ) : q3 g a a = [] := by simp [q3]

lemma q46 {g : ℤ → ℕ} {a b : ℤ} {x : ℕ} (h : x ∈ q3 g a b) :
    ∃ j, a ≤ j ∧ j < b ∧ g j = x := by
  simp only [q3, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨a + i, by omega, by omega, rfl⟩

lemma q47 (g : ℤ → ℕ) (a : ℤ) : ∀ k : ℕ,
    (q3 g a (a + k)).sum = ∑ j ∈ Finset.Ico a (a + k), g j
  | 0 => by simp [q24]
  | k + 1 => by
    rw [q6 g a (a + k) (a + (k + 1 : ℕ)) (by omega) (by omega), List.sum_append,
      q47 g a k, show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring, q15,
      q54 a (a + k + 1) (by omega), Finset.sum_insert (by simp)]
    simp only [List.sum_singleton, add_sub_cancel_right]; ring

lemma q106 (g : ℤ → ℕ) (e m M : ℤ) (hmM : m ≤ M) (hz : ∀ j, (j < m ∨ M ≤ j) → g j = 0) :
    q27 (q3 g m M, m, e) = g := by
  funext j
  simp only [q27]
  split_ifs with h
  · by_cases hj : j < M
    · rw [q41 _ _ _ _ (by omega)]; congr 1; omega
    · rw [List.getD_eq_default _ _ (by rw [q5]; omega), hz j (Or.inr (by omega))]
  · rw [hz j (Or.inl (by omega))]

lemma q34 (p : Pr) : q3 (q27 p) p.2.1 (p.2.1 + p.1.length) = p.1 := by
  apply List.ext_getElem
  · simp [q5]
  · intro i h1 h2
    have := q41 (q27 p) p.2.1 (p.2.1 + p.1.length) i (by rw [q5] at h1; exact h1)
    rw [List.getD_eq_getElem _ _ h1] at this
    rw [this, q27, if_pos (by omega), List.getD_eq_getElem _ _ (by omega)]
    try (congr 1; omega)

/-- The decoded properties of a minimal profile. -/
def MV (N : ℕ) (p : Pr) : Prop :=
  q96 (q27 p) p.2.2 p.2.1 (p.2.1 + p.1.length) ∧
  (∀ j, p.2.1 ≤ j → j < p.2.1 + p.1.length →
    (Odd (q27 p j) ↔ (min 0 p.2.2 ≤ j ∧ j < max 0 p.2.2))) ∧
  q27 p (p.2.2 - 2) ≤ 1 ∧ p.1.sum = N

lemma q101 (A B C : List ℕ) (i : ℕ) : (A ++ B ++ C).getD i 0 =
    if i < A.length then A.getD i 0 else if i < A.length + B.length then B.getD (i - A.length) 0
    else C.getD (i - A.length - B.length) 0 := by
  rw [List.append_assoc]
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    try (congr 1; omega)

lemma q48 {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- A profile `A ++ B ++ C` with the odd block `B` between `m + |A|` and `m + |A| + |B|`. -/
lemma q43 (A B C : List ℕ) (m e : ℤ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ Even a) (hB : ∀ b ∈ B, 1 ≤ b ∧ Odd b) (hC : ∀ c ∈ C, 1 ≤ c ∧ Even c)
    (hm0 : m ≤ 0) (hlo : min 0 e = m + A.length) (hhi : max 0 e = m + A.length + B.length) :
    q96 (q27 (A ++ B ++ C, m, e)) e m (m + (A ++ B ++ C).length) ∧
    (∀ j, m ≤ j → j < m + (A ++ B ++ C).length →
      (Odd (q27 (A ++ B ++ C, m, e) j) ↔ (min 0 e ≤ j ∧ j < max 0 e))) := by
  have hlen : (A ++ B ++ C).length = A.length + B.length + C.length := by
    simp only [List.length_append]
  have key : ∀ j, m ≤ j → j < m + (A ++ B ++ C).length →
      (1 ≤ q27 (A ++ B ++ C, m, e) j) ∧
      (Odd (q27 (A ++ B ++ C, m, e) j) ↔ (min 0 e ≤ j ∧ j < max 0 e)) := by
    intro j h1 h2
    simp only [q27, if_pos h1, q101]
    rw [hlen] at h2
    split_ifs with i1 i2
    · have := hA _ (q48 i1)
      refine ⟨this.1, ?_⟩
      constructor
      · intro ho; exact absurd ho (Nat.not_odd_iff_even.2 this.2)
      · intro h; omega
    · have := hB _ (q48 (l := B) (i := (j - m).toNat - A.length) (by omega))
      exact ⟨this.1, ⟨fun _ => by omega, fun _ => this.2⟩⟩
    · have := hC _ (q48 (l := C) (i := (j - m).toNat - A.length - B.length) (by omega))
      refine ⟨this.1, ?_⟩
      constructor
      · intro ho; exact absurd ho (Nat.not_odd_iff_even.2 this.2)
      · intro h; omega
  refine ⟨?_, fun j h1 h2 => (key j h1 h2).2⟩
  have hlen' : ((A ++ B ++ C).length : ℤ) = A.length + B.length + C.length := by
    rw [hlen]; push_cast; ring
  refine ⟨hm0, ?_, ?_, ?_, fun j => ?_⟩
  · rw [hlen']; omega
  · omega
  · rw [hlen']; omega
  constructor
  · intro h
    by_contra hn
    have : q27 (A ++ B ++ C, m, e) j = 0 := by
      simp only [q27]
      split_ifs with h'
      · exact List.getD_eq_default _ _ (by omega)
      · rfl
    omega
  · intro h; exact (key j h.1 h.2).1

lemma q36 {s : ℕ} {l : List ℕ} (h : l ∈ q20 s) : ∀ a ∈ l, 1 ≤ a ∧ Even a :=
  ((q7 _ s l).1 h).1

lemma all_odL {s : ℕ} {l : List ℕ} (h : l ∈ q116 s) : ∀ a ∈ l, 1 ≤ a ∧ Odd a :=
  ((q7 _ s l).1 h).1

lemma q28 (N : ℕ) (p : Pr) (h : p ∈ q12 N) : MV N p := by
  simp only [q12, Finset.mem_union, Finset.mem_image] at h
  rcases h with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · obtain ⟨t1, t2, tA, tB, tC⟩ := q11 hx
    obtain ⟨B', o, hB, hB', ho, hsB⟩ := (q59 _ _).1 tB
    have hBodd : ∀ b ∈ x.2.2.2.1, 1 ≤ b ∧ Odd b := by
      rw [hB]; intro b hb
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hb
      rcases hb with hb | hb | hb | hb
      · exact hB' b hb
      · subst hb; exact ⟨le_rfl, odd_one⟩
      · subst hb; exact ⟨by obtain ⟨k, hk⟩ := ho; omega, ho⟩
      · exact absurd hb (by simp)
    have hlenB : x.2.2.2.1.length = B'.length + 2 := by rw [hB]; simp
    obtain ⟨v1, v2⟩ := q43 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (-(x.2.2.1.length : ℤ))
      (x.2.2.2.1.length : ℤ) (q36 tA) hBodd (q36 tC) (by omega)
      (by rw [min_eq_left (by omega)]; omega) (by rw [max_eq_right (by omega)]; omega)
    refine ⟨v1, v2, ?_, ?_⟩
    · show q27 (q8 x) ((q8 x).2.2 - 2) ≤ 1
      unfold q27
      rw [if_pos (show (q8 x).2.1 ≤ (q8 x).2.2 - 2 by simp only [q8]; omega)]
      simp only [q8]
      rw [q101, if_neg (show ¬ (((x.2.2.2.1.length : ℤ) - 2 - -(x.2.2.1.length : ℤ)).toNat <
          x.2.2.1.length) by omega),
        if_pos (show ((x.2.2.2.1.length : ℤ) - 2 - -(x.2.2.1.length : ℤ)).toNat <
          x.2.2.1.length + x.2.2.2.1.length by omega)]
      rw [show ((x.2.2.2.1.length : ℤ) - 2 - -(x.2.2.1.length : ℤ)).toNat - x.2.2.1.length =
        B'.length by omega, hB, List.getD_append_right _ _ _ _ le_rfl]
      simp
    · simp only [q8, List.sum_append, q14 tA, q92 tB, q14 tC]; omega
  · obtain ⟨t1, t2, tA, tB, tC⟩ := q11 hx
    obtain ⟨hA0, -⟩ := (q55 _ _).1 tA
    obtain ⟨hB1, ho⟩ := (q57 _ _).1 tB
    have hBodd : ∀ b ∈ x.2.2.2.1, 1 ≤ b ∧ Odd b := by
      rw [hB1]; intro b hb; simp at hb; subst hb; exact ⟨by obtain ⟨k, hk⟩ := ho; omega, ho⟩
    obtain ⟨v1, v2⟩ := q43 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (-(x.2.2.1.length : ℤ))
      (x.2.2.2.1.length : ℤ) (by rw [hA0]; simp) hBodd (q36 tC) (by omega)
      (by rw [min_eq_left (by omega)]; omega) (by rw [max_eq_right (by omega)]; omega)
    refine ⟨v1, v2, ?_, ?_⟩
    · show q27 (q8 x) ((q8 x).2.2 - 2) ≤ 1
      unfold q27
      rw [if_neg (show ¬ ((q8 x).2.1 ≤ (q8 x).2.2 - 2) by simp only [q8, hA0, hB1]; simp)]
      omega
    · simp only [q8, List.sum_append, q80 tA, q90 tB, q14 tC]; omega
  · obtain ⟨t1, t2, tA, tB, tC⟩ := q11 hx
    obtain ⟨hB0, -⟩ := (q55 _ _).1 tB
    have hAe : ∀ a ∈ x.2.2.1, 1 ≤ a ∧ Even a := by
      intro a ha
      rcases (q31 _ _).1 tA with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
      · rw [h1] at ha; simp at ha
      · rw [h1] at ha; simp at ha; subst ha; exact ⟨by omega, h2⟩
    have hAl : x.2.2.1.length ≤ 1 := by
      rcases (q31 _ _).1 tA with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp
    obtain ⟨v1, v2⟩ := q43 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (-(x.2.2.1.length : ℤ))
      (x.2.2.2.1.length : ℤ) hAe (by rw [hB0]; simp) (q36 tC) (by omega)
      (by rw [min_eq_left (by omega)]; omega) (by rw [max_eq_right (by omega)]; omega)
    refine ⟨v1, v2, ?_, ?_⟩
    · show q27 (q8 x) ((q8 x).2.2 - 2) ≤ 1
      unfold q27
      rw [if_neg (show ¬ ((q8 x).2.1 ≤ (q8 x).2.2 - 2) by simp only [q8, hB0]; simp; omega)]
      omega
    · simp only [q8, List.sum_append, q60 tA, q80 tB, q14 tC]; omega
  · obtain ⟨t1, t2, tA, tB, tC⟩ := q11 hx
    obtain ⟨hBne, hBo, -⟩ := (q58 _ _).1 tB
    have hBl := List.length_pos_iff.2 hBne
    have hAe : ∀ a ∈ x.2.2.1, 1 ≤ a ∧ Even a := by
      intro a ha
      rcases (q31 _ _).1 tA with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
      · rw [h1] at ha; simp at ha
      · rw [h1] at ha; simp at ha; subst ha; exact ⟨by omega, h2⟩
    have hAl : x.2.2.1.length ≤ 1 := by
      rcases (q31 _ _).1 tA with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp
    obtain ⟨v1, v2⟩ := q43 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      (-((x.2.2.1.length + x.2.2.2.1.length : ℕ) : ℤ)) (-(x.2.2.2.1.length : ℤ)) hAe hBo
      (q36 tC) (by omega) (by rw [min_eq_right (by omega)]; push_cast; omega)
      (by rw [max_eq_left (by omega)]; push_cast; omega)
    refine ⟨v1, v2, ?_, ?_⟩
    · show q27 (q38 x) ((q38 x).2.2 - 2) ≤ 1
      unfold q27
      rw [if_neg (show ¬ ((q38 x).2.1 ≤ (q38 x).2.2 - 2) by simp only [q38]; push_cast; omega)]
      omega
    · simp only [q38, List.sum_append, q60 tA, q91 tB, q14 tC]; omega

/-! ## Every minimal profile is in one of the four families -/

lemma q49 (g : ℤ → ℕ) (a b : ℤ) (hab : a ≤ b) :
    (q3 g a b).sum = ∑ j ∈ Finset.Ico a b, g j := by
  have := q47 g a (b - a).toNat
  rwa [show a + ((b - a).toNat : ℤ) = b by omega] at this

lemma q16 (g : ℤ → ℕ) (a b : ℤ) (h : ∀ j, a ≤ j → j < b → 1 ≤ g j ∧ Even (g j)) :
    ∀ x ∈ q3 g a b, 1 ≤ x ∧ Even x := by
  intro x hx; obtain ⟨j, h1, h2, rfl⟩ := q46 hx; exact h j h1 h2

lemma q50 (g : ℤ → ℕ) (a b : ℤ) (h : ∀ j, a ≤ j → j < b → 1 ≤ g j ∧ Odd (g j)) :
    ∀ x ∈ q3 g a b, 1 ≤ x ∧ Odd x := by
  intro x hx; obtain ⟨j, h1, h2, rfl⟩ := q46 hx; exact h j h1 h2

lemma q76 (g : ℤ → ℕ) (a : ℤ) : q3 g a (a + 2) = [g a, g (a + 1)] := by
  simp [q3, List.range_succ]

lemma q95 : ([] : List ℕ) ∈ E1 ([] : List ℕ).sum := (q31 _ _).2 (Or.inl ⟨rfl, rfl⟩)

lemma q56 (a : ℕ) (h1 : 1 ≤ a) (h2 : Even a) : [a] ∈ E1 [a].sum :=
  (q31 _ _).2 (Or.inr ⟨by simp, by simpa using h2, by simp; omega⟩)

lemma q66 (N : ℕ) (g : ℤ → ℕ) (e m M : ℤ) (hv : q96 g e m M)
    (hpar : ∀ j, m ≤ j → j < M → (Odd (g j) ↔ (min 0 e ≤ j ∧ j < max 0 e)))
    (hmin : g (e - 2) ≤ 1) (hsum : ∑ j ∈ Finset.Ico m M, g j = N) :
    (q3 g m M, m, e) ∈ q12 N := by
  obtain ⟨hm0, hM0, hme, heM, hs⟩ := hv
  have hev : ∀ j, m ≤ j → j < M → ¬ (min 0 e ≤ j ∧ j < max 0 e) → 1 ≤ g j ∧ Even (g j) :=
    fun j h1 h2 h3 => ⟨(hs j).2 ⟨h1, h2⟩, Nat.not_odd_iff_even.1 (fun ho => h3 ((hpar j h1 h2).1 ho))⟩
  have hod : ∀ j, m ≤ j → j < M → (min 0 e ≤ j ∧ j < max 0 e) → 1 ≤ g j ∧ Odd (g j) :=
    fun j h1 h2 h3 => ⟨(hs j).2 ⟨h1, h2⟩, (hpar j h1 h2).2 h3⟩
  have hL : ∀ (A B C : List ℕ), q3 g m M = A ++ B ++ C →
      (q3 g m M).sum = N := fun _ _ _ _ => by rw [q49 g m M (by omega), hsum]
  simp only [q12, Finset.mem_union, Finset.mem_image]
  rcases lt_trichotomy e 0 with he | he | he
  · -- e < 0
    have hm : m = e ∨ m = e - 1 := by
      by_contra hn
      obtain ⟨h1, k, hk⟩ := hev (e - 2) (by omega) (by omega) (by omega)
      omega
    right
    set A := q3 g m e with hAdef
    set B := q3 g e 0 with hBdef
    set C := q3 g 0 M with hCdef
    have qz1 : q3 g m M = A ++ B ++ C := by
      rw [q6 g m e M hme heM, q6 g e 0 M (by omega) hM0, List.append_assoc]
    have tA : A ∈ E1 A.sum := by
      rcases hm with rfl | rfl
      · rw [hAdef, q24]; exact q95
      · have h2 := hev (e - 1) le_rfl (by omega) (by omega)
        have hA1 : q3 g (e - 1) e = [g (e - 1)] := by
          have := q15 g (e - 1); rwa [show e - 1 + 1 = e by ring] at this
        rw [hAdef, hA1]
        exact q56 _ h2.1 h2.2
    have tB : B ∈ OP B.sum := by
      rw [q58]
      refine ⟨?_, q50 g e 0 (fun j h1 h2 => hod j (by omega) (by omega) (by omega)), rfl⟩
      rw [← List.length_pos_iff, hBdef, q5]; omega
    have tC : C ∈ q20 C.sum := (q7 _ _ _).2
      ⟨q16 g 0 M (fun j h1 h2 => hev j (by omega) h2 (by omega)), rfl⟩
    refine ⟨⟨(A.sum, B.sum + C.sum), ⟨(B.sum, C.sum), (A, B, C)⟩⟩, ?_, ?_⟩
    · simp only [q10, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_product]
      refine ⟨?_, by simp, tA, tB, tC⟩
      have := hL A B C qz1; rw [qz1] at this; simp at this; omega
    · simp only [q38]
      rw [qz1]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [hAdef, hBdef, q5]; omega
      · simp only [hBdef, q5]; omega
  · -- e = 0
    subst he
    have hm : m = 0 ∨ m = -1 := by
      by_contra hn
      obtain ⟨h1, k, hk⟩ := hev (0 - 2) (by omega) (by omega) (by simp)
      omega
    left; right
    set A := q3 g m 0 with hAdef
    set C := q3 g 0 M with hCdef
    have qz1 : q3 g m M = A ++ [] ++ C := by
      rw [q6 g m 0 M hm0 hM0, List.append_nil]
    have tA : A ∈ E1 A.sum := by
      rcases hm with rfl | rfl
      · rw [hAdef, q24]; exact q95
      · have h2 := hev (-1) le_rfl (by omega) (by simp)
        rw [hAdef, show (0 : ℤ) = -1 + 1 by norm_num, q15]
        exact q56 _ h2.1 h2.2
    have tC : C ∈ q20 C.sum := (q7 _ _ _).2
      ⟨q16 g 0 M (fun j h1 h2 => hev j (by omega) h2 (by simp)), rfl⟩
    refine ⟨⟨(A.sum, 0 + C.sum), ⟨(0, C.sum), (A, [], C)⟩⟩, ?_, ?_⟩
    · simp only [q10, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_product]
      refine ⟨?_, by simp, tA, (q55 _ _).2 ⟨rfl, rfl⟩, tC⟩
      have := hL A [] C qz1; rw [qz1] at this; simp at this; omega
    · simp only [q8]
      rw [qz1]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [hAdef, q5]; omega
      · simp
  · rcases lt_or_eq_of_le (show 1 ≤ e by omega) with he' | he'
    · -- e ≥ 2
      left; left; left
      set A := q3 g m 0 with hAdef
      set B := q3 g 0 e with hBdef
      set C := q3 g e M with hCdef
      have qz1 : q3 g m M = A ++ B ++ C := by
        rw [q6 g m 0 M hm0 hM0, q6 g 0 e M (by omega) heM, List.append_assoc]
      have h2last : q3 g (e - 2) e = [g (e - 2), g (e - 1)] := by
        have := q76 g (e - 2)
        rwa [show e - 2 + 2 = e by ring, show e - 2 + 1 = e - 1 by ring] at this
      have hB : B = q3 g 0 (e - 2) ++ [g (e - 2), g (e - 1)] := by
        rw [hBdef, q6 g 0 (e - 2) e (by omega) (by omega), h2last]
      have hlo : min 0 e = 0 := min_eq_left (by omega)
      have hhi : max 0 e = e := max_eq_right (by omega)
      have h1 := hod (e - 2) (by omega) (by omega) (by rw [hlo, hhi]; omega)
      have h2 := hod (e - 1) (by omega) (by omega) (by rw [hlo, hhi]; omega)
      have tA : A ∈ q20 A.sum := (q7 _ _ _).2
        ⟨q16 g m 0 (fun j h1 h2 => hev j h1 (by omega) (by rw [hlo]; omega)), rfl⟩
      have tB : B ∈ BL B.sum := by
        rw [q59]
        refine ⟨q3 g 0 (e - 2), g (e - 1), by rw [hB, show g (e - 2) = 1 by omega],
          q50 g 0 (e - 2) (fun j h1' h2' => hod j (by omega) (by omega)
            (by rw [hlo, hhi]; omega)), h2.2, ?_⟩
        rw [hB]; simp; omega
      have tC : C ∈ q20 C.sum := (q7 _ _ _).2
        ⟨q16 g e M (fun j h1' h2' => hev j (by omega) h2' (by rw [hhi]; omega)), rfl⟩
      refine ⟨⟨(A.sum, B.sum + C.sum), ⟨(B.sum, C.sum), (A, B, C)⟩⟩, ?_, ?_⟩
      · simp only [q10, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_product]
        refine ⟨?_, by simp, tA, tB, tC⟩
        have := hL A B C qz1; rw [qz1] at this; simp at this; omega
      · simp only [q8]
        rw [qz1]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp only [hAdef, q5]; omega
        · simp only [hBdef, q5]; omega
    · -- e = 1
      subst he'
      have hm : m = 0 := by
        by_contra hn
        obtain ⟨h1, k, hk⟩ := hev (1 - 2) (by omega) (by omega) (by simp)
        omega
      subst hm
      left; left; right
      set C := q3 g 1 M with hCdef
      have qz1 : q3 g 0 M = [] ++ [g 0] ++ C := by
        rw [q6 g 0 1 M (by omega) heM, show (1 : ℤ) = 0 + 1 by norm_num, q15]
        rfl
      have ho := hod 0 le_rfl (by omega) (by simp)
      have tC : C ∈ q20 C.sum := (q7 _ _ _).2
        ⟨q16 g 1 M (fun j h1 h2 => hev j (by omega) h2 (by simp; omega)), rfl⟩
      refine ⟨⟨(0, g 0 + C.sum), ⟨(g 0, C.sum), ([], [g 0], C)⟩⟩, ?_, ?_⟩
      · simp only [q10, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_product]
        refine ⟨?_, by simp, (q55 _ _).2 ⟨rfl, rfl⟩, (q57 _ _).2 ⟨rfl, ho.2⟩, tC⟩
        have := hL [] [g 0] C qz1; rw [qz1] at this; simp at this; omega
      · simp only [q8]
        rw [qz1]
        simp

/-! ## From profiles to multisets of terms -/

/-- The visit counts of a profile. -/
def q81 (p : Pr) (j : ℤ) : ℕ :=
  (q27 p (j - 1) + q27 p j + (if j = 0 then 1 else 0) + (if j = p.2.2 then 1 else 0)) / 2

/-- The multiset of visited points of a profile. -/
noncomputable def q102 (p : Pr) : Multiset ℤ :=
  ∑ j ∈ Finset.Icc p.2.1 (p.2.1 + p.1.length), Multiset.replicate (q81 p j) j

lemma q29 (p : Pr) (x : ℤ) : (q102 p).count x =
    if x ∈ Finset.Icc p.2.1 (p.2.1 + p.1.length) then q81 p x else 0 := by
  rw [q102, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']

lemma q62 (N : ℕ) (p : Pr) (h : MV N p) : q78 (q81 p) (q27 p) p.2.2 := by
  obtain ⟨⟨hm0, hM0, hme, heM, hs⟩, hpar, -, -⟩ := h
  have hmod : ∀ j, q27 p j % 2 = if min 0 p.2.2 ≤ j ∧ j < max 0 p.2.2 then 1 else 0 := by
    intro j
    by_cases hj : p.2.1 ≤ j ∧ j < p.2.1 + p.1.length
    · have := hpar j hj.1 hj.2
      split_ifs with h
      · exact Nat.odd_iff.1 (this.2 h)
      · exact Nat.even_iff.1 (Nat.not_odd_iff_even.1 (fun ho => h (this.1 ho)))
    · have : q27 p j = 0 := by
        by_contra hn; exact hj ((hs j).1 (by omega))
      rw [this]; split_ifs <;> omega
  intro j
  have h1 := hmod (j - 1)
  have h2 := hmod j
  simp only [q81]
  split_ifs at h1 h2 ⊢ <;> omega

lemma q67 (N : ℕ) (p : Pr) (hp : p ∈ q12 N) :
    ∃ r : List ℤ, L0 (p.2.2 :: r) ∧ Ch (p.2.2 :: r) ∧ (p.2.2 :: r).length = N + 1 ∧
      ((p.2.2 :: r : List ℤ) : Multiset ℤ) = q102 p := by
  have hMV := q28 N p hp
  obtain ⟨hv, hpar, -, hsN⟩ := hMV
  have hsum : ∑ j ∈ Finset.Ico p.2.1 (p.2.1 + p.1.length), q27 p j = N := by
    rw [← q49 _ _ _ (by omega), q34, hsN]
  obtain ⟨hm0, hM0, hme, heM, hs⟩ := hv
  obtain ⟨r, h1, h2, h3⟩ := q97 N (q27 p) p.2.2 p.2.1 (p.2.1 + p.1.length) hsum hm0 hM0 hme
    heM hs hpar
  have hrel := q44 r p.2.2 h1 h2
  rw [show cross (p.2.2 :: r) = q27 p from funext h3] at hrel
  have hrel' := q62 N p (q28 N p hp)
  have hcnt : ∀ j, (p.2.2 :: r).count j = q81 p j := fun j => by
    have a := hrel j; have b := hrel' j; simp only at a; omega
  have hsupp := q23 _ _ _ _ _ hrel ⟨hm0, hM0, hme, heM, hs⟩
  have hin : ∀ x ∈ p.2.2 :: r, p.2.1 ≤ x ∧ x ≤ p.2.1 + p.1.length := fun x hx =>
    (hsupp x).1 (List.count_pos_iff.2 hx)
  refine ⟨r, h1, h2, ?_, ?_⟩
  · have := q37 (p.2.2 :: r) _ _ h2 hin
    rw [show cross (p.2.2 :: r) = q27 p from funext h3, hsum] at this
    simp only [List.length_cons] at this ⊢; omega
  · ext x
    rw [Multiset.coe_count, q29]
    split_ifs with hx
    · exact hcnt x
    · have : ¬ 1 ≤ (p.2.2 :: r).count x := fun h => hx (by rw [Finset.mem_Icc]; exact (hsupp x).1 h)
      omega

lemma q115 (m M m' M' : ℤ) (hm : m ≤ 0) (hM : 0 ≤ M) (hm' : m' ≤ 0) (hM' : 0 ≤ M')
    (h : ∀ j, (m ≤ j ∧ j < M) ↔ (m' ≤ j ∧ j < M')) : m = m' ∧ M = M' := by
  by_cases hmM : m < M
  · have a := (h m).1 ⟨le_rfl, hmM⟩
    have b := (h (M - 1)).1 ⟨by omega, by omega⟩
    have c := (h m').2 ⟨le_rfl, by omega⟩
    have d := (h (M' - 1)).2 ⟨by omega, by omega⟩
    omega
  · have : m' = M' := by
      by_contra hn
      have := (h m').2 ⟨le_rfl, by omega⟩
      omega
    omega

lemma q99 (N : ℕ) : Set.InjOn q102 (q12 N : Set Pr) := by
  intro p hp p' hp' hpp
  have hp1 := q28 N p hp
  have hp2 := q28 N p' hp'
  have r1 := q62 N p hp1
  have r2 := q62 N p' hp2
  have s1 := q23 _ _ _ _ _ r1 hp1.1
  have s2 := q23 _ _ _ _ _ r2 hp2.1
  have e1 : ∀ x, (q102 p).count x = q81 p x := fun x => by
    rw [q29]; split_ifs with h
    · rfl
    · have : ¬ 1 ≤ q81 p x := fun h' => h (by rw [Finset.mem_Icc]; exact (s1 x).1 h')
      omega
  have e2 : ∀ x, (q102 p').count x = q81 p' x := fun x => by
    rw [q29]; split_ifs with h
    · rfl
    · have : ¬ 1 ≤ q81 p' x := fun h' => h (by rw [Finset.mem_Icc]; exact (s2 x).1 h')
      omega
  have hc : q81 p = q81 p' := funext fun x => by rw [← e1, ← e2, hpp]
  rw [← hc] at r2
  obtain ⟨he, hg⟩ := q73 (q81 p) (q27 p) (q27 p') p.2.2 p'.2.2 _ _ _ _ r1 hp1.1 hp1.2.2.1
    r2 hp2.1 hp2.2.2.1
  obtain ⟨hm, hM⟩ := q115 _ _ _ _ hp1.1.1 hp1.1.2.1 hp2.1.1 hp2.1.2.1 (fun j => by
    rw [← (hp1.1.2.2.2.2 j), ← (hp2.1.2.2.2.2 j), hg])
  have hl : p.1 = p'.1 := by
    rw [← q34 p, ← q34 p', hg, hM, hm]
  exact Prod.ext hl (Prod.ext hm he)

lemma q68 (N : ℕ) (e : ℤ) (r : List ℤ) (h1 : L0 (e :: r)) (h2 : Ch (e :: r))
    (hlen : (e :: r).length = N + 1) :
    ∃ p ∈ q12 N, q102 p = ((e :: r : List ℤ) : Multiset ℤ) := by
  set w := e :: r with hw
  have hne : w.toFinset.Nonempty := ⟨e, by simp [hw]⟩
  set m := w.toFinset.min' hne
  set M := w.toFinset.max' hne
  have hmw : m ∈ w := List.mem_toFinset.1 (Finset.min'_mem _ _)
  have hMw : M ∈ w := List.mem_toFinset.1 (Finset.max'_mem _ _)
  have hb : ∀ x ∈ w, m ≤ x ∧ x ≤ M := fun x hx =>
    ⟨Finset.min'_le _ _ (List.mem_toFinset.2 hx), Finset.le_max' _ _ (List.mem_toFinset.2 hx)⟩
  have h0 := hb 0 (q25 _ h1)
  have he := hb e (by simp [hw])
  have hval : q96 (cross w) e m M := by
    refine ⟨h0.1, h0.2, he.1, he.2, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨a, b⟩ := q13 w j h2 hj
      have := hb j a; have := hb (j + 1) b; omega
    · exact q9 w m M j h2 hmw hMw (Or.inl hj)
  have hrel := q44 r e h1 h2
  obtain ⟨g', e', hr', hv', hmin', hs'⟩ := q72 _ m M _ (cross w) e rfl hrel hval
  have hsc := q37 w m M h2 hb
  have hpar := q71 _ _ _ _ _ hr' hv'
  have hpar' : ∀ j, m ≤ j → j < M → (Odd (g' j) ↔ (min 0 e' ≤ j ∧ j < max 0 e')) := by
    intro j _ _
    have := hpar j
    rw [Nat.odd_iff]
    by_cases h : min 0 e' ≤ j ∧ j < max 0 e'
    · rw [if_pos h] at this; exact ⟨fun _ => h, fun _ => this⟩
    · rw [if_neg h] at this; exact ⟨fun h' => by omega, fun h' => absurd h' h⟩
  have hsumN : ∑ j ∈ Finset.Ico m M, g' j = N := by
    rw [hs', hsc, hlen]; rfl
  refine ⟨(q3 g' m M, m, e'), q66 N g' e' m M hv' hpar' hmin' hsumN, ?_⟩
  have hmM : m ≤ M := by omega
  have hz : ∀ j, (j < m ∨ M ≤ j) → g' j = 0 := fun j hj => by
    by_contra hn; have := (hv'.2.2.2.2 j).1 (by omega); omega
  have hg := q106 g' e' m M hmM hz
  have hcnt : ∀ x, q81 (q3 g' m M, m, e') x = w.count x := fun x => by
    have := hr' x
    simp only [q81, hg] at this ⊢
    rw [hw]
    omega
  have hlenL : m + ((q3 g' m M).length : ℤ) = M := by rw [q5]; omega
  ext x
  rw [Multiset.coe_count, q29]
  simp only [hlenL]
  split_ifs with hx
  · exact hcnt x
  · symm
    rw [List.count_eq_zero]
    intro hxw
    exact hx (Finset.mem_Icc.2 (hb x hxw))

/-! ## Back to the sequences of the statement -/

lemma q77 {a b : ℤ} (h : |a - b| = 1) : q100 a b := by
  rcases abs_eq (zero_le_one) |>.1 h with h | h
  · left; omega
  · right; omega

lemma q82 : ∀ (n : ℕ) (f : Fin n → ℤ),
    (∀ (i : ℕ) (h : i + 1 < n), q100 (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩)) → Ch (List.ofFn f)
  | 0, _, _ => trivial
  | 1, _, _ => by simp [List.ofFn_succ, Ch]
  | n + 2, f, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    refine ⟨h 0 (by omega), ?_⟩
    have := q82 (n + 1) (fun i => f i.succ) (fun i hi => by
      have := h (i + 1) (by omega); simpa [Fin.succ] using this)
    rwa [List.ofFn_succ] at this

lemma q83 : ∀ (n : ℕ) (f : Fin (n + 1) → ℤ), f (Fin.last n) = 0 → L0 (List.ofFn f)
  | 0, f, h => by simp [List.ofFn_succ, L0]; simpa using h
  | n + 1, f, h => by
    rw [List.ofFn_succ]
    have := q83 n (fun i => f i.succ) (by simpa using h)
    rw [List.ofFn_succ] at this ⊢
    exact this

lemma q84 : ∀ (w : List ℤ), L0 w → w.getD (w.length - 1) 0 = 0
  | [], h => by simp [L0] at h
  | [a], h => by simp [L0] at h; simp [h]
  | a :: b :: l, h => by
    have := q84 (b :: l) h
    simpa using this

lemma q85 : ∀ (w : List ℤ), Ch w → ∀ k, k + 1 < w.length →
    q100 (w.getD k 0) (w.getD (k + 1) 0)
  | [], _, k, hk => by simp at hk
  | [a], _, k, hk => by simp at hk
  | a :: b :: l, h, k, hk => by
    rcases k with _ | k
    · simpa using h.1
    · have := q85 (b :: l) h.2 k (by simp at hk ⊢; omega)
      simpa using this

lemma q107 (N : ℕ) :
    {M : Multiset ℤ | ∃ x : Fin (N + 1) → ℤ, InX x ∧ Multiset.map x Finset.univ.val = M} =
      ((q12 N).image q102 : Set (Multiset ℤ)) := by
  ext M
  simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    set f : Fin (N + 1) → ℤ := fun i => x (Fin.rev i) with hf
    have hCh : Ch (List.ofFn f) := q82 (N + 1) f (fun i h => by
      apply q77
      have := hx1 ⟨N - (i + 1), by omega⟩ ⟨N - i, by omega⟩ (by simp; omega)
      simp only [hf, Fin.rev]
      rw [abs_sub_comm]
      convert this using 3 <;> simp <;> omega)
    have hL0 : L0 (List.ofFn f) := q83 N f (by simp [hf]; exact hx0 (by omega))
    have hcons : ∃ e r, List.ofFn f = e :: r := ⟨f 0, List.ofFn (fun i => f i.succ), List.ofFn_succ⟩
    obtain ⟨e, r, her⟩ := hcons
    rw [her] at hCh hL0
    obtain ⟨p, hp, hpe⟩ := q68 N e r hL0 hCh (by rw [← her]; simp)
    refine ⟨p, hp, ?_⟩
    rw [hpe, ← her, ← Fin.univ_val_map, hf]
    rw [show (fun i => x (Fin.rev i)) = x ∘ Fin.revPerm by rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, h1, h2, h3, h4⟩ := q67 N p hp
    set w := p.2.2 :: r with hw
    refine ⟨fun i => w.getD (N - i.val) 0, ⟨fun h => ?_, fun i j hij => ?_⟩, ?_⟩
    · have := q84 w h1; rw [h3] at this; simpa using this
    · have := q85 w h2 (N - j.val) (by rw [h3]; omega)
      rw [show N - j.val + 1 = N - i.val by omega] at this
      show |w.getD (N - i.val) 0 - w.getD (N - j.val) 0| = 1
      rcases this with h | h
      · rw [h]; simp
      · rw [h]; simp
    · rw [Fin.univ_val_map, ← h4, ← Multiset.coe_reverse w]
      congr 1
      apply List.ext_getElem
      · simp [h3]
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rw [List.getElem_ofFn, List.getElem_reverse,
          List.getD_eq_getElem _ _ (by rw [h3]; omega)]
        congr 1; simp only [Fin.val_mk]; omega

lemma q108 (N : ℕ) : a (N + 1) = (q12 N).card := by
  rw [a, q107, Set.ncard_coe_finset, Finset.card_image_of_injOn (q99 N)]

lemma q109 : a 0 = 1 := by
  rw [a]
  have : {M : Multiset ℤ | ∃ x : Fin 0 → ℤ, InX x ∧ Multiset.map x Finset.univ.val = M} =
      {0} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, rfl⟩; simp
    · rintro rfl
      exact ⟨Fin.elim0, ⟨fun h => absurd h (by omega), fun i => i.elim0⟩, by simp⟩
  rw [this, Set.ncard_singleton]

theorem main_proof :
    (1 - X - X ^ 2) * (1 - 2 * X ^ 2) ^ 2 * mk (fun n => (a n : ℤ)) =
      ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X - X ^ 2) : PowerSeries ℤ) := by
  have hq : mk (fun n => (a n : ℚ)) = 1 + X * S2 := by
    ext n
    rcases n with _ | N
    · simp [q109]
    · rw [coeff_mk, map_add, coeff_one, coeff_succ_X_mul, q108, q33]; simp
  have hmap : PowerSeries.map (Int.castRingHom ℚ)
      ((1 - X - X ^ 2) * (1 - 2 * X ^ 2) ^ 2 * mk (fun n => (a n : ℤ))) =
      PowerSeries.map (Int.castRingHom ℚ) ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X - X ^ 2)) := by
    have hm : PowerSeries.map (Int.castRingHom ℚ) (mk (fun n => (a n : ℤ))) =
        mk (fun n => (a n : ℚ)) := by ext n; simp
    simp only [map_mul, map_sub, map_pow, map_one, map_add, map_X, map_ofNat, hm, hq]
    exact q65
  ext n
  have := congrArg (coeff n) hmap
  rw [coeff_map, coeff_map, eq_intCast, eq_intCast] at this
  exact_mod_cast this

end OMA.S_oeis_a254007

theorem OMA.solution : type_of% @OMA.S_oeis_a254007.main :=
  OMA.S_oeis_a254007.main_proof
