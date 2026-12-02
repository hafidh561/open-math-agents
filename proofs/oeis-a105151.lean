import OMAStatements.S_oeis_a105151

namespace OMA.S_oeis_a105151

/-- 2x2 natural-number matrices represented as nested pairs `((a, b), (c, d))`. -/
abbrev t2 := (ℕ × ℕ) × (ℕ × ℕ)

def p2 (A B : t2) : t2 :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def r4 (A : t2) : t2 := ((A.1.1, A.2.1), (A.1.2, A.2.2))

def t0 : t2 := ((1, 0), (0, 1))

def r7 (x : ℕ) : t2 := ((x, 1), (1, 0))

def q0 : List ℕ → t2
  | [] => t0
  | x :: xs => p2 (r7 x) (q0 xs)

/-- The continuant `K(x_1, ..., x_k)`. -/
def K (xs : List ℕ) : ℕ := (q0 xs).1.1

lemma s3 (A : t2) : p2 t0 A = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [p2, t0]

lemma s1 (A : t2) : p2 A t0 = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [p2, t0]

lemma s9 (A B C : t2) : p2 (p2 A B) C = p2 A (p2 B C) := by
  rcases A with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases B with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  rcases C with ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩
  simp only [p2, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma s6 (A B : t2) : r4 (p2 A B) = p2 (r4 B) (r4 A) := by
  rcases A with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases B with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  simp only [p2, r4, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma q5 (u v : List ℕ) : q0 (u ++ v) = p2 (q0 u) (q0 v) := by
  induction u with
  | nil => simp [q0, s3]
  | cons x u ih => simp [q0, ih, s9]

lemma q6 (v : List ℕ) : q0 v.reverse = r4 (q0 v) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.reverse_cons, q5, ih, q0, q0, s1]
    simp only [q0, s6]
    rfl

lemma p0 (xs : List ℕ) : K xs.reverse = K xs := by
  unfold K; rw [q6]; rfl

lemma q3 (x : ℕ) (xs : List ℕ) :
    (q0 (x :: xs)).1.1 = x * (q0 xs).1.1 + (q0 xs).2.1 := by
  simp [q0, p2, r7]

lemma q2 (x : ℕ) (xs : List ℕ) :
    (q0 (x :: xs)).2.1 = (q0 xs).1.1 := by
  simp [q0, p2, r7]

lemma p8 (xs : List ℕ) (x : ℕ) :
    (q0 (xs ++ [x])).1.1 = x * (q0 xs).1.1 + (q0 xs).1.2 := by
  rw [q5]; simp [q0, p2, r7, t0]; ring

lemma p9 (xs : List ℕ) (x : ℕ) :
    (q0 (xs ++ [x])).1.2 = (q0 xs).1.1 := by
  rw [q5]; simp [q0, p2, r7, t0]

lemma r6 (x y : ℕ) (xs : List ℕ) : K (x :: y :: xs) = x * K (y :: xs) + K xs := by
  unfold K; rw [q3, q2]

lemma r2 (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) : 1 ≤ K xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    unfold K at ih ⊢
    rw [q3]
    have hx := hpos x (by simp)
    have hxs := ih (fun y hy => hpos y (by simp [hy]))
    nlinarith

lemma p5 (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (q0 xs).2.1 ≤ (q0 xs).1.1 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    rw [q3, q2]
    have hx := hpos x (by simp)
    have hxs := r2 xs (fun y hy => hpos y (by simp [hy]))
    unfold K at hxs
    nlinarith

lemma r8 (x : ℕ) (xs : List ℕ) (hpos : ∀ y ∈ x :: xs, 1 ≤ y)
    (h : 2 ≤ x ∨ xs ≠ []) : (q0 (x :: xs)).2.1 < (q0 (x :: xs)).1.1 := by
  rw [q3, q2]
  have hx := hpos x (by simp)
  have hxs := r2 xs (fun y hy => hpos y (by simp [hy]))
  unfold K at hxs
  rcases h with hx2 | hne
  · nlinarith
  · cases xs with
    | nil => exact absurd rfl hne
    | cons y rest =>
      rw [q2]
      have hrest := r2 rest (fun z hz => hpos z (by simp [hz]))
      unfold K at hrest
      nlinarith

lemma q9 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    1 ≤ (q0 xs).2.1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rw [q2]
    exact r2 xs (fun y hy => hpos y (by simp [hy]))

lemma r3 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    1 ≤ (q0 xs).1.2 := by
  have h : (q0 xs).1.2 = (q0 xs.reverse).2.1 := by rw [q6]; rfl
  rw [h]
  exact q9 xs.reverse (by simp [hne]) (fun y hy => hpos y (List.mem_reverse.mp hy))

lemma r9 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    cfVal xs = ((q0 xs).1.1 : ℚ) / ((q0 xs).2.1 : ℚ) ∧
    Nat.Coprime (q0 xs).1.1 (q0 xs).2.1 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp [cfVal, q0, p2, r7, t0]
      · simp [q0, p2, r7, t0]
    | cons y rest =>
      obtain ⟨hval, hcop⟩ := ih (by simp) (fun z hz => hpos z (by simp [hz]))
      have hp1 : 1 ≤ (q0 (y :: rest)).1.1 := r2 _ (fun z hz => hpos z (by simp [hz]))
      have hp2 : 1 ≤ (q0 (y :: rest)).2.1 := q9 _ (by simp) (fun z hz => hpos z (by simp [hz]))
      refine ⟨?_, ?_⟩
      · rw [show cfVal (x :: y :: rest) = (x : ℚ) + (cfVal (y :: rest))⁻¹ from rfl,
          hval, q3 x (y :: rest), q2 x (y :: rest)]
        have h1q : ((q0 (y :: rest)).1.1 : ℚ) ≠ 0 := by positivity
        have h2q : ((q0 (y :: rest)).2.1 : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      · rw [q3 x (y :: rest), q2 x (y :: rest), add_comm, mul_comm x]
        exact (Nat.coprime_add_mul_left_left _ _ _).mpr hcop.symm

lemma s2 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (cfVal xs).num.natAbs = K xs := by
  obtain ⟨hval, hcop⟩ := r9 xs hne hpos
  have hp1 : 1 ≤ (q0 xs).1.1 := r2 xs hpos
  have hp2 : 1 ≤ (q0 xs).2.1 := q9 xs hne hpos
  have hrat : cfVal xs = Rat.divInt ((q0 xs).1.1 : ℤ) ((q0 xs).2.1 : ℤ) := by
    rw [hval, Rat.divInt_eq_div]; push_cast; rfl
  have hnum_eq : ((cfVal xs).num : ℚ) / ((cfVal xs).den : ℚ) =
      ((q0 xs).1.1 : ℚ) / ((q0 xs).2.1 : ℚ) := by
    rw [Rat.num_div_den, hval]
  have hcross : (cfVal xs).num * ((q0 xs).2.1 : ℤ) =
      ((q0 xs).1.1 : ℤ) * ((cfVal xs).den : ℤ) := by
    have hq : ((cfVal xs).num : ℚ) * ((q0 xs).2.1 : ℚ) =
        ((q0 xs).1.1 : ℚ) * ((cfVal xs).den : ℚ) := by
      have hd1 : ((cfVal xs).den : ℚ) ≠ 0 := by exact_mod_cast (cfVal xs).den_nz
      have hd2 : ((q0 xs).2.1 : ℚ) ≠ 0 := by positivity
      field_simp at hnum_eq
      linarith
    exact_mod_cast hq
  have hnonneg : 0 ≤ (cfVal xs).num := by
    have : (0 : ℤ) ≤ ((q0 xs).1.1 : ℤ) * ((cfVal xs).den : ℤ) := by positivity
    have h2 : (0 : ℤ) < ((q0 xs).2.1 : ℤ) := by omega
    nlinarith
  have hnat : (cfVal xs).num.natAbs * (q0 xs).2.1 = (q0 xs).1.1 * (cfVal xs).den := by
    zify
    rw [abs_of_nonneg hnonneg]
    exact hcross
  have hdvd1 : (q0 xs).1.1 ∣ (cfVal xs).num.natAbs :=
    hcop.dvd_of_dvd_mul_right ⟨(cfVal xs).den, hnat⟩
  have hdvd2 : (cfVal xs).num.natAbs ∣ (q0 xs).1.1 :=
    (cfVal xs).reduced.dvd_of_dvd_mul_right ⟨(q0 xs).2.1, hnat.symm⟩
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Master reversal identity: reversing a subword `v` inside `u ++ v ++ w`. -/
lemma r5 (u v w : List ℕ) :
    (K (u ++ v.reverse ++ w) : ℤ) - (K (u ++ v ++ w) : ℤ) =
      (((q0 u).1.1 : ℤ) * ((q0 w).2.1 : ℤ) - ((q0 u).1.2 : ℤ) * ((q0 w).1.1 : ℤ)) *
      (((q0 v).2.1 : ℤ) - ((q0 v).1.2 : ℤ)) := by
  unfold K
  rw [q5, q5, q5, q5, q6]
  simp only [p2, r4]
  push_cast
  ring

lemma p1 (L : List ℕ) (M : ℕ) (hne : L ≠ []) (hpos : ∀ y ∈ L, 1 ≤ y)
    (hlt : ∀ y ∈ L, y < M) :
    (q0 (L ++ [M])).1.2 < (q0 (L ++ [M])).2.1 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons x L' =>
    rw [p9 (x :: L') M, List.cons_append, q2 x (L' ++ [M]),
      q3 x L', p8 L' M]
    have hx : x < M := hlt x (by simp)
    have hLpos : ∀ y ∈ L', 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have h11 : 1 ≤ (q0 L').1.1 := r2 L' hLpos
    have h21 : (q0 L').2.1 ≤ (q0 L').1.1 := p5 L' hLpos
    cases L' with
    | nil => simp [q0, t0]; omega
    | cons z rest =>
      have h12 : 1 ≤ (q0 (z :: rest)).1.2 := r3 _ (by simp) hLpos
      nlinarith

lemma s0 (R : List ℕ) (M : ℕ) (hne : R ≠ []) (hpos : ∀ y ∈ R, 1 ≤ y)
    (hlt : ∀ y ∈ R, y < M) :
    (q0 (M :: R)).2.1 < (q0 (M :: R)).1.2 := by
  have h := p1 R.reverse M (by simp [hne])
    (fun y hy => hpos y (List.mem_reverse.mp hy))
    (fun y hy => hlt y (List.mem_reverse.mp hy))
  have hr : R.reverse ++ [M] = (M :: R).reverse := by simp
  rw [hr, q6] at h
  exact h

lemma p3 (u' : List ℕ) (x y : ℕ) (rest : List ℕ)
    (hu : ∀ z ∈ u' ++ [x], 1 ≤ z) (hw : ∀ z ∈ y :: rest, 1 ≤ z)
    (hxy : y + 2 ≤ x ∨ (y + 1 ≤ x ∧ (rest = [] ∨ ∀ z ∈ rest, 2 ≤ z))) :
    (q0 (u' ++ [x])).1.2 * (q0 (y :: rest)).1.1 <
      (q0 (u' ++ [x])).1.1 * (q0 (y :: rest)).2.1 := by
  rw [p8 u' x, p9 u' x, q3 y rest, q2 y rest]
  have hU11 : 1 ≤ (q0 u').1.1 := r2 u' (fun z hz => hu z (by simp [hz]))
  have hR11 : 1 ≤ (q0 rest).1.1 := r2 rest (fun z hz => hw z (by simp [hz]))
  have hR21 : (q0 rest).2.1 ≤ (q0 rest).1.1 :=
    p5 rest (fun z hz => hw z (by simp [hz]))
  rcases hxy with h2 | ⟨h1, hrest⟩
  · have hposP : 1 ≤ (q0 u').1.1 * (q0 rest).1.1 := Nat.mul_pos hU11 hR11
    have hmul : (y + 2) * ((q0 u').1.1 * (q0 rest).1.1) ≤
        x * ((q0 u').1.1 * (q0 rest).1.1) := Nat.mul_le_mul_right _ h2
    have hleR : (q0 u').1.1 * (q0 rest).2.1 ≤ (q0 u').1.1 * (q0 rest).1.1 :=
      Nat.mul_le_mul_left _ hR21
    calc (q0 u').1.1 * (y * (q0 rest).1.1 + (q0 rest).2.1)
        = y * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.1 * (q0 rest).2.1 := by ring
      _ ≤ y * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.1 * (q0 rest).1.1 := by linarith
      _ < (y + 2) * ((q0 u').1.1 * (q0 rest).1.1) := by linarith
      _ ≤ x * ((q0 u').1.1 * (q0 rest).1.1) := hmul
      _ ≤ (x * (q0 u').1.1 + (q0 u').1.2) * (q0 rest).1.1 := by
          have : 0 ≤ (q0 u').1.2 * (q0 rest).1.1 := Nat.zero_le _
          linarith [show (x * (q0 u').1.1 + (q0 u').1.2) * (q0 rest).1.1 =
            x * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.2 * (q0 rest).1.1 by ring]
  · have hstrict : (q0 rest).2.1 < (q0 rest).1.1 := by
      rcases hrest with rfl | hge2
      · decide
      · cases rest with
        | nil => decide
        | cons z rest' =>
          exact r8 z rest' (fun t ht => hw t (by simp [ht])) (Or.inl (hge2 z (by simp)))
    have hmul : (y + 1) * ((q0 u').1.1 * (q0 rest).1.1) ≤
        x * ((q0 u').1.1 * (q0 rest).1.1) := Nat.mul_le_mul_right _ h1
    have hltR : (q0 u').1.1 * (q0 rest).2.1 < (q0 u').1.1 * (q0 rest).1.1 :=
      Nat.mul_lt_mul_of_pos_left hstrict hU11
    calc (q0 u').1.1 * (y * (q0 rest).1.1 + (q0 rest).2.1)
        = y * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.1 * (q0 rest).2.1 := by ring
      _ < y * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.1 * (q0 rest).1.1 := by linarith
      _ = (y + 1) * ((q0 u').1.1 * (q0 rest).1.1) := by ring
      _ ≤ x * ((q0 u').1.1 * (q0 rest).1.1) := hmul
      _ ≤ (x * (q0 u').1.1 + (q0 u').1.2) * (q0 rest).1.1 := by
          have : 0 ≤ (q0 u').1.2 * (q0 rest).1.1 := Nat.zero_le _
          linarith [show (x * (q0 u').1.1 + (q0 u').1.2) * (q0 rest).1.1 =
            x * ((q0 u').1.1 * (q0 rest).1.1) + (q0 u').1.2 * (q0 rest).1.1 by ring]

/-- Optimal arrangement of a strictly descending list `S`. -/
def p4 : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: (p4 xs).reverse

lemma s7 (S : List ℕ) : (p4 S).Perm S := by
  induction S with
  | nil => simp [p4]
  | cons x S ih =>
    simp only [p4]
    exact ((List.reverse_perm _).trans ih).cons x

lemma t1 (a b c d : ℕ) (rest : List ℕ) :
    K (p4 (a :: b :: c :: d :: rest)) =
      a * K (p4 (b :: c :: d :: rest)) + b * K (p4 (d :: rest)) + K (p4 rest) := by
  have h1 : p4 (a :: b :: c :: d :: rest) = a :: c :: ((p4 (d :: rest)).reverse ++ [b]) := by
    simp [p4]
  have h2 : (p4 (d :: rest)).reverse ++ [b] = (b :: p4 (d :: rest)).reverse := by simp
  have h3 : (p4 (b :: c :: d :: rest)).reverse = c :: ((p4 (d :: rest)).reverse ++ [b]) := by
    simp [p4]
  rw [h1, r6, ← h3, p0, h2, p0]
  have h4 : p4 (d :: rest) = d :: (p4 rest).reverse := rfl
  conv_lhs => rw [h4]
  rw [r6, p0, ← h4]
  ring

/-- Existence of a maximizer among permutations of `S`. -/
lemma q8 (f : List ℕ → ℕ) (S : List ℕ) :
    ∃ p, p.Perm S ∧ ∀ q, q.Perm S → f q ≤ f p := by
  have hne : S.permutations ≠ [] := by
    intro h
    have : S ∈ S.permutations := List.mem_permutations.mpr (List.Perm.refl S)
    rw [h] at this; simp at this
  have hex : ∀ l : List (List ℕ), l ≠ [] → ∃ p ∈ l, ∀ q ∈ l, f q ≤ f p := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x l ih =>
      intro _
      cases l with
      | nil => exact ⟨x, by simp, fun q hq => by simp at hq; rw [hq]⟩
      | cons y l' =>
        obtain ⟨p, hp, hmax⟩ := ih (by simp)
        by_cases hfx : f x ≤ f p
        · refine ⟨p, List.mem_cons_of_mem x hp, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hfx
          · exact hmax q hq'
        · refine ⟨x, List.mem_cons_self, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · exact le_trans (hmax q hq') (by omega)
  obtain ⟨p, hp, hmax⟩ := hex S.permutations hne
  exact ⟨p, List.mem_permutations.mp hp, fun q hq => hmax q (List.mem_permutations.mpr hq)⟩

/-- Core induction: when `u = u' ++ [x]` and `w = y :: w'` lie strictly above `S` with `y < x`,
`p4 S` maximizes `K (u ++ mid ++ w)` over all `mid.Perm S`. -/
lemma s8 : ∀ n : ℕ, ∀ S : List ℕ, S.length = n → S.Pairwise (· > ·) →
    (∀ t ∈ S, 1 ≤ t) →
    ∀ u' : List ℕ, ∀ x y : ℕ, ∀ w' : List ℕ,
      y < x →
      (∀ z ∈ u' ++ [x], 1 ≤ z) → (∀ z ∈ y :: w', 1 ≤ z) →
      (∀ z ∈ u' ++ [x], ∀ t ∈ S, t < z) → (∀ z ∈ y :: w', ∀ t ∈ S, t < z) →
      ∀ mid : List ℕ, mid.Perm S →
        K ((u' ++ [x]) ++ mid ++ (y :: w')) ≤ K ((u' ++ [x]) ++ p4 S ++ (y :: w')) := by
  intro n
  induction n with
  | zero =>
    intro S hlen _ _ u' x y w' _ _ _ _ _ mid hperm
    have hS : S = [] := List.eq_nil_of_length_eq_zero hlen
    subst hS
    rw [← List.Perm.nil_eq hperm.symm]; rfl
  | succ n ih =>
    intro S hlen hpw hpos u' x y w' hyx hu hw huS hwS mid hperm
    cases S with
    | nil => simp at hlen
    | cons M S' =>
      obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
      have hMpos : 1 ≤ M := hpos M (by simp)
      have hS'pos : ∀ t ∈ S', 1 ≤ t := fun t ht => hpos t (by simp [ht])
      obtain ⟨m, hm_perm, hm_max⟩ :=
        q8 (fun q => K ((u' ++ [x]) ++ q ++ (y :: w'))) (M :: S')
      refine le_trans (hm_max mid hperm) ?_
      have hMmem : M ∈ m := hm_perm.mem_iff.mpr (by simp)
      obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hMmem
      have hL_nil : L = [] := by
        by_contra hLne
        have hLpos : ∀ t ∈ L, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hLlt : ∀ t ∈ L, t < M := by
          intro t ht
          have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
          rw [hm_eq] at hnodup
          have hneM : t ≠ M := by
            intro he; subst he
            have := List.nodup_append.mp hnodup
            exact this.2.2 t ht t List.mem_cons_self rfl
          have htS : t ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
          rcases List.mem_cons.mp htS with rfl | htS'
          · exact absurd rfl hneM
          · exact hMgt t htS'
        have hRpos : ∀ t ∈ R ++ (y :: w'), 1 ≤ t := by
          intro t ht
          rcases List.mem_append.mp ht with htR | htw
          · exact hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [htR]))
          · exact hw t htw
        have hside : (q0 (u' ++ [x])).1.2 * (q0 (R ++ (y :: w'))).1.1 <
            (q0 (u' ++ [x])).1.1 * (q0 (R ++ (y :: w'))).2.1 := by
          cases R with
          | nil =>
            simp only [List.nil_append]
            exact p3 u' x y w' hu hw
              (Or.inr ⟨by omega, Or.inr (fun z hz => by have := hwS z (by simp [hz]) M (by simp); omega)⟩)
          | cons r R' =>
            simp only [List.cons_append]
            have hrM : r < M := by
              have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
              rw [hm_eq] at hnodup
              have hneM : r ≠ M := by
                intro he; subst he
                have := (List.nodup_append.mp hnodup).2.1
                exact (List.nodup_cons.mp this).1 (by simp)
              have hrS : r ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp)
              rcases List.mem_cons.mp hrS with rfl | hrS'
              · exact absurd rfl hneM
              · exact hMgt r hrS'
            have hMx : M < x := huS x (by simp) M (by simp)
            exact p3 u' x r (R' ++ y :: w') hu hRpos (Or.inl (by omega))
        have hrev := p1 L M hLne hLpos hLlt
        have hdiff := r5 (u' ++ [x]) (L ++ [M]) (R ++ (y :: w'))
        have hpos_diff : 0 < (K ((u' ++ [x]) ++ (L ++ [M]).reverse ++ (R ++ (y :: w'))) : ℤ) -
            (K ((u' ++ [x]) ++ (L ++ [M]) ++ (R ++ (y :: w'))) : ℤ) := by
          rw [hdiff]
          have h1 : (0 : ℤ) < ((q0 (u' ++ [x])).1.1 : ℤ) * ((q0 (R ++ (y :: w'))).2.1 : ℤ) -
              ((q0 (u' ++ [x])).1.2 : ℤ) * ((q0 (R ++ (y :: w'))).1.1 : ℤ) := by
            have : (q0 (u' ++ [x])).1.2 * (q0 (R ++ (y :: w'))).1.1 <
                (q0 (u' ++ [x])).1.1 * (q0 (R ++ (y :: w'))).2.1 := hside
            omega
          have h2 : (0 : ℤ) < ((q0 (L ++ [M])).2.1 : ℤ) - ((q0 (L ++ [M])).1.2 : ℤ) := by
            omega
          exact mul_pos h1 h2
        have hperm' : ((L ++ [M]).reverse ++ R).Perm (M :: S') := by
          have : ((L ++ [M]).reverse ++ R).Perm ((L ++ [M]) ++ R) :=
            List.Perm.append_right R (List.reverse_perm _)
          rw [List.append_assoc, List.singleton_append, ← hm_eq] at this
          exact this.trans hm_perm
        have hle := hm_max ((L ++ [M]).reverse ++ R) hperm'
        have heq1 : (u' ++ [x]) ++ (L ++ [M]).reverse ++ (R ++ (y :: w')) =
            (u' ++ [x]) ++ ((L ++ [M]).reverse ++ R) ++ (y :: w') := by simp [List.append_assoc]
        have heq2 : (u' ++ [x]) ++ (L ++ [M]) ++ (R ++ (y :: w')) =
            (u' ++ [x]) ++ m ++ (y :: w') := by rw [hm_eq]; simp [List.append_assoc]
        rw [heq1, heq2] at hpos_diff
        omega
      subst hL_nil
      simp only [List.nil_append] at hm_eq
      subst hm_eq
      have hRperm : R.Perm S' := (List.perm_cons M).mp hm_perm
      -- Reverse the whole list so `(y :: w').reverse = w'.reverse ++ [y]` is on the left
      -- and `(u' ++ [x] ++ [M]).reverse = M :: (u' ++ [x]).reverse` is on the right, with `M < y`!
      have hMy : M < y := hwS y (by simp) M (by simp)
      have hrev_le := ih S' (by simp at hlen; omega) hpw' hS'pos
        w'.reverse y M (u' ++ [x]).reverse hMy
        (fun z hz => hw z (by
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact List.mem_cons_of_mem y hz'
          · exact List.mem_cons_self))
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hMpos
          · exact hu z (List.mem_reverse.mp hz'))
        (fun z hz t ht => hwS z (by
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact List.mem_cons_of_mem y hz'
          · exact List.mem_cons_self) t (by simp [ht]))
        (fun z hz t ht => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hMgt t ht
          · exact huS z (List.mem_reverse.mp hz') t (by simp [ht]))
        R.reverse ((List.reverse_perm R).trans hRperm)
      have hLHS : ((u' ++ [x]) ++ (M :: R) ++ (y :: w')).reverse =
          (w'.reverse ++ [y]) ++ R.reverse ++ (M :: (u' ++ [x]).reverse) := by
        simp [List.append_assoc]
      have hRHS : ((u' ++ [x]) ++ p4 (M :: S') ++ (y :: w')).reverse =
          (w'.reverse ++ [y]) ++ p4 S' ++ (M :: (u' ++ [x]).reverse) := by
        simp [p4, List.append_assoc]
      rw [← p0 ((u' ++ [x]) ++ (M :: R) ++ (y :: w')),
        ← p0 ((u' ++ [x]) ++ p4 (M :: S') ++ (y :: w')), hLHS, hRHS]
      exact hrev_le

lemma r0 (M : ℕ) (S : List ℕ) (hpw : (M :: S).Pairwise (· > ·))
    (hpos : ∀ t ∈ M :: S, 1 ≤ t) (mid : List ℕ) (hperm : mid.Perm S) :
    K (M :: mid) ≤ K (p4 (M :: S)) := by
  cases S with
  | nil =>
    rw [← List.Perm.nil_eq hperm.symm]; rfl
  | cons M2 S' =>
    obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hM2gt, hpw''⟩ := List.pairwise_cons.mp hpw'
    obtain ⟨m, hm_perm, hm_max⟩ := q8 (fun q => K (M :: q)) (M2 :: S')
    refine le_trans (hm_max mid hperm) ?_
    have hM2mem : M2 ∈ m := hm_perm.mem_iff.mpr (by simp)
    obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hM2mem
    have hR_nil : R = [] := by
      by_contra hRne
      have hRpos : ∀ t ∈ R, 1 ≤ t := fun t ht =>
        hpos t (List.mem_cons_of_mem M (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])))
      have hRlt : ∀ t ∈ R, t < M2 := by
        intro t ht
        have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw'.imp (fun h => ne_of_gt h))
        rw [hm_eq] at hnodup
        have hneM2 : t ≠ M2 := by
          intro he; subst he
          exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 ht
        have htS : t ∈ M2 :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
        rcases List.mem_cons.mp htS with rfl | htS'
        · exact absurd rfl hneM2
        · exact hM2gt t htS'
      have hrev := s0 R M2 hRne hRpos hRlt
      have hdiff := r5 (M :: L) (M2 :: R) []
      have hMLpos : ∀ t ∈ M :: L, 1 ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htL
        · exact hpos _ (by simp)
        · exact hpos t (List.mem_cons_of_mem M (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [htL])))
      have h12 : 1 ≤ (q0 (M :: L)).1.2 := r3 (M :: L) (by simp) hMLpos
      have hpos_diff : 0 < (K ((M :: L) ++ (M2 :: R).reverse ++ []) : ℤ) -
          (K ((M :: L) ++ (M2 :: R) ++ []) : ℤ) := by
        rw [hdiff]
        have hid : q0 [] = t0 := rfl
        rw [hid]; simp only [t0]
        have h1 : ((q0 (M :: L)).1.1 : ℤ) * 0 - ((q0 (M :: L)).1.2 : ℤ) * 1 < 0 := by omega
        have h2 : ((q0 (M2 :: R)).2.1 : ℤ) - ((q0 (M2 :: R)).1.2 : ℤ) < 0 := by omega
        exact mul_pos_of_neg_of_neg h1 h2
      have hperm' : (L ++ (M2 :: R).reverse).Perm (M2 :: S') := by
        have : (L ++ (M2 :: R).reverse).Perm (L ++ (M2 :: R)) :=
          List.Perm.append_left L (List.reverse_perm _)
        rw [← hm_eq] at this
        exact this.trans hm_perm
      have hle := hm_max (L ++ (M2 :: R).reverse) hperm'
      have heq1 : (M :: L) ++ (M2 :: R).reverse ++ [] = M :: (L ++ (M2 :: R).reverse) := by simp
      have heq2 : (M :: L) ++ (M2 :: R) ++ [] = M :: m := by rw [hm_eq]; simp
      rw [heq1, heq2] at hpos_diff
      omega
    subst hR_nil
    have hLperm : L.Perm S' := by
      have : (M2 :: L).Perm (M2 :: S') := by
        have h1 : (M2 :: L).Perm (L ++ [M2]) := List.perm_append_singleton M2 L |>.symm
        exact h1.trans (by simpa [hm_eq] using hm_perm)
      exact (List.perm_cons M2).mp this
    have hlr := s8 S'.length S' rfl hpw''
      (fun t ht => hpos t (by simp [ht]))
      [] M M2 [] (hMgt M2 (by simp))
      (fun z hz => by simp at hz; subst hz; exact hpos _ (by simp))
      (fun z hz => by simp at hz; subst hz; exact hpos _ (by simp))
      (fun z hz t ht => by simp at hz; subst hz; exact hMgt t (by simp [ht]))
      (fun z hz t ht => by simp at hz; subst hz; exact hM2gt t ht)
      L hLperm
    have hopt : ([] ++ [M]) ++ p4 S' ++ [M2] = p4 (M :: M2 :: S') := by simp [p4]
    have hsrc : ([] ++ [M]) ++ L ++ [M2] = M :: m := by rw [hm_eq]; simp
    rw [hopt, hsrc] at hlr
    exact hlr

/-- General maximizer theorem: for any strictly descending list `S` of positive integers,
`p4 S` maximizes `K` over all permutations of `S`. -/
lemma t3 (S : List ℕ) (hpw : S.Pairwise (· > ·)) (hpos : ∀ t ∈ S, 1 ≤ t)
    (p : List ℕ) (hperm : p.Perm S) : K p ≤ K (p4 S) := by
  cases S with
  | nil => rw [← List.Perm.nil_eq hperm.symm]; rfl
  | cons M S' =>
    obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨m, hm_perm, hm_max⟩ := q8 K (M :: S')
    refine le_trans (hm_max p hperm) ?_
    have hMmem : M ∈ m := hm_perm.mem_iff.mpr (by simp)
    obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hMmem
    by_cases hL : L = []
    · subst hL; simp only [List.nil_append] at hm_eq; subst hm_eq
      exact r0 M S' hpw hpos R ((List.perm_cons M).mp hm_perm)
    · by_cases hR : R = []
      · subst hR
        rw [← p0 m, hm_eq]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
        have hLperm : L.reverse.Perm S' := by
          have h1 : (M :: L.reverse).Perm (M :: S') := by
            have : (M :: L.reverse).Perm (L ++ [M]) := by
              rw [show M :: L.reverse = (L ++ [M]).reverse by simp]
              exact List.reverse_perm _
            exact this.trans (by simpa [hm_eq] using hm_perm)
          exact (List.perm_cons M).mp h1
        exact r0 M S' hpw hpos L.reverse hLperm
      · exfalso
        have hLpos : ∀ t ∈ L, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hLlt : ∀ t ∈ L, t < M := by
          intro t ht
          have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
          rw [hm_eq] at hnodup
          have hneM : t ≠ M := by
            intro he; subst he
            exact (List.nodup_append.mp hnodup).2.2 t ht t List.mem_cons_self rfl
          have htS : t ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
          rcases List.mem_cons.mp htS with rfl | htS'
          · exact absurd rfl hneM
          · exact hMgt t htS'
        have hRpos : ∀ t ∈ R, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hrev := p1 L M hL hLpos hLlt
        have hR21 : 1 ≤ (q0 R).2.1 := q9 R hR hRpos
        have hdiff := r5 [] (L ++ [M]) R
        have hpos_diff : 0 < (K ([] ++ (L ++ [M]).reverse ++ R) : ℤ) -
            (K ([] ++ (L ++ [M]) ++ R) : ℤ) := by
          rw [hdiff]
          have hid : q0 [] = t0 := rfl
          rw [hid]; simp only [t0]
          have h1 : (0 : ℤ) < 1 * ((q0 R).2.1 : ℤ) - 0 * ((q0 R).1.1 : ℤ) := by omega
          have h2 : (0 : ℤ) < ((q0 (L ++ [M])).2.1 : ℤ) - ((q0 (L ++ [M])).1.2 : ℤ) := by omega
          exact mul_pos h1 h2
        have hperm' : ((L ++ [M]).reverse ++ R).Perm (M :: S') := by
          have : ((L ++ [M]).reverse ++ R).Perm ((L ++ [M]) ++ R) :=
            List.Perm.append_right R (List.reverse_perm _)
          rw [List.append_assoc, List.singleton_append, ← hm_eq] at this
          exact this.trans hm_perm
        have hle := hm_max ((L ++ [M]).reverse ++ R) hperm'
        have heq1 : [] ++ (L ++ [M]).reverse ++ R = (L ++ [M]).reverse ++ R := by simp
        have heq2 : [] ++ (L ++ [M]) ++ R = m := by rw [hm_eq]; simp
        rw [heq1, heq2] at hpos_diff
        omega

/-- Descending list `[n, n-1, ..., 1]`. -/
def q1 : ℕ → List ℕ
  | 0 => []
  | n + 1 => (n + 1) :: q1 n

lemma p6 (n : ℕ) : q1 n = (List.range' 1 n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append, ← ih]
    rw [show 1 + 1 * n = n + 1 by omega]
    rfl

lemma p7 (n : ℕ) : (q1 n).Perm (List.range' 1 n) := by
  rw [p6]; exact List.reverse_perm _

lemma q7 {n t : ℕ} : t ∈ q1 n ↔ 1 ≤ t ∧ t ≤ n := by
  induction n with
  | zero => simp [q1]; omega
  | succ n ih => simp [q1, ih]; omega

lemma r1 (n : ℕ) : (q1 n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [q1]
  | succ n ih =>
    simp only [q1, List.pairwise_cons]
    exact ⟨fun t ht => by have := q7.mp ht; omega, ih⟩

lemma s4 (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma s5 (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

lemma q4 (n : ℕ) (hn : 1 ≤ n) : a n = K (p4 (q1 n)) := by
  unfold a
  apply le_antisymm
  · apply s4
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hperm : p.Perm (List.range' 1 n) := List.mem_permutations.mp hp
    have hpermD : p.Perm (q1 n) := hperm.trans (p7 n).symm
    have hne : p ≠ [] := by
      intro he; subst he
      have := hperm.length_eq; simp at this; omega
    have hpos : ∀ t ∈ p, 1 ≤ t := fun t ht =>
      (q7.mp (hpermD.mem_iff.mp ht)).1
    rw [s2 p hne hpos]
    exact t3 (q1 n) (r1 n) (fun t ht => (q7.mp ht).1) p hpermD
  · have hperm : (p4 (q1 n)).Perm (List.range' 1 n) :=
      (s7 (q1 n)).trans (p7 n)
    have hne : p4 (q1 n) ≠ [] := by
      intro he
      have := hperm.length_eq; rw [he] at this; simp at this; omega
    have hpos : ∀ t ∈ p4 (q1 n), 1 ≤ t := fun t ht =>
      (q7.mp ((s7 (q1 n)).mem_iff.mp ht)).1
    rw [← s2 (p4 (q1 n)) hne hpos]
    apply s5
    exact List.mem_map.mpr ⟨p4 (q1 n), List.mem_permutations.mpr hperm, rfl⟩

lemma main_proved : ∀ n : ℕ, 5 ≤ n →
    a n = n * a (n - 1) + (n - 1) * a (n - 3) + a (n - 4) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 3 = k + 2 by omega,
    show k + 5 - 4 = k + 1 by omega,
    q4 (k + 5) (by omega), q4 (k + 4) (by omega),
    q4 (k + 2) (by omega), q4 (k + 1) (by omega)]
  exact t1 (k + 5) (k + 4) (k + 3) (k + 2) (q1 (k + 1))

-- Control checks against listed OEIS A105151 terms: 1, 3, 11, 48, 253, 1576
lemma t4 :
    a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 11 ∧ a 4 = 48 ∧ a 5 = 253 ∧ a 6 = 1576 := by
  rw [q4 1 (by omega), q4 2 (by omega), q4 3 (by omega),
    q4 4 (by omega), q4 5 (by omega), q4 6 (by omega)]
  decide

end OMA.S_oeis_a105151

theorem OMA.solution : type_of% @OMA.S_oeis_a105151.main := OMA.S_oeis_a105151.main_proved
