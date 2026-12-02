import OMAStatements.S_oeis_a288634

namespace OMA.S_oeis_a288634

open Filter Topology





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem q67 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · exact h1 l (ih l (by omega))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- The rule 1 -> 10 reads its letter alone, so the pass restarts at every letter 1. -/
lemma q69 (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  refine q67 (P := fun u => ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w))
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 0 :: 1 :: 1 :: 0 :: step (l ++ 1 :: w) = 0 :: 1 :: 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro l ih w
    show 1 :: 0 :: step (l ++ 1 :: w) = 1 :: 0 :: step l ++ step (1 :: w)
    rw [ih]
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: w) = 0 :: step ((y + 1) :: l) ++ step (1 :: w)
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: w) = (x + 2) :: step l ++ step (1 :: w)
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token k is the word 1 0^k. -/
def tok (k : ℕ) : List ℕ := 1 :: List.replicate k 0

/-- The word of a list of tokens. -/
def q4 (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 1 -> 10, 10 -> 100, 100 -> 100.1.10. -/
def q7 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | _ => [2, 0, 1]

/-- The token morphism. -/
def q0 (s : List ℕ) : List ℕ := s.flatMap q7

/-- All tokens are 0, 1 or 2. -/
def q9 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 2

lemma q19 (k : ℕ) (s : List ℕ) : q4 (k :: s) = tok k ++ q4 s := by
  simp [q4]

lemma q28 (u v : List ℕ) : q4 (u ++ v) = q4 u ++ q4 v := by
  simp [q4]

lemma q26 (k : ℕ) (s : List ℕ) : q0 (k :: s) = q7 k ++ q0 s := by
  simp [q0]

lemma q60 (u v : List ℕ) : q0 (u ++ v) = q0 u ++ q0 v := by
  simp [q0]

lemma q21 (k : ℕ) : q0 [k] = q7 k := by
  simp [q0]

lemma q35 (k : ℕ) : q9 (q7 k) := by
  intro x hx
  rcases k with _ | _ | k <;> simp [q7] at hx <;> omega

lemma q34 (s : List ℕ) : q9 (q0 s) := by
  intro x hx
  simp only [q0, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q35 k x hk

lemma q16 {k : ℕ} {s : List ℕ} (h : q9 (k :: s)) : k ≤ 2 ∧ q9 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q48 (u s : List ℕ) : step (u ++ q4 s) = step u ++ step (q4 s) := by
  rcases s with _ | ⟨j, s⟩
  · rw [show q4 [] = [] from rfl, List.append_nil, show step [] = [] from rfl,
      List.append_nil]
  · rw [q19, show tok j ++ q4 s = 1 :: (List.replicate j 0 ++ q4 s) from rfl,
      q69]

lemma q66 (k : ℕ) (hk : k ≤ 2) : step (tok k) = q4 (q7 k) := by
  interval_cases k <;> rfl

lemma q68 (s : List ℕ) (hs : q9 s) : step (q4 s) = q4 (q0 s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q16 hs
    rw [q19, q26, q28, q48, q66 k hk, ih hs']

lemma q27 (n : ℕ) (u v : List ℕ) : q0^[n] (u ++ v) = q0^[n] u ++ q0^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q60, ih]

lemma q22 (n : ℕ) (s : List ℕ) (hs : q9 s) : q9 (q0^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q34 _

lemma q58 : q9 [0, 1] := by
  intro x hx
  simp at hx
  omega

lemma q33 : q9 [2] := by
  intro x hx
  simp at hx
  omega

/-- Iterate n + 1 is 0 followed by the tokens q0^n(0 1). -/
lemma q77 (n : ℕ) : iter (n + 1) = 0 :: q4 (q0^[n] [0, 1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1 + 1) = step (iter (n + 1)) from rfl, ih,
      show 0 :: q4 (q0^[n] [0, 1]) = [0] ++ q4 (q0^[n] [0, 1]) from rfl, q48,
      q68 _ (q22 n _ q58), Function.iterate_succ_apply']
    rfl

/-! ### The fixed point -/

/-- Y n: the word of the tokens q0^n(1). -/
def Y (n : ℕ) : List ℕ := q4 (q0^[n] [1])

lemma q62 (n : ℕ) : q0^[n + 1] [0] = q0^[n] [1] := by
  rw [Function.iterate_succ_apply, q21]
  rfl

lemma q23 (n : ℕ) : q0^[n + 1] [1] = q0^[n] [2] := by
  rw [Function.iterate_succ_apply, q21]
  rfl

lemma q47 (n : ℕ) : q0^[n + 1] [2] = q0^[n] [2] ++ q0^[n] [0, 1] := by
  rw [Function.iterate_succ_apply, q21, show q7 2 = [2] ++ [0, 1] from rfl,
    q27]

/-- Iterate n + 2 is 0 followed by Y n and Y (n + 1). -/
lemma q78 (n : ℕ) : iter (n + 2) = 0 :: (Y n ++ Y (n + 1)) := by
  rw [show n + 2 = n + 1 + 1 from rfl, q77 (n + 1),
    show ([0, 1] : List ℕ) = [0] ++ [1] from rfl, q27, q28,
    q62]
  rfl

lemma q93 (n : ℕ) : Y n <+: Y (n + 1) := by
  cases n with
  | zero => exact ⟨[0], rfl⟩
  | succ n =>
    unfold Y
    rw [q23 n, q23 (n + 1), q47, q28]
    exact List.prefix_append _ _

lemma q31 {m n : ℕ} (h : m ≤ n) : Y m <+: Y n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q93 n)

lemma q86 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (q4 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q19, List.length_append]
    simp [tok]
    omega

lemma q61 (k : ℕ) : q7 k ≠ [] := by
  rcases k with _ | _ | k <;> simp [q7]

lemma q59 (s : List ℕ) (hs : s ≠ []) : q0 s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q26]
    intro h
    exact q61 k (List.append_eq_nil_iff.mp h).1

lemma q64 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : q0^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q59 s hs)

lemma q63 (n : ℕ) : q0^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma q41 (n : ℕ) : n + 2 ≤ (Y n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have h : (Y (n + 1 + 1)).length = (Y (n + 1)).length + (q4 (q0^[n] [0, 1])).length := by
        unfold Y
        rw [q23 (n + 1), q47, q28, List.length_append,
          q23 n]
      have := q86 (q0^[n] [0, 1]) (q64 n _ (by simp))
      omega

lemma q37 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma q40 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) : (0 :: l₁) <+: (0 :: l₂) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl⟩

/-- 0 followed by Y n is a prefix of every iterate from iterate n + 2 on. -/
lemma q70 (n m : ℕ) (h : n ≤ m) : (0 :: Y n) <+: iter (m + 2) := by
  rw [q78]
  exact q40 ((q31 h).trans (List.prefix_append _ _))

lemma q42 (n i : ℕ) (hi : i < (Y n).length + 1) : W i = (0 :: Y n).getD i 0 := by
  unfold W
  have hi' : i < (0 :: Y i).length := by have := q41 i; simp; omega
  rw [← q37 (q70 i i le_rfl) hi']
  rcases le_total i n with h | h
  · exact q37 (q40 (q31 h)) hi'
  · exact (q37 (q40 (q31 h)) (by simpa using hi)).symm

/-! ### The Perron root -/

lemma q50 : ∃ x : ℝ, 1.8392 ≤ x ∧ x ≤ 1.8393 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.8392 1.8393) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8392 : ℝ) ≤ 1.8393 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.8392)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.8393) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the token morphism, the tribonacci constant 1.83928... -/
noncomputable def q2 : ℝ := Classical.choose q50

lemma q15 : 1.8392 ≤ q2 ∧ q2 ≤ 1.8393 ∧ q2 ^ 3 - q2 ^ 2 - q2 - 1 = 0 :=
  Classical.choose_spec q50

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := (q2 ^ 2 - 1) / 2

lemma q18 : 1.19132 ≤ cc ∧ cc ≤ 1.19152 := by
  obtain ⟨h1, h2, -⟩ := q15
  unfold cc
  constructor <;> nlinarith

/-! ### Deviation and weight of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) - cc * (s.length : ℝ)

lemma q24 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma q79 (k : ℕ) : g [k] = k - cc := by
  simp [g]

lemma q87 (s : List ℕ) (hs : q9 s) :
    s.sum = s.count 1 + 2 * s.count 2 ∧ s.length = s.count 0 + s.count 1 + s.count 2 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q16 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma q46 (s : List ℕ) (hs : q9 s) :
    (q0 s).count 0 = s.count 2 ∧ (q0 s).count 1 = s.count 0 + s.count 2 ∧
      (q0 s).count 2 = s.count 1 + s.count 2 := by
  induction s with
  | nil => simp [q0]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q16 hs
    obtain ⟨h1, h2, h3⟩ := ih hs'
    rw [q26, List.count_append, List.count_append, List.count_append]
    interval_cases k <;> simp [q7, List.count_cons] <;> omega

lemma q38 (s : List ℕ) (hs : q9 s) :
    g s = -cc * (s.count 0 : ℝ) + (1 - cc) * (s.count 1 : ℝ) + (2 - cc) * (s.count 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := q87 s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- The deviation satisfies the recurrence of the two other eigenvalues. -/
lemma q80 (s : List ℕ) (hs : q9 s) :
    g (q0 (q0 s)) = (1 - q2) * g (q0 s) - g s / q2 := by
  obtain ⟨hl1, -, hp⟩ := q15
  have hl : 0 < q2 := by linarith
  have hv := q34 s
  obtain ⟨a1, a2, a3⟩ := q46 s hs
  obtain ⟨b1, b2, b3⟩ := q46 (q0 s) hv
  have key : g (q0 (q0 s)) * q2 = (1 - q2) * g (q0 s) * q2 - g s := by
    rw [q38 _ (q34 _), q38 _ hv, q38 _ hs, b1, b2, b3, a1, a2, a3]
    unfold cc
    push_cast
    linear_combination ((s.count 0 : ℝ) * (-1 / 2 - q2 / 2) +
      (s.count 1 : ℝ) * (-3 / 2 - q2 / 2) + (s.count 2 : ℝ) * (-5 / 2 - 3 * q2 / 2)) * hp
  have hl0 : q2 ≠ 0 := ne_of_gt hl
  field_simp
  linear_combination key

lemma q83 (x : ℕ) (hx : x ≤ 2) : |g [x]| ≤ 1.2 ∧ |g (q7 x)| ≤ 1.2 * 1.3 := by
  obtain ⟨hc1, hc2⟩ := q18
  have e0 : g [0] = -cc := by simp [g]
  have e1 : g [1] = 1 - cc := by simp [g]
  have e2 : g [2] = 2 - cc := by simp [g]
  have e3 : g [2, 0, 1] = 3 - 3 * cc := by simp [g] <;> ring
  interval_cases x
  · rw [show q7 0 = [1] from rfl, e0, e1, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show q7 1 = [2] from rfl, e1, e2, abs_le, abs_le]
    constructor <;> constructor <;> linarith
  · rw [show q7 2 = [2, 0, 1] from rfl, e2, e3, abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma q82 : ∀ j, ∀ x, x ≤ 2 →
    |g (q0^[j] [x])| ≤ 1.2 * 1.3 ^ j ∧ |g (q0^[j + 1] [x])| ≤ 1.2 * 1.3 ^ (j + 1) := by
  obtain ⟨hl1, hl2, -⟩ := q15
  intro j
  induction j with
  | zero =>
    intro x hx
    have h := q83 x hx
    simp only [Function.iterate_zero, id, pow_zero, mul_one, zero_add, pow_one,
      Function.iterate_one, q21]
    exact h
  | succ j ih =>
    intro x hx
    refine ⟨(ih x hx).2, ?_⟩
    have hv : q9 (q0^[j] [x]) := q22 j _ (by intro y hy; simp at hy; omega)
    have e : q0^[j + 1 + 1] [x] = q0 (q0 (q0^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : q0^[j + 1] [x] = q0 (q0^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, q80 _ hv, ← e1]
    obtain ⟨h0, h1⟩ := ih x hx
    have hl : 0 < q2 := by linarith
    have hp : 0 ≤ (1.3 : ℝ) ^ j := by positivity
    have hA : (q2 - 1) * |g (q0^[j + 1] [x])| ≤ (q2 - 1) * (1.2 * 1.3 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : |g (q0^[j] [x])| / q2 ≤ (1.2 * 1.3 ^ j) / q2 :=
      div_le_div_of_nonneg_right h0 hl.le
    have hinv : (1.2 * 1.3 ^ j) / q2 ≤ 0.5438 * (1.2 * 1.3 ^ j) := by
      rw [div_le_iff₀ hl]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hl1)]
    have e1' : (1.3 : ℝ) ^ (j + 1) = 1.3 ^ j * 1.3 := pow_succ _ _
    have e2' : (1.3 : ℝ) ^ (j + 1 + 1) = 1.3 ^ j * 1.3 * 1.3 := by rw [pow_succ, pow_succ]
    have hC : (q2 - 1) * (1.2 * 1.3 ^ (j + 1)) ≤ 0.8393 * (1.2 * 1.3 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |(1 - q2) * g (q0^[j + 1] [x]) - g (q0^[j] [x]) / q2|
        ≤ |(1 - q2) * g (q0^[j + 1] [x])| + |g (q0^[j] [x]) / q2| := by
          have h := abs_add_le ((1 - q2) * g (q0^[j + 1] [x])) (-(g (q0^[j] [x]) / q2))
          rwa [← sub_eq_add_neg, abs_neg] at h
      _ = (q2 - 1) * |g (q0^[j + 1] [x])| + |g (q0^[j] [x])| / q2 := by
          rw [abs_mul, abs_div, abs_of_pos hl, abs_of_neg (by linarith : 1 - q2 < 0), neg_sub]
      _ ≤ 1.2 * 1.3 ^ (j + 1 + 1) := by
          linarith [hA, hB, hinv, hC, e1', e2', hp]

/-! ### Prefixes of token lists -/

lemma q65 (j : ℕ) : ∀ u v, q0^[j] (u ++ v) = q0^[j] u ++ q0^[j] v :=
  q27 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma q72 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 2 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q9 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [List.append_nil] at h
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := q16 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q24,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q24]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

lemma q81 (J : ℕ) : ∀ u : List ℕ, q9 u →
    |g (q0^[J] u)| ≤ u.length * (1.2 * 1.3 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [q63]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := q16 hu
    rw [show y :: u = [y] ++ u from rfl, q27, q24, List.length_append]
    have a1 := (q82 J y hy).1
    have a2 := ih hu'
    have a3 := abs_add_le (g (q0^[J] [y])) (g (q0^[J] u))
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

/-- |g| over the prefixes of q0^J(x). -/
lemma q71 (J : ℕ) : ∀ x, x ≤ 2 → ∀ i ≤ (q0^[J] [x]).length,
    |g ((q0^[J] [x]).take i)| ≤ 12 * 1.3 ^ J := by
  obtain ⟨hc1, hc2⟩ := q18
  induction J with
  | zero =>
    intro x hx i hi
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, q79]
      rw [abs_le]
      interval_cases x <;> norm_num <;> constructor <;> linarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
    have e : q0^[J + 1] [x] = q0^[J] (q7 x) := by
      rw [Function.iterate_succ_apply, q21]
    rw [e] at hi ⊢
    obtain ⟨q, hq, hq'⟩ := q72 (q0^[J]) (q65 J) _ (by positivity) ih (q7 x)
      (q35 x) i hi
    have hlen : (q7 x).length ≤ 3 := by
      rcases x with _ | _ | x <;> simp [q7]
    have hvq : q9 ((q7 x).take q) := by
      intro y hy
      exact q35 x y (List.mem_of_mem_take hy)
    have hfirst : |g (q0^[J] ((q7 x).take q))| ≤ 3 * (1.2 * 1.3 ^ J) := by
      have h := q81 J _ hvq
      have hl : (((q7 x).take q).length : ℝ) ≤ 3 := by
        have : ((q7 x).take q).length ≤ 3 := by rw [List.length_take]; omega
        exact_mod_cast this
      have hpos : 0 ≤ 1.2 * (1.3 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((q0^[J] (q7 x)).take i)| ≤
        |g (q0^[J] ((q7 x).take q))| + 12 * 1.3 ^ J := by
      have := abs_sub_abs_le_abs_sub (g ((q0^[J] (q7 x)).take i))
        (g (q0^[J] ((q7 x).take q)))
      linarith
    rw [pow_succ]
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q39 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma q51 (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, List.count_replicate, List.count_cons]

lemma q101 (s : List ℕ) : gL (q4 s) = g s := by
  induction s with
  | nil => simp [gL, g, q4]
  | cons k s ih =>
    rw [q19, q39, q51, ih, show k :: s = [k] ++ s from rfl, q24]

lemma q84 (k : ℕ) (hk : k ≤ 2) (r : ℕ) : |gL ((tok k).take r)| ≤ 3 := by
  obtain ⟨hc1, hc2⟩ := q18
  rcases r with _ | r
  · simp [gL]
  · obtain ⟨m, hm, e⟩ : ∃ m, m ≤ 2 ∧ (tok k).take (r + 1) = 1 :: List.replicate m 0 :=
      ⟨min r k, by omega, by simp [tok, List.take_replicate]⟩
    have hg : gL (1 :: List.replicate m 0) = m - cc := by
      simp [gL, List.count_replicate, List.count_cons]
    rw [e, hg, abs_le]
    have h2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    constructor <;> linarith

lemma q85 : ∀ S : List ℕ, q9 S → ∀ t ≤ (q4 S).length,
    ∃ i ≤ S.length, |gL ((q4 S).take t) - g (S.take i)| ≤ 3 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [q4] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q16 hv
    rw [q19] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (tok k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using q84 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (tok k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q39, q51,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q24]
      have : g [k] + gL ((q4 S).take (t - (tok k).length)) - (g [k] + g (S.take i)) =
          gL ((q4 S).take (t - (tok k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

lemma q54 (J : ℕ) : Y (J + 1) = q4 (q0^[J] [2]) := by
  unfold Y
  rw [q23]

/-- Over the prefixes of 0 Y (J + 1), |g| <= 12 1.3^J + 4. -/
lemma q45 (J N : ℕ) (hN : N ≤ (Y (J + 1)).length + 1) :
    |gL ((0 :: Y (J + 1)).take N)| ≤ 12 * 1.3 ^ J + 4 := by
  have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
  rcases N with _ | N
  · simp only [List.take_zero, gL, List.count_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith
  · rw [q54] at hN ⊢
    rw [List.take_succ_cons, show (0 :: (q4 (q0^[J] [2])).take N) =
      [0] ++ (q4 (q0^[J] [2])).take N from rfl, q39]
    obtain ⟨i, hi, hi'⟩ := q85 _ (q22 J _ q33) N (by omega)
    have h := q71 J 2 (by norm_num) i hi
    have h0 : gL [0] = 1 := by simp [gL]
    have h1 := abs_sub_abs_le_abs_sub (gL ((q4 (q0^[J] [2])).take N)) (g ((q0^[J] [2]).take i))
    have h2 := abs_add_le (gL [0]) (gL ((q4 (q0^[J] [2])).take N))
    rw [h0, abs_one] at h2
    rw [h0]
    linarith

/-! ### The length of the words Y -/

/-- The weight of a token: q2^k for the token k. -/
noncomputable def wt (k : ℕ) : ℝ := q2 ^ k

/-- The weight of a token list; q0 multiplies it by q2. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma q43 (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma q98 (s : List ℕ) (hs : q9 s) : Phi (q0 s) = q2 * Phi s := by
  obtain ⟨-, -, hp⟩ := q15
  induction s with
  | nil => simp [Phi, q0]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q16 hs
    rw [q26, q43, ih hs', show k :: s = [k] ++ s from rfl, q43, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, q7, wt] <;>
      first | ring1 | linear_combination (-1 : ℝ) * hp | linear_combination hp

lemma q99 (J : ℕ) : Phi (q0^[J] [2]) = q2 ^ (J + 2) := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', q98 _ (q22 J _ q33), ih, pow_succ]
    ring

lemma q75 (s : List ℕ) (hs : q9 s) : 0.88 * Phi s ≤ ((q4 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := q15
  induction s with
  | nil => simp [Phi, q4]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q16 hs
    rw [q19, List.length_append, show k :: s = [k] ++ s from rfl, q43]
    push_cast
    have := ih hs'
    have hk' : 0.88 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, tok] <;> norm_num <;> nlinarith
    linarith

lemma q96 (J : ℕ) : 0.88 * q2 ^ (J + 2) ≤ ((Y (J + 1)).length : ℝ) := by
  rw [q54, ← q99 J]
  exact q75 _ (q22 J _ q33)

lemma q95 {m n : ℕ} (h : m ≤ n) : (Y m).length ≤ (Y n).length :=
  (q31 h).length_le

/-! ### Counting along the fixed point -/

lemma q94 (n : ℕ) : ∀ x ∈ Y n, x ≤ 1 := by
  intro x hx
  unfold Y at hx
  simp only [q4, List.mem_flatMap, tok, List.mem_cons, List.mem_replicate] at hx
  obtain ⟨k, -, hk⟩ := hx
  omega

lemma q97 (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Y i).length + 1 := by have := q41 i; omega
  rw [q42 i i hi]
  rcases i with _ | j
  · simp
  · rw [List.getD_cons_succ]
    have hj : j < (Y (j + 1)).length := by omega
    rw [List.getD_eq_getElem _ _ hj]
    exact q94 _ _ (List.getElem_mem hj)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q30 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q55 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q52 (n N : ℕ) (hN : N ≤ (Y n).length + 1) :
    Z N = ((0 :: Y n).take N).count 0 ∧ O N = ((0 :: Y n).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (0 :: Y n).length := by simp; omega
    have hW : W N = (0 :: Y n)[N] := by
      rw [q42 n N (by omega), List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q30, q55, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q57 (n N : ℕ) (hN : N ≤ (Y n).length + 1) : D N = gL ((0 :: Y n).take N) := by
  obtain ⟨h1, h2⟩ := q52 n N hN
  simp [D, gL, h1, h2]

lemma q20 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q55, q30]
    have := q97 N
    split_ifs <;> omega

lemma q73 (J : ℕ) (hJ : 11 ≤ J) : 38 * 1.3 ^ J + 13 < q2 ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q15
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.8392 : ℝ) ^ 11 ≤ q2 ^ 11 := pow_le_pow_left₀ (by norm_num) hl1 11
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ q2 ^ J := by positivity
    nlinarith

lemma q32 : (Y 11).length = 1431 := by decide +kernel

lemma q76 (J : ℕ) : 1.8392 * q2 ^ J ≤ q2 ^ (J + 1) := by
  obtain ⟨hl1, -, -⟩ := q15
  have hp : 0 ≤ q2 ^ J := by positivity
  rw [pow_succ]
  nlinarith

lemma q74 (J : ℕ) (L N : ℝ) (hL : 0.88 * q2 ^ (J + 1) ≤ L) (hLN : L + 1 < N) :
    1.6184 * q2 ^ J < N := by
  obtain ⟨hl1, -, -⟩ := q15
  have h2 := q76 J
  have hp : 0 ≤ q2 ^ J := by positivity
  linarith

/-- For N > 1432 there is a q36 J >= 11 with 1.6184 q2^J < N and |D(N)| <= 12 1.3^J + 4. -/
lemma q36 (N : ℕ) (hN : 1432 < N) :
    ∃ J, 11 ≤ J ∧ 1.6184 * q2 ^ J < (N : ℝ) ∧ |D N| ≤ 12 * 1.3 ^ J + 4 := by
  have hex : ∃ J, N ≤ (Y (J + 1)).length + 1 := ⟨N, by have := q41 (N + 1); omega⟩
  classical
  have hJN : N ≤ (Y (Nat.find hex + 1)).length + 1 := Nat.find_spec hex
  have h11 := q32
  have hJ11 : 11 ≤ Nat.find hex := by
    by_contra h
    have := q95 (show Nat.find hex + 1 ≤ 11 by omega)
    omega
  have hmin : (Y (Nat.find hex)).length + 1 < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega
  have hlen := q96 (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega,
    show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hlen
  refine ⟨Nat.find hex, hJ11, ?_, ?_⟩
  · exact q74 _ _ _ hlen (by exact_mod_cast hmin)
  · rw [q57 (Nat.find hex + 1) N hJN]
    exact q45 _ N hJN

/-- Over every prefix of W longer than 1432 letters, |D| < N / 5. -/
lemma q56 (N : ℕ) (hN : 1432 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := q36 N hN
  have hp := q73 J hJ
  linarith

/-- |D(N)|^2 <= 28900 N for every N >= 1. -/
lemma D_sq (N : ℕ) (hN : 1 ≤ N) : D N ^ 2 ≤ 28900 * N := by
  obtain ⟨hl1, hl2, -⟩ := q15
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases le_or_gt N 1432 with h | h
  · have h11 := q32
    have hb : |gL ((0 :: Y 11).take N)| ≤ 12 * 1.3 ^ 10 + 4 :=
      q45 10 N (by show N ≤ (Y 11).length + 1; omega)
    rw [q57 11 N (by omega)]
    have h1 : |gL ((0 :: Y 11).take N)| ≤ 170 := by
      have : (12 : ℝ) * 1.3 ^ 10 + 4 ≤ 170 := by norm_num
      exact le_trans hb this
    have h2 : gL ((0 :: Y 11).take N) ^ 2 ≤ 170 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    clear hb h1 h11
    generalize gL ((0 :: Y 11).take N) = x at h2 ⊢
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := q36 N h
    have hp : 0 ≤ (1.3 : ℝ) ^ J := by positivity
    have h1 : D N ^ 2 ≤ (12 * 1.3 ^ J + 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : ((1.3 : ℝ) ^ J) ^ 2 ≤ q2 ^ J := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    have h3 : (1 : ℝ) ≤ 1.3 ^ J := one_le_pow₀ (by norm_num)
    have h4 : (12 * 1.3 ^ J + 4) ^ 2 ≤ 256 * ((1.3 : ℝ) ^ J) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : (0 : ℝ) ≤ 7 * 1.3 ^ J + 1)]
    have hlp : 0 ≤ q2 ^ J := by positivity
    clear hD
    linarith

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = (q2^2 + 1)/(q2^2 - 1) = q2 = 1.83928... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma q49 : 1.8392 ≤ m0 ∧ m0 ≤ 1.8395 := by
  obtain ⟨hc1, hc2⟩ := q18
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma q44 : (setOf (fun i => W i = 0)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q18
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, Z (B + 1 + j) = Z (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 0 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q30, if_neg hno, ih, add_zero]
  have h := q56 (B + 1 + (4 * Z (B + 1) + 1500)) (by omega)
  have hs := q20 (B + 1 + (4 * Z (B + 1) + 1500))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨h1, -⟩ := h
  have hO : (O (B + 1 + (4 * Z (B + 1) + 1500)) : ℝ) =
      ((B + 1 + (4 * Z (B + 1) + 1500) : ℕ) : ℝ) - Z (B + 1) := by
    have : (O (B + 1 + (4 * Z (B + 1) + 1500)) : ℝ) + Z (B + 1) =
        ((B + 1 + (4 * Z (B + 1) + 1500) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hO] at h1
  generalize hz : (Z (B + 1) : ℝ) = z at h1
  have hz0 : 0 ≤ z := by rw [← hz]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (4 * Z (B + 1) + 1500) : ℕ) : ℝ) = (B : ℝ) + 1 + (4 * z + 1500) := by
    rw [← hz]; push_cast; ring
  rw [hz'] at h1
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc1 hz0
  have hQ := mul_le_mul_of_nonneg_right hc1 hB0
  clear hconst hs hO hz hz' hB
  nlinarith [hP, hQ]

lemma q29 (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hinf := q44
  have hZp : Z (Nat.nth (fun i => W i = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hZ1 : Z (a n) = n := by
    unfold a
    rw [q30, if_pos hWp, hZp]
    omega
  refine ⟨hZ1, ?_⟩
  have := q20 (a n)
  omega

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma q53 (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := q18
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := q29 n hn
  have hle : n ≤ a n := by have := q20 (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 28392 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 28392 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma q89 : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 28392 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil =>
    intro t z _ i hi
    simp at hi
  | cons x l ih =>
    intro t z h i hi hx
    by_cases h0 : x = 0
    · subst h0
      have h' : 10000 * (t + 1) < 28392 * (z + 1) ∧ chk l (t + 1) (z + 1) = true := by
        simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (z + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((0 :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 + 1 := by
          simp [List.take_succ_cons, List.count_cons]
        rw [e]
        omega
    · have h' : chk l (t + 1) z = true := by simpa [chk, h0] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h0
      · have := ih (t + 1) z h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 := by
          simp [List.take_succ_cons, List.count_cons, h0]
        rw [e]
        omega

lemma q88 : chk (0 :: Y 11) 0 0 = true := by decide +kernel

lemma q90 : ∀ t < 1432, (0 :: Y 11).getD t 0 = 0 →
    10000 * (t + 1) < 28392 * ((0 :: Y 11).take (t + 1)).count 0 := by
  intro t ht hW
  have h := q89 (0 :: Y 11) 0 0 q88 t (by simp [q32]; omega) hW
  simpa using h

lemma q91 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 1432) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q49
  obtain ⟨hZ, hO⟩ := q29 n hn
  have hinf := q44
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 0) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 0) (n - 1) with ht
  have hlen := q32
  have hW : (0 :: Y 11).getD t 0 = 0 := by rw [← q42 11 t (by omega)]; exact hWp
  have hc := q90 t (by omega) hW
  have hZ' : ((0 :: Y 11).take (t + 1)).count 0 = n := by
    rw [← (q52 11 (t + 1) (by omega)).1, ← ha', hZ]
  rw [hZ'] at hc
  have hle : n ≤ a n := by have := q20 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 28392 * n := by
    rw [ha']
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.8392 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma q92 (n : ℕ) (hn : 1 ≤ n) (ha : 1432 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q18
  have hc : 0 < cc := by linarith
  have hD := q56 (a n) ha
  obtain ⟨hZ, hO⟩ := q29 n hn
  have hle : n ≤ a n := by have := q20 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := q53 n hn
  have hDdef : D (a n) = (n : ℝ) - cc * ((a n : ℝ) - n) := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m0 - (a n : ℝ) / n = (m0 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hA0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have hP : 1.19132 * (a n : ℝ) ≤ cc * a n := mul_le_mul_of_nonneg_right hc1 hA0
  have hQ1 : 1.19132 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 1.19152 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  have hE : cc * ((a n : ℝ) - n) = cc * a n - cc * n := by ring
  rw [hE] at hD1 hD2 ⊢
  constructor
  · rw [lt_div_iff₀ hnpos, lt_div_iff₀ hc]
    linarith
  · rw [div_lt_iff₀ hnpos, div_lt_iff₀ hc]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.83..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (1.83 ≤ m ∧ m < 1.84) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q49
  obtain ⟨hc1, hc2⟩ := q18
  have hc : 0 < cc := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
    intro n hn
    rcases le_or_gt (a n) 1432 with h | h
    · exact q91 n hn h
    · exact q92 n hn h
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (28900 * 3 / cc ^ 2 / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (28900 * 3 / cc ^ 2)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hZ, hO⟩ := q29 n hn
  have hle : n ≤ a n := by have := q20 (a n); omega
  have hsq := D_sq (a n) (le_trans hn hle)
  have hb := hbound n hn
  have ha3 : (a n : ℝ) ≤ 3 * n := by
    have h1 : (a n : ℝ) / n < 2.8395 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hdev := q53 n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
    rw [← hdev]
    field_simp
    ring
  have key : ((a n : ℝ) / n - m0) ^ 2 = D (a n) ^ 2 / (cc ^ 2 * n ^ 2) := by
    rw [e]
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hnpos]
  have hD3 : D (a n) ^ 2 ≤ 28900 * (3 * n) := by
    have : (28900 : ℝ) * (a n) ≤ 28900 * (3 * n) := by linarith
    linarith
  have e2 : 28900 * 3 / cc ^ 2 * (cc ^ 2 * (n : ℝ) ^ 2) = 28900 * 3 * n ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [hD3, hnpos]

end OMA.S_oeis_a288634

theorem OMA.solution : type_of% @OMA.S_oeis_a288634.main :=
  OMA.S_oeis_a288634.conjecture
