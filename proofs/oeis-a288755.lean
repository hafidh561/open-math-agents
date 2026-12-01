import OMAStatements.S_oeis_a288755

namespace OMA.S_oeis_a288755

open Filter Topology





/-! ### One pass -/

/-- A word is closed when the pass over it followed by any word is the pass over it followed by
the pass over that word. -/
def q78 (u : List ℕ) : Prop := ∀ y, step (u ++ y) = step u ++ step y

lemma closed_append {u v : List ℕ} (hu : q78 u) (hv : q78 v) : q78 (u ++ v) := by
  intro y
  rw [List.append_assoc, hu (v ++ y), hv y, hu v, List.append_assoc]

/-! ### Tokens -/

/-- The tokens A = 00, B = 1000, C = 01000, D = 11000, E = 011000. -/
def tok : ℕ → List ℕ
  | 0 => [0, 0]
  | 1 => [1, 0, 0, 0]
  | 2 => [0, 1, 0, 0, 0]
  | 3 => [1, 1, 0, 0, 0]
  | _ => [0, 1, 1, 0, 0, 0]

/-- All tokens are 0, 1, 2, 3 or 4. -/
def q85 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma q30 (k : ℕ) (hk : k ≤ 4) : q78 (tok k) := by
  interval_cases k <;> exact fun _ => rfl

/-- The word of a list of tokens. -/
def q92 (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens under one pass: A -> B, B -> AE, C -> AAD, D -> BD, E -> CD. -/
def q93 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [0, 4]
  | 2 => [0, 0, 3]
  | 3 => [1, 3]
  | _ => [2, 3]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap q93

lemma q38 (k : ℕ) (s : List ℕ) : q92 (k :: s) = tok k ++ q92 s := by
  simp [q92]

lemma q16 (u v : List ℕ) : q92 (u ++ v) = q92 u ++ q92 v := by
  simp [q92]

lemma q51 (k : ℕ) (s : List ℕ) : tau (k :: s) = q93 k ++ tau s := by
  simp [tau]

lemma q32 (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma q28 (k : ℕ) : tau [k] = q93 k := by
  simp [tau]

lemma q33 (k : ℕ) : q85 (q93 k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [q93] at hx <;> omega

lemma q37 (s : List ℕ) : q85 (tau s) := by
  intro x hx
  simp only [tau, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q33 k x hk

lemma q25 {k : ℕ} {s : List ℕ} (h : q85 (k :: s)) : k ≤ 4 ∧ q85 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q12 {x : ℕ} (hx : x ≤ 4) : q85 [x] := by
  intro y hy
  simp at hy
  omega

lemma q60 (k : ℕ) (hk : k ≤ 4) : step (tok k) = q92 (q93 k) := by
  interval_cases k <;> rfl

lemma q47 (s : List ℕ) (hs : q85 s) : step (q92 s) = q92 (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    rw [q38, q30 k hk, q60 k hk, ih hs', q51, q16]

lemma q2 (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q32, ih]

lemma q7 (n : ℕ) (s : List ℕ) (hs : q85 s) : q85 (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q37 _

lemma q20 (k : ℕ) : q93 k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [q93]

lemma q31 (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q51]
    intro h
    exact q20 k (List.append_eq_nil_iff.mp h).1

lemma q4 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q31 s hs)

lemma q6 (s : List ℕ) (hs : q85 s) : 2 * s.length ≤ (q92 s).length := by
  induction s with
  | nil => simp [q92]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    rw [q38, List.length_append, List.length_cons]
    have := ih hs'
    interval_cases k <;> simp [tok] <;> omega

/-! ### The iterates -/

lemma q67 (n : ℕ) : iter n = q92 (tau^[n] [0]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih,
      q47 _ (q7 n _ (q12 (by norm_num))),
      ← Function.iterate_succ_apply' tau n]

/-- Iterate n + 2 is iterate n followed by the word of tau^n(E). -/
lemma q53 (n : ℕ) : iter (n + 2) = iter n ++ q92 (tau^[n] [4]) := by
  rw [q67, q67, Function.iterate_add_apply, show tau^[2] [0] = [0] ++ [4] from rfl,
    q2, q16]

lemma q0 (n : ℕ) : iter n <+: iter (n + 2) := by
  rw [q53]
  exact List.prefix_append _ _

lemma q1 (n : ℕ) : n + 2 ≤ (iter n).length ∧ n + 3 ≤ (iter (n + 1)).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    rw [show n + 1 + 1 = n + 2 from rfl, q53, List.length_append]
    have h2 := q6 (tau^[n] [4]) (q7 _ _ (q12 (by norm_num)))
    have h3 := List.length_pos_of_ne_nil (q4 n [4] (by simp))
    omega

lemma q21 (n : ℕ) : n + 2 ≤ (iter n).length := (q1 n).1

lemma q14 (n : ℕ) : ∀ x ∈ iter n, x ≤ 1 := by
  intro x hx
  rw [q67] at hx
  simp only [q92, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  rcases k with _ | _ | _ | _ | k <;> simp [tok] at hk <;> omega

lemma q19 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

/-! ### The limiting word -/

/-- The residue mod 2 of the iterates whose limit is W. -/
def res : ℕ := 0

/-- V k: iterate 2k + res. -/
def V (k : ℕ) : List ℕ := iter (2 * k + res)

lemma q11 (k : ℕ) : V k <+: V (k + 1) := by
  unfold V
  rw [show 2 * (k + 1) + res = 2 * k + res + 2 by ring]
  exact q0 _

lemma q54 {k k' : ℕ} (h : k ≤ k') : V k <+: V k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (q11 k')

lemma q55 (k : ℕ) : k + 2 ≤ (V k).length := by
  unfold V
  have := q21 (2 * k + res)
  omega

lemma q94 (k i : ℕ) (hi : i < (V k).length) : W i = (V k).getD i 0 := by
  have hW : W i = (V (i + 1)).getD i 0 := rfl
  have hi' : i < (V (i + 1)).length := by have := q55 (i + 1); omega
  rw [hW]
  rcases le_total (i + 1) k with h | h
  · exact q19 (q54 h) hi'
  · exact (q19 (q54 h) hi).symm

/-! ### The real roots of x^5 - x^4 - x^3 - 3x + 2 -/

lemma q29 :
    ∃ x : ℝ, 1.846225 ≤ x ∧ x ≤ 1.846226 ∧ x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2)
      (Set.Icc 1.846225 1.846226) := by fun_prop
  have h := intermediate_value_Icc (show (1.846225 : ℝ) ≤ 1.846226 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) 1.846225)
      ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) 1.846226) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

lemma q42 :
    ∃ x : ℝ, -1.386768 ≤ x ∧ x ≤ -1.386767 ∧ x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2)
      (Set.Icc (-1.386768) (-1.386767)) := by fun_prop
  have h := intermediate_value_Icc (show (-1.386768 : ℝ) ≤ -1.386767 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) (-1.386768))
      ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) (-1.386767)) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

lemma q41 :
    ∃ x : ℝ, 0.584102 ≤ x ∧ x ≤ 0.584103 ∧ x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2)
      (Set.Icc 0.584102 0.584103) := by fun_prop
  have h := intermediate_value_Icc' (show (0.584102 : ℝ) ≤ 0.584103 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) 0.584103)
      ((fun x : ℝ => x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2) 0.584102) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root, 1.84622..., the growth rate of the iterates. -/
noncomputable def lam : ℝ := Classical.choose q29

/-- The negative real root, -1.38676... -/
noncomputable def mu : ℝ := Classical.choose q42

/-- The real root inside the unit disk, 0.58410... -/
noncomputable def nu : ℝ := Classical.choose q41

lemma q49 :
    1.846225 ≤ lam ∧ lam ≤ 1.846226 ∧ lam ^ 5 - lam ^ 4 - lam ^ 3 - 3 * lam + 2 = 0 :=
  Classical.choose_spec q29

lemma q66 : -1.386768 ≤ mu ∧ mu ≤ -1.386767 ∧ mu ^ 5 - mu ^ 4 - mu ^ 3 - 3 * mu + 2 = 0 :=
  Classical.choose_spec q42

lemma q65 : 0.584102 ≤ nu ∧ nu ≤ 0.584103 ∧ nu ^ 5 - nu ^ 4 - nu ^ 3 - 3 * nu + 2 = 0 :=
  Classical.choose_spec q41

lemma q52 : 3.4085467 ≤ lam ^ 2 ∧ lam ^ 2 ≤ 3.4085505 ∧ 6.2929442 ≤ lam ^ 3 ∧
    lam ^ 3 ≤ 6.2929545 ∧ 11.6181909 ≤ lam ^ 4 ∧ lam ^ 4 ≤ 11.6182162 := by
  obtain ⟨h1, h2, -⟩ := q49
  have a2 := pow_le_pow_left₀ (by norm_num) h1 2
  have b2 := pow_le_pow_left₀ (by linarith) h2 2
  have a3 := pow_le_pow_left₀ (by norm_num) h1 3
  have b3 := pow_le_pow_left₀ (by linarith) h2 3
  have a4 := pow_le_pow_left₀ (by norm_num) h1 4
  have b4 := pow_le_pow_left₀ (by linarith) h2 4
  norm_num at a2 b2 a3 b3 a4 b4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The limiting number of letters 0 per letter 1, 2.53306... -/
noncomputable def cc : ℝ := -1 / 2 - lam / 4 - 3 * lam ^ 2 / 4 + lam ^ 3 / 2 + lam ^ 4 / 4

lemma q36 : 2.53305 ≤ cc ∧ cc ≤ 2.53307 := by
  obtain ⟨h1, h2, -⟩ := q49
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := q52
  unfold cc
  constructor <;> linarith

/-! ### Deviation of words and token lists -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q40 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

/-- The deviation of a token list: the deviation of its word. -/
noncomputable def g (s : List ℕ) : ℝ := gL (q92 s)

lemma q58 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  unfold g
  rw [q16, q40]

lemma q9 (s : List ℕ) (hs : q85 s) :
    (q92 s).count 0 = 2 * s.count 0 + 3 * s.count 1 + 4 * s.count 2 + 3 * s.count 3 +
      4 * s.count 4 ∧ (q92 s).count 1 = s.count 1 + s.count 2 + 2 * s.count 3 + 2 * s.count 4 := by
  induction s with
  | nil => simp [q92]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    obtain ⟨h0, h1⟩ := ih hs'
    rw [q38, List.count_append, List.count_append, h0, h1]
    interval_cases k <;> simp [tok] <;> omega

lemma q50 (s : List ℕ) (hs : q85 s) :
    g s = 2 * (s.count 0 : ℝ) + (3 - cc) * (s.count 1 : ℝ) + (4 - cc) * (s.count 2 : ℝ) +
      (3 - 2 * cc) * (s.count 3 : ℝ) + (4 - 2 * cc) * (s.count 4 : ℝ) := by
  obtain ⟨h0, h1⟩ := q9 s hs
  unfold g gL
  rw [h0, h1]
  push_cast
  ring

lemma q26 (s : List ℕ) (hs : q85 s) :
    (tau s).count 0 = s.count 1 + 2 * s.count 2 ∧ (tau s).count 1 = s.count 0 + s.count 3 ∧
      (tau s).count 2 = s.count 4 ∧ (tau s).count 3 = s.count 2 + s.count 3 + s.count 4 ∧
      (tau s).count 4 = s.count 1 := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih hs'
    rw [q51, List.count_append, List.count_append, List.count_append, List.count_append,
      List.count_append]
    interval_cases k <;> simp [q93] <;> omega

/-- The deviation has no component along the Perron root: it follows the quartic
f(x)/(x - lam). -/
lemma q91 (s : List ℕ) (hs : q85 s) :
    g (tau (tau (tau (tau s)))) + (lam - 1) * g (tau (tau (tau s))) +
      (lam ^ 2 - lam - 1) * g (tau (tau s)) + (lam ^ 3 - lam ^ 2 - lam) * g (tau s) +
      (lam ^ 4 - lam ^ 3 - lam ^ 2 - 3) * g s = 0 := by
  obtain ⟨-, -, hf⟩ := q49
  have v1 := q37 s
  have v2 := q37 (tau s)
  have v3 := q37 (tau (tau s))
  have v4 := q37 (tau (tau (tau s)))
  obtain ⟨a0, a1, a2, a3, a4⟩ := q26 s hs
  obtain ⟨b0, b1, b2, b3, b4⟩ := q26 (tau s) v1
  obtain ⟨d0, d1, d2, d3, d4⟩ := q26 (tau (tau s)) v2
  obtain ⟨e0, e1, e2, e3, e4⟩ := q26 (tau (tau (tau s))) v3
  rw [q50 _ v4, q50 _ v3, q50 _ v2, q50 _ v1, q50 _ hs,
    e0, e1, e2, e3, e4, d0, d1, d2, d3, d4, b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]
  unfold cc
  push_cast
  linear_combination ((s.count 0 : ℝ) * (-5 / 4 - lam - lam ^ 2 / 4) +
    (s.count 1 : ℝ) * (-2 - 5 * lam / 4 - lam ^ 2 - lam ^ 3 / 4) +
    (s.count 2 : ℝ) * (-3 - 3 * lam / 2 - lam ^ 2 - lam ^ 3 / 4) +
    (s.count 3 : ℝ) * (-2 - 5 * lam / 4 - 7 * lam ^ 2 / 4 - lam ^ 3 / 2) +
    (s.count 4 : ℝ) * (-9 / 4 - 5 * lam / 4 - 7 * lam ^ 2 / 4 - lam ^ 3 / 2)) * hf

/-! ### Removing the real modes -/

/-- A root of x^5 - x^4 - x^3 - 3x + 2 other than lam is a root of the quartic. -/
lemma q80 (x : ℝ) (hx : x ^ 5 - x ^ 4 - x ^ 3 - 3 * x + 2 = 0) (hne : x ≠ lam) :
    x ^ 4 + (lam - 1) * x ^ 3 + (lam ^ 2 - lam - 1) * x ^ 2 + (lam ^ 3 - lam ^ 2 - lam) * x +
      (lam ^ 4 - lam ^ 3 - lam ^ 2 - 3) = 0 := by
  obtain ⟨-, -, hf⟩ := q49
  have h : (x - lam) * (x ^ 4 + (lam - 1) * x ^ 3 + (lam ^ 2 - lam - 1) * x ^ 2 +
      (lam ^ 3 - lam ^ 2 - lam) * x + (lam ^ 4 - lam ^ 3 - lam ^ 2 - 3)) = 0 := by
    linear_combination hx - hf
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- The coefficients of the cubic left after removing the nu-mode. -/
noncomputable def e2 : ℝ := lam - 1 + nu

noncomputable def e1 : ℝ := lam ^ 2 - lam - 1 + nu * e2

noncomputable def e0 : ℝ := lam ^ 3 - lam ^ 2 - lam + nu * e1

/-- The coefficients of the quadratic of the complex pair. -/
noncomputable def pp : ℝ := e2 + mu

noncomputable def qq : ℝ := e1 + mu * pp

lemma q97 : lam ^ 4 - lam ^ 3 - lam ^ 2 - 3 + nu * e0 = 0 := by
  obtain ⟨hl1, -, -⟩ := q49
  obtain ⟨-, hn2, hn⟩ := q65
  have h := q80 nu hn (fun h => by linarith)
  simp only [e0, e1, e2]
  linear_combination h

lemma q96 : e0 + mu * qq = 0 := by
  obtain ⟨hl1, -, -⟩ := q49
  obtain ⟨-, hm2, hm⟩ := q66
  obtain ⟨hn1, hn2, hn⟩ := q65
  have h1 := q80 mu hm (fun h => by linarith)
  have h2 := q80 nu hn (fun h => by linarith)
  have h : (mu - nu) * (e0 + mu * qq) = 0 := by
    simp only [qq, pp, e0, e1, e2]
    linear_combination h1 - h2
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) (by linarith)
  · exact h

/-- Corner bounds for a product of a nonpositive and a nonnegative interval quantity. -/
lemma q15 {x y x1 x2 y1 y2 : ℝ} (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hx0 : x2 ≤ 0)
    (hy1 : y1 ≤ y) (hy2 : y ≤ y2) (hy0 : 0 ≤ y1) : x1 * y2 ≤ x * y ∧ x * y ≤ x2 * y1 := by
  have a1 := mul_nonneg (sub_nonneg.2 hx1) (hy0.trans hy1)
  have a2 := mul_nonneg (neg_nonneg.2 (hx1.trans (hx2.trans hx0))) (sub_nonneg.2 hy2)
  have a3 := mul_nonneg (sub_nonneg.2 hx2) hy0
  have a4 := mul_nonneg (neg_nonneg.2 (hx2.trans hx0)) (sub_nonneg.2 hy1)
  constructor <;> nlinarith

/-- Corner bounds for a product of two nonnegative interval quantities. -/
lemma q18 {x y x1 x2 y1 y2 : ℝ} (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hx0 : 0 ≤ x1)
    (hy1 : y1 ≤ y) (hy2 : y ≤ y2) (hy0 : 0 ≤ y1) : x1 * y1 ≤ x * y ∧ x * y ≤ x2 * y2 := by
  have a1 := mul_nonneg (sub_nonneg.2 hx1) (hy0.trans hy1)
  have a2 := mul_nonneg hx0 (sub_nonneg.2 hy1)
  have a3 := mul_nonneg (sub_nonneg.2 hx2) (hy0.trans (hy1.trans hy2))
  have a4 := mul_nonneg (hx0.trans hx1) (sub_nonneg.2 hy2)
  constructor <;> nlinarith

lemma q39 : 0.043559 ≤ pp ∧ pp ≤ 0.043562 ∧ 1.33736 ≤ qq ∧ qq ≤ 1.33738 := by
  obtain ⟨hl1, hl2, -⟩ := q49
  obtain ⟨hm1, hm2, -⟩ := q66
  obtain ⟨hn1, hn2, -⟩ := q65
  obtain ⟨p1, p2, -, -, -, -⟩ := q52
  have he2 : 1.430327 ≤ e2 ∧ e2 ≤ 1.430329 := by unfold e2; constructor <;> linarith
  obtain ⟨ne1, ne2⟩ := q18 hn1 hn2 (by norm_num) he2.1 he2.2 (by norm_num)
  have he1 : 1.397777 ≤ e1 ∧ e1 ≤ 1.397786 := by unfold e1; constructor <;> linarith
  have hp : 0.043559 ≤ pp ∧ pp ≤ 0.043562 := by
    unfold pp
    constructor <;> linarith [he2.1, he2.2]
  obtain ⟨mp1, mp2⟩ := q15 hm1 hm2 (by norm_num) hp.1 hp.2 (by norm_num)
  refine ⟨hp.1, hp.2, ?_, ?_⟩ <;> unfold qq <;> linarith [he1.1, he1.2]

/-! ### The filtered deviations -/

/-- u x j: the deviation of tau^j(x). -/
noncomputable def u (x j : ℕ) : ℝ := g (tau^[j] [x])

/-- v x j: u without its nu-mode. -/
noncomputable def v (x j : ℕ) : ℝ := u x (j + 1) - nu * u x j

/-- w x j: v without its mu-mode. -/
noncomputable def w (x j : ℕ) : ℝ := v x (j + 1) - mu * v x j

lemma q90 (x j : ℕ) (hx : x ≤ 4) :
    u x (j + 4) + (lam - 1) * u x (j + 3) + (lam ^ 2 - lam - 1) * u x (j + 2) +
      (lam ^ 3 - lam ^ 2 - lam) * u x (j + 1) + (lam ^ 4 - lam ^ 3 - lam ^ 2 - 3) * u x j = 0 := by
  have hv : q85 (tau^[j] [x]) := q7 j _ (q12 hx)
  have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
  have e2 : tau^[j + 2] [x] = tau (tau (tau^[j] [x])) := by
    rw [show j + 2 = j + 1 + 1 from rfl, Function.iterate_succ_apply', e1]
  have e3 : tau^[j + 3] [x] = tau (tau (tau (tau^[j] [x]))) := by
    rw [show j + 3 = j + 2 + 1 from rfl, Function.iterate_succ_apply', e2]
  have e4 : tau^[j + 4] [x] = tau (tau (tau (tau (tau^[j] [x])))) := by
    rw [show j + 4 = j + 3 + 1 from rfl, Function.iterate_succ_apply', e3]
  unfold u
  rw [e4, e3, e2, e1]
  exact q91 _ hv

lemma q89 (x j : ℕ) (hx : x ≤ 4) :
    v x (j + 3) + e2 * v x (j + 2) + e1 * v x (j + 1) + e0 * v x j = 0 := by
  have h := q90 x j hx
  have hq := q97
  unfold v
  rw [show j + 3 + 1 = j + 4 from rfl, show j + 2 + 1 = j + 3 from rfl,
    show j + 1 + 1 = j + 2 from rfl]
  simp only [e0, e1, e2] at hq ⊢
  linear_combination h - u x j * hq

lemma q88 (x j : ℕ) (hx : x ≤ 4) : w x (j + 2) + pp * w x (j + 1) + qq * w x j = 0 := by
  have h := q89 x j hx
  have hr := q96
  unfold w
  rw [show j + 2 + 1 = j + 3 from rfl, show j + 1 + 1 = j + 2 from rfl]
  simp only [qq, pp] at hr ⊢
  linear_combination h - v x j * hr

/-! ### The quadratic form of the complex pair -/

/-- The quadratic form along w. -/
noncomputable def E (x j : ℕ) : ℝ := w x (j + 1) ^ 2 + pp * w x (j + 1) * w x j + qq * w x j ^ 2

lemma q82 (x j : ℕ) (hx : x ≤ 4) : E x (j + 1) = qq * E x j := by
  have h := q88 x j hx
  have e : w x (j + 2) = -(pp * w x (j + 1) + qq * w x j) := by linarith
  unfold E
  rw [show j + 1 + 1 = j + 2 from rfl, e]
  ring

lemma q95 (x j : ℕ) : 1.336 * w x j ^ 2 ≤ E x j := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := q39
  unfold E
  have h : w x (j + 1) ^ 2 + pp * w x (j + 1) * w x j + qq * w x j ^ 2 =
      (w x (j + 1) + pp / 2 * w x j) ^ 2 + (qq - pp ^ 2 / 4) * w x j ^ 2 := by ring
  rw [h]
  have h2 : 1.336 ≤ qq - pp ^ 2 / 4 := by nlinarith
  have h3 : 0 ≤ w x j ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (w x (j + 1) + pp / 2 * w x j)]

lemma q64 (x j : ℕ) : 0 ≤ E x j := by
  have := q95 x j
  have h3 : 0 ≤ w x j ^ 2 := sq_nonneg _
  linarith

lemma q99 (x j : ℕ) (hx : x ≤ 4) (K : ℝ) (h0 : E x 0 ≤ K) : E x j ≤ K * 1.3456 ^ j := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := q39
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [q82 x j hx, pow_succ (1.3456 : ℝ) j]
    have h1 := q64 x j
    have h2 := mul_le_mul_of_nonneg_right (show qq ≤ 1.3456 by linarith) h1
    have h3 : 0 ≤ (1.3456 : ℝ) ^ j := by positivity
    nlinarith

lemma q69 (x j : ℕ) (hx : x ≤ 4) (K Kw : ℝ) (h0 : E x 0 ≤ K) (hK : K ≤ 1.336 * Kw ^ 2)
    (hKw : 0 ≤ Kw) : |w x j| ≤ Kw * 1.16 ^ j := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h1 := q95 x j
  have h2 := q99 x j hx K h0
  have e : (Kw * (1.16 : ℝ) ^ j) ^ 2 = Kw ^ 2 * 1.3456 ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [e]
  have hp : 0 ≤ (1.3456 : ℝ) ^ j := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK hp]

lemma q70 (x j : ℕ) (Kw Kp Kv : ℝ) (hw : ∀ j, |w x j| ≤ Kw * 1.16 ^ j)
    (h0 : |v x 0| ≤ Kv - Kp) (hKp : Kw ≤ 0.2267 * Kp) (hKp0 : 0 ≤ Kp) :
    |v x j| ≤ Kv * 1.39 ^ j - Kp * 1.16 ^ j := by
  obtain ⟨hm1, hm2, -⟩ := q66
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have e : v x (j + 1) = mu * v x j + w x j := by unfold w; ring
    rw [e, pow_succ (1.39 : ℝ) j, pow_succ (1.16 : ℝ) j]
    have h1 := abs_add_le (mu * v x j) (w x j)
    rw [abs_mul, abs_of_neg (by linarith : mu < 0)] at h1
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ -mu)
    have h3 := hw j
    have hb : 0 ≤ Kv * 1.39 ^ j - Kp * 1.16 ^ j := le_trans (abs_nonneg _) ih
    have hs : (0 : ℝ) ≤ 1.16 ^ j := by positivity
    have hq : 0 ≤ Kp * (1.16 : ℝ) ^ j := by positivity
    have hr : 0 ≤ Kv * (1.39 : ℝ) ^ j := by linarith
    have i1 := mul_le_mul_of_nonneg_right (show -mu ≤ 1.39 by linarith) hr
    have i2 := mul_le_mul_of_nonneg_right (show (1.3867 : ℝ) ≤ -mu by linarith) hq
    have i3 := mul_le_mul_of_nonneg_right hKp hs
    linarith

lemma q71 (x j : ℕ) (Kp Kv Ku : ℝ) (hv : ∀ j, |v x j| ≤ Kv * 1.39 ^ j - Kp * 1.16 ^ j)
    (hKp0 : 0 ≤ Kp) (h0 : |u x 0| ≤ Ku) (hKu : Kv ≤ 0.8058 * Ku) : |u x j| ≤ Ku * 1.39 ^ j := by
  obtain ⟨hn1, hn2, -⟩ := q65
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have e : u x (j + 1) = nu * u x j + v x j := by unfold v; ring
    rw [e, pow_succ (1.39 : ℝ) j]
    have h1 := abs_add_le (nu * u x j) (v x j)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < nu)] at h1
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ nu)
    have h3 := hv j
    have hs : (0 : ℝ) ≤ 1.39 ^ j := by positivity
    have hq : 0 ≤ Kp * (1.16 : ℝ) ^ j := by positivity
    have hr : 0 ≤ Ku * (1.39 : ℝ) ^ j := le_trans (abs_nonneg _) ih
    have i1 := mul_le_mul_of_nonneg_right (show nu ≤ 0.5842 by linarith) hr
    have i2 := mul_le_mul_of_nonneg_right hKu hs
    linarith

/-! ### The starting values for B and C -/

lemma q76 : u 1 0 = 3 - cc ∧ u 1 1 = 6 - 2 * cc ∧ u 1 2 = 10 - 4 * cc ∧ u 1 3 = 19 - 7 * cc ∧
    u 2 0 = 4 - cc ∧ u 2 1 = 7 - 2 * cc ∧ u 2 2 = 12 - 5 * cc ∧ u 2 3 = 24 - 9 * cc := by
  have k : ∀ (s : List ℕ) (z o : ℕ), (q92 s).count 0 = z → (q92 s).count 1 = o →
      g s = z - cc * o := by
    intro s z o hz ho
    unfold g gL
    rw [hz, ho]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show u 1 0 = g [1] from rfl, k _ 3 1 (by decide) (by decide)]; ring
  · rw [show u 1 1 = g [0, 4] from rfl, k _ 6 2 (by decide) (by decide)]; ring
  · rw [show u 1 2 = g [1, 2, 3] from rfl, k _ 10 4 (by decide) (by decide)]; ring
  · rw [show u 1 3 = g [0, 4, 0, 0, 3, 1, 3] from rfl, k _ 19 7 (by decide) (by decide)]; ring
  · rw [show u 2 0 = g [2] from rfl, k _ 4 1 (by decide) (by decide)]; ring
  · rw [show u 2 1 = g [0, 0, 3] from rfl, k _ 7 2 (by decide) (by decide)]; ring
  · rw [show u 2 2 = g [1, 1, 1, 3] from rfl, k _ 12 5 (by decide) (by decide)]; ring
  · rw [show u 2 3 = g [0, 4, 0, 4, 0, 4, 1, 3] from rfl, k _ 24 9 (by decide) (by decide)]; ring

/-- The form at the start, from bounds on w x 0 and w x 1. -/
lemma q46 (x : ℕ) (W0 W1 : ℝ) (h0 : |w x 0| ≤ W0) (h1 : |w x 1| ≤ W1) :
    E x 0 ≤ W1 ^ 2 + 0.043562 * (W1 * W0) + 1.33738 * W0 ^ 2 := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ := q39
  have e : E x 0 = w x 1 ^ 2 + pp * w x 1 * w x 0 + qq * w x 0 ^ 2 := rfl
  rw [e]
  have hW0 : 0 ≤ W0 := le_trans (abs_nonneg _) h0
  have hW1 : 0 ≤ W1 := le_trans (abs_nonneg _) h1
  have a0 : w x 0 ^ 2 ≤ W0 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have a1 : w x 1 ^ 2 ≤ W1 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : pp * w x 1 * w x 0 ≤ 0.043562 * (W1 * W0) := by
    have hm := mul_le_mul h1 h0 (abs_nonneg _) hW1
    have hpos : 0 ≤ |w x 1| * |w x 0| := by positivity
    have h' : |pp * w x 1 * w x 0| ≤ 0.043562 * (W1 * W0) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < pp), mul_assoc]
      have := mul_le_mul_of_nonneg_right hp2 hpos
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 0.043562)
      linarith
    exact le_trans (le_abs_self _) h'
  have a3 : qq * w x 0 ^ 2 ≤ 1.33738 * W0 ^ 2 := by
    have h2 := sq_nonneg (w x 0)
    have := mul_le_mul_of_nonneg_right hq2 h2
    have := mul_le_mul_of_nonneg_left a0 (by norm_num : (0 : ℝ) ≤ 1.33738)
    linarith
  linarith

/-- Interval bounds for the products of mu, nu and c met in the starting values. -/
lemma q17 :
    -1.386768 * 0.584103 ≤ mu * nu ∧ mu * nu ≤ -1.386767 * 0.584102 ∧
    (-1.386768 + 0.584102) * 2.53307 ≤ (mu + nu) * cc ∧
      (mu + nu) * cc ≤ (-1.386767 + 0.584103) * 2.53305 ∧
    -1.386768 * 0.584103 * 2.53307 ≤ mu * nu * cc ∧ mu * nu * cc ≤ -1.386767 * 0.584102 * 2.53305 ∧
    0.584102 * 2.53305 ≤ nu * cc ∧ nu * cc ≤ 0.584103 * 2.53307 := by
  obtain ⟨hc1, hc2⟩ := q36
  obtain ⟨hm1, hm2, -⟩ := q66
  obtain ⟨hn1, hn2, -⟩ := q65
  obtain ⟨t1, t2⟩ := q15 hm1 hm2 (by norm_num) hn1 hn2 (by norm_num)
  have hs1 : -1.386768 + 0.584102 ≤ mu + nu := by linarith
  have hs2 : mu + nu ≤ -1.386767 + 0.584103 := by linarith
  obtain ⟨sc1, sc2⟩ := q15 hs1 hs2 (by norm_num) hc1 hc2 (by norm_num)
  obtain ⟨tc1, tc2⟩ := q15 t1 t2 (by norm_num) hc1 hc2 (by norm_num)
  obtain ⟨nc1, nc2⟩ := q18 hn1 hn2 (by norm_num) hc1 hc2 (by norm_num)
  exact ⟨t1, t2, sc1, sc2, tc1, tc2, nc1, nc2⟩

lemma q74 : |v 1 0| ≤ 0.6612 ∧ E 1 0 ≤ 0.2459 := by
  obtain ⟨hc1, hc2⟩ := q36
  obtain ⟨hm1, hm2, -⟩ := q66
  obtain ⟨hn1, hn2, -⟩ := q65
  obtain ⟨u0, u1, u2, u3, -, -, -, -⟩ := q76
  obtain ⟨t1, t2, sc1, sc2, tc1, tc2, nc1, nc2⟩ := q17
  have ev0 : v 1 0 = 6 - 2 * cc - 3 * nu + nu * cc := by
    show u 1 1 - nu * u 1 0 = _
    rw [u1, u0]; ring
  have ew0 : w 1 0 = 10 - 4 * cc - 6 * (mu + nu) + 2 * ((mu + nu) * cc) + 3 * (mu * nu) -
      mu * nu * cc := by
    show u 1 2 - nu * u 1 1 - mu * (u 1 1 - nu * u 1 0) = _
    rw [u2, u1, u0]; ring
  have ew1 : w 1 1 = 19 - 7 * cc - 10 * (mu + nu) + 4 * ((mu + nu) * cc) + 6 * (mu * nu) -
      2 * (mu * nu * cc) := by
    show u 1 3 - nu * u 1 2 - mu * (u 1 2 - nu * u 1 1) = _
    rw [u3, u2, u1]; ring
  have hv0 : |v 1 0| ≤ 0.6612 := by rw [ev0, abs_le]; constructor <;> linarith
  have hw0 : |w 1 0| ≤ 0.2393 := by rw [ew0, abs_le]; constructor <;> linarith
  have hw1 : |w 1 1| ≤ 0.4062 := by rw [ew1, abs_le]; constructor <;> linarith
  refine ⟨hv0, ?_⟩
  have h := q46 1 0.2393 0.4062 hw0 hw1
  norm_num at h
  linarith

lemma q73 : |v 2 0| ≤ 1.0771 ∧ E 2 0 ≤ 0.9403 := by
  obtain ⟨hc1, hc2⟩ := q36
  obtain ⟨hm1, hm2, -⟩ := q66
  obtain ⟨hn1, hn2, -⟩ := q65
  obtain ⟨-, -, -, -, u0, u1, u2, u3⟩ := q76
  obtain ⟨t1, t2, sc1, sc2, tc1, tc2, nc1, nc2⟩ := q17
  have ev0 : v 2 0 = 7 - 2 * cc - 4 * nu + nu * cc := by
    show u 2 1 - nu * u 2 0 = _
    rw [u1, u0]; ring
  have ew0 : w 2 0 = 12 - 5 * cc - 7 * (mu + nu) + 2 * ((mu + nu) * cc) + 4 * (mu * nu) -
      mu * nu * cc := by
    show u 2 2 - nu * u 2 1 - mu * (u 2 1 - nu * u 2 0) = _
    rw [u2, u1, u0]; ring
  have ew1 : w 2 1 = 24 - 9 * cc - 12 * (mu + nu) + 5 * ((mu + nu) * cc) + 7 * (mu * nu) -
      2 * (mu * nu * cc) := by
    show u 2 3 - nu * u 2 2 - mu * (u 2 2 - nu * u 2 1) = _
    rw [u3, u2, u1]; ring
  have hv0 : |v 2 0| ≤ 1.0771 := by rw [ev0, abs_le]; constructor <;> linarith
  have hw0 : |w 2 0| ≤ 0.3014 := by rw [ew0, abs_le]; constructor <;> linarith
  have hw1 : |w 2 1| ≤ 0.8983 := by rw [ew1, abs_le]; constructor <;> linarith
  refine ⟨hv0, ?_⟩
  have h := q46 2 0.3014 0.8983 hw0 hw1
  norm_num at h
  linarith

lemma q56 (j : ℕ) : |u 1 j| ≤ 3.18 * 1.39 ^ j := by
  obtain ⟨hv0, hE0⟩ := q74
  have hw : ∀ j, |w 1 j| ≤ 0.4291 * 1.16 ^ j := fun j =>
    q69 1 j (by norm_num) 0.2459 0.4291 hE0 (by norm_num) (by norm_num)
  have hv : ∀ j, |v 1 j| ≤ 2.556 * 1.39 ^ j - 1.894 * 1.16 ^ j := fun j =>
    q70 1 j 0.4291 1.894 2.556 hw (by linarith) (by norm_num) (by norm_num)
  have h0 : |u 1 0| ≤ 3.18 := by
    obtain ⟨hc1, hc2⟩ := q36
    rw [q76.1, abs_le]
    constructor <;> linarith
  exact q71 1 j 1.894 2.556 3.18 hv (by norm_num) h0 (by norm_num)

lemma q59 (j : ℕ) : |u 2 j| ≤ 5.94 * 1.39 ^ j := by
  obtain ⟨hv0, hE0⟩ := q73
  have hw : ∀ j, |w 2 j| ≤ 0.839 * 1.16 ^ j := fun j =>
    q69 2 j (by norm_num) 0.9403 0.839 hE0 (by norm_num) (by norm_num)
  have hv : ∀ j, |v 2 j| ≤ 4.779 * 1.39 ^ j - 3.701 * 1.16 ^ j := fun j =>
    q70 2 j 0.839 3.701 4.779 hw (by linarith) (by norm_num) (by norm_num)
  have h0 : |u 2 0| ≤ 5.94 := by
    obtain ⟨hc1, hc2⟩ := q36
    rw [q76.2.2.2.2.1, abs_le]
    constructor <;> linarith
  exact q71 2 j 3.701 4.779 5.94 hv (by norm_num) h0 (by norm_num)

lemma q57 (j : ℕ) : 2 * |u 0 j| ≤ 5.94 * 1.39 ^ j := by
  rcases j with _ | j
  · have e : u 0 0 = 2 := by
      have h0 : (q92 [0]).count 0 = 2 := by decide
      have h1 : (q92 [0]).count 1 = 0 := by decide
      show gL (q92 [0]) = 2
      unfold gL
      rw [h0, h1]
      push_cast
      ring
    rw [e]
    norm_num
  · have e : u 0 (j + 1) = u 1 j := by
      unfold u
      rw [Function.iterate_succ_apply, q28]
      rfl
    rw [e, pow_succ]
    have h := q56 j
    have hp : 0 ≤ (1.39 : ℝ) ^ j := by positivity
    nlinarith

/-! ### Prefixes of token lists -/

lemma q3 (A B : List ℕ) (bA bB : ℝ) (hA : ∀ i, |g (A.take i)| ≤ bA)
    (hB : ∀ i, |g (B.take i)| ≤ bB) (i : ℕ) : |g ((A ++ B).take i)| ≤ max bA (|g A| + bB) := by
  rw [List.take_append]
  rcases le_or_gt i A.length with h | h
  · rw [show i - A.length = 0 by omega, List.take_zero, List.append_nil]
    exact le_trans (hA i) (le_max_left _ _)
  · rw [List.take_of_length_le h.le, q58]
    have h1 := hB (i - A.length)
    have h2 := abs_add_le (g A) (g (B.take (i - A.length)))
    exact le_trans (by linarith) (le_max_right _ _)

lemma q34 (x : ℕ) (hx : x ≤ 4) : |g [x]| ≤ 2.1 := by
  obtain ⟨hc1, hc2⟩ := q36
  have k : ∀ (z o : ℕ), (q92 [x]).count 0 = z → (q92 [x]).count 1 = o → g [x] = z - cc * o := by
    intro z o hz ho
    unfold g gL
    rw [hz, ho]
  interval_cases x
  · rw [k 2 0 (by decide) (by decide), abs_le]; constructor <;> norm_num
  · rw [k 3 1 (by decide) (by decide), abs_le]; constructor <;> norm_num <;> linarith
  · rw [k 4 1 (by decide) (by decide), abs_le]; constructor <;> norm_num <;> linarith
  · rw [k 3 2 (by decide) (by decide), abs_le]; constructor <;> norm_num <;> linarith
  · rw [k 4 2 (by decide) (by decide), abs_le]; constructor <;> norm_num <;> linarith

/-- |g| over the prefixes of tau^J(x). -/
lemma q13 (J : ℕ) : ∀ x, x ≤ 4 → ∀ i, |g ((tau^[J] [x]).take i)| ≤ 15.3 * 1.39 ^ J - 13.2 := by
  induction J with
  | zero =>
    intro x hx i
    simp only [Function.iterate_zero, id, pow_zero]
    rcases i with _ | i
    · norm_num [g, q92, gL]
    · rw [show [x].take (i + 1) = [x] by simp]
      have := q34 x hx
      norm_num
      linarith
  | succ J ih =>
    intro x hx i
    have hp : 0 ≤ (1.39 : ℝ) ^ J := by positivity
    have hP : 0 ≤ 15.3 * (1.39 : ℝ) ^ J - 13.2 := by
      have : (1 : ℝ) ≤ 1.39 ^ J := one_le_pow₀ (by norm_num)
      linarith
    have hA := q57 J
    have hB := q56 J
    have hC := q59 J
    rw [Function.iterate_succ_apply, q28, pow_succ]
    interval_cases x
    · exact le_trans (ih 1 (by norm_num) i) (by nlinarith)
    · rw [show q93 1 = [0] ++ [4] from rfl, q2]
      have h := q3 _ _ _ _ (ih 0 (by norm_num)) (ih 4 (by norm_num)) i
      refine le_trans h (max_le (by nlinarith) ?_)
      show |u 0 J| + (15.3 * 1.39 ^ J - 13.2) ≤ 15.3 * (1.39 ^ J * 1.39) - 13.2
      nlinarith
    · rw [show q93 2 = [0] ++ ([0] ++ [3]) from rfl, q2, q2]
      have h1 := q3 _ _ _ _ (ih 0 (by norm_num)) (ih 3 (by norm_num))
      have h2 := q3 _ _ _ _ (ih 0 (by norm_num)) h1 i
      refine le_trans h2 (max_le (by nlinarith) ?_)
      have hm : max (15.3 * 1.39 ^ J - 13.2) (|g (tau^[J] [0])| + (15.3 * 1.39 ^ J - 13.2)) ≤
          |g (tau^[J] [0])| + (15.3 * 1.39 ^ J - 13.2) :=
        max_le (by linarith [abs_nonneg (g (tau^[J] [0]))]) le_rfl
      show |u 0 J| + max (15.3 * 1.39 ^ J - 13.2) (|u 0 J| + (15.3 * 1.39 ^ J - 13.2)) ≤
        15.3 * (1.39 ^ J * 1.39) - 13.2
      have hm' : max (15.3 * 1.39 ^ J - 13.2) (|u 0 J| + (15.3 * 1.39 ^ J - 13.2)) ≤
          |u 0 J| + (15.3 * 1.39 ^ J - 13.2) := hm
      nlinarith
    · rw [show q93 3 = [1] ++ [3] from rfl, q2]
      have h := q3 _ _ _ _ (ih 1 (by norm_num)) (ih 3 (by norm_num)) i
      refine le_trans h (max_le (by nlinarith) ?_)
      show |u 1 J| + (15.3 * 1.39 ^ J - 13.2) ≤ 15.3 * (1.39 ^ J * 1.39) - 13.2
      nlinarith
    · rw [show q93 4 = [2] ++ [3] from rfl, q2]
      have h := q3 _ _ _ _ (ih 2 (by norm_num)) (ih 3 (by norm_num)) i
      refine le_trans h (max_le (by nlinarith) ?_)
      show |u 2 J| + (15.3 * 1.39 ^ J - 13.2) ≤ 15.3 * (1.39 ^ J * 1.39) - 13.2
      nlinarith

/-! ### Letters -/

lemma q22 (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((tok k).take r)| ≤ 5.07 := by
  obtain ⟨hc1, hc2⟩ := q36
  have hz : ((tok k).take r).count 0 ≤ 4 := by
    calc ((tok k).take r).count 0 ≤ (tok k).count 0 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 4 := by interval_cases k <;> decide
  have ho : ((tok k).take r).count 1 ≤ 2 := by
    calc ((tok k).take r).count 1 ≤ (tok k).count 1 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 2 := by interval_cases k <;> decide
  have hz' : (((tok k).take r).count 0 : ℝ) ≤ 4 := by exact_mod_cast hz
  have ho' : (((tok k).take r).count 1 : ℝ) ≤ 2 := by exact_mod_cast ho
  have hz0 : (0 : ℝ) ≤ ((tok k).take r).count 0 := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ ((tok k).take r).count 1 := Nat.cast_nonneg _
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma q35 : ∀ S : List ℕ, q85 S → ∀ t,
    ∃ i, |gL ((q92 S).take t) - g (S.take i)| ≤ 5.07 := by
  intro S
  induction S with
  | nil =>
    intro _ t
    refine ⟨0, ?_⟩
    norm_num [q92, g, gL]
  | cons k S ih =>
    intro hv t
    obtain ⟨hk, hv'⟩ := q25 hv
    rw [q38]
    rcases le_or_gt t (tok k).length with h | h
    · refine ⟨0, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g, q92, gL] using q22 k hk t
    · obtain ⟨i, hi⟩ := ih hv' (t - (tok k).length)
      refine ⟨i + 1, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q40,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q58]
      have e : g [k] = gL (tok k) := by simp [g, q92]
      rw [e]
      have : gL (tok k) + gL ((q92 S).take (t - (tok k).length)) - (gL (tok k) + g (S.take i)) =
          gL ((q92 S).take (t - (tok k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi

/-! ### The length of the iterates -/

/-- The Perron weight of a token. -/
noncomputable def wt (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then lam
  else if k = 2 then 1 - lam / 2 + lam ^ 2 / 2 + lam ^ 3 - lam ^ 4 / 2
  else if k = 3 then -1 - lam / 2 - lam ^ 2 / 2 + lam ^ 4 / 2 else lam ^ 2 - 1

/-- The weight of a token list; tau multiplies it by lam. -/
noncomputable def Phi (s : List ℕ) : ℝ := (s.map wt).sum

lemma q27 (u v : List ℕ) : Phi (u ++ v) = Phi u + Phi v := by
  simp [Phi]

lemma q75 (s : List ℕ) (hs : q85 s) : Phi (tau s) = lam * Phi s := by
  obtain ⟨-, -, hf⟩ := q49
  induction s with
  | nil => simp [Phi, tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    rw [q51, q27, ih hs', show k :: s = [k] ++ s from rfl, q27, mul_add]
    congr 1
    interval_cases k <;> simp [Phi, q93, wt] <;>
      first | ring1 | linear_combination (-1 / 2 : ℝ) * hf | linear_combination (1 / 2 : ℝ) * hf

lemma q63 (J : ℕ) : Phi (tau^[J] [0]) = lam ^ J := by
  induction J with
  | zero => simp [Phi, wt]
  | succ J ih =>
    rw [Function.iterate_succ_apply', q75 _ (q7 J _ (q12 (by norm_num))),
      ih, pow_succ]
    ring

lemma q10 (s : List ℕ) (hs : q85 s) : 2 * Phi s ≤ ((q92 s).length : ℝ) := by
  obtain ⟨hl1, hl2, -⟩ := q49
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := q52
  induction s with
  | nil => simp [Phi, q92]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q25 hs
    rw [q38, List.length_append, show k :: s = [k] ++ s from rfl, q27]
    push_cast
    have := ih hs'
    have hk' : 2 * Phi [k] ≤ ((tok k).length : ℝ) := by
      interval_cases k <;> simp [Phi, wt, tok] <;> linarith
    linarith

lemma q5 (J : ℕ) : 2 * lam ^ J ≤ ((iter J).length : ℝ) := by
  have h := q10 _ (q7 J _ (q12 (show 0 ≤ 4 by norm_num)))
  rw [q63] at h
  rw [q67]
  exact h

/-! ### Counting along the limiting word -/

lemma q98 (i : ℕ) : W i ≤ 1 := by
  have hi : i < (V (i + 1)).length := by have := q55 (i + 1); omega
  rw [q94 (i + 1) i hi, List.getD_eq_getElem _ _ hi]
  exact q14 _ _ (List.getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q81 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q77 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q44 (k N : ℕ) (hN : N ≤ (V k).length) :
    Z N = ((V k).take N).count 0 ∧ O N = ((V k).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (V k).length := by omega
    have hW : W N = (V k)[N] := by rw [q94 k N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q81, q77, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q100 (k N : ℕ) (hN : N ≤ (V k).length) : D N = gL ((V k).take N) := by
  obtain ⟨h1, h2⟩ := q44 k N hN
  simp [D, gL, h1, h2]

lemma q68 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q77, q81]
    have := q98 N
    split_ifs <;> omega

lemma q83 (N : ℕ) : |D N| ≤ cc * N := by
  obtain ⟨hc1, hc2⟩ := q36
  have hs : ((O N : ℕ) : ℝ) + (Z N : ℝ) = N := by exact_mod_cast q68 N
  have hz : (0 : ℝ) ≤ Z N := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ O N := Nat.cast_nonneg _
  unfold D
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Level of a prefix -/

lemma q48 (J : ℕ) (hJ : 14 ≤ J) : 91.5 * 1.39 ^ J < 2 * lam ^ J := by
  obtain ⟨hl1, hl2, -⟩ := q49
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (1.846225 : ℝ) ^ 14 ≤ lam ^ 14 := pow_le_pow_left₀ (by norm_num) hl1 14
    norm_num at this ⊢
    linarith
  | succ J hJ ih =>
    rw [pow_succ lam J, pow_succ (1.39 : ℝ) J]
    have hp : 0 ≤ lam ^ J := by positivity
    have h := mul_le_mul_of_nonneg_left (show (1.39 : ℝ) ≤ lam by linarith) hp
    nlinarith

lemma q45 : (V 7).length = 12040 := by decide +kernel

/-- For N > 12040 there is a q86 J >= 14 with 2 lam^J < N and |D(N)| <= 18.3 * 1.39^J. -/
lemma q86 (N : ℕ) (hN : 12040 < N) :
    ∃ J, 14 ≤ J ∧ 2 * lam ^ J < (N : ℝ) ∧ |D N| ≤ 18.3 * 1.39 ^ J := by
  have hex : ∃ k, N ≤ (V k).length := ⟨N, by have := q55 N; omega⟩
  classical
  have hk : N ≤ (V (Nat.find hex)).length := Nat.find_spec hex
  have h7 := q45
  have hk8 : 8 ≤ Nat.find hex := by
    by_contra h
    have := (q54 (show Nat.find hex ≤ 7 by omega)).length_le
    omega
  have hmin : (V (Nat.find hex - 1)).length < N := by
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    omega
  have h2 : 2 * Nat.find hex + res = 2 * (Nat.find hex - 1) + res + 2 := by omega
  have e : V (Nat.find hex) = iter (2 * (Nat.find hex - 1) + res) ++
      q92 (tau^[2 * (Nat.find hex - 1) + res] [4]) := by
    rw [← q53, ← h2]
    rfl
  have e' : V (Nat.find hex - 1) = iter (2 * (Nat.find hex - 1) + res) := rfl
  set J := 2 * (Nat.find hex - 1) + res with hJ
  refine ⟨J, by omega, ?_, ?_⟩
  · have hl := q5 J
    rw [e'] at hmin
    have : ((iter J).length : ℝ) < N := by exact_mod_cast hmin
    linarith
  · rw [q100 (Nat.find hex) N hk, e]
    rw [e'] at hmin
    rw [List.take_append, List.take_of_length_le hmin.le, q40]
    obtain ⟨i, hi⟩ := q35 (tau^[J] [4]) (q7 J _ (q12 (by norm_num)))
      (N - (iter J).length)
    have hpre := q13 J 4 (by norm_num) i
    have hA := q57 J
    have hu : gL (iter J) = u 0 J := by rw [q67]; rfl
    rw [hu]
    have h1 := abs_add_le (u 0 J) (gL ((q92 (tau^[J] [4])).take (N - (iter J).length)))
    have h3 := abs_sub_abs_le_abs_sub (gL ((q92 (tau^[J] [4])).take (N - (iter J).length)))
      (g ((tau^[J] [4]).take i))
    have hp : (1 : ℝ) ≤ 1.39 ^ J := one_le_pow₀ (by norm_num)
    linarith

/-- Over every prefix of W longer than 12040 letters, |D| < N / 5. -/
lemma q72 (N : ℕ) (hN : 12040 < N) : |D N| < (N : ℝ) / 5 := by
  obtain ⟨J, hJ, hNr, hD⟩ := q86 N hN
  have hp := q48 J hJ
  linarith

/-- D(N)^4 <= 600000 N^3 for every N. -/
lemma q84 (N : ℕ) : D N ^ 4 ≤ 600000 * (N : ℝ) ^ 3 := by
  obtain ⟨hc1, hc2⟩ := q36
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have e4 : D N ^ 4 = (|D N| ^ 2) ^ 2 := by rw [sq_abs]; ring
  rcases le_or_gt N 12040 with h | h
  · have h1 := q83 N
    have hN1 : (N : ℝ) ≤ 12040 := by exact_mod_cast h
    have h2 : |D N| ^ 2 ≤ (cc * N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (|D N| ^ 2) ^ 2 ≤ ((cc * N) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    have h4 : ((cc * N) ^ 2) ^ 2 = cc ^ 4 * N * N ^ 3 := by ring
    have h5 : cc ^ 4 ≤ 42 := by
      have := pow_le_pow_left₀ (by linarith) hc2 4
      norm_num at this
      linarith
    have h6 : cc ^ 4 * (N : ℝ) * N ^ 3 ≤ 42 * 12040 * N ^ 3 := by
      have hc4 : 0 ≤ cc ^ 4 := by positivity
      have hN3 : (0 : ℝ) ≤ N ^ 3 := by positivity
      have := mul_le_mul h5 hN1 hN0 (by norm_num)
      nlinarith
    rw [e4]
    nlinarith
  · obtain ⟨J, hJ, hNr, hD⟩ := q86 N h
    obtain ⟨hl1, hl2, -⟩ := q49
    obtain ⟨-, -, p3, -, -, -⟩ := q52
    have h2 : |D N| ^ 2 ≤ (18.3 * 1.39 ^ J) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h3 : (|D N| ^ 2) ^ 2 ≤ ((18.3 * 1.39 ^ J) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    have h4 : ((18.3 * (1.39 : ℝ) ^ J) ^ 2) ^ 2 = 18.3 ^ 4 * (1.39 ^ 4) ^ J := by
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm J (2 * 2)]
    have h5 : ((1.39 : ℝ) ^ 4) ^ J ≤ (lam ^ J) ^ 3 := by
      rw [← pow_mul lam J 3, mul_comm J 3, pow_mul lam 3 J]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) J
    have h6 : (2 * lam ^ J) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hNr.le 3
    have h7 : (0 : ℝ) ≤ (lam ^ J) ^ 3 := by positivity
    rw [e4]
    nlinarith

/-! ### The positions of 1 -/

/-- The limit, 1 + c = 3.53306... -/
noncomputable def m1 : ℝ := 1 + cc

lemma q43 : 3.53305 ≤ m1 ∧ m1 ≤ 3.53307 := by
  obtain ⟨hc1, hc2⟩ := q36
  unfold m1
  constructor <;> linarith

lemma q8 : (setOf (fun i => W i = 1)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q36
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, O (B + 1 + j) = O (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 1 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q77, if_neg hno, ih, add_zero]
  have h := q72 (B + 1 + (6 * O (B + 1) + 12100)) (by omega)
  have hs := q68 (B + 1 + (6 * O (B + 1) + 12100))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_lt] at h
  obtain ⟨-, h2⟩ := h
  have hZ : (Z (B + 1 + (6 * O (B + 1) + 12100)) : ℝ) =
      ((B + 1 + (6 * O (B + 1) + 12100) : ℕ) : ℝ) - O (B + 1) := by
    have : (O (B + 1) : ℝ) + Z (B + 1 + (6 * O (B + 1) + 12100)) =
        ((B + 1 + (6 * O (B + 1) + 12100) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hZ] at h2
  generalize ho : (O (B + 1) : ℝ) = z at h2
  have hz0 : 0 ≤ z := by rw [← ho]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (6 * O (B + 1) + 12100) : ℕ) : ℝ) = (B : ℝ) + 1 + (6 * z + 12100) := by
    rw [← ho]; push_cast; ring
  rw [hz'] at h2
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_le_mul_of_nonneg_right hc2 hz0
  clear hconst hs hZ ho hz' hB
  nlinarith [hP]

lemma q79 (n : ℕ) (hn : 1 ≤ n) : O (a n) = n ∧ Z (a n) = a n - n := by
  have hinf := q8
  have hOp : O (Nat.nth (fun i => W i = 1) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hO1 : O (a n) = n := by
    unfold a
    rw [q77, if_pos hWp, hOp]
    omega
  refine ⟨hO1, ?_⟩
  have := q68 (a n)
  omega

/-- At the n-th 1, m n - a(n) = -D. -/
lemma q87 (n : ℕ) (hn : 1 ≤ n) : m1 * n - a n = -D (a n) := by
  obtain ⟨hO, hZ⟩ := q79 n hn
  have hle : n ≤ a n := by have := q68 (a n); omega
  unfold D m1
  rw [hZ, hO]
  push_cast [hle]
  ring

/-- A linear scan of a word, checking 154 n < 100 (t + 1) < 453 n at the n-th letter 1, with
t + 1 its position. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (154 * (o + 1) < 100 * (t + 1) ∧
      100 * (t + 1) < 453 * (o + 1)) && chk l (t + 1) (o + 1)
    else chk l (t + 1) o

lemma q62 : ∀ (L : List ℕ) (t o : ℕ), chk L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      154 * (o + (L.take (i + 1)).count 1) < 100 * (t + i + 1) ∧
        100 * (t + i + 1) < 453 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil =>
    intro t o _ i hi
    simp at hi
  | cons x l ih =>
    intro t o h i hi hx
    by_cases h1 : x = 1
    · subst h1
      have h' : (154 * (o + 1) < 100 * (t + 1) ∧ 100 * (t + 1) < 453 * (o + 1)) ∧
          chk l (t + 1) (o + 1) = true := by
        simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (o + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((1 :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 + 1 := by
          simp [List.take_succ_cons]
        rw [e]
        constructor <;> omega
    · have h' : chk l (t + 1) o = true := by simpa [chk, h1] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h1
      · have := ih (t + 1) o h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 1 = (l.take (i + 1)).count 1 := by
          simp [List.take_succ_cons, h1]
        rw [e]
        constructor <;> omega

lemma q61 : chk (V 7) 0 0 = true := by decide +kernel

lemma q23 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 12040) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
  obtain ⟨hm1, hm2⟩ := q43
  obtain ⟨hO, hZ⟩ := q79 n hn
  have hinf := q8
  have hWp : W (Nat.nth (fun i => W i = 1) (n - 1)) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 1) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 1) (n - 1) with ht
  have hlen := q45
  have hW : (V 7).getD t 0 = 1 := by rw [← q94 7 t (by omega)]; exact hWp
  have hc := q62 (V 7) 0 0 q61 t (by omega) hW
  have hO' : ((V 7).take (t + 1)).count 1 = n := by
    rw [← (q44 7 (t + 1) (by omega)).2, ← ha', hO]
  rw [hO'] at hc
  simp only [zero_add] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (154 : ℝ) * n < 100 * (a n) := by
    rw [ha']
    exact_mod_cast hc.1
  have hc2 : (100 : ℝ) * (a n) < 453 * n := by
    rw [ha']
    exact_mod_cast hc.2
  have h1 : (a n : ℝ) / n < 4.53 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1.54 < (a n : ℝ) / n := by
    rw [lt_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma q24 (n : ℕ) (hn : 1 ≤ n) (ha : 12040 < a n) :
    -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
  obtain ⟨hc1, hc2⟩ := q36
  have hD := q72 (a n) ha
  obtain ⟨hO, hZ⟩ := q79 n hn
  have hle : n ≤ a n := by have := q68 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdev := q87 n hn
  have hDdef : D (a n) = ((a n : ℝ) - n) - cc * n := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  rw [abs_lt, hDdef] at hD
  obtain ⟨hD1, hD2⟩ := hD
  have e : m1 - (a n : ℝ) / n = (m1 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  have hQ1 : 2.53305 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 2.53307 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  constructor
  · rw [lt_div_iff₀ hnpos]
    linarith
  · rw [div_lt_iff₀ hnpos]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 3.53..., and -1 < m - a(n)/n < 2
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (3.53 ≤ m ∧ m < 3.54) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 2 := by
  obtain ⟨hm1, hm2⟩ := q43
  have hbound : ∀ n : ℕ, 1 ≤ n → -1 < m1 - (a n : ℝ) / n ∧ m1 - (a n : ℝ) / n < 2 := by
    intro n hn
    rcases le_or_gt (a n) 12040 with h | h
    · exact q23 n hn h
    · exact q24 n hn h
  refine ⟨m1, ⟨by linarith, by linarith⟩, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (75000000 / n))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (75000000 : ℝ)).sqrt).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hbound n hn
  have ha5 : (a n : ℝ) ≤ 5 * n := by
    have h1 : (a n : ℝ) / n < 4.54 := by linarith [hb.1]
    rw [div_lt_iff₀ hnpos] at h1
    linarith
  have hA0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hsq := q84 (a n)
  have hdev := q87 n hn
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have h4 : (((a n : ℝ) / n - m1) ^ 2) ^ 2 ≤ 75000000 / n := by
    have e : (a n : ℝ) / n - m1 = D (a n) / n := by
      have : (a n : ℝ) = m1 * n + D (a n) := by linarith
      rw [this]
      field_simp
      ring
    have key : (((a n : ℝ) / n - m1) ^ 2) ^ 2 = D (a n) ^ 4 / n ^ 4 := by
      rw [e]
      field_simp
    rw [key, div_le_div_iff₀ (by positivity) hnpos]
    have hA3 : (a n : ℝ) ^ 3 ≤ (5 * n) ^ 3 := pow_le_pow_left₀ hA0 ha5 3
    have h5 : D (a n) ^ 4 ≤ 600000 * (5 * n) ^ 3 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h5 hnpos.le
    nlinarith
  have h2 : |((a n : ℝ) / n - m1) ^ 2| ≤ Real.sqrt (75000000 / n) := Real.abs_le_sqrt h4
  rwa [abs_of_nonneg (sq_nonneg _)] at h2

end OMA.S_oeis_a288755

theorem OMA.solution : type_of% @OMA.S_oeis_a288755.main :=
  OMA.S_oeis_a288755.conjecture
