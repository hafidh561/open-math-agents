import OMAStatements.S_mse_4110221

namespace OMA.S_mse_4110221.Proof

open Filter Topology OMA.S_mse_4110221

/-! ### Part 1: Recurrences for the continued fraction convergents -/

private lemma q38 (d : ℕ) : ∀ k : ℕ, (k : ℝ) ^ 3 ≤ tail k d := by
  induction d with
  | zero =>
    intro k
    simp only [tail, v]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  | succ d ih =>
    intro k
    simp only [tail, u, v]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 3 := by positivity
    have htail : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ tail (k + 1) d := ih (k + 1)
    have hdiv : ((k + 1 : ℕ) : ℝ) ^ 6 / tail (k + 1) d ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hpos htail)]
      have h6 : ((k + 1 : ℕ) : ℝ) ^ 6 = ((k + 1 : ℕ) : ℝ) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := by ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left htail (le_of_lt hpos)
    push_cast at hdiv ⊢
    nlinarith [sq_nonneg (k : ℝ)]

private lemma q28 {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : 0 < tail k d := by
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ 3 ≤ tail k d := q38 d k
  have h3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ h1
  linarith

private noncomputable def q11 : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, d + 1 => q11 (k + 1) d * tail (k + 1) d

private lemma q23 {k : ℕ} (hk : 1 ≤ k) : ∀ d : ℕ, 0 < q11 k d
  | 0 => by simp [q11]
  | d + 1 => mul_pos (q23 (by omega) d) (q28 (by omega) d)

private lemma q7 {X : ℕ → ℝ}
    (hX : ∀ n : ℕ, 1 ≤ n → X (n + 1) = v n * X n - u n * X (n - 1)) :
    ∀ (d k : ℕ), 1 ≤ k → X (k + d + 1) = q11 k d * (tail k d * X k - u k * X (k - 1)) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    simp only [Nat.add_zero, q11, tail, one_mul]
    exact hX k hk
  | succ d ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    have hstep : k + 1 + d + 1 = k + (d + 1) + 1 := by omega
    rw [hstep] at h1
    have hXk1 : X (k + 1) = v k * X k - u k * X (k - 1) := hX k hk
    have ht_ne : tail (k + 1) d ≠ 0 := ne_of_gt (q28 (by omega) d)
    simp only [q11, tail, Nat.add_sub_cancel] at h1 ⊢
    rw [h1, hXk1]
    field_simp [ht_ne]
    ring

/-- Normalized convergent numerator sequence `A n`, satisfying `(n+1)^3 A_{n+1} = v_n A_n - n^3 A_{n-1}`. -/
private noncomputable def q3 : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => (v (n + 1) * q3 (n + 1) - ((n + 1 : ℕ) : ℝ) ^ 3 * q3 n) / ((n + 2 : ℕ) : ℝ) ^ 3

/-- Normalized convergent denominator sequence `B n`, satisfying `(n+1)^3 B_{n+1} = v_n B_n - n^3 B_{n-1}`. -/
private noncomputable def q15 : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (v (n + 1) * q15 (n + 1) - ((n + 1 : ℕ) : ℝ) ^ 3 * q15 n) / ((n + 2 : ℕ) : ℝ) ^ 3

private lemma q29 (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * q3 (n + 1) = v n * q3 n - (n : ℝ) ^ 3 * q3 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [q3, Nat.add_sub_cancel]
  have hne : ((m + 2 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp [hne]

private lemma q40 (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * q15 (n + 1) = v n * q15 n - (n : ℝ) ^ 3 * q15 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [q15, Nat.add_sub_cancel]
  have hne : ((m + 2 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp [hne]

private noncomputable def q33 (n : ℕ) : ℝ := ((n.factorial : ℝ) ^ 3) * q3 n
private noncomputable def q34 (n : ℕ) : ℝ := ((n.factorial : ℝ) ^ 3) * q15 n

private lemma q47 (n : ℕ) (hn : 1 ≤ n) :
    q33 (n + 1) = v n * q33 n - u n * q33 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := q29 (m + 1) (by omega)
  simp only [q33, u, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul] at hrec ⊢
  have h1 : (((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) * (m.factorial : ℝ))) ^ 3 * q3 (m + 1 + 1) =
      ((m + 1 : ℕ) * (m.factorial : ℝ)) ^ 3 * (((m + 1 + 1 : ℕ) : ℝ) ^ 3 * q3 (m + 1 + 1)) := by ring
  rw [h1, hrec]
  ring

private lemma q48 (n : ℕ) (hn : 1 ≤ n) :
    q34 (n + 1) = v n * q34 n - u n * q34 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := q40 (m + 1) (by omega)
  simp only [q34, u, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul] at hrec ⊢
  have h1 : (((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) * (m.factorial : ℝ))) ^ 3 * q15 (m + 1 + 1) =
      ((m + 1 : ℕ) * (m.factorial : ℝ)) ^ 3 * (((m + 1 + 1 : ℕ) : ℝ) ^ 3 * q15 (m + 1 + 1)) := by ring
  rw [h1, hrec]
  ring

private lemma q20 (N : ℕ) : cf N = q3 (N + 2) / q15 (N + 2) := by
  have hP := q7 q47 N 1 le_rfl
  have hQ := q7 q48 N 1 le_rfl
  have hidx : 1 + N + 1 = N + 2 := by omega
  rw [hidx] at hP hQ
  have hP0 : q33 0 = 1 := by simp [q33, q3]
  have hP1 : q33 1 = 1 := by simp [q33, q3]
  have hQ0 : q34 0 = 0 := by simp [q34, q15]
  have hQ1 : q34 1 = 1 := by simp [q34, q15]
  simp only [Nat.sub_self, hP0, hP1, hQ0, hQ1, mul_one, mul_zero, sub_zero] at hP hQ
  have htp : q11 1 N ≠ 0 := ne_of_gt (q23 le_rfl N)
  have ht1 : tail 1 N ≠ 0 := ne_of_gt (q28 le_rfl N)
  have hfac : (((N + 2).factorial : ℝ) ^ 3) ≠ 0 := by positivity
  have hcfPQ : cf N = q33 (N + 2) / q34 (N + 2) := by
    rw [cf, hP, hQ]
    field_simp [htp, ht1]
  rw [hcfPQ, q33, q34]
  field_simp [hfac]

private lemma q35 (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n + 1 : ℕ) : ℝ) ^ 3 ≤ v n - (n : ℝ) ^ 3 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [v]
  push_cast
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

private lemma q26 : ∀ n : ℕ, 1 ≤ q3 n ∧ q3 n ≤ q3 (n + 1) ∧
    (1 ≤ n → 2 * q3 n ≤ q3 (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [q3], by simp [q3], by intro h; omega⟩
  | succ m ih =>
    rcases ih with ⟨hge1, hle, _⟩
    have hrec := q29 (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have hv := q35 (m + 1) (by omega)
    have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 3 := by positivity
    have hmul : 2 * ((m + 2 : ℕ) : ℝ) ^ 3 * q3 (m + 1) ≤
        ((m + 2 : ℕ) : ℝ) ^ 3 * q3 (m + 2) := by
      have h1 : (v (m + 1) - ((m + 1 : ℕ) : ℝ) ^ 3) * q3 (m + 1) ≤
          v (m + 1) * q3 (m + 1) - ((m + 1 : ℕ) : ℝ) ^ 3 * q3 m := by
        have hcube : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by positivity
        nlinarith
      rw [show m + 1 + 1 = m + 2 from rfl] at hrec
      rw [hrec]
      nlinarith
    have h2 : 2 * q3 (m + 1) ≤ q3 (m + 2) := by
      nlinarith
    refine ⟨by linarith, by linarith, fun _ => h2⟩

private lemma q41 (n : ℕ) : (2 : ℝ) ^ n ≤ 2 * q3 n := by
  induction n with
  | zero => simp [q3]
  | succ m ih =>
    cases m with
    | zero => simp [q3]
    | succ k =>
      have h2 := (q26 (k + 1)).2.2 (by omega)
      rw [pow_succ']
      linarith

private lemma q49 (n : ℕ) : 0 < q3 n := by
  linarith [(q26 n).1]

/-! ### Part 2: Relating `riemannZeta 3` to the odd reciprocal cubes sum -/

private lemma summable_inv_cube : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  simpa only [one_div] using h

private lemma summable_inv_odd_cube : Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
    intro a b hab
    dsimp only at hab
    omega
  have h := summable_inv_cube.comp_injective hinj
  have heq : (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) =
      (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) ∘ (fun m : ℕ => 2 * m + 1) := by
    ext m
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [heq]
  exact h

private lemma q18 : Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ)) ^ 3) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
    intro a b hab
    dsimp only at hab
    omega
  have h := summable_inv_cube.comp_injective hinj
  have heq : (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ)) ^ 3) =
      (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) ∘ (fun m : ℕ => 2 * m) := by
    ext m
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [heq]
  exact h

private lemma q4 :
    ∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3 = (7 / 8 : ℝ) * (riemannZeta 3).re := by
  have hzeta : riemannZeta (3 : ℂ) = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 := by
    have h := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)
    simpa only [Nat.cast_ofNat] using h
  have hsumC : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ 3) := by
    have hnorm : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ 3‖) := by
      have heq : (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ 3‖) = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3 := by
        ext n
        simp
      rw [heq]
      exact summable_inv_cube
    exact hnorm.of_norm
  have hre : (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    rw [hzeta, Complex.re_tsum hsumC]
    congr 1
    ext n
    have hcast : ((1 : ℂ) / (n : ℂ) ^ 3) = (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hsum_even : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 3) := by
    have heq : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 3) =
        fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ)) ^ 3 := by
      ext k; push_cast; rfl
    rw [heq]; exact q18
  have hsum_odd : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3) := by
    have heq : (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3) =
        fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 3 := by
      ext k; push_cast; rfl
    rw [heq]; exact summable_inv_odd_cube
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) hsum_even hsum_odd
  have heven : ∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 3 =
      (1 / 8 : ℝ) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3 := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    push_cast
    ring
  have hodd : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3 =
      ∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 3 := by
    congr 1; ext k; push_cast; rfl
  rw [heven, hodd] at hsplit
  rw [hre]
  linarith

private lemma q12 : 0 < ∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3 := by
  have h0 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3 ≤ ∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3 :=
    summable_inv_odd_cube.le_tsum 0 (fun m _ => by positivity)
  have h1 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3 = 1 := by norm_num
  linarith

/-! ### Part 3: The hypergeometric rational function `f_n(t)` and Zeilberger telescoping -/

private noncomputable def q36 (n : ℕ) (t : ℝ) : ℝ :=
  (∏ j ∈ Finset.range n, (2 * t - (j : ℝ))) / (∏ j ∈ Finset.range (n + 1), (t - (j : ℝ)))

private noncomputable def q0 (n : ℕ) (t : ℝ) : ℝ := (q36 n t) ^ 2

private noncomputable def q24 (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, (2 : ℝ) / (2 * t - (j : ℝ))) -
  (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (t - (j : ℝ)))

private def q16 (n : ℕ) (t : ℝ) : ℝ :=
  4 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) ^ 2 - ((n : ℝ) + 1) ^ 3

private noncomputable def q8 (n : ℕ) (t : ℝ) : ℝ := q16 n t * q0 (n + 1) t

private lemma q19 (t : ℝ) : q0 0 t = 1 / t ^ 2 := by
  simp [q0, q36]

private lemma q50 {t : ℝ} (ht : t ≠ 0) : q0 1 t = 4 / (t - 1) ^ 2 := by
  simp only [q0, q36, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero,
    Nat.cast_one, one_mul, sub_zero]
  field_simp [ht]
  ring

private lemma q44 (n : ℕ) (t : ℝ) :
    q36 (n + 1) t = ((2 * t - (n : ℝ)) / (t - ((n + 1 : ℕ) : ℝ))) * q36 n t := by
  unfold q36
  rw [Finset.prod_range_succ (fun j => 2 * t - (j : ℝ)) n,
      Finset.prod_range_succ (fun j => t - (j : ℝ)) (n + 1)]
  rw [mul_comm (∏ x ∈ Finset.range n, (2 * t - (x : ℝ))),
      mul_comm (∏ x ∈ Finset.range (n + 1), (t - (x : ℝ))),
      mul_div_mul_comm]

private lemma q17 (n : ℕ) (t : ℝ) :
    q0 (n + 1) t = ((2 * t - (n : ℝ)) / (t - ((n + 1 : ℕ) : ℝ))) ^ 2 * q0 n t := by
  simp only [q0, q44]
  ring

private lemma q45 (n : ℕ) (t : ℝ) :
    q24 (n + 1) t = q24 n t + 2 / (2 * t - (n : ℝ)) - 1 / (t - ((n + 1 : ℕ) : ℝ)) := by
  simp only [q24, Finset.sum_range_succ]
  ring

private lemma q42 (k : ℕ) {t : ℝ} (ht1 : t + 1 ≠ 0) :
    q36 (k + 2) (t + 1) = (2 * (2 * t + 1) / (t - ((k + 1 : ℕ) : ℝ))) * q36 k t := by
  simp only [q36]
  have hnum : ∏ j ∈ Finset.range (k + 2), (2 * (t + 1) - (j : ℝ)) =
      (∏ j ∈ Finset.range k, (2 * t - (j : ℝ))) * (2 * t + 1) * (2 * (t + 1)) := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hcongr : ∏ x ∈ Finset.range k, (2 * (t + 1) - ((x + 1 + 1 : ℕ) : ℝ)) =
        ∏ x ∈ Finset.range k, (2 * t - (x : ℝ)) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hcongr]
    push_cast
    ring
  have hden : ∏ j ∈ Finset.range (k + 3), (t + 1 - (j : ℝ)) =
      (∏ j ∈ Finset.range (k + 1), (t - (j : ℝ))) * (t - ((k + 1 : ℕ) : ℝ)) * (t + 1) := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    have hcongr : ∏ x ∈ Finset.range (k + 1), (t + 1 - ((x + 1 : ℕ) : ℝ)) =
        ∏ x ∈ Finset.range (k + 1), (t - (x : ℝ)) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hcongr]
    push_cast
    ring
  rw [hnum, hden]
  have hne : t + 1 ≠ 0 := ht1
  rw [show (∏ j ∈ Finset.range k, (2 * t - (j : ℝ))) * (2 * t + 1) * (2 * (t + 1)) =
      (2 * (2 * t + 1) * (∏ j ∈ Finset.range k, (2 * t - (j : ℝ)))) * (t + 1) by ring]
  rw [mul_div_mul_right _ _ hne]
  rw [mul_comm (∏ j ∈ Finset.range (k + 1), (t - (j : ℝ))), mul_div_mul_comm]

private lemma q43 (k : ℕ) {t : ℝ} (ht1 : t + 1 ≠ 0) :
    q0 (k + 2) (t + 1) = (2 * (2 * t + 1) / (t - ((k + 1 : ℕ) : ℝ))) ^ 2 * q0 k t := by
  simp only [q0, q42 k ht1]
  ring

/-- The exact Zeilberger creative telescoping identity for all `n ≥ 1` and `t < 0, t ≠ -1`. -/
private lemma q21 (k : ℕ) {t : ℝ} (ht : t < 0) (ht1 : t + 1 ≠ 0) :
    ((k + 2 : ℕ) : ℝ) ^ 3 * q0 (k + 2) t
      - 4 * v (k + 1) * q0 (k + 1) t
      + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q0 k t
    = q8 (k + 1) (t + 1) - q8 (k + 1) t := by
  simp only [q8, q16, v]
  rw [q43 k ht1, q17 (k + 1) t, q17 k t]
  push_cast
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hd1 : t - ((k : ℝ) + 1) ≠ 0 := by linarith
  have hd2 : t - ((k : ℝ) + 1 + 1) ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

/-! ### Part 4: Derivatives and bounds on `(-∞, 0)` and at `1/2` -/

private lemma q5 (n : ℕ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (q0 n) (2 * q0 n t * q24 n t) t := by
  induction n with
  | zero =>
    have h0 : q0 0 = fun s : ℝ => (s⁻¹) ^ 2 := by
      ext s; simp [q19, inv_pow]
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv (ne_of_lt ht)
    have hd : HasDerivAt (fun s : ℝ => (s⁻¹) ^ 2) (2 * t⁻¹ ^ (2 - 1) * (-(t ^ 2)⁻¹)) t :=
      hinv.fun_pow 2
    have hval : 2 * t⁻¹ ^ (2 - 1) * (-(t ^ 2)⁻¹) = 2 * q0 0 t * q24 0 t := by
      simp only [q19, q24, zero_add, Finset.sum_range_zero, Finset.sum_range_one,
        Nat.cast_zero, sub_zero, zero_sub, Nat.reduceSub, pow_one]
      have htne : t ≠ 0 := ne_of_lt ht
      field_simp [htne]
    rw [← hval, h0]
    exact hd
  | succ m ih =>
    have hnum_ne : 2 * t - (m : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hden_ne : t - ((m + 1 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - (m : ℝ)) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const (m : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s - ((m + 1 : ℕ) : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const ((m + 1 : ℕ) : ℝ)
    have hq : HasDerivAt (fun s : ℝ => (2 * s - (m : ℝ)) / (s - ((m + 1 : ℕ) : ℝ)))
        ((2 * (t - ((m + 1 : ℕ) : ℝ)) - (2 * t - (m : ℝ)) * 1) / (t - ((m + 1 : ℕ) : ℝ)) ^ 2) t :=
      h1.fun_div h2 hden_ne
    have hsq : HasDerivAt (fun s : ℝ => ((2 * s - (m : ℝ)) / (s - ((m + 1 : ℕ) : ℝ))) ^ 2)
        (2 * ((2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ))) ^ (2 - 1) *
          ((2 * (t - ((m + 1 : ℕ) : ℝ)) - (2 * t - (m : ℝ)) * 1) / (t - ((m + 1 : ℕ) : ℝ)) ^ 2)) t :=
      hq.fun_pow 2
    have hmul := hsq.fun_mul ih
    have heq : q0 (m + 1) = fun s =>
        ((2 * s - (m : ℝ)) / (s - ((m + 1 : ℕ) : ℝ))) ^ 2 * q0 m s := by
      ext s; exact q17 m s
    have hval :
        2 * ((2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ))) ^ (2 - 1) *
            ((2 * (t - ((m + 1 : ℕ) : ℝ)) - (2 * t - (m : ℝ)) * 1) / (t - ((m + 1 : ℕ) : ℝ)) ^ 2) *
            q0 m t +
          ((2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ))) ^ 2 * (2 * q0 m t * q24 m t) =
        2 * q0 (m + 1) t * q24 (m + 1) t := by
      simp only [Nat.reduceSub, pow_one]
      rw [q17 m t, q45 m t]
      field_simp [hnum_ne, hden_ne]
      ring
    rw [← hval, heq]
    exact hmul

private lemma q13 (n : ℕ) {t : ℝ} (ht : t < 0) :
    deriv (q0 n) t = 2 * q0 n t * q24 n t :=
  (q5 n ht).deriv

private lemma q9 (n : ℕ) (t : ℝ) :
    HasDerivAt (q16 n) (8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - (n : ℝ) - 1) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const (n : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => (s - (n : ℝ) - 1) ^ 2) (2 * (t - (n : ℝ) - 1) ^ (2 - 1) * 1) t :=
    h1.fun_pow 2
  have h3 : HasDerivAt (q16 n) (4 * (2 * (n : ℝ) + 1) * (2 * (t - (n : ℝ) - 1) ^ (2 - 1) * 1)) t :=
    (h2.const_mul (4 * (2 * (n : ℝ) + 1))).sub_const (((n : ℝ) + 1) ^ 3)
  have hval : 4 * (2 * (n : ℝ) + 1) * (2 * (t - (n : ℝ) - 1) ^ (2 - 1) * 1) =
      8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) := by ring
  rw [← hval]
  exact h3

private lemma q10 (n : ℕ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (q8 n)
      (8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) * q0 (n + 1) t +
       q16 n t * (2 * q0 (n + 1) t * q24 (n + 1) t)) t := by
  exact (q9 n t).fun_mul (q5 (n + 1) ht)

private lemma q1 (a : ℝ) (b : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => ∏ j ∈ Finset.range m, (a * s - b j)) x := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero]
    exact differentiableAt_const 1
  | succ r ih =>
    have heq : (fun s : ℝ => ∏ j ∈ Finset.range (r + 1), (a * s - b j)) =
        fun s : ℝ => (∏ j ∈ Finset.range r, (a * s - b j)) * (a * s - b r) := by
      ext s; exact Finset.prod_range_succ _ _
    rw [heq]
    exact ih.mul ((differentiableAt_id.const_mul a).sub (differentiableAt_const (b r)))

private lemma q27 (k : ℕ) : deriv (q8 (k + 1)) (1 / 2) = 0 := by
  let h : ℝ → ℝ := fun s =>
    q16 (k + 1) s *
      (((2 * s * ∏ j ∈ Finset.range k, (2 * s - ((j + 2 : ℕ) : ℝ))) /
        (∏ j ∈ Finset.range (k + 3), (s - (j : ℝ)))) ^ 2)
  have hfac : q8 (k + 1) = fun s => (2 * s - 1) ^ 2 * h s := by
    ext s
    simp only [q8, q0, q36, h]
    have hnum : ∏ j ∈ Finset.range (k + 2), (2 * s - (j : ℝ)) =
        (2 * s - 1) * (2 * s * ∏ j ∈ Finset.range k, (2 * s - ((j + 2 : ℕ) : ℝ))) := by
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      have hc : ∏ x ∈ Finset.range k, (2 * s - ((x + 1 + 1 : ℕ) : ℝ)) =
          ∏ x ∈ Finset.range k, (2 * s - ((x + 2 : ℕ) : ℝ)) := by rfl
      rw [hc]
      push_cast
      ring
    rw [hnum]
    ring
  have hden_ne : ∏ j ∈ Finset.range (k + 3), ((1 / 2 : ℝ) - (j : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    by_cases hj : j = 0
    · subst hj; norm_num
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      linarith
  have hdiff_h : DifferentiableAt ℝ h (1 / 2) := by
    have hq : DifferentiableAt ℝ (q16 (k + 1)) (1 / 2) :=
      (q9 (k + 1) (1 / 2)).differentiableAt
    have hnum : DifferentiableAt ℝ
        (fun s : ℝ => 2 * s * ∏ j ∈ Finset.range k, (2 * s - ((j + 2 : ℕ) : ℝ))) (1 / 2) :=
      (differentiableAt_id.const_mul 2).mul
        (q1 2 (fun j => ((j + 2 : ℕ) : ℝ)) k (1 / 2))
    have hden : DifferentiableAt ℝ (fun s : ℝ => ∏ j ∈ Finset.range (k + 3), (s - (j : ℝ))) (1 / 2) := by
      simpa only [one_mul] using q1 1 (fun j => (j : ℝ)) (k + 3) (1 / 2)
    exact hq.mul ((hnum.div hden hden_ne).pow 2)
  have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
  have hsq : HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 2) 0 (1 / 2) := by
    have h2 := hlin.fun_pow 2
    have hval : (2 : ℝ) * (2 * (1 / 2 : ℝ) - 1) ^ (2 - 1) * 2 = 0 := by norm_num
    rw [← hval]
    exact h2
  have hprod : HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 2 * h s)
      (0 * h (1 / 2) + (2 * (1 / 2 : ℝ) - 1) ^ 2 * deriv h (1 / 2)) (1 / 2) :=
    hsq.fun_mul hdiff_h.hasDerivAt
  rw [hfac, hprod.deriv]
  ring

private lemma q30 (n : ℕ) {t : ℝ} (ht : t < 0) :
    0 ≤ q0 n t ∧ q0 n t ≤ (4 : ℝ) ^ n / t ^ 2 := by
  induction n with
  | zero =>
    rw [q19, pow_zero]
    exact ⟨by positivity, le_rfl⟩
  | succ m ih =>
    rw [q17 m t]
    have hpos_d : 0 < -(t - ((m + 1 : ℕ) : ℝ)) := by
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hnum_le : 0 < -(2 * t - (m : ℝ)) ∧ -(2 * t - (m : ℝ)) ≤ 2 * (-(t - ((m + 1 : ℕ) : ℝ))) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      constructor <;> linarith
    have hratio : ((2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ))) ^ 2 ≤ 4 := by
      have h1 : (-(2 * t - (m : ℝ)) / -(t - ((m + 1 : ℕ) : ℝ))) ≤ 2 := by
        rw [div_le_iff₀ hpos_d]
        exact hnum_le.2
      have h2 : 0 ≤ -(2 * t - (m : ℝ)) / -(t - ((m + 1 : ℕ) : ℝ)) :=
        div_nonneg (le_of_lt hnum_le.1) (le_of_lt hpos_d)
      have heq : (2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ)) =
          -(2 * t - (m : ℝ)) / -(t - ((m + 1 : ℕ) : ℝ)) := by rw [neg_div_neg_eq]
      rw [heq]
      nlinarith
    refine ⟨mul_nonneg (sq_nonneg _) ih.1, ?_⟩
    calc ((2 * t - (m : ℝ)) / (t - ((m + 1 : ℕ) : ℝ))) ^ 2 * q0 m t
        ≤ 4 * ((4 : ℝ) ^ m / t ^ 2) := mul_le_mul hratio ih.2 ih.1 (by norm_num)
      _ = (4 : ℝ) ^ (m + 1) / t ^ 2 := by rw [pow_succ']; ring

private lemma q31 (n : ℕ) {t : ℝ} (ht : t < 0) :
    |q24 n t| ≤ (2 * (n : ℝ) + 1) / (-t) := by
  have hnt : 0 < -t := by linarith
  have h1 : |∑ j ∈ Finset.range n, (2 : ℝ) / (2 * t - (j : ℝ))| ≤ (n : ℝ) / (-t) := by
    calc |∑ j ∈ Finset.range n, (2 : ℝ) / (2 * t - (j : ℝ))|
        ≤ ∑ j ∈ Finset.range n, |(2 : ℝ) / (2 * t - (j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) / (-t) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hneg : 2 * t - (j : ℝ) < 0 := by linarith
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg hneg]
          rw [div_le_div_iff₀ (by linarith) hnt]
          linarith
      _ = (n : ℝ) / (-t) := by simp [div_eq_mul_inv]
  have h2 : |∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (t - (j : ℝ))| ≤ ((n : ℝ) + 1) / (-t) := by
    calc |∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (t - (j : ℝ))|
        ≤ ∑ j ∈ Finset.range (n + 1), |(1 : ℝ) / (t - (j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) / (-t) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hneg : t - (j : ℝ) < 0 := by linarith
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_neg hneg]
          rw [div_le_div_iff₀ (by linarith) hnt]
          linarith
      _ = ((n : ℝ) + 1) / (-t) := by simp [div_eq_mul_inv]
  calc |q24 n t|
      = |(∑ j ∈ Finset.range n, (2 : ℝ) / (2 * t - (j : ℝ))) -
          (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (t - (j : ℝ)))| := rfl
    _ ≤ |∑ j ∈ Finset.range n, (2 : ℝ) / (2 * t - (j : ℝ))| +
          |∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (t - (j : ℝ))| := abs_sub _ _
    _ ≤ (n : ℝ) / (-t) + ((n : ℝ) + 1) / (-t) := add_le_add h1 h2
    _ = (2 * (n : ℝ) + 1) / (-t) := by ring

private lemma q6 (n : ℕ) {t : ℝ} (ht : t < 0) :
    |deriv (q0 n) t| ≤ 2 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n / (-t) ^ 3 := by
  rw [q13 n ht, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf := q30 n ht
  have hl := q31 n ht
  rw [abs_of_nonneg hf.1]
  have h1 : q0 n t * |q24 n t| ≤ ((4 : ℝ) ^ n / t ^ 2) * ((2 * (n : ℝ) + 1) / (-t)) :=
    mul_le_mul hf.2 hl (abs_nonneg _) (by positivity)
  have h2 : 2 * (((4 : ℝ) ^ n / t ^ 2) * ((2 * (n : ℝ) + 1) / (-t))) =
      2 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n / (-t) ^ 3 := by
    have hsq : (-t) ^ 2 = t ^ 2 := by ring
    have hcube : (-t) ^ 3 = t ^ 2 * (-t) := by ring
    rw [hcube]
    ring
  linarith

private lemma q14 (n : ℕ) :
    Tendsto (fun M : ℕ => deriv (q8 n) (-(M : ℝ) + 1 / 2)) atTop (𝓝 0) := by
  -- Bound |deriv (q8 n) (-M + 1/2)| ≤ C / (M - 1/2) for M ≥ 1
  let C1 : ℝ := 8 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) * (4 : ℝ) ^ (n + 1)
  let C2 : ℝ := (4 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) ^ 2 + 4 * ((n : ℝ) + 1) ^ 3) *
      (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (n + 1))
  have hbound : ∀ M : ℕ, 1 ≤ M →
      |deriv (q8 n) (-(M : ℝ) + 1 / 2)| ≤ (C1 + C2) / ((M : ℝ) - 1 / 2) := by
    intro M hM
    set t : ℝ := -(M : ℝ) + 1 / 2 with ht_def
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have ht : t < 0 := by linarith
    have hnt : 1 / 2 ≤ -t := by linarith
    have hnt_pos : 0 < -t := by linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [(q10 n ht).deriv]
    have hsub : |t - (n : ℝ) - 1| = (-t) + ((n : ℝ) + 1) := by
      rw [abs_of_neg (by linarith)]
      ring
    have hle : (-t) + ((n : ℝ) + 1) ≤ (1 + 2 * ((n : ℝ) + 1)) * (-t) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith
    have hQ' : |8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1)| ≤
        8 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) * (-t) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * (2 * (n : ℝ) + 1)), hsub]
      have hc : (0 : ℝ) ≤ 8 * (2 * (n : ℝ) + 1) := by positivity
      nlinarith
    have hQ : |q16 n t| ≤
        (4 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) ^ 2 + 4 * ((n : ℝ) + 1) ^ 3) * (-t) ^ 2 := by
      have hsq : (t - (n : ℝ) - 1) ^ 2 ≤ ((1 + 2 * ((n : ℝ) + 1)) * (-t)) ^ 2 := by
        rw [← sq_abs, hsub]
        have hpos_lhs : (0 : ℝ) ≤ (-t) + ((n : ℝ) + 1) := by linarith
        have hpos_rhs : (0 : ℝ) ≤ (1 + 2 * ((n : ℝ) + 1)) * (-t) := by positivity
        nlinarith
      have h1 : |q16 n t| ≤ 4 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) ^ 2 + ((n : ℝ) + 1) ^ 3 := by
        have hab := abs_sub (4 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) ^ 2) (((n : ℝ) + 1) ^ 3)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) ^ 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3)] at hab
        exact hab
      have h2 : ((n : ℝ) + 1) ^ 3 ≤ 4 * ((n : ℝ) + 1) ^ 3 * (-t) ^ 2 := by
        have h4t : 1 ≤ 4 * (-t) ^ 2 := by nlinarith
        have hc : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
        nlinarith
      have hc1 : (0 : ℝ) ≤ 4 * (2 * (n : ℝ) + 1) := by positivity
      nlinarith
    have hf := q30 (n + 1) ht
    have hdf := q6 (n + 1) ht
    rw [← q13 (n + 1) ht]
    have ht1 : |8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) * q0 (n + 1) t| ≤ C1 / (-t) := by
      rw [abs_mul, abs_of_nonneg hf.1]
      calc |8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1)| * q0 (n + 1) t
          ≤ (8 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) * (-t)) * ((4 : ℝ) ^ (n + 1) / t ^ 2) :=
            mul_le_mul hQ' hf.2 hf.1 (by positivity)
        _ = C1 / (-t) := by
            have hne : -t ≠ 0 := ne_of_gt hnt_pos
            have hsq : t ^ 2 = (-t) * (-t) := by ring
            rw [hsq]
            dsimp only [C1]
            field_simp [hne]
    have ht2 : |q16 n t * deriv (q0 (n + 1)) t| ≤ C2 / (-t) := by
      rw [abs_mul]
      calc |q16 n t| * |deriv (q0 (n + 1)) t|
          ≤ ((4 * (2 * (n : ℝ) + 1) * (1 + 2 * ((n : ℝ) + 1)) ^ 2 + 4 * ((n : ℝ) + 1) ^ 3) * (-t) ^ 2) *
              (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) * (4 : ℝ) ^ (n + 1) / (-t) ^ 3) :=
            mul_le_mul hQ hdf (abs_nonneg _) (by positivity)
        _ = C2 / (-t) := by
            have hne : -t ≠ 0 := ne_of_gt hnt_pos
            dsimp only [C2]
            field_simp [hne]
    have hsum := abs_add_le
      (8 * (2 * (n : ℝ) + 1) * (t - (n : ℝ) - 1) * q0 (n + 1) t)
      (q16 n t * deriv (q0 (n + 1)) t)
    have hneg : -t = (M : ℝ) - 1 / 2 := by dsimp only [t]; ring
    rw [← hneg]
    linarith [add_div C1 C2 (-t)]
  refine squeeze_zero_norm' (a := fun M : ℕ => (C1 + C2) / ((M : ℝ) - 1 / 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact hbound M hM
  · have hsub : Tendsto (fun M : ℕ => (M : ℝ) - 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsub).const_mul (C1 + C2)

/-! ### Part 5: The residue series `S n`, recurrence, and limit -/

private noncomputable def q22 (n : ℕ) : ℝ :=
  (1 / 16 : ℝ) * ∑' m : ℕ, deriv (q0 n) (-(m : ℝ) - 1 / 2)

private lemma q2 (n : ℕ) :
    Summable (fun m : ℕ => deriv (q0 n) (-(m : ℝ) - 1 / 2)) := by
  have hdom : Summable (fun m : ℕ =>
      (16 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3)) :=
    summable_inv_odd_cube.mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have ht : -(m : ℝ) - 1 / 2 < 0 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h := q6 n ht
  have heq : 2 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n / (-(-(m : ℝ) - 1 / 2)) ^ 3 =
      (16 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) := by
    have h2 : -(-(m : ℝ) - 1 / 2) = (2 * (m : ℝ) + 1) / 2 := by ring
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [h2]
    field_simp [ne_of_gt hpos]
    ring
  rw [Real.norm_eq_abs, ← heq]
  exact h

private lemma q46 : q22 0 = (7 / 8 : ℝ) * (riemannZeta 3).re := by
  rw [q22, ← q4]
  rw [← tsum_mul_left]
  congr 1
  ext m
  have ht : -(m : ℝ) - 1 / 2 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [q13 0 ht, q19, q24]
  simp only [zero_add, Finset.sum_range_zero, Finset.sum_range_one, Nat.cast_zero, sub_zero, zero_sub]
  have hneg : -(m : ℝ) - 1 / 2 = -(2 * (m : ℝ) + 1) / 2 := by ring
  have hne2 : 2 * (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hneg]
  field_simp [hne2]
  ring

private lemma q51 : q22 1 = 4 * ((7 / 8 : ℝ) * (riemannZeta 3).re - 1) := by
  rw [q22, ← q4]
  have hterm : ∀ m : ℕ, deriv (q0 1) (-(m : ℝ) - 1 / 2) =
      64 * ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 3) := by
    intro m
    have ht : -(m : ℝ) - 1 / 2 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : q0 1 =ᶠ[𝓝 (-(m : ℝ) - 1 / 2)] fun s => 4 / (s - 1) ^ 2 := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact q50 (ne_of_lt hs)
    have hne : -(m : ℝ) - 1 / 2 - 1 ≠ 0 := by linarith
    have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 (-(m : ℝ) - 1 / 2) := by
      simpa using (hasDerivAt_id (-(m : ℝ) - 1 / 2)).sub_const 1
    have hd1 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2)
        (2 * (-(m : ℝ) - 1 / 2 - 1) ^ (2 - 1) * 1) (-(m : ℝ) - 1 / 2) :=
      hsub.fun_pow 2
    have hd : HasDerivAt (fun s : ℝ => 4 / (s - 1) ^ 2)
        ((0 * (-(m : ℝ) - 1 / 2 - 1) ^ 2 - 4 * (2 * (-(m : ℝ) - 1 / 2 - 1) ^ (2 - 1) * 1)) /
          ((-(m : ℝ) - 1 / 2 - 1) ^ 2) ^ 2) (-(m : ℝ) - 1 / 2) :=
      (hasDerivAt_const (-(m : ℝ) - 1 / 2) (4 : ℝ)).fun_div hd1 (pow_ne_zero 2 hne)
    rw [h1.deriv_eq, hd.deriv]
    have hneg : -(m : ℝ) - 1 / 2 - 1 = -(2 * ((m + 1 : ℕ) : ℝ) + 1) / 2 := by push_cast; ring
    have hne2 : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.reduceSub, pow_one]
    rw [hneg]
    field_simp [hne2]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hshift := summable_inv_odd_cube.tsum_eq_zero_add
  have h0 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3 = 1 := by norm_num
  rw [h0] at hshift
  have htail : ∑' m : ℕ, (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 3 =
      (∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) - 1 := by
    linarith
  rw [htail]
  ring

private lemma q25 (k m : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
      - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
      + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2)
    = deriv (q8 (k + 1)) (-(m : ℝ) + 1 / 2) - deriv (q8 (k + 1)) (-(m : ℝ) - 1 / 2) := by
  set t0 : ℝ := -(m : ℝ) - 1 / 2 with ht0_def
  have ht0 : t0 < 0 := by linarith [ht0_def, Nat.cast_nonneg (α := ℝ) m]
  have ht0_ne : t0 + 1 ≠ 0 := by
    cases m with
    | zero => rw [ht0_def]; norm_num
    | succ r =>
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      rw [ht0_def]; push_cast; linarith
  have heq : (fun s : ℝ =>
      ((k + 2 : ℕ) : ℝ) ^ 3 * q0 (k + 2) s
        - 4 * v (k + 1) * q0 (k + 1) s
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q0 k s)
      =ᶠ[𝓝 t0]
      (fun s : ℝ => q8 (k + 1) (s + 1) - q8 (k + 1) s) := by
    have hlt : ∀ᶠ s in 𝓝 t0, s < 0 := eventually_lt_nhds ht0
    have hne : ∀ᶠ s in 𝓝 t0, s + 1 ≠ 0 :=
      (continuous_id.add continuous_const).continuousAt.eventually_ne ht0_ne
    filter_upwards [hlt, hne] with s hs hsn
    exact q21 k hs hsn
  have hd_lhs : HasDerivAt (fun s : ℝ =>
      ((k + 2 : ℕ) : ℝ) ^ 3 * q0 (k + 2) s
        - 4 * v (k + 1) * q0 (k + 1) s
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q0 k s)
      (((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) t0
        - 4 * v (k + 1) * deriv (q0 (k + 1)) t0
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) t0) t0 := by
    have d2 := ((q5 (k + 2) ht0).differentiableAt.hasDerivAt).const_mul (((k + 2 : ℕ) : ℝ) ^ 3)
    have d1 := ((q5 (k + 1) ht0).differentiableAt.hasDerivAt).const_mul (4 * v (k + 1))
    have d0 := ((q5 k ht0).differentiableAt.hasDerivAt).const_mul (16 * ((k + 1 : ℕ) : ℝ) ^ 3)
    exact (d2.fun_sub d1).fun_add d0
  have hdiff_shift : DifferentiableAt ℝ (q8 (k + 1)) (t0 + 1) := by
    cases m with
    | zero =>
      have h12 : t0 + 1 = 1 / 2 := by rw [ht0_def]; norm_num
      rw [h12]
      have hden_ne : ∏ j ∈ Finset.range (k + 3), ((1 / 2 : ℝ) - (j : ℝ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _
        by_cases hj : j = 0
        · subst hj; norm_num
        · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
          linarith
      have hq : DifferentiableAt ℝ (q16 (k + 1)) (1 / 2) :=
        (q9 (k + 1) (1 / 2)).differentiableAt
      have hnum : DifferentiableAt ℝ (fun s : ℝ => ∏ j ∈ Finset.range (k + 2), (2 * s - (j : ℝ))) (1 / 2) :=
        q1 2 (fun j => (j : ℝ)) (k + 2) (1 / 2)
      have hden : DifferentiableAt ℝ (fun s : ℝ => ∏ j ∈ Finset.range (k + 3), (s - (j : ℝ))) (1 / 2) := by
        simpa only [one_mul] using q1 1 (fun j => (j : ℝ)) (k + 3) (1 / 2)
      exact hq.mul ((hnum.div hden hden_ne).pow 2)
    | succ r =>
      have hneg : t0 + 1 < 0 := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [ht0_def]; push_cast; linarith
      exact (q10 (k + 1) hneg).differentiableAt
  have hd_gshift : HasDerivAt (fun s : ℝ => q8 (k + 1) (s + 1)) (deriv (q8 (k + 1)) (t0 + 1)) t0 := by
    have hcomp := hdiff_shift.hasDerivAt.comp t0 ((hasDerivAt_id t0).add_const 1)
    rw [mul_one] at hcomp
    exact hcomp
  have hd_g : HasDerivAt (q8 (k + 1)) (deriv (q8 (k + 1)) t0) t0 :=
    (q10 (k + 1) ht0).differentiableAt.hasDerivAt
  have hd_rhs : HasDerivAt (fun s : ℝ => q8 (k + 1) (s + 1) - q8 (k + 1) s)
      (deriv (q8 (k + 1)) (t0 + 1) - deriv (q8 (k + 1)) t0) t0 :=
    hd_gshift.fun_sub hd_g
  have hres : deriv (fun s : ℝ =>
      ((k + 2 : ℕ) : ℝ) ^ 3 * q0 (k + 2) s
        - 4 * v (k + 1) * q0 (k + 1) s
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q0 k s) t0 =
      deriv (fun s : ℝ => q8 (k + 1) (s + 1) - q8 (k + 1) s) t0 := heq.deriv_eq
  rw [hd_lhs.deriv, hd_rhs.deriv] at hres
  have ht01 : t0 + 1 = -(m : ℝ) + 1 / 2 := by rw [ht0_def]; ring
  rw [ht01] at hres
  exact hres

private lemma q37 (g : ℝ → ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, (g (-(m : ℝ) + 1 / 2) - g (-(m : ℝ) - 1 / 2)) =
      g (1 / 2) - g (-(M : ℝ) + 1 / 2) := by
  induction M with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h : -((r + 1 : ℕ) : ℝ) + 1 / 2 = -(r : ℝ) - 1 / 2 := by push_cast; ring
    rw [h]
    ring

private lemma q52 (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ 3 * q22 (k + 2)
      - 4 * v (k + 1) * q22 (k + 1)
      + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q22 k = 0 := by
  have hs2 := (q2 (k + 2)).mul_left (((k + 2 : ℕ) : ℝ) ^ 3)
  have hs1 := (q2 (k + 1)).mul_left (4 * v (k + 1))
  have hs0 := (q2 k).mul_left (16 * ((k + 1 : ℕ) : ℝ) ^ 3)
  have hsum := (hs2.sub hs1).add hs0
  have htsum_eq : ∑' m : ℕ, (
      ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
      - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
      + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2)) = 0 := by
    have ht1 : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (
        ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
        - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2)))
        atTop (𝓝 (∑' m : ℕ, (
        ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
        - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2)))) :=
      hsum.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (
        ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
        - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
        + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2)))
        atTop (𝓝 0) := by
      have hfn : (fun M : ℕ => ∑ m ∈ Finset.range M, (
          ((k + 2 : ℕ) : ℝ) ^ 3 * deriv (q0 (k + 2)) (-(m : ℝ) - 1 / 2)
          - 4 * v (k + 1) * deriv (q0 (k + 1)) (-(m : ℝ) - 1 / 2)
          + 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * deriv (q0 k) (-(m : ℝ) - 1 / 2))) =
          fun M : ℕ => -deriv (q8 (k + 1)) (-(M : ℝ) + 1 / 2) := by
        ext M
        simp_rw [q25 k]
        rw [q37 (deriv (q8 (k + 1))) M, q27 k, zero_sub]
      rw [hfn]
      simpa using (q14 (k + 1)).neg
    exact tendsto_nhds_unique ht1 ht2
  rw [Summable.tsum_add (hs2.sub hs1) hs0, Summable.tsum_sub hs2 hs1,
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at htsum_eq
  simp only [q22]
  linarith

private lemma q39 (n : ℕ) :
    q22 n = (4 : ℝ) ^ n * ((7 / 8 : ℝ) * (riemannZeta 3).re * q3 n - q15 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [q46, q3, q15]
    | 1 =>
      simp [q51, q3, q15]
    | k + 2 =>
      have hk := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hS := q52 k
      have hA := q29 (k + 1) (by omega)
      have hB := q40 (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hA hB
      have hne : ((k + 2 : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [show ((k + 2 : ℕ) : ℝ) ^ 3 * q22 (k + 2) =
          4 * v (k + 1) * q22 (k + 1) - 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * q22 k by linarith]
      rw [hk1, hk]
      have hgoal : ((k + 2 : ℕ) : ℝ) ^ 3 *
            ((4 : ℝ) ^ (k + 2) * ((7 / 8 : ℝ) * (riemannZeta 3).re * q3 (k + 2) - q15 (k + 2))) =
          (4 : ℝ) ^ (k + 2) *
            ((7 / 8 : ℝ) * (riemannZeta 3).re * (((k + 2 : ℕ) : ℝ) ^ 3 * q3 (k + 2)) -
             ((k + 2 : ℕ) : ℝ) ^ 3 * q15 (k + 2)) := by ring
      rw [show k + 1 + 1 = k + 2 from rfl] at hA hB
      rw [hgoal, hA, hB]
      ring

private lemma q32 (n : ℕ) :
    |q22 n| ≤ (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n * ((7 / 8 : ℝ) * (riemannZeta 3).re) := by
  rw [q22, ← q4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have hdom : Summable (fun m : ℕ =>
      (16 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3)) :=
    summable_inv_odd_cube.mul_left _
  have h1 : |∑' m : ℕ, deriv (q0 n) (-(m : ℝ) - 1 / 2)| ≤
      ∑' m : ℕ, (16 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) := by
    have hnorm := norm_tsum_le_tsum_norm (q2 n).norm
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm (Summable.tsum_le_tsum ?_ (q2 n).norm hdom)
    intro m
    have ht : -(m : ℝ) - 1 / 2 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb := q6 n ht
    have heq : 2 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n / (-(-(m : ℝ) - 1 / 2)) ^ 3 =
        (16 * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n) * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 3) := by
      have h2 : -(-(m : ℝ) - 1 / 2) = (2 * (m : ℝ) + 1) / 2 := by ring
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [h2]
      field_simp [ne_of_gt hpos]
      ring
    rw [Real.norm_eq_abs, ← heq]
    exact hb
  rw [tsum_mul_left] at h1
  linarith

private lemma tendsto_linear_div_pow_two :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) * ((n : ℝ) - 1)) / 2 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => norm_num
      | succ r =>
        cases r with
        | zero => norm_num
        | succ m =>
          cases m with
          | zero => norm_num
          | succ q =>
            have h1 := ih (by omega)
            rw [pow_succ']
            have h1' : (((q + 3 : ℕ) : ℝ) * (((q + 3 : ℕ) : ℝ) - 1)) / 2 ≤ (2 : ℝ) ^ (q + 3) := h1
            have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            push_cast at h1' ⊢
            nlinarith
  refine squeeze_zero_norm' (a := fun n : ℕ => (12 : ℝ) / (n : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow := hle n (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (12 : ℝ)

private lemma tendsto_seqB_div_seqA :
    Tendsto (fun n : ℕ => q15 n / q3 n) atTop (𝓝 ((7 / 8 : ℝ) * (riemannZeta 3).re)) := by
  set c : ℝ := (7 / 8 : ℝ) * (riemannZeta 3).re
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [← q4]; exact q12
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n : ℕ => (2 * c) * ((2 * (n : ℝ) + 1) / (2 : ℝ) ^ n)) ?_ ?_
  · filter_upwards with n
    have hApos : 0 < q3 n := q49 n
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hdiff : q15 n / q3 n - c = -(q22 n / ((4 : ℝ) ^ n * q3 n)) := by
      rw [q39 n]
      field_simp [ne_of_gt hApos, ne_of_gt h4pos]
      ring
    rw [norm_norm, Real.norm_eq_abs, hdiff, abs_neg, abs_div,
        abs_of_pos (mul_pos h4pos hApos)]
    have hS := q32 n
    have hApow := q41 n
    have hden : (4 : ℝ) ^ n * (2 : ℝ) ^ n ≤ 2 * ((4 : ℝ) ^ n * q3 n) := by nlinarith
    calc |q22 n| / ((4 : ℝ) ^ n * q3 n)
        ≤ ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n * c) / ((4 : ℝ) ^ n * q3 n) :=
          div_le_div_of_nonneg_right hS (by positivity)
      _ = ((2 * (n : ℝ) + 1) * c) / q3 n := by
          field_simp [ne_of_gt h4pos, ne_of_gt hApos]
      _ ≤ ((2 * (n : ℝ) + 1) * c) / ((2 : ℝ) ^ n / 2) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (2 * c) * ((2 * (n : ℝ) + 1) / (2 : ℝ) ^ n) := by ring
  · simpa using tendsto_linear_div_pow_two.const_mul (2 * c)

private lemma main_proof : Tendsto cf atTop (𝓝 (8 / (7 * (riemannZeta 3).re))) := by
  have hc_pos : 0 < (7 / 8 : ℝ) * (riemannZeta 3).re := by
    rw [← q4]
    exact q12
  have hinv : Tendsto (fun n : ℕ => (q15 n / q3 n)⁻¹) atTop
      (𝓝 (((7 / 8 : ℝ) * (riemannZeta 3).re)⁻¹)) :=
    tendsto_seqB_div_seqA.inv₀ (ne_of_gt hc_pos)
  have hshift := hinv.comp (tendsto_add_atTop_nat 2)
  have hlim : (((7 / 8 : ℝ) * (riemannZeta 3).re)⁻¹) = 8 / (7 * (riemannZeta 3).re) := by
    have hne : (riemannZeta 3).re ≠ 0 := by linarith
    field_simp [hne]
  rw [hlim] at hshift
  refine hshift.congr fun N => ?_
  simp only [Function.comp_apply, inv_div, q20]

end OMA.S_mse_4110221.Proof

theorem OMA.solution : type_of% @OMA.S_mse_4110221.main :=
  OMA.S_mse_4110221.Proof.main_proof