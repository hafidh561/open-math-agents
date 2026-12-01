import OMAStatements.S_mse_2692080

namespace OMA.P_mse_2692080

open OMA.S_mse_2692080

private noncomputable def term (k : ℕ) : ℝ :=
  Real.exp (-((k + 1 : ℕ) : ℝ)) /
    (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ))

private lemma exp_one_div_16_bounds :
    (1064494458917859429563 / 1000000000000000000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧ Real.exp (1 / 16 : ℝ) ≤ (266123614729464857391 / 250000000000000000000 : ℝ) := by
  have hbd := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 16) (by norm_num) (by norm_num)
  rw [abs_le] at hbd
  have hsum : (∑ m ∈ Finset.range 16, (1 / 16 : ℝ) ^ m / (m.factorial : ℝ)) = (1604880706443526238206603522801 / 1507645899890367707813511168000 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum, show (16 : ℕ).succ = (17 : ℕ) from rfl] at hbd
  have herr2 : |(1 / 16 : ℝ)| ^ 16 * (((17 : ℕ) : ℝ) / ((Nat.factorial 16 : ℝ) * (16 : ℕ))) = (17 / 6175317605950946131204141744128000 : ℝ) := by
    norm_num [Nat.factorial]
  rw [herr2] at hbd
  constructor <;> linarith

private lemma exp1_ge : (135914091422952261767 / 50000000000000000000 : ℝ) ≤ Real.exp 1 := by
  have h16 := exp_one_div_16_bounds.1
  have hpow : ((1064494458917859429563 / 1000000000000000000000 : ℝ)) ^ 16 ≤ (Real.exp (1 / 16 : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) h16 16
  have hexp : (Real.exp (1 / 16 : ℝ)) ^ 16 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at hpow
  have hnum : (135914091422952261767 / 50000000000000000000 : ℝ) ≤ ((1064494458917859429563 / 1000000000000000000000 : ℝ)) ^ 16 := by norm_num
  linarith

private lemma exp1_le : Real.exp 1 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) := by
  have h16 := exp_one_div_16_bounds.2
  have hpow : (Real.exp (1 / 16 : ℝ)) ^ 16 ≤ ((266123614729464857391 / 250000000000000000000 : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h16 16
  have hexp : (Real.exp (1 / 16 : ℝ)) ^ 16 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at hpow
  have hnum : ((266123614729464857391 / 250000000000000000000 : ℝ)) ^ 16 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) := by norm_num
  linarith

private lemma term_nonneg (k : ℕ) : 0 ≤ term k := by
  unfold term
  positivity

private lemma term_summable : Summable term := by
  refine Summable.of_nonneg_of_le term_nonneg (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  unfold term
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hpow : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    cases k with
    | zero => norm_num
    | succ m =>
      have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
      calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ((m + 2 : ℕ) : ℝ) ^ (m + 2) := pow_le_pow_left₀ (by norm_num) h2 (m + 2)
  have hden : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  calc Real.exp (-((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ))
      ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hexp (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]

private lemma expneg (n : ℕ) : Real.exp (-(n : ℝ)) = ((Real.exp 1) ^ n)⁻¹ := by
  rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num

private lemma term_ge (k : ℕ) (c s : ℝ)
    (hs : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ s)
    (hc : c ≤ (((271828182845904523539 / 100000000000000000000 : ℝ) ^ (k + 1)) *
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * s))⁻¹) :
    c ≤ term k := by
  unfold term
  have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ))) = ((Real.exp 1) ^ (k + 1))⁻¹ := by
    simpa using expneg (k + 1)
  have hpow : (Real.exp 1) ^ (k + 1) ≤ (271828182845904523539 / 100000000000000000000 : ℝ) ^ (k + 1) :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp1_le (k + 1)
  have hden : (Real.exp 1) ^ (k + 1) *
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      (271828182845904523539 / 100000000000000000000 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (k + 1) * s) :=
    mul_le_mul hpow (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity)
  have hpos : 0 < (Real.exp 1) ^ (k + 1) *
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by positivity
  have hinv := inv_anti₀ hpos hden
  have hrew : Real.exp (-(((k + 1 : ℕ) : ℝ))) /
      (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ))) =
      ((Real.exp 1) ^ (k + 1) *
        (((k + 1 : ℕ) : ℝ) ^ (k + 1) * Real.sqrt ((k + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [hexp, div_eq_mul_inv]
    simp only [mul_inv]
  rw [hrew]
  exact le_trans hc hinv

private lemma rhs_upper :
    (-92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2) /
      (2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2)) ≤ (1426110254022133110992043451008932018634403 / 3629657239508752765534043999272357475022148 : ℝ) := by
  have hlo := exp1_ge
  have hhi := exp1_le
  have hsq_lo : (135914091422952261767 / 50000000000000000000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlo 2
  have hsq_hi : (Real.exp 1) ^ 2 ≤ (271828182845904523539 / 100000000000000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hhi 2
  have hnum_le : -92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2 ≤ (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) := by
    linarith
  have hden_ge : (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) ≤ 2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2) := by
    linarith
  have hnum_pos : 0 ≤ (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) := by norm_num
  have hden_pos : 0 < (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) := by norm_num
  have hdiv : (-92 - 95 * Real.exp 1 + 86 * (Real.exp 1) ^ 2) /
        (2 * (130 - 4 * Real.exp 1 + 33 * (Real.exp 1) ^ 2)) ≤
      (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) / (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) :=
    div_le_div₀ hnum_pos hnum_le hden_pos hden_ge
  have heq : (1426110254022133110992043451008932018634403 / 5000000000000000000000000000000000000000 : ℝ) / (907414309877188191383510999818089368755537 / 1250000000000000000000000000000000000000 : ℝ) = (1426110254022133110992043451008932018634403 / 3629657239508752765534043999272357475022148 : ℝ) := by norm_num
  linarith

private theorem main_disproof : ¬ (type_of% @OMA.S_mse_2692080.main) := by
  intro hmain
  have hsum_le : (∑ k ∈ Finset.range 14, term k) ≤ ∑' k : ℕ, term k :=
    term_summable.sum_le_tsum (Finset.range 14) (fun k _ => term_nonneg k)
  have h14 : (19645246918895662301 / 50000000000000000000 : ℝ) ≤ ∑ k ∈ Finset.range 14, term k := by
    rw [show Finset.range 14 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} from by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have h1 := term_ge 0 (36787944117144232159 / 100000000000000000000 : ℝ) (1) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h2 := term_ge 1 (1196206206380136549 / 50000000000000000000 : ℝ) (141421356237309504881 / 100000000000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h3 := term_ge 2 (106461397497587219 / 100000000000000000000 : ℝ) (173205080756887729353 / 100000000000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h4 := term_ge 3 (1788636610227947 / 50000000000000000000 : ℝ) (2) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h5 := term_ge 4 (96425648119973 / 100000000000000000000 : ℝ) (223606797749978969641 / 100000000000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h6 := term_ge 5 (271119025047 / 12500000000000000000 : ℝ) (12247448713915890491 / 5000000000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h7 := term_ge 6 (4185075783 / 10000000000000000000 : ℝ) (529150262213 / 200000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h8 := term_ge 7 (706934627 / 100000000000000000000 : ℝ) (2828427124747 / 1000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h9 := term_ge 8 (424723 / 4000000000000000000 : ℝ) (3) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h10 := term_ge 9 (143567 / 100000000000000000000 : ℝ) (3162277660169 / 1000000000000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h11 := term_ge 10 (353 / 20000000000000000000 : ℝ) (26533 / 8000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h12 := term_ge 11 (19 / 100000000000000000000 : ℝ) (1732051 / 500000) (by rw [Real.sqrt_le_iff]; constructor <;> norm_num) (by norm_num)
    have h13 := term_nonneg 12
    have h14 := term_nonneg 13
    linarith
  have hrhs := rhs_upper
  have hgt : (1426110254022133110992043451008932018634403 / 3629657239508752765534043999272357475022148 : ℝ) < (19645246918895662301 / 50000000000000000000 : ℝ) := by norm_num
  change (∑' k : ℕ, term k) = _ at hmain
  linarith

end OMA.P_mse_2692080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2692080.main) :=
  OMA.P_mse_2692080.main_disproof
