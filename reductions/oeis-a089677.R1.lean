import OMAStatements.S_oeis_a089677
import Mathlib.Tactic

-- Reduction oeis-a089677.R1 of A089677: Exponential convolution of A000670(n), with A000670(0)=0, with the sequence of all ones alternating in sign.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the vanishing of the Fubini-weighted coefficient functional on every difference
-- polynomial (the moment identity for A000670).  H2 is the value of the difference polynomial
-- at -1.  H3 is nonnegativity of the sequence.  Together they say that the sequence vector
-- solves `coefficientMatrix N *ᵥ v = e₁`, hence is the second inverse column.

namespace OMA.R_oeis_a089677_R1

open Polynomial Matrix
open OMA.S_oeis_a089677

/-- The row polynomial, disambiguated from `Matrix.row`. -/
private noncomputable def frow : ℕ → ℚ[X] := OMA.S_oeis_a089677.row

/-- The sequence, disambiguated from `_root_.sequence`. -/
private noncomputable def seq : ℕ → ℚ := OMA.S_oeis_a089677.sequence

def H1 : Prop :=
  ∀ m : ℕ, ∑ j ∈ Finset.range (m + 2), (difference m).coeff j * fubini j = 0

def H2 : Prop :=
  ∀ m : ℕ, (difference m).eval (-1) = if m = 0 then (-2 : ℚ) else 0

def H3 : Prop :=
  ∀ n : ℕ, 0 ≤ seq n

lemma bernoulli_natDegree_le (n : ℕ) : (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [Polynomial.bernoulli_def]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  exact (natDegree_monomial_le _).trans (by simpa using (Finset.mem_range.mp hi))

lemma fubini_zero : fubini 0 = 1 := by
  have h : PowerSeries.constantCoeff ((2 : PowerSeries ℚ) - PowerSeries.exp ℚ) = 1 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_ofNat]
    norm_num
  simp only [fubini, fubiniSeries, Nat.factorial_zero, mul_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h]
  norm_num

lemma seq_zero : seq 0 = 0 := by
  simp only [seq, OMA.S_oeis_a089677.sequence]
  simp [fubini_zero]

lemma row_deg (i : ℕ) : (frow i).natDegree ≤ i := by
  cases i with
  | zero => simp [frow, OMA.S_oeis_a089677.row]
  | succ m =>
      rw [show frow (m + 1) = difference m from rfl, difference, bernoulli_comp_one_add_X]
      have hb : (Polynomial.bernoulli (m + 1)).natDegree ≤ m + 1 := bernoulli_natDegree_le _
      have hx : (X ^ m : ℚ[X]).natDegree = m := natDegree_X_pow m
      have h1x : ((1 + X : ℚ[X])).natDegree ≤ 1 := by
        refine le_trans (natDegree_add_le _ _) ?_
        simp
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_C_mul_le _ _) ?_
        refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (natDegree_add_le _ _) (max_le hb ?_)
          refine le_trans (natDegree_smul_le _ _) ?_
          simp [hx]
        · simp
      · calc ((1 + X : ℚ[X]) ^ m).natDegree ≤ m * (1 + X).natDegree := natDegree_pow_le
          _ ≤ m * 1 := Nat.mul_le_mul_left m h1x
          _ ≤ m + 1 := by omega

lemma row_coeff_self (i : ℕ) : (frow i).coeff i = if i = 0 then 1 else (i : ℚ)⁻¹ := by
  cases i with
  | zero => simp [frow, OMA.S_oeis_a089677.row]
  | succ m =>
      rw [show frow (m + 1) = difference m from rfl, difference, bernoulli_comp_one_add_X]
      rw [if_neg (Nat.succ_ne_zero m)]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_bernoulli]
      rw [if_pos le_rfl]
      have hm : m + 1 ≠ 0 := by omega
      simp only [Nat.add_sub_cancel]
      simp [hm, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have h1 : (((m : ℚ[X]) + 1) * X ^ m).coeff (m + 1) = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt]
        compute_degree!
      have h2 : (((1 : ℚ[X]) + X) ^ m).coeff (m + 1) = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt]
        compute_degree!
      rw [h2, h1]
      ring

lemma two_mul_seq (n : ℕ) : 2 * seq n = fubini n - (-1) ^ n := by
  simp only [seq, OMA.S_oeis_a089677.sequence]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a089677.main := by
  intro h1 h2 h3 N i
  let C := coefficientMatrix N
  let v : Fin (N + 2) → ℚ := fun i => seq i.val
  have hsum : ∀ m : ℕ, m ≤ N →
      (∑ j : Fin (N + 2), (difference m).coeff j.val * seq j.val) =
        if m = 0 then 1 else 0 := by
    intro m hm
    have hdeg : (difference m).natDegree ≤ m + 1 := row_deg (m + 1)
    have hsub : Finset.range (m + 2) ⊆ Finset.range (N + 2) :=
      Finset.range_subset_range.mpr (by omega)
    have hfub_range : (∑ j : Fin (N + 2), (difference m).coeff j.val * fubini j.val) =
        ∑ j ∈ Finset.range (m + 2), (difference m).coeff j * fubini j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (difference m).coeff j * fubini j)]
      refine (Finset.sum_subset hsub ?_).symm
      intro j _ hj
      have hj' : m + 2 ≤ j := by
        by_contra h; exact hj (Finset.mem_range.mpr (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    have hfub : (∑ j : Fin (N + 2), (difference m).coeff j.val * fubini j.val) = 0 := by
      rw [hfub_range, h1 m]
    have halt_range : (∑ j ∈ Finset.range (m + 2), (difference m).coeff j * (-1) ^ j) =
        (difference m).eval (-1) := by
      rw [eval_eq_sum_range]
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
      intro j hj hj'
      have hj2 : (difference m).natDegree + 1 ≤ j := by
        by_contra h; exact hj' (Finset.mem_range.mpr (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    have halt : (∑ j : Fin (N + 2), (difference m).coeff j.val * (-1) ^ j.val) =
        (difference m).eval (-1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (difference m).coeff j * (-1) ^ j)]
      refine (Finset.sum_subset hsub ?_).symm.trans halt_range
      intro j _ hj
      have hj' : m + 2 ≤ j := by
        by_contra h; exact hj (Finset.mem_range.mpr (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    have htwo : 2 * (∑ j : Fin (N + 2), (difference m).coeff j.val * seq j.val) =
        (∑ j : Fin (N + 2), (difference m).coeff j.val * fubini j.val) -
          ∑ j : Fin (N + 2), (difference m).coeff j.val * (-1) ^ j.val := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      calc 2 * ((difference m).coeff j.val * seq j.val)
          = (difference m).coeff j.val * (2 * seq j.val) := by ring
        _ = (difference m).coeff j.val * (fubini j.val - (-1) ^ j.val) := by rw [two_mul_seq]
        _ = (difference m).coeff j.val * fubini j.val -
              (difference m).coeff j.val * (-1) ^ j.val := by ring
    have h2' := h2 m
    rw [hfub, halt, h2'] at htwo
    cases m with
    | zero => norm_num at htwo ⊢; linarith
    | succ k => norm_num at htwo ⊢; linarith

  have hCb : C *ᵥ v = fun i => if i.val = 1 then 1 else 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    by_cases hi0 : i.val = 0
    · have hrow0 : frow (0 : ℕ) = 1 := rfl
      simp only [C, coefficientMatrix, v, hi0, Fin.val_zero]
      rw [Finset.sum_eq_single (⟨0, by omega⟩)]
      · simp [hrow0, seq_zero]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := by
          intro hh; exact hj (Fin.ext hh)
        have hc : (OMA.S_oeis_a089677.row 0).coeff j.val = 0 := by
          rw [show OMA.S_oeis_a089677.row 0 = (1 : ℚ[X]) from rfl, coeff_one]
          simp [hj0]
        simp [hc]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · by_cases hi1 : i.val = 1
      · have hdiff : ∀ j : Fin (N + 2), (coefficientMatrix N) i j * v j =
            (difference 0).coeff j.val * seq j.val := by
          intro j
          simp only [C, coefficientMatrix, v, hi1]
          change (frow (1 : ℕ)).coeff j.val * seq j.val = (difference 0).coeff j.val * seq j.val
          have hrow0 : frow (1 : ℕ) = difference 0 := rfl
          rw [hrow0]
        rw [Finset.sum_congr rfl (fun j _ => hdiff j)]
        rw [hsum 0 (Nat.zero_le N), if_pos rfl, if_pos hi1]
      · have hi2 : 2 ≤ i.val := by omega
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        have hmle : m ≤ N := by
          have : i.val ≤ N + 1 := by omega
          omega
        have hdiff : ∀ j : Fin (N + 2), (coefficientMatrix N) i j * v j =
            (difference m).coeff j.val * seq j.val := by
          intro j
          simp only [C, coefficientMatrix, v]
          change (frow i.val).coeff j.val * seq j.val = (difference m).coeff j.val * seq j.val
          have hrow : frow i.val = difference m := by rw [hm]; rfl
          rw [hrow]
        rw [Finset.sum_congr rfl (fun j _ => hdiff j)]
        rw [hsum m hmle, if_neg (by omega : m ≠ 0), if_neg hi1]

  have htri : C.IsLowerTriangular := by
    intro a b hab
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (row_deg a.val) hab)
  have hdiag : ∀ a : Fin (N + 2), C a a ≠ 0 := by
    intro a
    rw [show C a a = (frow a.val).coeff a.val from rfl, row_coeff_self]
    split_ifs with ha
    · norm_num
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr ha)
  have hdet : C.det ≠ 0 := by
    rw [det_of_isLowerTriangular C htri]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hdiag a)

  haveI : Invertible C.det := (isUnit_iff_ne_zero.mpr hdet).invertible
  haveI : Invertible C := invertibleOfDetInvertible C
  have hCinv : C⁻¹ * C = 1 := inv_mul_of_invertible C

  have hv : v = C⁻¹ *ᵥ (fun i => if i.val = 1 then 1 else 0) := by
    have h := congrArg (fun w => C⁻¹ *ᵥ w) hCb
    rwa [Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec] at h

  have hfinal : (C⁻¹) i 1 = seq i.val := by
    have h := congrFun hv i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [show seq i.val = ∑ x, C⁻¹ i x * (if x.val = 1 then 1 else 0) from h]
    rw [Finset.sum_eq_single (⟨1, by omega⟩)]
    · simp
    · intro j _ hj
      have : j.val ≠ 1 := by
        intro hh
        exact hj (Fin.ext hh)
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

  rw [hfinal]
  exact abs_of_nonneg (h3 i.val)

end OMA.R_oeis_a089677_R1
