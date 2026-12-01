import OMAStatements.S_oeis_a165204
import Mathlib

/-!
# Proof of OEIS A165204: Hankel transform of A165203

We conjugate the Hankel matrix `H_n = (b(i+j))_{0 ≤ i, j ≤ n}` by the unit lower-triangular matrix
`R_{k, i} = [w^k](g(w) x(w)^i)` induced by the Catalan substitution `x(w) = w / (1 + w)^2` and
`g(w) = (1 - w - w^2) / (1 + w)`. This transforms `H_n` into an explicit symmetric pentadiagonal
matrix `M_n = R_n H_n R_n^T`. We then exhibit an explicit period-3 banded `L_n U_n = M_n`
factorization whose diagonal entries telescope to signed Fibonacci numbers `±G(k)` where
`G(0) = 1`, `G(1) = 5`, `G(k + 2) = 4 G(k + 1) + G(k)`, immediately yielding the 4-term recurrence
and rational generating function.
-/

namespace OMA.A165204Proof

open PowerSeries Finset Matrix

noncomputable abbrev cSer : ℚ⟦X⟧ := OMA.S_oeis_a165204.catalanSeries
noncomputable abbrev bSer : ℚ⟦X⟧ := OMA.S_oeis_a165204.bSeries
noncomputable abbrev bSeq : ℕ → ℚ := OMA.S_oeis_a165204.b
noncomputable abbrev aSeq : ℕ → ℚ := OMA.S_oeis_a165204.a

/-! ### Part 1: Catalan substitution and the transformed matrix `M = R H R^T` -/

/-- `(1 + X)⁻¹` in `ℚ⟦X⟧`. -/
noncomputable def uSer : ℚ⟦X⟧ := (1 + X)⁻¹

/-- The Catalan substitution `x(w) = w / (1 + w)^2`. -/
noncomputable def xW : ℚ⟦X⟧ := X * uSer ^ 2

/-- The multiplier `g(w) = (1 - w - w^2) / (1 + w)`. -/
noncomputable def gSer : ℚ⟦X⟧ := (1 - X - X ^ 2) * uSer

lemma q39 (k : ℕ) [k.AtLeastTwo] :
    (C (OfNat.ofNat k : ℚ) : ℚ⟦X⟧) = OfNat.ofNat k :=
  map_ofNat (C : ℚ →+* ℚ⟦X⟧) k

lemma q54 : uSer * (1 + X) = 1 :=
  PowerSeries.inv_mul_cancel (1 + X) (by simp)

lemma q9 : constantCoeff uSer = 1 := by
  have h := congrArg constantCoeff q54
  simp at h
  exact h

lemma q17 : constantCoeff xW = 0 := by simp [xW]

lemma q13 : constantCoeff gSer = 1 := by
  simp [gSer, q9]

lemma q31 : HasSubst xW :=
  HasSubst.of_constantCoeff_zero' q17

/-- Substitution `f ↦ f(x(w))` as a `ℚ`-algebra homomorphism `ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧`. -/
noncomputable def subW : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ :=
  PowerSeries.substAlgHom q31

lemma q36 (F : ℚ⟦X⟧) : subW F = F.subst xW :=
  congrFun (coe_substAlgHom (R := ℚ) q31) F

lemma subW_X : subW X = xW :=
  substAlgHom_X q31

lemma subW_C (r : ℚ) : subW (C r) = C r := by
  rw [q36, subst_C]
  rfl

lemma q43 : xW * (1 + X) ^ 2 = X := by
  calc xW * (1 + X) ^ 2 = X * (uSer * (1 + X)) ^ 2 := by unfold xW; ring
    _ = X := by rw [q54]; ring

lemma q11 : gSer * (1 + X) = 1 - X - X ^ 2 := by
  calc gSer * (1 + X) = (1 - X - X ^ 2) * (uSer * (1 + X)) := by unfold gSer; ring
    _ = 1 - X - X ^ 2 := by rw [q54]; ring

lemma q33 : gSer * (1 + X) ^ 2 = 1 - 2 * X ^ 2 - X ^ 3 := by
  calc gSer * (1 + X) ^ 2 = (gSer * (1 + X)) * (1 + X) := by ring
    _ = (1 - X - X ^ 2) * (1 + X) := by rw [q11]
    _ = 1 - 2 * X ^ 2 - X ^ 3 := by ring

lemma q16 : X * cSer ^ 2 - cSer + 1 = 0 := by
  ext n
  cases n with
  | zero =>
    simp [cSer, OMA.S_oeis_a165204.catalanSeries]
  | succ m =>
    have hmul : coeff (m + 1) (X * cSer ^ 2) = coeff m (cSer * cSer) := by
      rw [sq, coeff_succ_X_mul]
    have hcat : (catalan (m + 1) : ℚ) =
        ∑ p ∈ HasAntidiagonal.antidiagonal m, (catalan p.1 : ℚ) * (catalan p.2 : ℚ) := by
      exact_mod_cast catalan_succ' m
    have hsq : coeff m (cSer * cSer) = (catalan (m + 1) : ℚ) := by
      rw [coeff_mul, hcat]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [cSer, OMA.S_oeis_a165204.catalanSeries]
    simp only [map_add, map_sub, hmul, hsq, map_zero]
    have hcm : coeff (m + 1) cSer = (catalan (m + 1) : ℚ) := by
      simp [cSer, OMA.S_oeis_a165204.catalanSeries]
    have h1 : coeff (m + 1) (1 : ℚ⟦X⟧) = 0 := by simp
    rw [hcm, h1]
    ring

lemma q44 : subW cSer = 1 + X := by
  set C1 : ℚ⟦X⟧ := subW cSer with hC1
  have hEq1 : C1 = 1 + xW * C1 ^ 2 := by
    have h := congrArg subW q16
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, subW_X] at h
    linear_combination -h
  have hEq2 : (1 + X : ℚ⟦X⟧) = 1 + xW * (1 + X) ^ 2 := by
    rw [q43]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hEq1, hEq2]
    simp only [map_add, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_eq : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rcases hp1 : p.1 with _ | k
    · have : coeff 0 xW = 0 := by simpa using q17
      simp [this]
    · congr 1
      rw [sq, sq, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_eq : q.1 + q.2 = p.2 := HasAntidiagonal.mem_antidiagonal.mp hq
      rw [ih q.1 (by omega), ih q.2 (by omega)]

lemma q21 : bSer * (1 - X * cSer ^ 3) = (1 + X) * cSer ^ 3 := by
  unfold bSer OMA.S_oeis_a165204.bSeries
  rw [mul_assoc, PowerSeries.inv_mul_cancel (1 - X * cSer ^ 3) (by simp), mul_one]

lemma q14 : gSer * subW bSer = 1 + 3 * X + X ^ 2 := by
  have h := congrArg subW q21
  simp only [map_mul, map_sub, map_add, map_pow, map_one, subW_X, q44] at h
  have hden : 1 - xW * (1 + X) ^ 3 = 1 - X - X ^ 2 := by
    calc 1 - xW * (1 + X) ^ 3 = 1 - (xW * (1 + X) ^ 2) * (1 + X) := by ring
      _ = 1 - X * (1 + X) := by rw [q43]
      _ = 1 - X - X ^ 2 := by ring
  have hnum : (1 + xW) * (1 + X) ^ 3 = (1 + 3 * X + X ^ 2) * (1 + X) := by
    calc (1 + xW) * (1 + X) ^ 3 = ((1 + X) ^ 2 + xW * (1 + X) ^ 2) * (1 + X) := by ring
      _ = ((1 + X) ^ 2 + X) * (1 + X) := by rw [q43]
      _ = (1 + 3 * X + X ^ 2) * (1 + X) := by ring
  rw [hden, hnum] at h
  calc gSer * subW bSer = uSer * (subW bSer * (1 - X - X ^ 2)) := by unfold gSer; ring
    _ = uSer * ((1 + 3 * X + X ^ 2) * (1 + X)) := by rw [h]
    _ = (1 + 3 * X + X ^ 2) * (uSer * (1 + X)) := by ring
    _ = 1 + 3 * X + X ^ 2 := by rw [q54, mul_one]

/-- The unit lower-triangular transformation matrix `R_{k, i} = [w^k](g(w) x(w)^i)`. -/
noncomputable def Rval (k i : ℕ) : ℚ := coeff k (gSer * xW ^ i)

lemma q10 {k i : ℕ} (h : k < i) : Rval k i = 0 := by
  unfold Rval
  have heq : gSer * xW ^ i = X ^ i * (gSer * uSer ^ (2 * i)) := by
    unfold xW; rw [mul_pow, ← pow_mul]; ring
  rw [heq, coeff_X_pow_mul', if_neg (not_le.mpr h)]

lemma q41 (i : ℕ) : Rval i i = 1 := by
  unfold Rval
  have heq : gSer * xW ^ i = X ^ i * (gSer * uSer ^ (2 * i)) := by
    unfold xW; rw [mul_pow, ← pow_mul]; ring
  rw [heq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
  simp [q13, q9]

lemma q1 {m i : ℕ} (h : m < i) : coeff m (xW ^ i) = 0 := by
  have heq : xW ^ i = X ^ i * uSer ^ (2 * i) := by
    unfold xW; rw [mul_pow, ← pow_mul]
  rw [heq, coeff_X_pow_mul', if_neg (not_le.mpr h)]

lemma q5 (F : ℚ⟦X⟧) (k : ℕ) :
    coeff k (gSer * subW F) = ∑ i ∈ Finset.range (k + 1), Rval k i * coeff i F := by
  rw [q36, coeff_mul]
  have hsub : ∀ p ∈ HasAntidiagonal.antidiagonal k,
      coeff p.1 gSer * coeff p.2 (F.subst xW) =
        ∑ i ∈ Finset.range (k + 1), coeff i F * (coeff p.1 gSer * coeff p.2 (xW ^ i)) := by
    intro p hp
    have hp_eq : p.1 + p.2 = k := HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 ≤ k := by omega
    rw [coeff_subst' q31]
    have hfin : (finsum fun d : ℕ => coeff d F • coeff p.2 (xW ^ d)) =
        ∑ i ∈ Finset.range (k + 1), coeff i F * coeff p.2 (xW ^ i) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun i _ => smul_eq_mul _ _
      · intro d hd
        rw [Function.mem_support] at hd
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hc
        apply hd
        rw [q1 (by omega), smul_zero]
    rw [hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← coeff_mul]
  unfold Rval
  ring

/-- Shifted power series `∑_i coeff (i + j) F * X^i`. -/
noncomputable def q60 (j : ℕ) (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => coeff (i + j) F

lemma q6 (j : ℕ) (F : ℚ⟦X⟧) :
    X * q60 (j + 1) F = q60 j F - C (coeff j F) := by
  ext n
  cases n with
  | zero => simp [q60]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [map_sub, q60, coeff_mk, coeff_C, Nat.succ_ne_zero, ite_false, sub_zero]
    rw [show m + (j + 1) = m + 1 + j by omega]

/-- `hSer j = g(w) * (shift_j b)(x(w))`, whose `k`-th coefficient is `∑_{i ≤ k} R_{k, i} b(i + j)`. -/
noncomputable def hSer (j : ℕ) : ℚ⟦X⟧ := gSer * subW (q60 j bSer)

lemma q45 : hSer 0 = 1 + 3 * X + X ^ 2 := by
  have hs : q60 0 bSer = bSer := by ext i; simp [q60]
  rw [hSer, hs, q14]

lemma q20 (j : ℕ) :
    X * hSer (j + 1) = (1 + X) ^ 2 * hSer j - C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3) := by
  have hs := congrArg subW (q6 j bSer)
  simp only [map_mul, map_sub, subW_X, subW_C] at hs
  have h1 : xW * hSer (j + 1) = hSer j - C (bSeq j) * gSer := by
    unfold hSer bSeq OMA.S_oeis_a165204.b
    calc xW * (gSer * subW (q60 (j + 1) bSer))
        = gSer * (xW * subW (q60 (j + 1) bSer)) := by ring
      _ = gSer * (subW (q60 j bSer) - C (coeff j bSer)) := by rw [hs]
      _ = gSer * subW (q60 j bSer) - C (coeff j bSer) * gSer := by ring
  calc X * hSer (j + 1) = (xW * (1 + X) ^ 2) * hSer (j + 1) := by rw [q43]
    _ = (1 + X) ^ 2 * (xW * hSer (j + 1)) := by ring
    _ = (1 + X) ^ 2 * (hSer j - C (bSeq j) * gSer) := by rw [h1]
    _ = (1 + X) ^ 2 * hSer j - C (bSeq j) * (gSer * (1 + X) ^ 2) := by ring
    _ = (1 + X) ^ 2 * hSer j - C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3) := by rw [q33]

/-- `fSer k = ∑_j (coeff k (hSer j)) * X^j`. -/
noncomputable def fSer (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun j => coeff k (hSer j)

/-- `MSer k = g(w) * (fSer k)(x(w))`, whose `l`-th coefficient is `(R H R^T)_{k, l}`. -/
noncomputable def MSer (k : ℕ) : ℚ⟦X⟧ := gSer * subW (fSer k)

lemma q2 (F : ℚ⟦X⟧) :
    (coeff 0 ((1 + X) ^ 2 * F) = coeff 0 F) ∧
    (coeff 1 ((1 + X) ^ 2 * F) = coeff 1 F + 2 * coeff 0 F) ∧
    (∀ k, coeff (k + 2) ((1 + X) ^ 2 * F) = coeff (k + 2) F + 2 * coeff (k + 1) F + coeff k F) := by
  have heq : (1 + X : ℚ⟦X⟧) ^ 2 * F = F + C 2 * (X * F) + X ^ 2 * F := by
    rw [q39 2]; ring
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [heq]; simp
  · rw [heq]; simp [coeff_succ_X_mul, coeff_X_pow_mul']
  · rw [heq]
    have h2 : coeff (k + 2) (X ^ 2 * F) = coeff k F := by
      rw [coeff_X_pow_mul']; simp
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, h2]

lemma q32 (m : ℕ) :
    coeff m (1 - 2 * X ^ 2 - X ^ 3 : ℚ⟦X⟧) =
      if m = 0 then 1 else if m = 2 then -2 else if m = 3 then -1 else 0 := by
  have h2 : (2 : ℚ⟦X⟧) * X ^ 2 = C 2 * X ^ 2 := by rw [q39 2]
  rw [h2]
  simp only [map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  split_ifs <;> (first | (norm_num; done) | omega)

lemma q52 : fSer 0 = bSer := by
  ext j
  have h := congrArg (coeff 0) (q20 j)
  have hc := (q2 (hSer j)).1
  have hq : coeff 0 (C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3)) = bSeq j := by
    rw [coeff_C_mul, q32]; simp
  simp only [coeff_zero_X_mul, map_sub, hc, hq] at h
  simp only [fSer, coeff_mk]
  change coeff 0 (hSer j) = bSeq j
  linarith

lemma q55 : X * fSer 1 = (1 - 2 * X) * fSer 0 - 1 := by
  have h2 : (1 - 2 * X : ℚ⟦X⟧) * fSer 0 - 1 = fSer 0 - C 2 * (X * fSer 0) - 1 := by
    rw [q39 2]; ring
  rw [h2]
  ext n
  cases n with
  | zero =>
    have hb0 : constantCoeff (fSer 0) = 1 := by
      rw [q52]
      have h := congrArg constantCoeff q21
      simp [cSer, OMA.S_oeis_a165204.catalanSeries] at h
      exact h
    simp [hb0]
  | succ j =>
    have h := congrArg (coeff 1) (q20 j)
    have hc := (q2 (hSer j)).2.1
    have hq : coeff 1 (C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3)) = 0 := by
      rw [coeff_C_mul, q32]; simp
    simp only [coeff_succ_X_mul, map_sub, hc, hq, sub_zero] at h
    rw [coeff_succ_X_mul]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ite_false,
      sub_zero, fSer, coeff_mk]
    linarith

lemma q57 : X * fSer 2 = (1 - 2 * X) * fSer 1 - 3 * X * fSer 0 - C 3 := by
  have h2 : (1 - 2 * X : ℚ⟦X⟧) * fSer 1 - 3 * X * fSer 0 - C 3 =
      fSer 1 - C 2 * (X * fSer 1) - C 3 * (X * fSer 0) - C 3 := by
    rw [q39 2, q39 3]; ring
  rw [h2]
  ext n
  cases n with
  | zero =>
    have hf10 : constantCoeff (fSer 1) = 3 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp only [fSer, coeff_mk, q45]
      rw [← q39 3]
      simp [coeff_X_pow]
    simp [hf10]
  | succ j =>
    have h := congrArg (coeff 2) (q20 j)
    have hc := (q2 (hSer j)).2.2 0
    have hq : coeff 2 (C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3)) = -2 * bSeq j := by
      rw [coeff_C_mul, q32]; simp; ring
    have hb : coeff 0 (hSer j) = bSeq j := by
      have := congrArg (coeff j) q52
      simpa [fSer, bSeq, OMA.S_oeis_a165204.b] using this
    simp only [coeff_succ_X_mul, map_sub, hc, hq] at h
    rw [coeff_succ_X_mul]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, ite_false,
      sub_zero, fSer, coeff_mk]
    linarith

lemma q37 : X * fSer 3 = (1 - 2 * X) * fSer 2 - X * fSer 1 - X * fSer 0 - 1 := by
  have h2 : (1 - 2 * X : ℚ⟦X⟧) * fSer 2 - X * fSer 1 - X * fSer 0 - 1 =
      fSer 2 - C 2 * (X * fSer 2) - X * fSer 1 - X * fSer 0 - 1 := by
    rw [q39 2]; ring
  rw [h2]
  ext n
  cases n with
  | zero =>
    have hf20 : constantCoeff (fSer 2) = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp only [fSer, coeff_mk, q45]
      rw [← q39 3]
      simp [coeff_X_pow]
    simp [hf20]
  | succ j =>
    have h := congrArg (coeff 3) (q20 j)
    have hc := (q2 (hSer j)).2.2 1
    have hq : coeff 3 (C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3)) = -bSeq j := by
      rw [coeff_C_mul, q32]; simp
    have hb : coeff 0 (hSer j) = bSeq j := by
      have := congrArg (coeff j) q52
      simpa [fSer, bSeq, OMA.S_oeis_a165204.b] using this
    simp only [coeff_succ_X_mul, map_sub, hc, hq] at h
    rw [coeff_succ_X_mul]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ite_false,
      sub_zero, fSer, coeff_mk]
    linarith

lemma q27 (k : ℕ) :
    X * fSer (k + 4) = (1 - 2 * X) * fSer (k + 3) - X * fSer (k + 2) := by
  have h2 : (1 - 2 * X : ℚ⟦X⟧) * fSer (k + 3) - X * fSer (k + 2) =
      fSer (k + 3) - C 2 * (X * fSer (k + 3)) - X * fSer (k + 2) := by
    rw [q39 2]; ring
  rw [h2]
  ext n
  cases n with
  | zero =>
    have hf0 : constantCoeff (fSer (k + 3)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp only [fSer, coeff_mk, q45]
      rw [← q39 3]
      simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    simp [hf0]
  | succ j =>
    have h := congrArg (coeff (k + 4)) (q20 j)
    have hc := (q2 (hSer j)).2.2 (k + 2)
    have hq : coeff (k + 4) (C (bSeq j) * (1 - 2 * X ^ 2 - X ^ 3)) = 0 := by
      rw [coeff_C_mul, q32, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        mul_zero]
    simp only [coeff_succ_X_mul, map_sub, hc, hq, sub_zero] at h
    rw [coeff_succ_X_mul]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, fSer, coeff_mk]
    linarith

lemma q50 : MSer 0 = 1 + 3 * X + X ^ 2 := by
  rw [MSer, q52, q14]

lemma q38 (k : ℕ) :
    X * MSer k = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer k)) := by
  calc X * MSer k = (xW * (1 + X) ^ 2) * (gSer * subW (fSer k)) := by rw [q43]; rfl
    _ = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer k)) := by ring

lemma q58 : MSer 1 = 3 + 4 * X + 4 * X ^ 2 + X ^ 3 := by
  have h := congrArg subW q55
  simp only [map_mul, map_sub, map_one, map_ofNat, subW_X] at h
  have hX : X * MSer 1 = X * (3 + 4 * X + 4 * X ^ 2 + X ^ 3) := by
    calc X * MSer 1 = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer 1)) := q38 1
      _ = ((1 + X) ^ 2 * gSer) * ((1 - 2 * xW) * subW (fSer 0) - 1) := by rw [h]
      _ = ((1 + X) ^ 2 - 2 * (xW * (1 + X) ^ 2)) * MSer 0 - gSer * (1 + X) ^ 2 := by
            unfold MSer; ring
      _ = ((1 + X) ^ 2 - 2 * X) * (1 + 3 * X + X ^ 2) - (1 - 2 * X ^ 2 - X ^ 3) := by
            rw [q43, q50, q33]
      _ = X * (3 + 4 * X + 4 * X ^ 2 + X ^ 3) := by ring
  exact mul_left_cancel₀ X_ne_zero hX

/-- The pentadiagonal Toeplitz symbol `1 + 4X + 5X^2 + 4X^3 + X^4`. -/
noncomputable def PSer : ℚ⟦X⟧ := 1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 + X ^ 4

lemma q61 : MSer 2 = PSer := by
  have h := congrArg subW q57
  simp only [map_mul, map_sub, map_one, map_ofNat, subW_X] at h
  have hX : X * MSer 2 = X * PSer := by
    calc X * MSer 2 = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer 2)) := q38 2
      _ = ((1 + X) ^ 2 * gSer) * ((1 - 2 * xW) * subW (fSer 1) -
            3 * xW * subW (fSer 0) - 3) := by rw [h]
      _ = ((1 + X) ^ 2 - 2 * (xW * (1 + X) ^ 2)) * MSer 1 -
            3 * (xW * (1 + X) ^ 2) * MSer 0 - 3 * (gSer * (1 + X) ^ 2) := by
            unfold MSer; ring
      _ = ((1 + X) ^ 2 - 2 * X) * (3 + 4 * X + 4 * X ^ 2 + X ^ 3) -
            3 * X * (1 + 3 * X + X ^ 2) - 3 * (1 - 2 * X ^ 2 - X ^ 3) := by
            rw [q43, q58, q50, q33]
      _ = X * PSer := by unfold PSer; ring
  exact mul_left_cancel₀ X_ne_zero hX

lemma q40 : MSer 3 = X * PSer := by
  have h := congrArg subW q37
  simp only [map_mul, map_sub, map_one, map_ofNat, subW_X] at h
  have hX : X * MSer 3 = X * (X * PSer) := by
    calc X * MSer 3 = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer 3)) := q38 3
      _ = ((1 + X) ^ 2 * gSer) * ((1 - 2 * xW) * subW (fSer 2) -
            xW * subW (fSer 1) - xW * subW (fSer 0) - 1) := by rw [h]
      _ = ((1 + X) ^ 2 - 2 * (xW * (1 + X) ^ 2)) * MSer 2 -
            (xW * (1 + X) ^ 2) * MSer 1 - (xW * (1 + X) ^ 2) * MSer 0 -
            gSer * (1 + X) ^ 2 := by unfold MSer; ring
      _ = ((1 + X) ^ 2 - 2 * X) * PSer - X * (3 + 4 * X + 4 * X ^ 2 + X ^ 3) -
            X * (1 + 3 * X + X ^ 2) - (1 - 2 * X ^ 2 - X ^ 3) := by
            rw [q43, q61, q58, q50, q33]
      _ = X * (X * PSer) := by unfold PSer; ring
  exact mul_left_cancel₀ X_ne_zero hX

lemma q48 (k : ℕ) :
    X * MSer (k + 4) = (1 + X ^ 2) * MSer (k + 3) - X * MSer (k + 2) := by
  have h := congrArg subW (q27 k)
  simp only [map_mul, map_sub, map_one, map_ofNat, subW_X] at h
  calc X * MSer (k + 4) = ((1 + X) ^ 2 * gSer) * (xW * subW (fSer (k + 4))) := q38 (k + 4)
    _ = ((1 + X) ^ 2 * gSer) * ((1 - 2 * xW) * subW (fSer (k + 3)) -
          xW * subW (fSer (k + 2))) := by rw [h]
    _ = ((1 + X) ^ 2 - 2 * (xW * (1 + X) ^ 2)) * MSer (k + 3) -
          (xW * (1 + X) ^ 2) * MSer (k + 2) := by unfold MSer; ring
    _ = ((1 + X) ^ 2 - 2 * X) * MSer (k + 3) - X * MSer (k + 2) := by rw [q43]
    _ = (1 + X ^ 2) * MSer (k + 3) - X * MSer (k + 2) := by ring

lemma q26 (k : ℕ) : MSer (k + 2) = X ^ k * PSer := by
  suffices h : ∀ m, MSer (m + 2) = X ^ m * PSer ∧ MSer (m + 3) = X ^ (m + 1) * PSer from
    (h k).1
  intro m
  induction m with
  | zero =>
    exact ⟨by simpa using q61, by simpa using q40⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hX : X * MSer (m + 4) = X * (X ^ (m + 2) * PSer) := by
      rw [q48 m, ih.2, ih.1]
      ring
    exact mul_left_cancel₀ X_ne_zero hX

/-- Explicit entries of the symmetric pentadiagonal matrix `M`. -/
def Mval (k l : ℕ) : ℚ :=
  if k = 0 then (if l = 0 then 1 else if l = 1 then 3 else if l = 2 then 1 else 0)
  else if k = 1 then (if l = 0 then 3 else if l = 1 then 4 else if l = 2 then 4 else if l = 3 then 1 else 0)
  else if l + 2 = k then 1 else if l + 1 = k then 4 else if l = k then 5
  else if l = k + 1 then 4 else if l = k + 2 then 1 else 0

lemma q34 (m : ℕ) :
    coeff m PSer =
      if m = 0 then 1 else if m = 1 then 4 else if m = 2 then 5
      else if m = 3 then 4 else if m = 4 then 1 else 0 := by
  unfold PSer
  rw [← q39 4, ← q39 5]
  simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> (first | (norm_num; done) | omega)

lemma q29 (k l : ℕ) :
    Mval (k + 2) l =
      if l = k then 1 else if l = k + 1 then 4 else if l = k + 2 then 5
      else if l = k + 3 then 4 else if l = k + 4 then 1 else 0 := by
  unfold Mval
  have h0 : k + 2 ≠ 0 := by omega
  have h1 : k + 2 ≠ 1 := by omega
  have e1 : (l + 2 = k + 2) ↔ (l = k) := by omega
  have e2 : (l + 1 = k + 2) ↔ (l = k + 1) := by omega
  have e3 : (l = k + 2 + 1) ↔ (l = k + 3) := by omega
  have e4 : (l = k + 2 + 2) ↔ (l = k + 4) := by omega
  simp only [h0, h1, ite_false, e1, e2, e3, e4]

lemma q35 (k l : ℕ) : coeff l (MSer k) = Mval k l := by
  rcases k with _ | _ | k
  · rw [q50, ← q39 3]
    rcases l with _ | _ | _ | l
    · simp [Mval]
    · simp [Mval]
    · simp [Mval]
    · have h0 : l + 3 ≠ 0 := by omega
      have h1 : l + 3 ≠ 1 := by omega
      have h2 : l + 3 ≠ 2 := by omega
      simp only [Mval, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow,
        h0, h1, h2, ite_true, ite_false]
      ring
  · rw [q58, ← q39 3, ← q39 4]
    rcases l with _ | _ | _ | _ | l
    · simp [Mval]
    · simp [Mval]
    · simp [Mval]
    · simp [Mval]
    · have h0 : l + 4 ≠ 0 := by omega
      have h1 : l + 4 ≠ 1 := by omega
      have h2 : l + 4 ≠ 2 := by omega
      have h3 : l + 4 ≠ 3 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by omega
      simp only [Mval, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
        h0, h1, h2, h3, h10, ite_true, ite_false]
      ring
  · rw [q26, coeff_X_pow_mul', q29]
    by_cases hkl : k ≤ l
    · rw [if_pos hkl, q34]
      have e0 : (l - k = 0) ↔ (l = k) := by omega
      have e1 : (l - k = 1) ↔ (l = k + 1) := by omega
      have e2 : (l - k = 2) ↔ (l = k + 2) := by omega
      have e3 : (l - k = 3) ↔ (l = k + 3) := by omega
      have e4 : (l - k = 4) ↔ (l = k + 4) := by omega
      simp only [e0, e1, e2, e3, e4]
    · have h0 : l ≠ k := by omega
      have h1 : l ≠ k + 1 := by omega
      have h2 : l ≠ k + 2 := by omega
      have h3 : l ≠ k + 3 := by omega
      have h4 : l ≠ k + 4 := by omega
      simp only [hkl, h0, h1, h2, h3, h4, ite_false]

lemma q46 (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => Rval i j) *
      (Matrix.of fun i j : Fin (n + 1) => bSeq ((i : ℕ) + j)) *
      (Matrix.of fun i j : Fin (n + 1) => Rval i j)ᵀ =
      Matrix.of fun i j : Fin (n + 1) => Mval i j := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∑ x : Fin (n + 1), (∑ y : Fin (n + 1), Rval k y * bSeq ((y : ℕ) + x)) * Rval l x =
      ∑ x ∈ Finset.range (l + 1), Rval l x *
        (∑ y ∈ Finset.range (k + 1), Rval k y * bSeq (y + x)) := by
    rw [Fin.sum_univ_eq_sum_range (fun x =>
      (∑ y : Fin (n + 1), Rval k y * bSeq ((y : ℕ) + x)) * Rval l x)]
    have houter : ∑ x ∈ Finset.range (n + 1),
        (∑ y : Fin (n + 1), Rval k y * bSeq ((y : ℕ) + x)) * Rval l x =
        ∑ x ∈ Finset.range (l + 1),
        (∑ y : Fin (n + 1), Rval k y * bSeq ((y : ℕ) + x)) * Rval l x := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => ?_).symm
      rw [Finset.mem_range] at hx
      rw [q10 (by omega), mul_zero]
    rw [houter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, Fin.sum_univ_eq_sum_range (fun y => Rval k y * bSeq (y + x))]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun y _ hy => ?_).symm
    rw [Finset.mem_range] at hy
    rw [q10 (by omega), zero_mul]
  rw [h1]
  have hinner : ∀ x : ℕ, ∑ y ∈ Finset.range (k + 1), Rval k y * bSeq (y + x) =
      coeff x (fSer k) := by
    intro x
    simp only [fSer, coeff_mk, hSer]
    rw [q5]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [q60, bSeq, OMA.S_oeis_a165204.b]
  simp_rw [hinner]
  rw [← q5, ← MSer, q35]

/-! ### Part 2: Explicit period-3 banded `L U = M` factorization -/

/-- The Fibonacci subsequence `G(k) = F_{3k+2}`: `1, 5, 21, 89, 377, ...`. -/
def G : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | k + 2 => 4 * G (k + 1) + G k

lemma G_pos (k : ℕ) : 0 < G k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · unfold G
      have h1 := ih (k + 1) (by omega)
      omega

lemma q49 (k : ℕ) : (G k : ℚ) ≠ 0 := by exact_mod_cast (G_pos k).ne'

lemma q42 (k : ℕ) : (G (k + 2) : ℚ) = 4 * (G (k + 1) : ℚ) + (G k : ℚ) := by
  exact_mod_cast (rfl : G (k + 2) = 4 * G (k + 1) + G k)

/-- Diagonal entries `D(i)` of the `L D L^T` factorization of `M`. -/
def Dval (i : ℕ) : ℚ :=
  if i % 3 = 0 then 1
  else if i % 3 = 1 then -(G (2 * (i / 3) + 1) : ℚ) / (G (2 * (i / 3)) : ℚ)
  else (G (2 * (i / 3) + 2) : ℚ) / (G (2 * (i / 3) + 1) : ℚ)

lemma q62 (q : ℕ) : Dval (3 * q) = 1 := by
  unfold Dval; simp

lemma q56 (q : ℕ) : Dval (3 * q + 1) = -(G (2 * q + 1) : ℚ) / (G (2 * q) : ℚ) := by
  unfold Dval
  have hm : (3 * q + 1) % 3 = 1 := by omega
  have hd : (3 * q + 1) / 3 = q := by omega
  simp [hm, hd]

lemma q53 (q : ℕ) : Dval (3 * q + 2) = (G (2 * q + 2) : ℚ) / (G (2 * q + 1) : ℚ) := by
  unfold Dval
  have hm : (3 * q + 2) % 3 = 2 := by omega
  have hd : (3 * q + 2) / 3 = q := by omega
  simp [hm, hd]

lemma q28 (i : ℕ) : Dval i ≠ 0 := by
  obtain ⟨q, r, h⟩ : ∃ q r, r < 3 ∧ i = 3 * q + r := ⟨i / 3, i % 3, by omega, by omega⟩
  rcases h with ⟨hr, rfl⟩
  interval_cases r
  · simp [q62]
  · rw [q56]
    exact div_ne_zero (neg_ne_zero.mpr (q49 _)) (q49 _)
  · rw [q53]
    exact div_ne_zero (q49 _) (q49 _)

/-- Upper-triangular factor `U = D L^T` of `M`. -/
def Uval (j i : ℕ) : ℚ :=
  if j = i then Dval i
  else if j + 2 = i then 1
  else if j + 1 = i then
    if i % 3 = 1 then 3
    else if i % 3 = 2 then 1
    else Dval j
  else 0

/-- Unit lower-triangular factor `L` of `M`. -/
def Lval (i j : ℕ) : ℚ := Uval j i / Dval j

lemma q51 (i : ℕ) : Lval i i = 1 := by
  unfold Lval Uval
  simp [q28 i]

lemma q12 {i j : ℕ} (h : i < j) : Lval i j = 0 := by
  unfold Lval Uval
  have h1 : j ≠ i := by omega
  have h2 : j + 2 ≠ i := by omega
  have h3 : j + 1 ≠ i := by omega
  simp [h1, h2, h3]

lemma q7 {j i : ℕ} (h : i < j) : Uval j i = 0 := by
  unfold Uval
  have h1 : j ≠ i := by omega
  have h2 : j + 2 ≠ i := by omega
  have h3 : j + 1 ≠ i := by omega
  simp [h1, h2, h3]

lemma q4 {j i : ℕ} (h : j + 2 < i) : Uval j i = 0 := by
  unfold Uval
  have h1 : j ≠ i := by omega
  have h2 : j + 2 ≠ i := by omega
  have h3 : j + 1 ≠ i := by omega
  simp [h1, h2, h3]

lemma q22 (q : ℕ) : Uval (3 * q) (3 * q + 1) = 3 := by
  unfold Uval
  have hm : (3 * q + 1) % 3 = 1 := by omega
  simp [hm]

lemma q24 (q : ℕ) : Uval (3 * q + 1) (3 * q + 2) = 1 := by
  unfold Uval
  have hm : (3 * q + 2) % 3 = 2 := by omega
  simp [hm]

lemma q23 (q : ℕ) : Uval (3 * q + 2) (3 * q + 3) = Dval (3 * q + 2) := by
  unfold Uval
  have hm : (3 * q + 3) % 3 = 0 := by omega
  simp [hm]

lemma q59 (j : ℕ) : Uval j (j + 2) = 1 := by
  unfold Uval; simp

lemma q47 (i j : ℕ) : Mval i j = Mval j i := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  · rfl
  · rfl
  · rcases j with _ | j
    · rfl
    · rw [q29]
      have h1 : j + 3 ≠ 0 := by omega
      have h2 : j + 3 ≠ 1 := by omega
      have h3 : j + 3 ≠ 2 := by omega
      have h4 : (0 : ℕ) ≠ j + 1 := by omega
      have h5 : (0 : ℕ) ≠ j + 1 + 1 := by omega
      have h6 : (0 : ℕ) ≠ j + 1 + 2 := by omega
      have h7 : (0 : ℕ) ≠ j + 1 + 3 := by omega
      have h8 : (0 : ℕ) ≠ j + 1 + 4 := by omega
      simp only [Mval, h1, h2, h3, h4, h5, h6, h7, h8, ite_true, ite_false]
  · rfl
  · rfl
  · rcases j with _ | _ | j
    · rfl
    · rfl
    · rw [q29]
      have h1 : j + 4 ≠ 0 := by omega
      have h2 : j + 4 ≠ 1 := by omega
      have h3 : j + 4 ≠ 2 := by omega
      have h4 : j + 4 ≠ 3 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by omega
      have h5 : (1 : ℕ) ≠ j + 2 := by omega
      have h6 : (1 : ℕ) ≠ j + 2 + 1 := by omega
      have h7 : (1 : ℕ) ≠ j + 2 + 2 := by omega
      have h8 : (1 : ℕ) ≠ j + 2 + 3 := by omega
      have h9 : (1 : ℕ) ≠ j + 2 + 4 := by omega
      simp only [Mval, h1, h2, h3, h4, h10, h5, h6, h7, h8, h9, ite_true, ite_false]
  · rcases i with _ | i
    · rfl
    · rw [q29]
      have h1 : i + 3 ≠ 0 := by omega
      have h2 : i + 3 ≠ 1 := by omega
      have h3 : i + 3 ≠ 2 := by omega
      have h4 : (0 : ℕ) ≠ i + 1 := by omega
      have h5 : (0 : ℕ) ≠ i + 1 + 1 := by omega
      have h6 : (0 : ℕ) ≠ i + 1 + 2 := by omega
      have h7 : (0 : ℕ) ≠ i + 1 + 3 := by omega
      have h8 : (0 : ℕ) ≠ i + 1 + 4 := by omega
      simp only [Mval, h1, h2, h3, h4, h5, h6, h7, h8, ite_true, ite_false]
  · rcases i with _ | _ | i
    · rfl
    · rfl
    · rw [q29]
      have h1 : i + 4 ≠ 0 := by omega
      have h2 : i + 4 ≠ 1 := by omega
      have h3 : i + 4 ≠ 2 := by omega
      have h4 : i + 4 ≠ 3 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by omega
      have h5 : (1 : ℕ) ≠ i + 2 := by omega
      have h6 : (1 : ℕ) ≠ i + 2 + 1 := by omega
      have h7 : (1 : ℕ) ≠ i + 2 + 2 := by omega
      have h8 : (1 : ℕ) ≠ i + 2 + 3 := by omega
      have h9 : (1 : ℕ) ≠ i + 2 + 4 := by omega
      simp only [Mval, h1, h2, h3, h4, h10, h5, h6, h7, h8, h9, ite_true, ite_false]
  · rw [q29, q29]
    by_cases h0 : j + 2 = i
    · have a0 : i + 2 ≠ j := by omega
      have a1 : i + 2 ≠ j + 1 := by omega
      have a2 : i + 2 ≠ j + 2 := by omega
      have a3 : i + 2 ≠ j + 3 := by omega
      have a4 : i + 2 = j + 4 := by omega
      rw [if_pos h0, if_neg a0, if_neg a1, if_neg a2, if_neg a3, if_pos a4]
    · by_cases h1 : j + 2 = i + 1
      · have a0 : i + 2 ≠ j := by omega
        have a1 : i + 2 ≠ j + 1 := by omega
        have a2 : i + 2 ≠ j + 2 := by omega
        have a3 : i + 2 = j + 3 := by omega
        rw [if_neg h0, if_pos h1, if_neg a0, if_neg a1, if_neg a2, if_pos a3]
      · by_cases h2 : j + 2 = i + 2
        · have a0 : i + 2 ≠ j := by omega
          have a1 : i + 2 ≠ j + 1 := by omega
          have a2 : i + 2 = j + 2 := by omega
          rw [if_neg h0, if_neg h1, if_pos h2, if_neg a0, if_neg a1, if_pos a2]
        · by_cases h3 : j + 2 = i + 3
          · have a0 : i + 2 ≠ j := by omega
            have a1 : i + 2 = j + 1 := by omega
            rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg a0, if_pos a1]
          · by_cases h4 : j + 2 = i + 4
            · have a0 : i + 2 = j := by omega
              rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos a0]
            · have a0 : i + 2 ≠ j := by omega
              have a1 : i + 2 ≠ j + 1 := by omega
              have a2 : i + 2 ≠ j + 2 := by omega
              have a3 : i + 2 ≠ j + 3 := by omega
              have a4 : i + 2 ≠ j + 4 := by omega
              rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
                if_neg a0, if_neg a1, if_neg a2, if_neg a3, if_neg a4]

lemma q3 {i j : ℕ} (h : i + 2 < j) : Mval i j = 0 := by
  unfold Mval
  by_cases hi0 : i = 0
  · rw [if_pos hi0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · by_cases hi1 : i = 1
    · rw [if_neg hi0, if_pos hi1, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hi0, if_neg hi1, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma q18 (k : ℕ) : Mval (k + 2) (k + 2) = 5 := by
  unfold Mval
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma q8 (k : ℕ) : Mval (k + 1) (k + 2) = 4 := by
  rcases k with _ | k
  · rfl
  · unfold Mval
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]

lemma q30 (i : ℕ) : Mval i (i + 2) = 1 := by
  rcases i with _ | _ | i
  · rfl
  · rfl
  · unfold Mval
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma q25 {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) :
    ∑ m ∈ Finset.range (n + 1), Lval i m * Uval m j = Mval i j := by
  by_cases hfar : i + 2 < j
  · have hsum : ∑ m ∈ Finset.range (n + 1), Lval i m * Uval m j = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : i < m
      · rw [q12 hmi, zero_mul]
      · rw [q4 (by omega), mul_zero]
    rw [hsum, q3 hfar]
  · have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by omega
    rcases hcases with hji | hji | hji
    · subst j
      rcases i with _ | _ | k
      · rw [Finset.sum_eq_single 0]
        · have hd0 : Dval 0 = 1 := by simpa using q62 0
          simp [q51, Uval, hd0, Mval]
        · intro m _ hm
          rw [q12 (by omega), zero_mul]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hsub : ∑ m ∈ Finset.range (n + 1), Lval 1 m * Uval m 1 =
            Lval 1 0 * Uval 0 1 + Lval 1 1 * Uval 1 1 := by
          have h2 : ∑ m ∈ Finset.range (n + 1), Lval 1 m * Uval m 1 =
              ∑ m ∈ Finset.range 2, Lval 1 m * Uval m 1 := by
            refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_).symm
            rw [Finset.mem_range] at hm
            rw [q12 (by omega), zero_mul]
          rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
        rw [hsub, q51, Lval, show Uval 1 1 = Dval 1 from by unfold Uval; simp]
        have h01 : Uval 0 1 = 3 := by simpa using q22 0
        have hd0 : Dval 0 = 1 := by simpa using q62 0
        have hd1 : Dval 1 = -5 := by
          have := q56 0
          simp [G] at this
          exact this
        rw [h01, hd0, hd1]
        simp [Mval]
        norm_num
      · have hsub : ∑ m ∈ Finset.range (n + 1), Lval (k + 2) m * Uval m (k + 2) =
            Lval (k + 2) k * Uval k (k + 2) +
            Lval (k + 2) (k + 1) * Uval (k + 1) (k + 2) +
            Lval (k + 2) (k + 2) * Uval (k + 2) (k + 2) := by
          have hs : ({k, k + 1, k + 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rw [Finset.mem_range]
            omega
          have heq : ∑ m ∈ Finset.range (n + 1), Lval (k + 2) m * Uval m (k + 2) =
              ∑ m ∈ ({k, k + 1, k + 2} : Finset ℕ), Lval (k + 2) m * Uval m (k + 2) := by
            refine (Finset.sum_subset hs fun m _ hm => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            by_cases h1 : k + 2 < m
            · rw [q12 h1, zero_mul]
            · rw [q4 (by omega), mul_zero]
          rw [heq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_singleton]
          ring
        rw [hsub, q51, Lval, Lval, q59,
          show Uval (k + 2) (k + 2) = Dval (k + 2) from by unfold Uval; simp,
          q18]
        obtain ⟨q, r, hr, hk⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
          ⟨k / 3, k % 3, by omega, by omega⟩
        subst hk
        interval_cases r
        · simp only [Nat.add_zero]
          rw [q62, q56, q53, q24]
          have hG0 := q49 (2 * q)
          have hG1 := q49 (2 * q + 1)
          have hrec := q42 (2 * q)
          field_simp
          linarith
        · rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, show 3 * q + 1 + 2 = 3 * q + 3 by omega]
          rw [q56, q23, q53, show 3 * q + 3 = 3 * (q + 1) by omega, q62]
          have hG0 := q49 (2 * q)
          have hG1 := q49 (2 * q + 1)
          have hG2 := q49 (2 * q + 2)
          have hrec := q42 (2 * q)
          field_simp
          linarith
        · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by omega,
            show 3 * q + 2 + 2 = 3 * (q + 1) + 1 by omega]
          rw [q53, q62, q22, q56]
          have hG1 := q49 (2 * q + 1)
          have hG2 := q49 (2 * q + 2)
          have hrec := q42 (2 * q + 1)
          rw [show 2 * q + 1 + 2 = 2 * q + 3 by omega,
            show 2 * q + 1 + 1 = 2 * q + 2 by omega] at hrec
          rw [show 2 * (q + 1) + 1 = 2 * q + 3 by omega, show 2 * (q + 1) = 2 * q + 2 by omega]
          field_simp
          linarith
    · subst j
      rcases i with _ | k
      · rw [Finset.sum_eq_single 0]
        · rw [q51, one_mul]
          have h01 : Uval 0 1 = 3 := by simpa using q22 0
          rw [h01]; simp [Mval]
        · intro m _ hm
          rw [q12 (by omega), zero_mul]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · have hsub : ∑ m ∈ Finset.range (n + 1), Lval (k + 1) m * Uval m (k + 2) =
            Lval (k + 1) k * Uval k (k + 2) +
            Lval (k + 1) (k + 1) * Uval (k + 1) (k + 2) := by
          have hs : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rw [Finset.mem_range]
            omega
          have heq : ∑ m ∈ Finset.range (n + 1), Lval (k + 1) m * Uval m (k + 2) =
              ∑ m ∈ ({k, k + 1} : Finset ℕ), Lval (k + 1) m * Uval m (k + 2) := by
            refine (Finset.sum_subset hs fun m _ hm => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            by_cases h1 : k + 1 < m
            · rw [q12 h1, zero_mul]
            · rw [q4 (by omega), mul_zero]
          rw [heq, Finset.sum_insert (by simp), Finset.sum_singleton]
        rw [hsub, q51, Lval, q59, mul_one, one_mul, q8]
        obtain ⟨q, r, hr, hk⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
          ⟨k / 3, k % 3, by omega, by omega⟩
        subst hk
        interval_cases r
        · simp only [Nat.add_zero]
          rw [q22, q62, q24]
          norm_num
        · rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, show 3 * q + 1 + 2 = 3 * q + 3 by omega]
          rw [q24, q56, q23, q53]
          have hG0 := q49 (2 * q)
          have hG1 := q49 (2 * q + 1)
          have hrec := q42 (2 * q)
          field_simp
          linarith
        · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by omega,
            show 3 * q + 2 + 2 = 3 * (q + 1) + 1 by omega]
          rw [show 3 * (q + 1) = 3 * q + 3 by omega]
          rw [q23, div_self (q28 _)]
          rw [show 3 * q + 3 = 3 * (q + 1) by omega, q22]
          norm_num
    · subst j
      rw [Finset.sum_eq_single i]
      · rw [q51, one_mul, q59, q30]
      · intro m _ hm
        by_cases h1 : i < m
        · rw [q12 h1, zero_mul]
        · rw [q4 (by omega), mul_zero]
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim

lemma q63 (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => Lval i j) *
      (Matrix.of fun i j : Fin (n + 1) => Uval i j) =
      Matrix.of fun i j : Fin (n + 1) => Mval i j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m => Lval i m * Uval m j)]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · exact q25 (by omega) (by omega) hij
  · have hsym : ∑ m ∈ Finset.range (n + 1), Lval i m * Uval m j =
        ∑ m ∈ Finset.range (n + 1), Lval j m * Uval m i := by
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold Lval
      ring
    rw [hsym, q25 (by omega) (by omega) (by omega), q47]

/-! ### Part 3: Determinant evaluation, closed form, recurrence, and g.f. -/

lemma q15 (n : ℕ) : aSeq n = ∏ i ∈ Finset.range (n + 1), Dval i := by
  set Hn : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => bSeq ((i : ℕ) + j) with hHn
  set Rn : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => Rval i j with hRn
  set Mn : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => Mval i j with hMn
  set Ln : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => Lval i j with hLn
  set Un : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => Uval i j with hUn
  have hRn_tri : Rn.IsLowerTriangular := fun i j hij => q10 hij
  have hLn_tri : Ln.IsLowerTriangular := fun i j hij => q12 hij
  have hUn_tri : Un.IsUpperTriangular := fun i j hij => q7 hij
  have hdetR : Rn.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Rn hRn_tri]
    exact Finset.prod_eq_one fun i _ => q41 i
  have hdetL : Ln.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Ln hLn_tri]
    exact Finset.prod_eq_one fun i _ => q51 i
  have hdetU : Un.det = ∏ i ∈ Finset.range (n + 1), Dval i := by
    rw [Matrix.det_of_isUpperTriangular hUn_tri]
    have hdiag : ∀ i : Fin (n + 1), Un i i = Dval i := fun i => by
      simp [hUn, Uval]
    simp_rw [hdiag]
    exact Fin.prod_univ_eq_prod_range Dval (n + 1)
  have h1 : Mn.det = Hn.det := by
    rw [hMn, ← q46 n, ← hRn, ← hHn, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hdetR]
    ring
  have h2 : Mn.det = Ln.det * Un.det := by
    rw [hMn, ← q63 n, ← hLn, ← hUn, Matrix.det_mul]
  change Hn.det = _
  rw [← h1, h2, hdetL, one_mul, hdetU]

lemma q19 (q : ℕ) :
    aSeq (3 * q) = (-1 : ℚ) ^ q * (G (2 * q) : ℚ) ∧
    aSeq (3 * q + 1) = (-1 : ℚ) ^ (q + 1) * (G (2 * q + 1) : ℚ) ∧
    aSeq (3 * q + 2) = (-1 : ℚ) ^ (q + 1) * (G (2 * q + 2) : ℚ) := by
  have hstep : ∀ k, aSeq (k + 1) = aSeq k * Dval (k + 1) := by
    intro k
    rw [q15 (k + 1), q15 k, Finset.prod_range_succ]
  induction q with
  | zero =>
    have ha0 : aSeq 0 = 1 := by
      rw [q15 0, Finset.prod_range_one]
      simpa using q62 0
    have ha1 : aSeq 1 = -5 := by
      rw [hstep 0, ha0, one_mul]
      have := q56 0
      simp [G] at this
      exact this
    have ha2 : aSeq 2 = -21 := by
      rw [hstep 1, ha1]
      have := q53 0
      simp [G] at this
      rw [this]
      norm_num
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha0, ha1, ha2, G]
  | succ q ih =>
    have ha3 : aSeq (3 * (q + 1)) = (-1 : ℚ) ^ (q + 1) * (G (2 * (q + 1)) : ℚ) := by
      rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, hstep, ih.2.2]
      rw [show (3 * q + 2) + 1 = 3 * (q + 1) by omega, q62, mul_one]
      rw [show 2 * (q + 1) = 2 * q + 2 by omega]
    have ha31 : aSeq (3 * (q + 1) + 1) =
        (-1 : ℚ) ^ (q + 2) * (G (2 * (q + 1) + 1) : ℚ) := by
      rw [hstep, ha3, q56]
      have hG := q49 (2 * (q + 1))
      field_simp
      ring
    have ha32 : aSeq (3 * (q + 1) + 2) =
        (-1 : ℚ) ^ (q + 2) * (G (2 * (q + 1) + 2) : ℚ) := by
      rw [show 3 * (q + 1) + 2 = (3 * (q + 1) + 1) + 1 by omega, hstep, ha31]
      rw [show 3 * (q + 1) + 1 + 1 = 3 * (q + 1) + 2 by omega, q53]
      have hG := q49 (2 * (q + 1) + 1)
      field_simp
    exact ⟨ha3, ha31, ha32⟩

lemma aSeq_rec : ∀ n > 3,
    aSeq n = 3 * aSeq (n - 1) - 8 * aSeq (n - 2) + 3 * aSeq (n - 3) - aSeq (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 3 ∧ m = 3 * q + r :=
    ⟨m / 3, m % 3, by omega, by omega⟩
  subst hm
  have hq := q19 q
  have hq1 := q19 (q + 1)
  have hq2 := q19 (q + 2)
  interval_cases r
  · have h3 : 3 * q + 0 + 4 - 1 = 3 * (q + 1) := by omega
    have h2 : 3 * q + 0 + 4 - 2 = 3 * q + 2 := by omega
    have h1 : 3 * q + 0 + 4 - 3 = 3 * q + 1 := by omega
    have h0 : 3 * q + 0 + 4 - 4 = 3 * q := by omega
    have h4 : 3 * q + 0 + 4 = 3 * (q + 1) + 1 := by omega
    rw [h3, h2, h1, h0, h4, hq1.2.1, hq1.1, hq.2.2, hq.2.1, hq.1]
    have r1 := q42 (2 * q)
    have r2 := q42 (2 * q + 1)
    rw [show 2 * q + 1 + 2 = 2 * q + 3 by omega, show 2 * q + 1 + 1 = 2 * q + 2 by omega] at r2
    rw [show 2 * (q + 1) + 1 = 2 * q + 3 by omega, show 2 * (q + 1) = 2 * q + 2 by omega]
    linear_combination (-1 : ℚ) ^ q * r2 - (-1 : ℚ) ^ q * r1
  · have h3 : 3 * q + 1 + 4 - 1 = 3 * (q + 1) + 1 := by omega
    have h2 : 3 * q + 1 + 4 - 2 = 3 * (q + 1) := by omega
    have h1 : 3 * q + 1 + 4 - 3 = 3 * q + 2 := by omega
    have h0 : 3 * q + 1 + 4 - 4 = 3 * q + 1 := by omega
    have h4 : 3 * q + 1 + 4 = 3 * (q + 1) + 2 := by omega
    rw [h3, h2, h1, h0, h4, hq1.2.2, hq1.2.1, hq1.1, hq.2.2, hq.2.1]
    have r2 := q42 (2 * q + 1)
    have r3 := q42 (2 * q + 2)
    rw [show 2 * q + 1 + 2 = 2 * q + 3 by omega, show 2 * q + 1 + 1 = 2 * q + 2 by omega] at r2
    rw [show 2 * q + 2 + 2 = 2 * q + 4 by omega, show 2 * q + 2 + 1 = 2 * q + 3 by omega] at r3
    rw [show 2 * (q + 1) + 2 = 2 * q + 4 by omega, show 2 * (q + 1) + 1 = 2 * q + 3 by omega,
      show 2 * (q + 1) = 2 * q + 2 by omega]
    linear_combination (-1 : ℚ) ^ q * r3 + (-1 : ℚ) ^ q * r2
  · have h3 : 3 * q + 2 + 4 - 1 = 3 * (q + 1) + 2 := by omega
    have h2 : 3 * q + 2 + 4 - 2 = 3 * (q + 1) + 1 := by omega
    have h1 : 3 * q + 2 + 4 - 3 = 3 * (q + 1) := by omega
    have h0 : 3 * q + 2 + 4 - 4 = 3 * q + 2 := by omega
    have h4 : 3 * q + 2 + 4 = 3 * (q + 2) := by omega
    rw [h3, h2, h1, h0, h4, hq2.1, hq1.2.2, hq1.2.1, hq1.1, hq.2.2]
    have r3 := q42 (2 * q + 2)
    rw [show 2 * q + 2 + 2 = 2 * q + 4 by omega, show 2 * q + 2 + 1 = 2 * q + 3 by omega] at r3
    rw [show 2 * (q + 2) = 2 * q + 4 by omega, show 2 * (q + 1) + 2 = 2 * q + 4 by omega,
      show 2 * (q + 1) + 1 = 2 * q + 3 by omega, show 2 * (q + 1) = 2 * q + 2 by omega]
    linear_combination -2 * (-1 : ℚ) ^ q * r3

lemma aSeq_gf :
    PowerSeries.mk aSeq * (1 - 3 * X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
      1 - 8 * X + 2 * X ^ 2 - X ^ 3 := by
  have h0 : aSeq 0 = 1 := by simpa [G] using (q19 0).1
  have h1 : aSeq 1 = -5 := by simpa [G] using (q19 0).2.1
  have h2 : aSeq 2 = -21 := by simpa [G] using (q19 0).2.2
  have h3 : aSeq 3 = -21 := by simpa [G] using (q19 1).1
  have hlhs : PowerSeries.mk aSeq * (1 - 3 * X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
      PowerSeries.mk aSeq - C 3 * (X * PowerSeries.mk aSeq) +
        C 8 * (X ^ 2 * PowerSeries.mk aSeq) - C 3 * (X ^ 3 * PowerSeries.mk aSeq) +
        X ^ 4 * PowerSeries.mk aSeq := by
    rw [q39 3, q39 8]; ring
  have hrhs : (1 - 8 * X + 2 * X ^ 2 - X ^ 3 : ℚ⟦X⟧) =
      1 - C 8 * X + C 2 * X ^ 2 - X ^ 3 := by
    rw [q39 8, q39 2]
  rw [hlhs, hrhs]
  ext n
  rcases n with _ | _ | _ | _ | k
  · simp [h0]
  · simp [h0, h1, coeff_succ_X_mul, coeff_X_pow_mul']
    norm_num
  · simp [h0, h1, h2, coeff_succ_X_mul, coeff_X_pow_mul']
    norm_num
  · simp [h0, h1, h2, h3, coeff_succ_X_mul, coeff_X_pow_mul']
    norm_num
  · have hrec := aSeq_rec (k + 4) (by omega)
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul',
      coeff_one, coeff_X, coeff_X_pow, coeff_mk]
    have c1 : 2 ≤ k + 4 := by omega
    have c2 : 3 ≤ k + 4 := by omega
    have c3 : 4 ≤ k + 4 := by omega
    simp only [c1, c2, c3, ite_true]
    have z0 : k + 4 ≠ 0 := by omega
    have z1 : k + 4 ≠ 1 := by omega
    have z2 : k + 4 ≠ 2 := by omega
    have z3 : k + 4 ≠ 3 := by omega
    simp only [z0, z1, z2, z3, ite_false]
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    have e3 : k + 4 - 3 = k + 1 := by omega
    have e4 : k + 4 - 4 = k := by omega
    rw [e1, e2, e3, e4] at hrec
    rw [e2, e3, e4]
    linarith

end OMA.A165204Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a165204.main :=
  ⟨OMA.A165204Proof.aSeq_gf, OMA.A165204Proof.aSeq_rec⟩
