import OMAStatements.S_oeis_a156330
import Mathlib

/-! Adapted verbatim from Volkopat's merged proofs of A156377 / A156201 (same continued
fraction family); only the parameter M = 6 (Euler(n, 1/12)) changes. -/

namespace OMA.P_oeis_a156330

open OMA.S_oeis_a156330 Finset

/-! ### Part 1: Formal power series inverse lemmas -/

private lemma q1 (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma q14 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [q1]; simp

private lemma q12 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [q1, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; rw [PowerSeries.coeff_X, if_neg hb, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private lemma q21 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (invOneSub f) = invOneSubAux f n := by
  unfold invOneSub; simp

private lemma q0 (f : PowerSeries ℚ) :
    (1 - PowerSeries.X * f) * invOneSub f = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_assoc, q14, PowerSeries.coeff_one, if_pos rfl, q21]
    simp [invOneSubAux]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q21, invOneSubAux,
      mul_assoc, q12, q1]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (m - i) (invOneSub f) =
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * invOneSubAux f (m - i) :=
      Finset.sum_congr rfl (fun i _ => by rw [q21])
    rw [hsum, sub_self]

private lemma q37 (f : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1) :
    f * invUnit1 f = 1 := by
  have h1 : 1 - PowerSeries.X * PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) f) = f := by
    apply PowerSeries.ext; intro n
    rw [map_sub]
    cases n with
    | zero => rw [PowerSeries.coeff_one, if_pos rfl, q14, sub_zero, hc0]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), q12,
        PowerSeries.coeff_mk, zero_sub, neg_neg]
  unfold invUnit1
  conv_lhs => arg 1; rw [← h1]
  exact q0 _

private lemma q5 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (invUnit1 f) = 1 := by
  unfold invUnit1; rw [q21]; simp [invOneSubAux]

private lemma q6 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n ≤ m, PowerSeries.coeff n (invOneSub f) = PowerSeries.coeff n (invOneSub g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    rw [q21, q21]
    cases n with
    | zero => simp [invOneSubAux]
    | succ k =>
      simp only [invOneSubAux]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      rw [h i (by omega)]
      congr 1
      rw [← q21, ← q21]
      exact ih (k - i) (by omega) (by omega)

private lemma q27 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m, PowerSeries.coeff n (invUnit1 f) = PowerSeries.coeff n (invUnit1 g) := by
  unfold invUnit1
  refine q6 _ _ m (fun i hi => ?_)
  simp only [PowerSeries.coeff_mk]
  rw [h (i + 1) (by omega)]

private lemma q36 (f₁ f₂ g₁ g₂ : PowerSeries ℚ) (m : ℕ)
    (hf : ∀ n ≤ m, PowerSeries.coeff n f₁ = PowerSeries.coeff n f₂)
    (hg : ∀ n ≤ m, PowerSeries.coeff n g₁ = PowerSeries.coeff n g₂) :
    ∀ n ≤ m, PowerSeries.coeff n (f₁ * g₁) = PowerSeries.coeff n (f₂ * g₂) := by
  intro n hn
  rw [q1, q1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i < n + 1 := Finset.mem_range.mp hi
  rw [hf i (by omega), hg (n - i) (by omega)]

private lemma q22 (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      PowerSeries.coeff n (PowerSeries.X ^ 2 * g) := by
  intro n hn
  have hsq : PowerSeries.X ^ 2 = (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X := sq _
  rw [hsq, mul_assoc, mul_assoc]
  cases n with
  | zero => rw [q14, q14]
  | succ n1 =>
    rw [q12, q12]
    cases n1 with
    | zero => rw [q14, q14]
    | succ n2 =>
      rw [q12, q12]
      exact h n2 (by omega)

private lemma q25 (k : ℕ) (t₁ t₂ : PowerSeries ℚ) (m : ℕ)
    (ht : ∀ n ≤ m, PowerSeries.coeff n t₁ = PowerSeries.coeff n t₂) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (gladStep k t₁) = PowerSeries.coeff n (gladStep k t₂) := by
  intro n hn
  unfold gladStep
  dsimp only
  rw [map_sub, map_sub]
  congr 1
  have hinv_t : ∀ i ≤ m, PowerSeries.coeff i (invUnit1 t₁) = PowerSeries.coeff i (invUnit1 t₂) :=
    q27 t₁ t₂ m ht
  have hden : ∀ i ≤ m, PowerSeries.coeff i
        (PowerSeries.C ((36 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₁) =
      PowerSeries.coeff i
        (PowerSeries.C ((36 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₂) := by
    intro i hi
    rw [map_add, map_add]
    congr 1
    exact q36 _ _ _ _ m (fun _ _ => rfl) hinv_t i hi
  have hinv_den := q27 _ _ m hden
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  exact q22 _ _ m hinv_den n hn

private lemma q26 (k d : ℕ) (t₁ t₂ : PowerSeries ℚ)
    (hc0 : PowerSeries.coeff 0 t₁ = PowerSeries.coeff 0 t₂) :
    ∀ n ≤ 2 * d, PowerSeries.coeff n (gladFold k d t₁) = PowerSeries.coeff n (gladFold k d t₂) := by
  induction d generalizing k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simpa [gladFold] using hc0
  | succ d ih =>
    intro n hn
    simp only [gladFold]
    exact q25 k _ _ (2 * d) (ih (k + 1)) n (by omega)

/-! ### Part 2: Exact numerator formula `(oeis_a156330Val n : ℚ) = 12^n * eulerVal (1/12) n` -/

/-- Integer scaled Euler value `a(n) = 12^n * E_n(1/12)`. -/
private def q46 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 1 - ∑ k : Fin (n + 1),
      ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * ((2 : ℤ) ^ (n - k.val) * (6 : ℤ) ^ (n + 1 - k.val)) * q46 k.val

private lemma q23 (n : ℕ) :
    (q46 n : ℚ) = (12 : ℚ) ^ n * eulerVal (1 / 12 : ℚ) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [q46, eulerVal]
    | succ n =>
      simp only [q46, eulerVal, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [mul_sub, ← mul_pow]
      have h1 : ((12 : ℚ) * (1 / 12 : ℚ)) ^ (n + 1) = 1 := by norm_num
      rw [h1]
      congr 1
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hklt : k.val < n + 1 := k.isLt
      rw [ih k.val hklt]
      have hpow : (12 : ℚ) ^ (n + 1) * (1 / 2 : ℚ) =
          (2 : ℚ) ^ (n - k.val) * (6 : ℚ) ^ (n + 1 - k.val) * (12 : ℚ) ^ k.val := by
        have hsplit : (12 : ℚ) ^ (n + 1) = (12 : ℚ) ^ (n + 1 - k.val) * (12 : ℚ) ^ k.val := by
          rw [← pow_add, show n + 1 - k.val + k.val = n + 1 by omega]
        have h2m : (12 : ℚ) = 2 * 6 := by norm_num
        have h2s : (2 : ℚ) ^ (n + 1 - k.val) = (2 : ℚ) ^ (n - k.val) * 2 := by
          rw [← pow_succ, show n - k.val + 1 = n + 1 - k.val by omega]
        rw [hsplit, h2m, mul_pow, h2s]
        ring
      linear_combination (Nat.choose (n + 1) k.val : ℚ) * eulerVal (1 / 12 : ℚ) k.val * hpow.symm

private lemma q18 (n : ℕ) : q46 n % (6 : ℤ) = 1 := by
  cases n with
  | zero => simp [q46]
  | succ n =>
    simp only [q46]
    have hdvd : (6 : ℤ) ∣ ∑ k : Fin (n + 1),
        ((Nat.choose (n + 1) k.val : ℕ) : ℤ) * ((2 : ℤ) ^ (n - k.val) * (6 : ℤ) ^ (n + 1 - k.val)) * q46 k.val := by
      refine Finset.dvd_sum (fun k _ => ?_)
      have hklt : k.val < n + 1 := k.isLt
      have hm1 : (6 : ℤ) ∣ (6 : ℤ) ^ (n + 1 - k.val) := dvd_pow_self (6 : ℤ) (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm1 _) _) _
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    omega

private lemma q8 (n : ℕ) :
    Nat.Coprime (q46 n).natAbs (12 ^ n) := by
  refine Nat.Coprime.pow_right n ?_
  have hm_cop : Nat.Coprime (q46 n).natAbs 6 := by
    have hmod := q18 n
    have hgcd_z : (Nat.gcd (q46 n).natAbs 6 : ℤ) ∣ 1 := by
      have hd1 : (Nat.gcd (q46 n).natAbs 6 : ℤ) ∣ q46 n := by
        have := Int.natCast_dvd.mpr (Nat.gcd_dvd_left (q46 n).natAbs 6)
        exact this
      have hd2 : (Nat.gcd (q46 n).natAbs 6 : ℤ) ∣ (6 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hsub : q46 n - (6 : ℤ) * (q46 n / (6 : ℤ)) = 1 := by omega
      rw [← hsub]
      exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
    have hgcd_n : Nat.gcd (q46 n).natAbs 6 ∣ 1 := Int.natCast_dvd_natCast.mp hgcd_z
    exact Nat.eq_one_of_dvd_one hgcd_n
  have h2_cop : Nat.Coprime (q46 n).natAbs 2 :=
    hm_cop.coprime_dvd_right (by decide : 2 ∣ 6)
  have hmul : Nat.Coprime (q46 n).natAbs (2 * 6) := h2_cop.mul_right hm_cop
  simpa using hmul

private lemma q13 (n : ℕ) : oeis_a156330Val n = q46 n := by
  unfold oeis_a156330Val
  have hq : eulerVal (1 / 12 : ℚ) n = (q46 n : ℚ) / ((12 ^ n : ℕ) : ℚ) := by
    have hc := q23 n
    have hne : (12 : ℚ) ^ n ≠ 0 := by positivity
    rw [eq_div_iff (by exact_mod_cast hne)]
    push_cast; linarith
  rw [hq]
  have hpos : 0 < (12 : ℕ) ^ n := by positivity
  have hcop := q8 n
  let r : ℚ := { num := q46 n, den := 12 ^ n, den_nz := hpos.ne', reduced := hcop }
  have hrat : ((q46 n : ℚ) / ((12 ^ n : ℕ) : ℚ)) = r := Rat.num_div_den r
  rw [hrat]

/-! ### Part 3: Formal exponential/hyperbolic series and Laplace transform ODE -/

private noncomputable def q51 (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => r ^ n / (n.factorial : ℚ))

private lemma q41 (r : ℚ) (n : ℕ) :
    PowerSeries.coeff n (q51 r) = r ^ n / (n.factorial : ℚ) := by
  unfold q51; simp

private lemma q45 : q51 0 = 1 := by
  ext n
  cases n with
  | zero => simp [q41]
  | succ m => simp [q41]

private lemma q47 (r s : ℚ) : q51 r * q51 s = q51 (r + s) := by
  ext n
  rw [q1, q41]
  simp_rw [q41]
  have hbin : (r + s) ^ n = ∑ i ∈ Finset.range (n + 1), r ^ i * s ^ (n - i) * (Nat.choose n i : ℚ) :=
    add_pow r s n
  rw [hbin, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hile
  have hne1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have hne3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  rw [← hch]; ring

/-- Formal derivative on `PowerSeries ℚ`. -/
private noncomputable def q48 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f)

private lemma q38 (f g : PowerSeries ℚ) :
    q48 (f + g) = q48 f + q48 g := by
  ext n; simp [q48]; ring

private lemma q39 (f g : PowerSeries ℚ) :
    q48 (f - g) = q48 f - q48 g := by
  ext n; simp [q48]; ring

private lemma q32 (a : ℚ) (f : PowerSeries ℚ) :
    q48 (PowerSeries.C a * f) = PowerSeries.C a * q48 f := by
  ext n; simp [q48]; ring

private lemma q42 (f g : PowerSeries ℚ) :
    q48 (f * g) = q48 f * g + f * q48 g := by
  ext n
  simp only [q48, PowerSeries.coeff_mk, map_add]
  rw [q1, q1, q1]
  simp only [PowerSeries.coeff_mk]
  have hsum : ((n + 1 : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (n + 2), PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g =
      (∑ i ∈ Finset.range (n + 2),
        ((i : ℚ) * PowerSeries.coeff i f) * PowerSeries.coeff (n + 1 - i) g) +
      (∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * (((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : i + (n + 1 - i) = n + 1)
    linear_combination -(PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hadd
  rw [hsum]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hidx : n + 1 - (i + 1) = n - i := by omega
    rw [hidx]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hidx : n + 1 - i = (n - i) + 1 := by omega
    rw [hidx]

private lemma q40 (f : PowerSeries ℚ) (k : ℕ) :
    q48 (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * q48 f := by
  induction k with
  | zero =>
    ext n; simp [q48, PowerSeries.coeff_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [pow_succ, q42, ih]
      simp only [Nat.add_sub_cancel]
      have hpow : f ^ k' * f = f ^ (k' + 1) := (pow_succ f k').symm
      have hcast : PowerSeries.C ((k' + 2 : ℕ) : ℚ) =
          PowerSeries.C ((k' + 1 : ℕ) : ℚ) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]; ring
      rw [hcast]
      linear_combination PowerSeries.C ((k' + 1 : ℕ) : ℚ) * q48 f * hpow

private lemma q33 (r : ℚ) : q48 (q51 r) = PowerSeries.C r * q51 r := by
  ext n
  simp only [q48, q41, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    pow_succ, Nat.factorial_succ]
  have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private noncomputable def q53 : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (q51 6 + q51 (-6))

private noncomputable def q52 : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (q51 6 - q51 (-6))

private noncomputable def q50 : PowerSeries ℚ :=
  invUnit1 q53

private lemma q10 : PowerSeries.coeff 0 q53 = 1 := by
  simp only [q53, PowerSeries.coeff_C_mul, map_add, q41]; norm_num

private lemma q11 : PowerSeries.coeff 0 q52 = 0 := by
  simp only [q52, PowerSeries.coeff_C_mul, map_sub, q41]; norm_num

private lemma q19 : PowerSeries.coeff 1 q52 = 6 := by
  simp [q52, q41]; norm_num

private lemma q16 : q53 * q50 = 1 :=
  q37 q53 q10

private lemma q34 : q48 q53 = PowerSeries.C (6 : ℚ) * q52 := by
  unfold q53 q52
  rw [q32, q38, q33, q33]
  rw [map_neg]
  ring

private lemma q28 : q48 q52 = PowerSeries.C (6 : ℚ) * q53 := by
  unfold q53 q52
  rw [q32, q39, q33, q33]
  rw [map_neg]
  ring

private lemma q31 : q48 q50 = -PowerSeries.C (6 : ℚ) * q52 * q50 ^ 2 := by
  have h0 : q48 (q53 * q50) = 0 := by
    rw [q16]
    ext n; simp [q48, PowerSeries.coeff_one]
  rw [q42, q34] at h0
  calc
    q48 q50 = 1 * q48 q50 := (one_mul _).symm
    _ = (q53 * q50) * q48 q50 := by rw [q16]
    _ = q50 * (q53 * q48 q50) := by ring
    _ = q50 * (-(PowerSeries.C (6 : ℚ) * q52 * q50)) := by
        have : q53 * q48 q50 = -(PowerSeries.C (6 : ℚ) * q52 * q50) := by
          linear_combination h0
        rw [this]
    _ = -PowerSeries.C (6 : ℚ) * q52 * q50 ^ 2 := by ring

/-- Auxiliary E.G.F. `uPS k = exp(-5 * t) * sinh(6 * t)^k * sech(6 * t)^(k + 1)`. -/
private noncomputable def uPS (k : ℕ) : PowerSeries ℚ :=
  q51 (-5) * q52 ^ k * q50 ^ (k + 1)

private lemma q3 (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (uPS 0) = (q46 n : ℚ) := by
  have hrel : (q51 (12 : ℚ) + 1) * uPS 0 = PowerSeries.C 2 * q51 1 := by
    unfold uPS
    simp only [pow_zero, mul_one, zero_add, pow_one]
    have hexp : q51 (12 : ℚ) + 1 = PowerSeries.C 2 * q51 (6 : ℚ) * q53 := by
      unfold q53
      have h1 : q51 (6 : ℚ) * q51 (6 : ℚ) = q51 (12 : ℚ) := by
        rw [q47]; norm_num
      have h2 : q51 (6 : ℚ) * q51 (-6 : ℚ) = 1 := by
        rw [q47]; simp [q45]
      have hc : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      calc
        q51 (12 : ℚ) + 1 = q51 6 * q51 6 + q51 6 * q51 (-6) := by rw [h1, h2]
        _ = 1 * (q51 6 * (q51 6 + q51 (-6))) := by ring
        _ = (PowerSeries.C 2 * PowerSeries.C (1 / 2 : ℚ)) * (q51 6 * (q51 6 + q51 (-6))) := by rw [hc]
        _ = PowerSeries.C 2 * q51 6 * (PowerSeries.C (1 / 2 : ℚ) * (q51 6 + q51 (-6))) := by ring
    have hprod : q51 (6 : ℚ) * q51 (-5 : ℚ) = q51 1 := by
      rw [q47]; norm_num
    calc
      (q51 12 + 1) * (q51 (-5) * q50)
        = PowerSeries.C 2 * (q51 6 * q51 (-5)) * (q53 * q50) := by rw [hexp]; ring
      _ = PowerSeries.C 2 * q51 1 * 1 := by rw [hprod, q16]
      _ = PowerSeries.C 2 * q51 1 := mul_one _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congr_arg (PowerSeries.coeff n) hrel
    rw [add_mul, one_mul, mul_comm (q51 12) (uPS 0), map_add, q1, PowerSeries.coeff_C_mul, q41] at hcoeff
    simp_rw [q41] at hcoeff
    cases n with
    | zero =>
      rw [Finset.sum_range_one] at hcoeff
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one] at hcoeff
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, q46, Int.cast_one]
      linarith
    | succ n =>
      rw [Finset.sum_range_succ] at hcoeff
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_pow] at hcoeff
      have hmul := congr_arg (fun x : ℚ => (((n + 1).factorial : ℚ) / 2) * x) hcoeff
      have hrhs : (((n + 1).factorial : ℚ) / 2) * (2 * (1 / ((n + 1).factorial : ℚ))) = 1 := by
        have hne : (((n + 1).factorial : ℚ)) ≠ 0 := by positivity
        field_simp
      rw [hrhs] at hmul
      have hsum_eq : (((n + 1).factorial : ℚ) / 2) *
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (uPS 0) * ((12 : ℚ) ^ (n + 1 - k) / ((n + 1 - k).factorial : ℚ)) =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (6 : ℚ) ^ (n + 1 - k)) *
              (q46 k : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        have hih := ih k hklt
        have hch : (Nat.choose (n + 1) k : ℚ) * (k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ) =
            ((n + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
        have hpow : (12 : ℚ) ^ (n + 1 - k) = 2 * ((2 : ℚ) ^ (n - k) * (6 : ℚ) ^ (n + 1 - k)) := by
          have h2m : (12 : ℚ) = 2 * 6 := by norm_num
          have h2s : (2 : ℚ) ^ (n + 1 - k) = 2 * (2 : ℚ) ^ (n - k) := by
            rw [← pow_succ', show n - k + 1 = n + 1 - k by omega]
          rw [h2m, mul_pow, h2s]; ring
        have hne1 : (k.factorial : ℚ) ≠ 0 := by positivity
        have hne2 : ((n + 1 - k).factorial : ℚ) ≠ 0 := by positivity
        rw [← hih, hpow]
        field_simp [hne1, hne2]
        rw [← hch]; ring
      have hlhs : (((n + 1).factorial : ℚ) / 2) *
            ((∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff k (uPS 0) * ((12 : ℚ) ^ (n + 1 - k) / ((n + 1 - k).factorial : ℚ))) +
              PowerSeries.coeff (n + 1) (uPS 0) + PowerSeries.coeff (n + 1) (uPS 0)) =
          (∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (6 : ℚ) ^ (n + 1 - k)) *
              (q46 k : ℚ)) +
            ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (uPS 0) := by
        rw [← hsum_eq]; ring
      rw [hlhs] at hmul
      simp only [q46, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hfin : ∑ k : Fin (n + 1),
            ((Nat.choose (n + 1) k.val : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k.val) * (6 : ℚ) ^ (n + 1 - k.val)) *
              (q46 k.val : ℚ) =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (6 : ℚ) ^ (n + 1 - k)) *
              (q46 k : ℚ) :=
        Fin.sum_univ_eq_sum_range (fun k =>
          ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((2 : ℚ) ^ (n - k) * (6 : ℚ) ^ (n + 1 - k)) *
            (q46 k : ℚ)) (n + 1)
      rw [hfin]
      linarith

private lemma q44 (k : ℕ) :
    q48 (uPS k) =
      (if k = 0 then 0 else PowerSeries.C (((k * 6 : ℕ) : ℚ)) * uPS (k - 1)) -
        PowerSeries.C (5 : ℚ) * uPS k -
        PowerSeries.C ((((k + 1) * 6 : ℕ) : ℚ)) * uPS (k + 1) := by
  unfold uPS
  rw [q42, q42, q33, q40, q40, q28, q31]
  simp only [Nat.add_sub_cancel]
  have hcs : q53 * q50 = 1 := q16
  cases k with
  | zero =>
    simp only [ite_true, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_one, one_mul,
      pow_one, zero_sub, Nat.zero_add, Nat.cast_one, map_one]
    rw [map_neg]
    ring
  | succ k' =>
    rw [if_neg (by omega : k' + 1 ≠ 0), Nat.add_sub_cancel]
    have hmid : q51 (-5) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * q52 ^ k' *
          (PowerSeries.C (6 : ℚ) * q53)) * q50 ^ (k' + 2) =
        PowerSeries.C ((((k' + 1) * 6 : ℕ) : ℚ)) * (q51 (-5) * q52 ^ k' * q50 ^ (k' + 1)) := by
      have hpow : q53 * q50 ^ (k' + 2) = q50 ^ (k' + 1) := by
        rw [pow_succ', ← mul_assoc, hcs, one_mul]
      have hcm : PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (6 : ℚ) =
          PowerSeries.C ((((k' + 1) * 6 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      calc
        q51 (-5) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * q52 ^ k' *
            (PowerSeries.C (6 : ℚ) * q53)) * q50 ^ (k' + 2)
          = (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (6 : ℚ)) *
              (q51 (-5) * q52 ^ k' * (q53 * q50 ^ (k' + 2))) := by ring
        _ = PowerSeries.C ((((k' + 1) * 6 : ℕ) : ℚ)) *
              (q51 (-5) * q52 ^ k' * q50 ^ (k' + 1)) := by rw [hcm, hpow]
    have hlast : q51 (-5) * q52 ^ (k' + 1) *
          (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * q50 ^ (k' + 1) *
            (-PowerSeries.C (6 : ℚ) * q52 * q50 ^ 2)) =
        -PowerSeries.C ((((k' + 2) * 6 : ℕ) : ℚ)) *
          (q51 (-5) * q52 ^ (k' + 2) * q50 ^ (k' + 3)) := by
      have hcm : PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (6 : ℚ) =
          PowerSeries.C ((((k' + 2) * 6 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      have hps1 : q52 ^ (k' + 1) * q52 = q52 ^ (k' + 2) := (pow_succ q52 (k' + 1)).symm
      have hps2 : q50 ^ (k' + 1) * q50 ^ 2 = q50 ^ (k' + 3) := by rw [← pow_add]
      calc
        q51 (-5) * q52 ^ (k' + 1) *
            (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * q50 ^ (k' + 1) *
              (-PowerSeries.C (6 : ℚ) * q52 * q50 ^ 2))
          = -(PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (6 : ℚ)) *
              (q51 (-5) * (q52 ^ (k' + 1) * q52) * (q50 ^ (k' + 1) * q50 ^ 2)) := by ring
        _ = -PowerSeries.C ((((k' + 2) * 6 : ℕ) : ℚ)) *
              (q51 (-5) * q52 ^ (k' + 2) * q50 ^ (k' + 3)) := by rw [hcm, hps1, hps2]
    rw [add_mul, hmid, hlast, map_neg]
    ring

private lemma q7 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (q52 ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, q1]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases heq : i = n
    · subst heq; simp [q11]
    · rw [ih i (by omega), zero_mul]

private lemma q4 (k : ℕ) :
    PowerSeries.coeff k (q52 ^ k) = (6 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, q1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (q52 ^ k) * PowerSeries.coeff (k + 1 - i) q52 = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [q7 k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, q11, mul_zero, add_zero,
      show k + 1 - k = 1 by omega, q19, ih, pow_succ]

private lemma q35 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (uPS k) = 0 := by
  unfold uPS
  rw [mul_assoc, q1]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : PowerSeries.coeff (n - i) (q52 ^ k * q50 ^ (k + 1)) = 0 := by
    rw [q1]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjle : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [q7 k j (by omega), zero_mul]
  rw [h2, mul_zero]

private lemma q24 (k : ℕ) :
    PowerSeries.coeff k (uPS k) = (6 : ℚ) ^ k := by
  unfold uPS
  have hc0_e : PowerSeries.coeff 0 (q51 (-5)) = 1 := by simp [q41]
  have hc0_s : PowerSeries.coeff 0 (q50 ^ (k + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      q50, q5, one_pow]
  have hprod : PowerSeries.coeff k (q52 ^ k * q50 ^ (k + 1)) = (6 : ℚ) ^ k := by
    rw [q1, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (q52 ^ k) * PowerSeries.coeff (k - i) (q50 ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [q7 k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, q4 k, hc0_s, mul_one]
  rw [mul_assoc, q1, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range k,
        PowerSeries.coeff (i + 1) (q51 (-5)) *
          PowerSeries.coeff (k - (i + 1)) (q52 ^ k * q50 ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hilt : i < k := Finset.mem_range.mp hi
    have h2 : PowerSeries.coeff (k - (i + 1)) (q52 ^ k * q50 ^ (k + 1)) = 0 := by
      rw [q1]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjle : j ≤ k - (i + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [q7 k j (by omega), zero_mul]
    rw [h2, mul_zero]
  rw [htail, zero_add, Nat.sub_zero, hc0_e, one_mul, hprod]

/-- Normalized Laplace transform `q54 k`:
`coeff n (q54 k) = ((n + k)! / (k! * 6^k)) * coeff (n + k) (uPS k)`. -/
private noncomputable def q54 (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (((k.factorial : ℚ) * (6 : ℚ) ^ k)⁻¹) *
    (((n + k).factorial : ℚ) * PowerSeries.coeff (n + k) (uPS k)))

private lemma q17 (k : ℕ) : PowerSeries.coeff 0 (q54 k) = 1 := by
  simp only [q54, PowerSeries.coeff_mk, zero_add, q24]
  have hne : (k.factorial : ℚ) * (6 : ℚ) ^ k ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

private lemma q20 (n : ℕ) :
    PowerSeries.coeff n (q54 0) = (q46 n : ℚ) := by
  simp only [q54, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
    Nat.cast_one, mul_one, inv_one, one_mul]
  exact q3 n

private lemma q29 :
    (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0 +
      PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 * q54 1 = 1 := by
  ext n
  have hode := q44 0
  rw [if_pos rfl, zero_sub] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, q14,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, q14, mul_zero, add_zero,
      q17, PowerSeries.coeff_one, if_pos rfl]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff n') hode
    simp only [q48, PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n')]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (5 : ℚ) * PowerSeries.X * q54 0) =
        (5 : ℚ) * PowerSeries.coeff n' (q54 0) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, q12]
    rw [hx1]
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1 (PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 * q54 1) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q12, q14, mul_zero]
      rw [hx2, add_zero]
      simp only [q54, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul]
      have hu10 : PowerSeries.coeff 0 (uPS 1) = 0 := q35 1 0 (by omega)
      rw [hu10, mul_zero, sub_zero] at hc
      norm_num at hc ⊢
      linarith
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2) (PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 * q54 1) =
          (36 : ℚ) * PowerSeries.coeff r (q54 1) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q12, q12]
      rw [hx2]
      simp only [q54, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul, Nat.factorial_one, pow_one]
      have hfac : ((r + 2).factorial : ℚ) = ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (6 : ℚ) ≠ 0 := by norm_num
      have hc' : ((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
          -(5 : ℚ) * PowerSeries.coeff (r + 1) (uPS 0) -
            (6 : ℚ) * PowerSeries.coeff (r + 1) (uPS 1) := by
        push_cast at hc ⊢; linarith
      have hidx : r + 1 + 1 = r + 2 := rfl
      rw [hidx, hfac, show ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
        ((r + 1).factorial : ℚ) * (((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0)) by ring, hc']
      field_simp [hne]
      ring

private lemma q30 (k : ℕ) :
    (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k + 1) +
      PowerSeries.C ((36 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * q54 (k + 2) =
      q54 k := by
  ext n
  have hode := q44 (k + 1)
  rw [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, q14,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, q14, mul_zero, add_zero,
      q17, q17]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff (n' + (k + 1))) hode
    simp only [q48, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (5 : ℚ) * PowerSeries.X * q54 (k + 1)) =
        (5 : ℚ) * PowerSeries.coeff n' (q54 (k + 1)) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, q12]
    rw [hx1]
    have hne_fac : (k.factorial : ℚ) ≠ 0 := by positivity
    have hne_k1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_k2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_m : (6 : ℚ) ≠ 0 := by norm_num
    have hne_mk : (6 : ℚ) ^ k ≠ 0 := by positivity
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1
          (PowerSeries.C ((36 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * q54 (k + 2)) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q12, q14, mul_zero]
      rw [hx2, add_zero]
      simp only [q54, PowerSeries.coeff_mk, zero_add]
      have hu2 : PowerSeries.coeff (k + 1) (uPS (k + 2)) = 0 := q35 (k + 2) (k + 1) (by omega)
      simp only [zero_add] at hc
      rw [hu2, mul_zero, sub_zero] at hc
      have hidx : 1 + (k + 1) = (k + 1) + 1 := by omega
      have hidx2 : 1 + k = k + 1 := by omega
      rw [hidx, hidx2, Nat.factorial_succ (k + 1), Nat.factorial_succ k, pow_succ (6 : ℚ) k]
      push_cast at hc ⊢
      have hc2 : (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 6 * PowerSeries.coeff (k + 1) (uPS k) -
            5 * PowerSeries.coeff (k + 1) (uPS (k + 1)) := by
        linear_combination hc
      have hmul_lhs : ((k : ℚ) + 1 + 1) * ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1)) =
          ((k + 1).factorial : ℚ) * (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) := by ring
      rw [Nat.factorial_succ k] at hmul_lhs
      push_cast at hmul_lhs
      have heq1 : (((k : ℚ) + 1 + 1) * (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            (((k : ℚ) + 1) * 6 * PowerSeries.coeff (k + 1) (uPS k) -
              5 * PowerSeries.coeff (k + 1) (uPS (k + 1))) := by
        rw [← hc2]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_m, hne_mk]
      ring
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2)
          (PowerSeries.C ((36 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * q54 (k + 2)) =
          ((36 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.coeff r (q54 (k + 2)) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          q12, q12]
      rw [hx2]
      simp only [q54, PowerSeries.coeff_mk]
      have hidx1 : r + 2 + (k + 1) = (r + 1 + (k + 1)) + 1 := by omega
      have hidx2 : r + 2 + k = r + 1 + (k + 1) := by omega
      have hidx3 : r + (k + 2) = r + 1 + (k + 1) := by omega
      rw [hidx1, hidx2, hidx3, Nat.factorial_succ (r + 1 + (k + 1)),
        Nat.factorial_succ (k + 1), Nat.factorial_succ k,
        pow_succ (6 : ℚ) (k + 1), pow_succ (6 : ℚ) k]
      push_cast at hc ⊢
      have hrep : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 6 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
            5 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
            ((k : ℚ) + 2) * 6 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2)) := by
        linear_combination hc
      have heq1 : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * ((r + 1 + (k + 1)).factorial : ℚ) *
            PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((r + 1 + (k + 1)).factorial : ℚ) *
            (((k : ℚ) + 1) * 6 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
              5 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
              ((k : ℚ) + 2) * 6 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2))) := by
        rw [← hrep]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_k2, hne_m, hne_mk]
      ring

/-! ### Part 4: Exact Gladkovskii tails `q49 k` and proof of main theorem -/

private noncomputable def q49 : ℕ → PowerSeries ℚ
  | 0 => (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0
  | k + 1 => (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k + 1) * invUnit1 (q54 k)

private lemma q2 :
    PowerSeries.coeff 0 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) = 1 := by
  simp

private lemma q9 (k : ℕ) : PowerSeries.coeff 0 (q49 k) = 1 := by
  cases k with
  | zero =>
    unfold q49
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      q2, q17, mul_one]
  | succ k' =>
    unfold q49
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      q2, q17, q5, mul_one, mul_one]

private lemma q43 (k : ℕ) : q49 k = gladStep k (q49 (k + 1)) := by
  set a : PowerSeries ℚ := PowerSeries.C ((36 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2
  set b : PowerSeries ℚ := (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      q2, one_pow]
  have ha0 : PowerSeries.coeff 0 a = 0 := by
    dsimp only [a]; rw [sq (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_C_mul, q14, mul_zero]
  have hden0 : PowerSeries.coeff 0 (a + b * invUnit1 (q49 (k + 1))) = 1 := by
    rw [map_add, ha0, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      hb0, q5, mul_one]
  have hinv_den := q37 (a + b * invUnit1 (q49 (k + 1))) hden0
  have hinv_tk1 := q37 (q49 (k + 1)) (q9 (k + 1))
  have hkey : q49 k * (b + a * q49 (k + 1)) = b := by
    cases k with
    | zero =>
      dsimp only [a, b, q49]
      have hrec := q29
      have hinv0 := q37 (q54 0) (q17 0)
      have hm1 : ((36 * (0 + 1) ^ 2 : ℕ) : ℚ) = (36 : ℚ) := by norm_num
      rw [hm1]
      calc
        (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0 *
            ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 1 * invUnit1 (q54 0)))
          = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0 +
                PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 * q54 1 * (q54 0 * invUnit1 (q54 0))) := by ring
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0 +
                PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 2 * q54 1 * 1) := by rw [hinv0]
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * 1 := by rw [mul_one, hrec]
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 := mul_one _
    | succ k' =>
      dsimp only [a, b, q49]
      have hrec := q30 k'
      have hinv0 := q37 (q54 k') (q17 k')
      have hinv1 := q37 (q54 (k' + 1)) (q17 (k' + 1))
      calc
        (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k' + 1) * invUnit1 (q54 k') *
            ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C ((36 * (k' + 1 + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k' + 2) * invUnit1 (q54 (k' + 1))))
          = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (q54 k') *
              ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k' + 1) +
                PowerSeries.C ((36 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * q54 (k' + 2) *
                  (q54 (k' + 1) * invUnit1 (q54 (k' + 1)))) := by ring
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (q54 k') *
              ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 (k' + 1) +
                PowerSeries.C ((36 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * q54 (k' + 2) * 1) := by rw [hinv1]
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 * (q54 k' * invUnit1 (q54 k')) := by
              rw [mul_one, hrec]; ring
        _ = (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2 := by rw [hinv0, mul_one]
  -- Now deduce `q49 k = 1 - a * invUnit1 (a + b * invUnit1 (q49 (k + 1)))`!
  have hmul_den : q49 k * (a + b * invUnit1 (q49 (k + 1))) = b * invUnit1 (q49 (k + 1)) := by
    calc
      q49 k * (a + b * invUnit1 (q49 (k + 1)))
        = q49 k * (b + a * q49 (k + 1)) * invUnit1 (q49 (k + 1)) := by
            linear_combination -q49 k * a * hinv_tk1
      _ = b * invUnit1 (q49 (k + 1)) := by rw [hkey]
  unfold gladStep
  dsimp only
  change q49 k = 1 - a * invUnit1 (a + b * invUnit1 (q49 (k + 1)))
  calc
    q49 k = q49 k * 1 := (mul_one _).symm
    _ = q49 k * ((a + b * invUnit1 (q49 (k + 1))) *
          invUnit1 (a + b * invUnit1 (q49 (k + 1)))) := by rw [hinv_den]
    _ = (q49 k * (a + b * invUnit1 (q49 (k + 1)))) *
          invUnit1 (a + b * invUnit1 (q49 (k + 1))) := by ring
    _ = (b * invUnit1 (q49 (k + 1))) *
          invUnit1 (a + b * invUnit1 (q49 (k + 1))) := by rw [hmul_den]
    _ = (a + b * invUnit1 (q49 (k + 1))) * invUnit1 (a + b * invUnit1 (q49 (k + 1))) -
          a * invUnit1 (a + b * invUnit1 (q49 (k + 1))) := by ring
    _ = 1 - a * invUnit1 (a + b * invUnit1 (q49 (k + 1))) := by rw [hinv_den]

private lemma q15 (k d : ℕ) :
    gladFold k d (q49 (k + d)) = q49 k := by
  induction d generalizing k with
  | zero => simp [gladFold]
  | succ d ih =>
    simp only [gladFold]
    have hidx : k + 1 + d = k + (d + 1) := by omega
    rw [← hidx, ih (k + 1)]
    exact (q43 k).symm

lemma solve_oeis_a156330 :
    ∀ n N : ℕ, n ≤ 2 * N → PowerSeries.coeff n (gladGF N) = (oeis_a156330Val n : ℚ) := by
  intro n N hn
  unfold gladGF
  have hc0 : PowerSeries.coeff 0 (1 : PowerSeries ℚ) = PowerSeries.coeff 0 (q49 N) := by
    rw [PowerSeries.coeff_one, if_pos rfl, q9]
  have hcongr := q26 0 N 1 (q49 N) hc0
  let invC := invUnit1 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X)
  have hmul := q36 (gladFold 0 N 1) (gladFold 0 N (q49 N)) invC invC (2 * N)
    hcongr (fun _ _ => rfl) n hn
  rw [hmul]
  have hfold := q15 0 N
  rw [Nat.zero_add] at hfold
  rw [hfold]
  have hU0 : q49 0 * invUnit1 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) = q54 0 := by
    unfold q49
    have hinv := q37 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) q2
    calc
      (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q54 0 *
          invUnit1 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X)
        = q54 0 * ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) *
            invUnit1 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X)) := by ring
      _ = q54 0 * 1 := by rw [hinv]
      _ = q54 0 := mul_one _
  rw [hU0, q20, q13]

end OMA.P_oeis_a156330

theorem OMA.solution : type_of% @OMA.S_oeis_a156330.main :=
  OMA.P_oeis_a156330.solve_oeis_a156330
