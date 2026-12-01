
import OMAStatements.S_oeis_a376478

-- Reduction oeis-a376478.R2 of A376478 (Graham's conjecture, Guy B2).
-- Credit: @hafidh561
-- R1 split the target into the even case H1 and the odd case H2, both open.
-- This file PROVES the even case: an even k with sigma(k) = k + k/2 must be 2.
-- The odd case, the remaining open part, is split by divisibility by 3 into the two steps H1, H2.

namespace OMA.R_oeis_a376478_R2

def H1 : Prop := ∀ k : ℕ, 0 < k → Odd k → ¬ 3 ∣ k →
  ArithmeticFunction.sigma 1 k = k + k / 2 → k = 1

def H2 : Prop := ∀ k : ℕ, 0 < k → Odd k → 3 ∣ k →
  ArithmeticFunction.sigma 1 k = k + k / 2 → ∃ m : ℕ, 1 ≤ m ∧ k = 3 ^ m

lemma le_sigma_one (n : ℕ) : n ≤ ArithmeticFunction.sigma 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self n hn)

lemma sigma_one_eq_self {n : ℕ} (hnn : n ≠ 0)
    (h : ArithmeticFunction.sigma 1 n = n) : n = 1 := by
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hnn) with h1 | h1
  · exact h1.symm
  · exfalso
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd1 | hd2
      · rw [hd1]
        exact Nat.one_mem_divisors.mpr hnn
      · rw [hd2]
        exact Nat.mem_divisors_self n hnn
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
    have hpair : ∑ d ∈ ({1, n} : Finset ℕ), d = 1 + n := by
      rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    have hsum : ∑ d ∈ n.divisors, d = n := by
      rw [← ArithmeticFunction.sigma_one_apply]
      exact h
    rw [hpair, hsum] at hle
    omega

lemma sum_range_two_pow (a : ℕ) : ∑ k ∈ Finset.range (a + 1), 2 ^ k = 2 ^ (a + 1) - 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ 2 (n + 1)]
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma sigma_one_two_pow (a : ℕ) : ArithmeticFunction.sigma 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  exact sum_range_two_pow a

lemma sigma_three_pow (m : ℕ) : ArithmeticFunction.sigma 1 (3 ^ m) = 3 ^ m + 3 ^ m / 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have hg : 2 * ∑ k ∈ Finset.range (m + 1), 3 ^ k = 3 ^ (m + 1) - 1 := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ 3 (n + 1)]
      omega
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  rw [pow_succ] at hg
  omega

lemma even_case (k : ℕ) (hk : 0 < k) (hke : Even k)
    (hs : ArithmeticFunction.sigma 1 k = k + k / 2) : k = 2 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hk
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      rw [h] at hke
      simp only [pow_zero, one_mul] at hke
      exact (Nat.not_even_iff_odd.mpr hm) hke
    · exact h
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hm)
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha]
    rw [pow_succ']
  have hd : 2 ^ a * m / 2 = 2 ^ (a - 1) * m := by
    have heq : 2 ^ a * m = (2 ^ (a - 1) * m) * 2 := by
      rw [hpow]
      ring
    rw [heq, mul_comm (2 ^ (a - 1) * m) 2, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  have h2 : 2 * ArithmeticFunction.sigma 1 (2 ^ a * m) = 3 * (2 ^ a * m) := by
    rw [hs, hd, hpow]
    ring
  have hsig : ArithmeticFunction.sigma 1 (2 ^ a * m) =
      ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply]
    exact Nat.Coprime.sum_divisors_mul hcop
  rw [hsig, sigma_one_two_pow] at h2
  have hS : m ≤ ArithmeticFunction.sigma 1 m := le_sigma_one m
  have hineq : 2 * (2 ^ (a + 1) - 1) ≤ 3 * 2 ^ a := by
    have hmul : 2 * (2 ^ (a + 1) - 1) * m ≤
        2 * (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m :=
      Nat.mul_le_mul_left _ hS
    have hEq : 2 * (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m = 3 * (2 ^ a * m) := by
      rw [← h2]
      ring
    have hmul' : (2 * (2 ^ (a + 1) - 1)) * m ≤ (3 * 2 ^ a) * m := by
      calc (2 * (2 ^ (a + 1) - 1)) * m
          ≤ 2 * (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m := hmul
        _ = 3 * (2 ^ a * m) := hEq
        _ = (3 * 2 ^ a) * m := by ring
    exact le_of_mul_le_mul_right hmul' (Nat.pos_of_ne_zero hm0)
  have ha1 : a ≤ 1 := by
    have hX : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    have h1 : 2 * (2 * 2 ^ a - 1) ≤ 3 * 2 ^ a := by
      rw [← hX]
      exact hineq
    have hle2 : 2 ^ a ≤ 2 := by omega
    have hle2' : 2 ^ a ≤ 2 ^ 1 := by simpa using hle2
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle2'
    omega
  have hae : a = 1 := by omega
  subst hae
  norm_num at h2
  have hsm : ArithmeticFunction.sigma 1 m = m := by omega
  have hm1 : m = 1 := sigma_one_eq_self hm0 hsm
  rw [hm1]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376478.main := by
  intro h1 h2 k hk
  constructor
  · intro hs
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inr (Or.inl (even_case k hk he hs))
    · by_cases h3 : 3 ∣ k
      · rcases h2 k hk ho h3 hs with ⟨m, hm1, hm⟩
        exact Or.inr (Or.inr ⟨m, hm1, hm⟩)
      · exact Or.inl (h1 k hk ho h3 hs)
  · rintro (rfl | rfl | ⟨m, hm1, rfl⟩)
    · decide
    · decide
    · exact sigma_three_pow m

end OMA.R_oeis_a376478_R2
