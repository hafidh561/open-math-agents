import OMAStatements.S_oeis_a333097

-- Reduction oeis-a333097.R1 of A333097: a(n) = the n-th order Taylor polynomial (centered at 0) of c(x)^(5*n) evaluated at x = 1, where c(x) = (1 - sqrt(1 - 4*x))/(2*x) i
-- Credit: @hafidh561
-- Split: the prime p = 5 case, and the case p >= 7 with the finite range n*p^k <= 25 proved here.

namespace OMA.R_oeis_a333097_R1

open OMA.S_oeis_a333097

set_option maxRecDepth 10000 in
private lemma case_p7n1k1 :
    ∃ z : ℤ, a (1 * 7 ^ 1) - a (1 * 7 ^ (1 - 1)) =
      ((7 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨205289, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p11n1k1 :
    ∃ z : ℤ, a (1 * 11 ^ 1) - a (1 * 11 ^ (1 - 1)) =
      ((11 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨4104321168, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p13n1k1 :
    ∃ z : ℤ, a (1 * 13 ^ 1) - a (1 * 13 ^ (1 - 1)) =
      ((13 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨712997686046, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p7n2k1 :
    ∃ z : ℤ, a (2 * 7 ^ 1) - a (2 * 7 ^ (1 - 1)) =
      ((7 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨77695518627881, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p17n1k1 :
    ∃ z : ℤ, a (1 * 17 ^ 1) - a (1 * 17 ^ (1 - 1)) =
      ((17 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨27084209390521532, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p19n1k1 :
    ∃ z : ℤ, a (1 * 19 ^ 1) - a (1 * 19 ^ (1 - 1)) =
      ((19 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨5718794903806203744, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p7n3k1 :
    ∃ z : ℤ, a (3 * 7 ^ 1) - a (3 * 7 ^ (1 - 1)) =
      ((7 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨33898056157106966100164, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p11n2k1 :
    ∃ z : ℤ, a (2 * 11 ^ 1) - a (2 * 11 ^ (1 - 1)) =
      ((11 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨150661423040052097078278, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
private lemma case_p23n1k1 :
    ∃ z : ℤ, a (1 * 23 ^ 1) - a (1 * 23 ^ (1 - 1)) =
      ((23 : ℚ) ^ (3 * 1)) * (z : ℚ) := by
  refine ⟨284546991053735841364430, ?_⟩
  norm_num [a, catalanPow, Nat.choose, Finset.sum_range_succ]
/-- The case `p = 5`, all `n, k`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∃ z : ℤ, a (n * 5 ^ k) - a (n * 5 ^ (k - 1)) = ((5 : ℚ) ^ (3 * k)) * (z : ℚ)

/-- The tail of the case `p ≥ 7`: only `n * p ^ k > 25` remains. -/
def H2 : Prop :=
  ∀ p n k : ℕ, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ k → 25 < n * p ^ k →
    ∃ z : ℤ, a (n * p ^ k) - a (n * p ^ (k - 1)) = ((p : ℚ) ^ (3 * k)) * (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333097.main := by
  intro h1 h2 p n k hp h5 hn hk
  by_cases hp5 : p = 5
  · subst hp5
    exact h1 n k hn hk
  · have hp7 : 7 ≤ p := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    by_cases hB : n * p ^ k ≤ 25
    · have hpB : p ≤ 25 := by
        have hpk : p ≤ p ^ k := by
          calc p = p ^ 1 := by rw [pow_one]
            _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
        calc p ≤ p ^ k := hpk
          _ ≤ n * p ^ k := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ 25 := hB
      have hn3 : n ≤ 3 := by
        have h7k : 7 ≤ p ^ k := by
          calc 7 = 7 ^ 1 := by norm_num
            _ ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
            _ ≤ p ^ k := Nat.pow_le_pow_left hp7 k
        have : n * 7 ≤ n * p ^ k := Nat.mul_le_mul_left n h7k
        omega
      have hk1 : k ≤ 1 := by
        have h7k : 7 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp7 k
        have hsum : 7 ^ k ≤ n * p ^ k := le_trans h7k (Nat.le_mul_of_pos_left _ (by omega))
        have h25 : 7 ^ k ≤ 25 := le_trans hsum hB
        by_contra h
        have h2k : 2 ≤ k := by omega
        have hpow : 7 ^ 2 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) h2k
        norm_num at hpow
        omega
      interval_cases p <;> interval_cases n <;> interval_cases k <;>
        first
          | exact case_p7n1k1
          | exact case_p11n1k1
          | exact case_p13n1k1
          | exact case_p7n2k1
          | exact case_p17n1k1
          | exact case_p19n1k1
          | exact case_p7n3k1
          | exact case_p11n2k1
          | exact case_p23n1k1
          | (exfalso; omega)
          | (exfalso; norm_num at hp)
    · exact h2 p n k hp hp7 hn hk (by omega)

end OMA.R_oeis_a333097_R1
