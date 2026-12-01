import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1

-- Reduction Erdos418.erdos_418.variants.odd_noncototient.R1.H1.R1 of step Erdos418.erdos_418.variants.odd_noncototient.R1.H1
-- Credit: @hafidh561
--
-- The hypotheses of the step are contradictory as soon as `k + 1 = 2 * p` is a sum of two
-- distinct primes `q, r`: then `k = q ^ 0 * r ^ 0 * (q + r - 1)` is in the second family, which
-- the step excludes.  So the step is settled by Goldbach's conjecture for the even numbers
-- `2 * p` with `p` prime (and its distinct-summand form, which for `p >= 5` is the only form
-- that can occur).  Here the case `2 * p - 3` prime is discharged with no hypothesis, using
-- `k = 3 + (2 * p - 3) - 1`; the rest is split by `p % 4 = 1` against its negation.

namespace OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1

/-- Goldbach at `2 * p`, `p ≡ 1 (mod 4)`, outside the case already settled below. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 51 ≤ p → ¬ (2 * p - 3).Prime → p % 4 = 1 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * p = q + r

/-- Goldbach at `2 * p`, `p ≢ 1 (mod 4)`, outside the case already settled below. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 51 ≤ p → ¬ (2 * p - 3).Prime → ¬ (p % 4 = 1) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * p = q + r

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.H1 := by
  intro h1 h2 k p hodd h100 hp hk1 hpp h2f h3f
  have hp51 : 51 ≤ p := by omega
  -- A decomposition of `k + 1` into two distinct primes contradicts the excluded second family.
  have key : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q + r = k + 1 → False := by
    intro q r hq hr hne hsum
    refine absurd ?_ (h2f q r 0 0 hq hr hne)
    simp only [pow_zero, one_mul]
    omega
  by_cases h3 : (2 * p - 3).Prime
  · exact (key 3 (2 * p - 3) Nat.prime_three h3 (by omega) (by omega)).elim
  · by_cases h4 : p % 4 = 1
    · obtain ⟨q, r, hq, hr, hne, hsum⟩ := h1 p hp hp51 h3 h4
      exact (key q r hq hr hne (by omega)).elim
    · obtain ⟨q, r, hq, hr, hne, hsum⟩ := h2 p hp hp51 h3 h4
      exact (key q r hq hr hne (by omega)).elim

end OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1
