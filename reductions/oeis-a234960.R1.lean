import OMAStatements.S_oeis_a234960

/-!
# Split of A234960: convergence of the relative density plus vanishing along the dyadic scale.

The target is `a(x) / π(x) → 0` where `a(x) = #{p ∈ T : p ≤ x}`.
`H1` states that the ratio converges (to some real limit); `H2` states that along the dyadic
subsequence `x = 2^n` the ratio tends to `0`.  Both are genuine, independent sub-claims:
convergence is an oscillation statement about the whole scale, `H2` is a sparsity statement
along one scale.  Together they force the limit to be `0`, because the limit along a
subsequence of a convergent sequence equals the limit of the sequence.
-/

namespace OMA.R_oeis_a234960_R1

open Filter

/-- The relative density of generated primes converges. -/
def H1 : Prop :=
  ∃ L : ℝ,
    Tendsto (fun x : ℕ => ({p : ℕ | p ∈ OMA.S_oeis_a234960.T ∧ p ≤ x}.ncard : ℝ) /
    (Nat.primeCounting (x) : ℝ)) atTop (nhds L)

/-- The relative density vanishes along the dyadic scale. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => ({p : ℕ | p ∈ OMA.S_oeis_a234960.T ∧ p ≤ 2 ^ n}.ncard : ℝ) /
    (Nat.primeCounting (2 ^ n) : ℝ)) atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234960.main := by
  rintro ⟨L, hL⟩ h2
  have hcomp : Tendsto (fun n : ℕ => ({p : ℕ | p ∈ OMA.S_oeis_a234960.T ∧ p ≤ 2 ^ n}.ncard : ℝ) /
    (Nat.primeCounting (2 ^ n) : ℝ)) atTop (nhds L) :=
    hL.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hL0 : L = 0 := tendsto_nhds_unique hcomp h2
  rw [hL0] at hL
  exact hL

end OMA.R_oeis_a234960_R1
