import OMAStatements.S_oeis_a226014

/-!
# Reduction oeis-a226014.R1

The target: for odd `1 < n` with `orderOf (10 : ZMod n) ∣ n - 1`, if either

* `n - 1 = c * 2 ^ x` where `c` is the least positive return time of
  `t ↦ oddpart (t + n)` from `1` (the A179382 cycle length), or
* `n + 1 = 2 ^ x`,

then `n` is prime.

Split: the finite base case `n < 9` is proved here by computation; the two
branches of the disjunction remain as hypotheses for `n ≥ 9`.
-/

namespace OMA.R_oeis_a226014_R1

/-- Mersenne branch, `n ≥ 9`: if `n + 1` is a power of two then `n` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → 1 < n → Odd n → orderOf (10 : ZMod n) ∣ n - 1 →
    (∃ x : ℕ, 0 < x ∧ n + 1 = 2 ^ x) → n.Prime

/-- Cycle branch, `n ≥ 9`: if `n - 1` is the A179382 cycle length times a
power of two then `n` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → 1 < n → Odd n → orderOf (10 : ZMod n) ∣ n - 1 →
    (∃ x : ℕ, 0 < x ∧
      n - 1 = sInf {k : ℕ | 0 < k ∧
        (fun t : ℕ => (t + n) / 2 ^ (t + n).factorization 2)^[k] 1 = 1} * 2 ^ x) →
    n.Prime

/-- The remaining base case `n < 9`: the odd numbers `1 < n < 9` are `3, 5, 7`. -/
lemma base (n : ℕ) (hn : 1 < n) (hodd : Odd n) (h9 : n < 9) : n.Prime := by
  obtain ⟨k, hk⟩ := hodd
  interval_cases n <;> first | omega | norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226014.main := by
  intro h1 h2 n hn1 hodd hord hbr
  by_cases h9 : n < 9
  · exact base n hn1 hodd h9
  · have h9' : 9 ≤ n := not_lt.mp h9
    rcases hbr with hcyc | hmer
    · exact h2 n h9' hn1 hodd hord hcyc
    · exact h1 n h9' hn1 hodd hord hmer

end OMA.R_oeis_a226014_R1
