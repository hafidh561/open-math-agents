import OMAStatements.S_oeis_a347603

-- Reduction oeis-a347603.R1 of A347603: Numbers k such that tau(k) = 2*tau(k-1) and sigma(k) = sigma(k-1), where tau(k) and sigma(k) are respectively the number and sum f
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A347603: density zero for `sigma k = sigma (k-1)`, plus infinitude

`S` (A347603) is the set of `k ≥ 2` with `tau k = 2 * tau (k-1)` and `sigma k = sigma (k-1)`.
Its density-zero half is implied by the *known theorem* of Erdős, Pomerance and Sárközy (1987)
that `#{k ≤ x : sigma k = sigma (k - 1)} = o(x)` — a deep sieve result not available in Mathlib.
The infinitude half is the genuinely open part: it asks for infinitely many `k` with
`sigma k = sigma (k - 1)` and the extra divisor-count factor `2`.

The two hypotheses are independent: `H1` only bounds a superset from above (no `tau` involved),
`H2` only asserts infinitude (no counting bound). Inside `main` we count `S` inside the
superset of `H1` and squeeze the ratio to `0`; the second conjunct is `H2` verbatim.
-/

namespace OMA.R_oeis_a347603_R1

open Filter
open scoped Topology

/-- Erdős–Pomerance–Sárközy (1987): the set of `k ≥ 2` with `sigma k = sigma (k - 1)` has
asymptotic density zero. This is a published theorem, not in Mathlib. -/
def H1 : Prop :=
  Filter.Tendsto (fun N : ℕ => ((Set.ncard
      {k ∈ ({j : ℕ | 2 ≤ j ∧ ArithmeticFunction.sigma 1 j = ArithmeticFunction.sigma 1 (j - 1)} : Set ℕ)
        | k ≤ N} : ℕ) : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- The remaining open half: infinitely many `k` satisfy both conditions. -/
def H2 : Prop := OMA.S_oeis_a347603.S.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347603.main := by
  intro h1 h2
  refine ⟨?_, h2⟩
  refine squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N => ?_) h1
  have hsub : {k ∈ OMA.S_oeis_a347603.S | k ≤ N} ⊆
      {k ∈ ({j : ℕ | 2 ≤ j ∧ ArithmeticFunction.sigma 1 j =
        ArithmeticFunction.sigma 1 (j - 1)} : Set ℕ) | k ≤ N} := by
    rintro k ⟨⟨hk2, _htau, hsig⟩, hkN⟩
    exact ⟨⟨hk2, hsig⟩, hkN⟩
  have hfin : ({k ∈ ({j : ℕ | 2 ≤ j ∧ ArithmeticFunction.sigma 1 j =
      ArithmeticFunction.sigma 1 (j - 1)} : Set ℕ) | k ≤ N} : Set ℕ).Finite :=
    (Set.finite_Iic N).subset (fun x hx => hx.2)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard hsub hfin)
    (Nat.cast_nonneg N)

end OMA.R_oeis_a347603_R1
