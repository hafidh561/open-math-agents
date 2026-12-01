import OMAStatements.S_oeis_a346973

/-! # Reduction oeis-a346973.R1 of A346973

The conjecture has two independent halves:

* the sequence never reaches `0` (its implicit presupposition, since the
  recurrence is only meaningful while the older terms are nonzero), and
* `a n ^ (1/n)` converges to some `c` with `1.11675 < c < 1.11690`.

We split the limit half at its two inequalities.  `H2` asserts convergence to
a value below the upper bound, `H3` convergence to a value above the lower
bound.  Each is strictly weaker than the full conjecture, and they need
different estimates (an upper growth bound versus a lower one).  `main` uses
uniqueness of limits in `ℝ`.  Positivity is `H1`.
-/

namespace OMA.R_oeis_a346973_R1

/-- The sequence is positive from the first term on. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < OMA.S_oeis_a346973.a n

/-- The normalized sequence converges to a real number below `1.11690`. -/
def H2 : Prop := ∃ c : ℝ, c < 1.11690 ∧
  Filter.Tendsto (fun n : ℕ => ((OMA.S_oeis_a346973.a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
    Filter.atTop (nhds c)

/-- The normalized sequence converges to a real number above `1.11675`. -/
def H3 : Prop := ∃ c : ℝ, 1.11675 < c ∧
  Filter.Tendsto (fun n : ℕ => ((OMA.S_oeis_a346973.a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
    Filter.atTop (nhds c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a346973.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  obtain ⟨c2, hc2, ht2⟩ := h2
  obtain ⟨c3, hc3, ht3⟩ := h3
  have he : c2 = c3 := tendsto_nhds_unique ht2 ht3
  subst he
  exact ⟨c2, hc3, hc2, ht2⟩

end OMA.R_oeis_a346973_R1
