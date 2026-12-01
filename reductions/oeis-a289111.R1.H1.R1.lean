import OMAReductions.R_oeis_a289111_R1

-- Reduction oeis-a289111.R1.H1.R1 of step oeis-a289111.R1.H1.
-- The good-even membership splits into the two shifted families, which are
-- covered by different finite sets of primes:
--   H1: `m - 2^k + 1` is composite for every `k >= 1`;
--   H2: `m - 2^k - 1` is composite for every `k >= 1`.

namespace OMA.R_oeis_a289111_R1_H1_R1

open OMA.S_oeis_a289111

/-- The `+1` family is composite for every positive exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Composite (Int.natAbs ((444813635232 : ℤ) - (2 : ℤ) ^ k + 1))

/-- The `-1` family is composite for every positive exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Composite (Int.natAbs ((444813635232 : ℤ) - (2 : ℤ) ^ k - 1))

theorem main : H1 → H2 → OMA.R_oeis_a289111_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a289111_R1.H1
  simp only [Set.mem_setOf_eq]
  refine ⟨⟨222406817616, by norm_num⟩, ?_⟩
  intro k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a289111_R1_H1_R1
