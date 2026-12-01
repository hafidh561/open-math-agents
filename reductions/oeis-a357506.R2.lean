import OMAStatements.S_oeis_a357506

-- Reduction oeis-a357506.R2 of A357506: a(n) = A005258(n)^3 * A005258(n-1).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The first congruence is proved here for the primes p = 3,5,7,11,13,17,19 by kernel computation
-- (a 19 < 2^250, so the numerals still reduce); only the tail p >= 23 is left as H1.
-- H2 is the separate p-power lifting conjecture of the entry (r >= 2), a different argument.

namespace OMA.R_oeis_a357506_R2

open OMA.S_oeis_a357506 (a)

/-- The first congruence for all primes `p >= 23`; the smaller primes are proved in `main`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → a p ≡ 27 [MOD p ^ 5]

/-- The p-power supercongruence conjecture for all `r >= 2`. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    a (p ^ r) ≡ a (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357506.main := by
  intro h1 h2
  refine ⟨?_, h2⟩
  intro p hp h3
  by_cases h23 : p < 23
  · interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · exact h1 p hp (by omega)

end OMA.R_oeis_a357506_R2
