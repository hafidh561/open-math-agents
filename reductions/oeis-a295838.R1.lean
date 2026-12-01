import OMAStatements.S_oeis_a295838

-- Reduction oeis-a295838.R1 of A295838: Largest value corresponding to a string of n printable ASCII characters.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The index `0` case is proved; the gaps are open prime-pair statements

`a 0 = 0`, so the target at `n = 0` says only that infinitely many primes `p` have `p + 0 = p`
prime, which is `Nat.infinite_setOfPred_prime`. That case is proved here.

For `n ≥ 1`, `a n = 126 * (1 + 256 + … + 256 ^ (n - 1))` is even (in fact divisible by 6), so
`p` and `p + a n` must both be odd, and no residue class of `p` modulo any prime is excluded:
every `q` forbids at most the two classes `0` and `-a n` modulo `q`. Hence there is no local
obstruction, and the claim at index `n` is exactly "the prime pair `(p, p + a n)` occurs
infinitely often", i.e. a single gap instance of the prime `k`-tuples (Dickson) conjecture.
No even gap `d ≥ 2` is known to occur infinitely often — already `d = 2` is the twin prime
conjecture — so these instances are open, not just missing from Mathlib. They are split here
at `n = 1` (the gap 126 quoted in the OEIS entry) and at `n ≥ 2`.
-/

namespace OMA.R_oeis_a295838_R1

open OMA.S_oeis_a295838

/-- The gap `a 1 = 126` from the OEIS example: infinitely many prime pairs with difference 126. -/
def H1 : Prop := Set.Infinite {p : ℕ | p.Prime ∧ (p + a 1).Prime}

/-- All the remaining gaps: for every `n ≥ 2`, infinitely many prime pairs with difference `a n`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Set.Infinite {p : ℕ | p.Prime ∧ (p + a n).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295838.main := by
  intro h1 h2 n
  rcases n with _ | _ | k
  · -- n = 0: the gap is `a 0 = 0`
    simpa [OMA.S_oeis_a295838.a] using Nat.infinite_setOfPred_prime
  · exact h1
  · exact h2 (k + 2) (by omega)

end OMA.R_oeis_a295838_R1
