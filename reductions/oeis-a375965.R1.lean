import OMAStatements.S_oeis_a375965

-- Reduction oeis-a375965.R1 of A375965: Primes which can be turned into a different prime by exchanging two consecutive digits.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two Dickson instances for the last-two-digit swap

A term of A375965 is a prime `p` with two adjacent decimal digits whose swap is again a prime `p' != p`.
The simplest infinite family is produced by the last two digits: if the decimal expansion of `p` ends
in the two digits `u v` (tens digit `u`, units digit `v`), then swapping them gives `p' = p + 9 * (v - u)`.

The brief's remark (R. Israel) is that Dickson's conjecture implies infinitude, via primes ending in 13
whose last two digits 31 form a prime. That instance is `H1`. We also record the independent instance
`H2` for the digit pair 37 -> 73. Under Dickson's conjecture each of the two families is infinite; the
proof takes both, so that every bound `N` is exceeded by a term from each family.

The digit arithmetic (the decimal digits of `p = 100*k + 10*u + v` are `v :: u :: digits k`, and reading
the swapped list back gives `100*k + 10*v + u`) is proved completely in this file; only the two Dickson
instances remain as hypotheses.
-/

namespace OMA.R_oeis_a375965_R1

open OMA.S_oeis_a375965 (IsTerm swapAdj)

/-- Dickson's conjecture for the two linear forms `100*n + 13` and `100*n + 31`:
their simultaneous prime values are unbounded. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (100 * k + 13).Prime ∧ (100 * k + 31).Prime

/-- Dickson's conjecture for the two linear forms `100*n + 37` and `100*n + 73`:
their simultaneous prime values are unbounded. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (100 * k + 37).Prime ∧ (100 * k + 73).Prime

/-- The decimal digits of `100*k + 10*u + v` are `v, u`, then the digits of `k`. -/
private lemma digits_last_two {k u v : ℕ} (hu : u < 10) (hv : v < 10)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    Nat.digits 10 (100 * k + 10 * u + v) = v :: u :: Nat.digits 10 k := by
  have h1 : Nat.digits 10 (v + 10 * (10 * k + u)) = v :: Nat.digits 10 (10 * k + u) :=
    Nat.digits_add 10 (by norm_num) v (10 * k + u) hv (Or.inl hv0)
  have h2 : Nat.digits 10 (u + 10 * k) = u :: Nat.digits 10 k :=
    Nat.digits_add 10 (by norm_num) u k hu (Or.inl hu0)
  rw [show 100 * k + 10 * u + v = v + 10 * (10 * k + u) by ring, h1,
    show 10 * k + u = u + 10 * k by ring, h2]

/-- Swapping the last two decimal digits of `100*k + 10*u + v` gives `100*k + 10*v + u`. -/
private lemma swap_last_two {k u v : ℕ} (hu : u < 10) (hv : v < 10)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    swapAdj (Nat.digits 10 (100 * k + 10 * u + v)) 0 = u :: v :: Nat.digits 10 k := by
  rw [digits_last_two hu hv hu0 hv0]
  unfold swapAdj
  simp

/-- Reading the swapped digits back gives `100*k + 10*v + u`. -/
private lemma ofDigits_swap_last_two {k u v : ℕ} (hu : u < 10) (hv : v < 10)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    Nat.ofDigits 10 (swapAdj (Nat.digits 10 (100 * k + 10 * u + v)) 0) = 100 * k + 10 * v + u := by
  rw [swap_last_two hu hv hu0 hv0]
  simp [Nat.ofDigits, Nat.ofDigits_digits]
  ring

/-- A prime `100*k + 10*u + v` whose last-two-digit swap `100*k + 10*v + u` is a different prime is a term. -/
private lemma isTerm_of_swap {k u v : ℕ} (hu : u < 10) (hv : v < 10)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hne : 10 * u + v ≠ 10 * v + u)
    (hp : (100 * k + 10 * u + v).Prime) (hq : (100 * k + 10 * v + u).Prime) :
    IsTerm (100 * k + 10 * u + v) := by
  refine ⟨hp, 0, ?_, ?_⟩
  · rw [digits_last_two hu hv hu0 hv0]
    simp
  · constructor
    · rw [ofDigits_swap_last_two hu hv hu0 hv0]
      intro h
      exact hne (by omega)
    · rw [ofDigits_swap_last_two hu hv hu0 hv0]
      exact hq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375965.main := by
  intro h1 h2
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hp, hq⟩ := h1 N
  obtain ⟨l, hl, hp', hq'⟩ := h2 N
  have hpk : 100 * k + 10 * 1 + 3 = 100 * k + 13 := by ring
  have hqk : 100 * k + 10 * 3 + 1 = 100 * k + 31 := by ring
  have hpl : 100 * l + 10 * 3 + 7 = 100 * l + 37 := by ring
  have hql : 100 * l + 10 * 7 + 3 = 100 * l + 73 := by ring
  have ht1 : IsTerm (100 * k + 13) := by
    rw [← hpk]
    exact isTerm_of_swap (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rwa [hpk]) (by rwa [hqk])
  have ht2 : IsTerm (100 * l + 37) := by
    rw [← hpl]
    exact isTerm_of_swap (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rwa [hpl]) (by rwa [hql])
  by_cases hc : 100 * k + 13 ≤ 100 * l + 37
  · exact ⟨100 * l + 37, ht2, by omega⟩
  · exact ⟨100 * k + 13, ht1, by omega⟩

end OMA.R_oeis_a375965_R1
