import OMAStatements.S_oeis_a275418

/-!
# Reduction of A275418: the third conjecture follows from the first two

`main` is the conjunction of three finiteness conjectures from OEIS A275418.  This file
splits it into two hypotheses, the first two conjectures, and proves the third one from
them.

The key observation is a set inclusion.  If `p` is a prime with
`c (p - 1) = c (p + 1)` and `c (p - 1)` prime, then the common value `q` is a prime:
either `q = 2`, in which case `c p = 2` because `p` is an odd prime, so `p` is a term of
the second set; or `q` is odd, so `p` is a term of the first set.  Hence the third set is
contained in the union of the first two sets, and a finite union has finite subsets.

Note that for a prime `p ≠ 2` the divisors of `p` are exactly `1` and `p`, both odd, so
`c p = 2`.  The prime `p = 2` is excluded because `c 1 = 1` is not prime.
-/

namespace OMA.R_oeis_a275418_R1

open OMA.S_oeis_a275418

/-- The first conjecture: finitely many `n` with an odd, equal odd-divisor count. -/
def H1 : Prop :=
  {n : ℕ | 1 < n ∧ c (n - 1) = c (n + 1) ∧ Odd (c (n - 1))}.Finite

/-- The second conjecture: finitely many `n` with all three odd-divisor counts equal to two. -/
def H2 : Prop :=
  {n : ℕ | 1 < n ∧ c (n - 1) = 2 ∧ c n = 2 ∧ c (n + 1) = 2}.Finite

/-- `c 1 = 1`: the only divisor of `1` is `1` itself. -/
lemma c_one : c 1 = 1 := by
  rw [c, Nat.divisors_one]
  rw [Finset.filter_true_of_mem (fun x hx => by
    rw [Finset.mem_singleton] at hx
    exact hx ▸ odd_one)]
  simp

/-- For an odd prime the divisors are `1` and `p`, both odd. -/
lemma c_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : c p = 2 := by
  have hodd : Odd p := hp.odd_of_ne_two h2
  have hall : ∀ x ∈ ({1, p} : Finset ℕ), Odd x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact odd_one
    · exact (Finset.mem_singleton.mp hx) ▸ hodd
  rw [c, hp.divisors, Finset.filter_true_of_mem hall]
  rw [Finset.card_insert_of_notMem (by simpa using hp.ne_one.symm), Finset.card_singleton]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275418.main := by
  intro h1 hH2
  refine ⟨h1, hH2, ?_⟩
  refine Set.Finite.subset (h1.union hH2) ?_
  rintro p ⟨hp, heq, hpprime⟩
  by_cases h2 : p = 2
  · -- `p = 2`: then `c 1 = 1` is not prime.
    subst h2
    have h1' : c (2 - 1) = 1 := by simpa using c_one
    rw [h1'] at hpprime
    exact absurd rfl hpprime.ne_one
  · have hcp : c p = 2 := c_prime hp h2
    rw [Set.mem_union]
    rcases hpprime.eq_two_or_odd' with hq2 | hqodd
    · right
      exact ⟨hp.one_lt, hq2, hcp, heq.symm.trans hq2⟩
    · left
      exact ⟨hp.one_lt, heq, hqodd⟩

end OMA.R_oeis_a275418_R1
