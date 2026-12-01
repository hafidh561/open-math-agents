import OMAStatements.S_oeis_a319120

/-!
# Reduction of oeis-a319120: the two conjectures of A319120

The target is the conjunction of two independent conjectures recorded on OEIS A319120.

* (Defant, Sep 2018) `T n k` counts the permutations `σ` of `[n]` such that `s(σ)` has `k`
  descents and avoids the patterns 231, 312, 321.  This is Conjecture 1 of Colin Defant,
  "Stack-sorting preimages of permutation classes", arXiv:1809.03123.  Theorem 8 there
  gives the descent refinement `Σ_{q ∈ Comp_{k+1}(n-k)} C_q D_q`, and Conjecture 1 is
  exactly the evaluation of that sum to `T n k`.
* (Callan, Mar 2019) `T n k` counts the permutations of `[n]` avoiding `32x1` with `k`
  entries that are neither left-to-right maxima nor right-to-left minima.

The two halves use different combinatorial characterisations and are expected to need
different arguments: the first is about West's stack-sorting map, the second about a
pattern class and a statistic on entries.  `main` assembles the target from them.

The target was also checked numerically for `1 ≤ n ≤ 8` by brute force over all `n!`
permutations: both counts equal `T n k` for every `k ≤ (n-1)/2`.  That finite part is not
proved in this file: `defantCount` and `callanCount` are `noncomputable` (their `Finset`
filters use a `Classical` decidable instance), so `decide` cannot reduce their values in
the kernel, and there is no computable reformulation in Mathlib to transfer the check to.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a319120_R1

def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ (n - 1) / 2 →
    (OMA.S_oeis_a319120.defantCount n k : ℚ) = OMA.S_oeis_a319120.T n k

def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ (n - 1) / 2 →
    (OMA.S_oeis_a319120.callanCount n k : ℚ) = OMA.S_oeis_a319120.T n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319120.main := by
  intro h1 h2 n k hn hk
  exact ⟨h1 n k hn hk, h2 n k hn hk⟩

end OMA.R_oeis_a319120_R1
