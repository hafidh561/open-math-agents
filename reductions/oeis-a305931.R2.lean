import OMAStatements.S_oeis_a305931

/-!
# Reduction R2 of A305931

A305931: powers of 3 having at least one digit `0` in their decimal representation.

The target has two conjuncts:
1. for every `k > 68`, `0` is a decimal digit of `3 ^ k`;
2. for every `n`, the set of exponents `k` with exactly `n` zero digits in `3 ^ k` is finite.

This file proves conjunct 1 for the whole computed range `69 ≤ k ≤ 50000` inside Lean
(one kernel evaluation of a `List.all` over the 49932 exponents), and derives the `n = 0` case
of conjunct 2 from the tail hypothesis `H1`. The two remaining open statements are:

* `H1`: conjunct 1 for all `k > 50000` (the tail of the first conjecture);
* `H2`: conjunct 2 for all positive `n` (the second conjecture, the `n = 0` case removed).
-/

namespace OMA.R_oeis_a305931_R2

/-- Kernel-checked: every power `3 ^ k` with `68 < k ≤ 50000` has a zero digit.
The kernel only walks the digits from the least significant end until it meets a zero,
so the total evaluation cost stays modest. -/
private lemma range_check :
    (List.range 50001).all (fun k => decide (68 < k → 0 ∈ Nat.digits 10 (3 ^ k))) = true := by
  decide +kernel

private lemma zero_digit {k : ℕ} (hk : 68 < k) (hle : k ≤ 50000) :
    0 ∈ Nat.digits 10 (3 ^ k) :=
  of_decide_eq_true (List.all_eq_true.mp range_check k (List.mem_range.mpr (by omega))) hk

/-- The tail of the first conjecture: every power `3 ^ k` with `k > 50000` has a zero digit. -/
def H1 : Prop := ∀ k : ℕ, 50000 < k → 0 ∈ Nat.digits 10 (3 ^ k)

/-- The second conjecture for positive zero counts. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → {k : ℕ | (Nat.digits 10 (3 ^ k)).count 0 = n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305931.main := by
  intro h1 h2
  constructor
  · -- the first conjunct: computed range, then the tail hypothesis
    intro k hk
    by_cases h : k ≤ 50000
    · exact zero_digit hk h
    · exact h1 k (by omega)
  · -- the second conjunct: `n = 0` follows from `H1`, positive `n` is `H2`
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      refine Set.Finite.subset (Finset.finite_toSet (Finset.range 50001)) ?_
      intro k hk
      have hk0 : (Nat.digits 10 (3 ^ k)).count 0 = 0 := hk
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hbad
      have hle : 50001 ≤ k := Nat.le_of_not_lt hbad
      have hz : 0 < (Nat.digits 10 (3 ^ k)).count 0 :=
        List.count_pos_iff.mpr (h1 k (by omega))
      omega
    · exact h2 n hn

end OMA.R_oeis_a305931_R2
