import OMAStatements.S_oeis_a302092

/-!
Reduction oeis-a302092.R2 of A302092 (Bell(n) times Bell(n) written backwards; conjecturally the
only semiprime terms are 4 and 25).

Proved here, for `a n = Bell(n) * reverseDigits Bell(n)`:

* `bell_succ_ge` / `bell_ge_two`: Bell numbers are nondecreasing and `Bell n >= 2` for `n >= 2`.
* `semi_mul_prime`: for natural numbers `x, y > 1`, the product `x * y` is a semiprime
  (`primeFactorsList.length = 2`, i.e. exactly two prime factors with multiplicity) if and only if
  both `x` and `y` are prime.  This is `Omega (x * y) = Omega x + Omega y` plus `Omega n = 1` iff
  `n` is prime.
* the four base cases: `a 0 = a 1 = 1` (not semiprime), `a 2 = 4`, `a 3 = 25`.

Left over (each its own step):

* `H1`: for every `n >= 2` the digit reversal `reverseDigits (Bell n)` is at least 2, i.e. no Bell
  number `Bell n` with `n >= 2` is a power of 10, so that the reversal is a genuine factor and not
  1.  (A digit argument: the reversal of `b >= 2` equals 1 exactly when `b = 10^k`.)
* `H2`: if `n >= 4` and `Bell n` is prime, then `reverseDigits (Bell n)` is not prime.  This is the
  genuinely open part of the conjecture: it only concerns the (unknown, very sparse) indices with
  prime Bell number, known ones being 2, 3, 7, 13, 42, 55, 2841, 3359, ...; the conjecture says the
  reversal is prime only for `n = 2` and `n = 3`.
-/

namespace OMA.R_oeis_a302092_R2

open OMA.S_oeis_a302092

/-- Every Bell number with index at least 2 has a digit reversal of at least 2, so no Bell number
`Bell n`, `n >= 2`, is a power of 10. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 1 < reverseDigits n.bell

/-- For `n >= 4`, a prime Bell number has a composite (in particular non-prime) digit reversal. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Nat.Prime n.bell → ¬ Nat.Prime (reverseDigits n.bell)

lemma bell_succ_ge (n : ℕ) : n.bell ≤ (n + 1).bell := by
  rw [Nat.bell_succ]
  have h0 : Nat.choose n 0 * (n - 0).bell ≤
      ∑ i ∈ Finset.Iic n, Nat.choose n i * (n - i).bell :=
    Finset.single_le_sum (f := fun i => Nat.choose n i * (n - i).bell)
      (fun i _ => Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))
  simpa using h0

lemma bell_ge_two : ∀ n : ℕ, 2 ≤ n → 2 ≤ n.bell := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using Nat.bell_two
  | succ m _ ih => exact le_trans ih (bell_succ_ge m)

lemma semi_mul_prime {x y : ℕ} (hx : 1 < x) (hy : 1 < y) :
    IsSemiprime (x * y) ↔ x.Prime ∧ y.Prime := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxO : 0 < ArithmeticFunction.cardFactors x := by
    rw [ArithmeticFunction.cardFactors_pos_iff_one_lt]; exact hx
  have hyO : 0 < ArithmeticFunction.cardFactors y := by
    rw [ArithmeticFunction.cardFactors_pos_iff_one_lt]; exact hy
  have key : ArithmeticFunction.cardFactors (x * y)
      = ArithmeticFunction.cardFactors x + ArithmeticFunction.cardFactors y :=
    ArithmeticFunction.cardFactors_mul hx0 hy0
  show ArithmeticFunction.cardFactors (x * y) = 2 ↔ x.Prime ∧ y.Prime
  rw [key]
  constructor
  · intro h
    have hx1 : ArithmeticFunction.cardFactors x = 1 := by omega
    have hy1 : ArithmeticFunction.cardFactors y = 1 := by omega
    exact ⟨ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hx1,
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hy1⟩
  · rintro ⟨hpx, hpy⟩
    rw [ArithmeticFunction.cardFactors_apply_prime hpx,
      ArithmeticFunction.cardFactors_apply_prime hpy]

lemma bell_three : Nat.bell 3 = 5 := by
  rw [Nat.bell_succ]
  have h : (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} := Eq.symm (Finset.eq_of_veq rfl)
  rw [h]
  simp [Nat.bell_two, Nat.bell_one]

lemma a_zero : a 0 = 1 := by
  unfold a reverseDigits
  norm_num [Nat.digits_of_lt, Nat.ofDigits_singleton]

lemma a_one : a 1 = 1 := by
  unfold a reverseDigits
  norm_num [Nat.digits_of_lt, Nat.ofDigits_singleton]

lemma a_two : a 2 = 4 := by
  unfold a reverseDigits
  rw [Nat.bell_two]
  norm_num [Nat.digits_of_lt, Nat.ofDigits_singleton]

lemma a_three : a 3 = 25 := by
  unfold a reverseDigits
  rw [bell_three]
  norm_num [Nat.digits_of_lt, Nat.ofDigits_singleton]

lemma isSemiprime_four : IsSemiprime 4 := by
  unfold IsSemiprime
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.primeFactorsList_add_two]
  norm_num [Nat.primeFactorsList_two]

lemma isSemiprime_twentyfive : IsSemiprime 25 := by
  unfold IsSemiprime
  rw [show (25 : ℕ) = 23 + 2 from rfl, Nat.primeFactorsList_add_two]
  norm_num
  rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.primeFactorsList_add_two]
  norm_num

lemma not_isSemiprime_one : ¬ IsSemiprime 1 := by
  unfold IsSemiprime
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302092.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, hs⟩
    by_cases hn : n ≤ 3
    · interval_cases n
      · rw [a_zero] at hs
        exact absurd hs not_isSemiprime_one
      · rw [a_one] at hs
        exact absurd hs not_isSemiprime_one
      · exact Or.inl a_two
      · exact Or.inr a_three
    · push_neg at hn
      exfalso
      have hb : 1 < n.bell := by have := bell_ge_two n (by omega); omega
      have hr : 1 < reverseDigits n.bell := h1 n (by omega)
      obtain ⟨hpb, hpr⟩ := (semi_mul_prime hb hr).mp hs
      exact h2 n (by omega) hpb hpr
  · rintro (rfl | rfl)
    · exact ⟨⟨2, a_two⟩, isSemiprime_four⟩
    · exact ⟨⟨3, a_three⟩, isSemiprime_twentyfive⟩

end OMA.R_oeis_a302092_R2
