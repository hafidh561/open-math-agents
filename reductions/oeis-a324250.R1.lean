import OMAStatements.S_oeis_a324250

/-!
# Reduction R1 for A324250: the Frobenius-Markoff uniqueness conjecture

For a Markoff number `m` the target asks for the pairs `0 < x < y < m` with
`F m x y = x^2 - 3*m*x*y + y^2 = -m^2` (these are exactly the Markoff triples `(x,y,m)`):

* `m > 2`: there is exactly one such pair;
* `m <= 2`: the only pair (with `0 < x <= y <= m`) is `(1,1)`.

The two halves of the `m > 2` statement are separated here.

`H1` is existence: some pair `0 < x < y < m` represents `-m^2`. This is classical: reflecting the
largest entry `z` of a Markoff triple to `3*x*y - z` (Vieta) yields another triple with a strictly
smaller maximum, so any triple containing `m` descends to one whose maximum is exactly `m`; the
other two entries are then positive and smaller than `m`.

`H2` is uniqueness: at most one such pair. This is the open Frobenius-Markoff conjecture.

The two cases `m = 1` and `m = 2` are settled below by computation, so only the `m > 2` tail
remains as `H1` and `H2`.
-/

namespace OMA.R_oeis_a324250_R1

open OMA.S_oeis_a324250

/-- The case `m <= 2` of the target: for `m = 1` (the only pairs have `p.2 <= 1`) and `m = 2`
(the three pairs `(1,1)`, `(1,2)`, `(2,2)` with `F 2 x y = -4` give only `(1,1)`) the unique
solution is `(1,1)`. -/
theorem small_case (m : ℕ) (hm : IsMarkoff m) (hm2 : m ≤ 2) :
    ∀ p : ℕ × ℕ, (0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m ∧
      F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) ↔ p = (1, 1) := by
  have hm0 : 0 < m := hm.1
  interval_cases m
  · intro p
    constructor
    · rintro ⟨h1, h12, h2, -⟩
      ext <;> omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [F]⟩
  · intro p
    constructor
    · rintro ⟨h1, h12, h2, hF⟩
      have e1 : p.1 = 1 ∨ p.1 = 2 := by omega
      have e2 : p.2 = 1 ∨ p.2 = 2 := by omega
      rcases e1 with h | h <;> rcases e2 with k | k <;>
        simp_all [F] <;> ext <;> omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num [F]⟩

/-- Existence: every Markoff number `m > 2` is the largest entry of some Markoff triple. -/
def H1 : Prop :=
  ∀ m : ℕ, IsMarkoff m → 2 < m → ∃ p : ℕ × ℕ,
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2

/-- Uniqueness: the Frobenius-Markoff conjecture for the pairs with `x < y < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, IsMarkoff m → 2 < m → ∀ p q : ℕ × ℕ,
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2 →
    0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2 →
    p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324250.main := by
  intro h1 h2 m hm
  constructor
  · intro hm2
    obtain ⟨p, hp⟩ := h1 m hm hm2
    exact ⟨p, hp, fun q hq => h2 m hm hm2 q p hq hp⟩
  · exact small_case m hm

end OMA.R_oeis_a324250_R1
