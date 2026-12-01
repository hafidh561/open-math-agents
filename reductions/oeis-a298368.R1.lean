import OMAStatements.S_oeis_a298368

-- Reduction oeis-a298368.R1 of A298368: Triangle read by rows: T(n, k) = floor((n-1)/2)*floor(n/2)*floor((k-1)/2)*floor(k/2).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298368_R1

/-- Lower-bound half: every polygonal drawing of `K_{k,n}` has at least `zarankiewicz n k`
interior crossings. This is the open half of Zarankiewicz's conjecture (known only when
`min k n ≤ 6`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∀ D : OMA.S_oeis_a298368.BipartiteDrawing k n,
      OMA.S_oeis_a298368.zarankiewicz n k ≤ OMA.S_oeis_a298368.crossingCount D

/-- Upper-bound half: there is a drawing of `K_{k,n}` with exactly `zarankiewicz n k`
interior crossings. This is the classical Zarankiewicz construction (a standard theorem,
not in Mathlib). -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∃ D : OMA.S_oeis_a298368.BipartiteDrawing k n,
      OMA.S_oeis_a298368.crossingCount D = OMA.S_oeis_a298368.zarankiewicz n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298368.main := by
  intro h1 h2 n k hn hk
  exact ⟨h1 n k hn hk, h2 n k hn hk⟩

end OMA.R_oeis_a298368_R1
