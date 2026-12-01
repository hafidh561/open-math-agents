import OMAReductions.R_oeis_a284027_R1

/-!
Step `oeis-a284027.R1.H1`: for `t >= 22` the origin is ON and the second axial cell `(2,0)` is OFF.

Here the first conjunct is proved outright: the origin is ON at every time, because its four
neighbours are equal by the square symmetries of Rule 782, so it sees `0` or `4` live neighbours
and stays ON.  What is left is the single claim about `(2,0)`, split into the two phase classes
`t % 4 ∈ {0,3}` and `t % 4 ∈ {1,2}` that the period-four oscillator on the axis distinguishes.
-/

namespace OMA.R_oeis_a284027_R1_H1_R1

open OMA.S_oeis_a284027

/-- In phases 1 and 2 mod 4 the second axial cell `(2,0)` is OFF. -/
def H1 : Prop := ∀ t : ℕ, 22 ≤ t → t % 4 = 1 ∨ t % 4 = 2 → cell 782 t 2 0 = false

/-- In phases 0 and 3 mod 4 the second axial cell `(2,0)` is OFF. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t → ¬(t % 4 = 1 ∨ t % 4 = 2) → cell 782 t 2 0 = false

section
open OMA.R_oeis_a284027_R1 (cell_succ cell_swap cell_neg_i cell_neg_j)

/-- The four neighbours of the origin are all the cell `(1,0)` by the square symmetries. -/
private lemma origin_neighbours (t : ℕ) :
    cell 782 t (0 + 1) 0 = cell 782 t 1 0 ∧
    cell 782 t (0 - 1) 0 = cell 782 t 1 0 ∧
    cell 782 t 0 (0 + 1) = cell 782 t 1 0 ∧
    cell 782 t 0 (0 - 1) = cell 782 t 1 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (0 : ℤ) - 1 = -(1 : ℤ) by norm_num, cell_neg_i]
  · exact (cell_swap t 0 1).symm
  · rw [show (0 : ℤ) - 1 = -(1 : ℤ) by norm_num, cell_neg_j]
    exact (cell_swap t 0 1).symm

lemma origin_on (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := origin_neighbours t
    rw [cell_succ, h1, h2, h3, h4, ih]
    cases cell 782 t 1 0 <;> rfl

end

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1.H1 := by
  intro h1 h2 t ht
  refine ⟨origin_on t, ?_⟩
  by_cases hp : t % 4 = 1 ∨ t % 4 = 2
  · exact h1 t ht hp
  · exact h2 t ht hp

end OMA.R_oeis_a284027_R1_H1_R1
