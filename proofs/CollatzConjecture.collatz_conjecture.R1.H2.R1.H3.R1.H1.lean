import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1
-- Credit: @Raimo33

private lemma aux (o E : ℕ) (h1 : 2 ^ E ≤ 3 ^ o) (h2 : 3001 ^ o < 1000 ^ o * 2 ^ (E + 1)) (e : ℕ)
    (h : 3 ^ o < 2 ^ e) : 3001 ^ o < 1000 ^ o * 2 ^ e := by
  have hE : E < e := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hc
    omega
  calc 3001 ^ o < 1000 ^ o * 2 ^ (E + 1) := h2
    _ ≤ 1000 ^ o * 2 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hE)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro o e ho ho41 h
  interval_cases o
  · refine aux _ 1 ?_ ?_ e h <;> norm_num
  · refine aux _ 3 ?_ ?_ e h <;> norm_num
  · refine aux _ 4 ?_ ?_ e h <;> norm_num
  · refine aux _ 6 ?_ ?_ e h <;> norm_num
  · refine aux _ 7 ?_ ?_ e h <;> norm_num
  · refine aux _ 9 ?_ ?_ e h <;> norm_num
  · refine aux _ 11 ?_ ?_ e h <;> norm_num
  · refine aux _ 12 ?_ ?_ e h <;> norm_num
  · refine aux _ 14 ?_ ?_ e h <;> norm_num
  · refine aux _ 15 ?_ ?_ e h <;> norm_num
  · refine aux _ 17 ?_ ?_ e h <;> norm_num
  · refine aux _ 19 ?_ ?_ e h <;> norm_num
  · refine aux _ 20 ?_ ?_ e h <;> norm_num
  · refine aux _ 22 ?_ ?_ e h <;> norm_num
  · refine aux _ 23 ?_ ?_ e h <;> norm_num
  · refine aux _ 25 ?_ ?_ e h <;> norm_num
  · refine aux _ 26 ?_ ?_ e h <;> norm_num
  · refine aux _ 28 ?_ ?_ e h <;> norm_num
  · refine aux _ 30 ?_ ?_ e h <;> norm_num
  · refine aux _ 31 ?_ ?_ e h <;> norm_num
  · refine aux _ 33 ?_ ?_ e h <;> norm_num
  · refine aux _ 34 ?_ ?_ e h <;> norm_num
  · refine aux _ 36 ?_ ?_ e h <;> norm_num
  · refine aux _ 38 ?_ ?_ e h <;> norm_num
  · refine aux _ 39 ?_ ?_ e h <;> norm_num
  · refine aux _ 41 ?_ ?_ e h <;> norm_num
  · refine aux _ 42 ?_ ?_ e h <;> norm_num
  · refine aux _ 44 ?_ ?_ e h <;> norm_num
  · refine aux _ 45 ?_ ?_ e h <;> norm_num
  · refine aux _ 47 ?_ ?_ e h <;> norm_num
  · refine aux _ 49 ?_ ?_ e h <;> norm_num
  · refine aux _ 50 ?_ ?_ e h <;> norm_num
  · refine aux _ 52 ?_ ?_ e h <;> norm_num
  · refine aux _ 53 ?_ ?_ e h <;> norm_num
  · refine aux _ 55 ?_ ?_ e h <;> norm_num
  · refine aux _ 57 ?_ ?_ e h <;> norm_num
  · refine aux _ 58 ?_ ?_ e h <;> norm_num
  · refine aux _ 60 ?_ ?_ e h <;> norm_num
  · refine aux _ 61 ?_ ?_ e h <;> norm_num
  · refine aux _ 63 ?_ ?_ e h <;> norm_num
