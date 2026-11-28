import OMAReductions.R_oeis_a070542_R1_H2_R1

-- Step oeis-a070542.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a070542.R1.H2.R1
-- Credit: @luciusacarr
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 49 →     (∀ p ∈ Finset.range (2 * n + 1), ∀ q ∈ Finset.range (2 * n + 1),       ¬ (p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2 * n) n ∧         q ∣ Nat.choose (2 * n) n ∧ p + q = 2 * n)) →     n ∈ ({1, 2, 3, 4, 6, 10, 15, 26, 28, 64} : Set ℕ)

/-! Finite check: for each `n ≤ 49` outside the exceptional list, an explicit pair of distinct
primes `p + q = 2n` dividing `C(2n, n)` contradicts the hypothesis. Divisibility of the
central binomial coefficient is checked through `C(2n,n) = (2n)! / (n! n!)`. -/

private theorem cd (n p : ℕ) (h : p ∣ (2 * n).factorial / (n.factorial * n.factorial)) :
    p ∣ Nat.choose (2 * n) n := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega]
  exact h

theorem OMA.solution : OMA.R_oeis_a070542_R1_H2_R1.H1 := by
  intro n h1 h49 h
  interval_cases n
  · simp
  · simp
  · simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 5 3 ?_, cd 5 7 ?_, ?_⟩ (h 3 ?_ 7 ?_) <;> first | norm_num | decide +kernel | simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 7 3 ?_, cd 7 11 ?_, ?_⟩ (h 3 ?_ 11 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 8 3 ?_, cd 8 13 ?_, ?_⟩ (h 3 ?_ 13 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 9 5 ?_, cd 9 13 ?_, ?_⟩ (h 5 ?_ 13 ?_) <;> first | norm_num | decide +kernel | simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 11 3 ?_, cd 11 19 ?_, ?_⟩ (h 3 ?_ 19 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 12 7 ?_, cd 12 17 ?_, ?_⟩ (h 7 ?_ 17 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 13 7 ?_, cd 13 19 ?_, ?_⟩ (h 7 ?_ 19 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 14 5 ?_, cd 14 23 ?_, ?_⟩ (h 5 ?_ 23 ?_) <;> first | norm_num | decide +kernel | simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 16 3 ?_, cd 16 29 ?_, ?_⟩ (h 3 ?_ 29 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 17 3 ?_, cd 17 31 ?_, ?_⟩ (h 3 ?_ 31 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 18 5 ?_, cd 18 31 ?_, ?_⟩ (h 5 ?_ 31 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 19 7 ?_, cd 19 31 ?_, ?_⟩ (h 7 ?_ 31 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 20 3 ?_, cd 20 37 ?_, ?_⟩ (h 3 ?_ 37 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 21 5 ?_, cd 21 37 ?_, ?_⟩ (h 5 ?_ 37 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 22 3 ?_, cd 22 41 ?_, ?_⟩ (h 3 ?_ 41 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 23 3 ?_, cd 23 43 ?_, ?_⟩ (h 3 ?_ 43 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 24 5 ?_, cd 24 43 ?_, ?_⟩ (h 5 ?_ 43 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 25 3 ?_, cd 25 47 ?_, ?_⟩ (h 3 ?_ 47 ?_) <;> first | norm_num | decide +kernel | simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 27 7 ?_, cd 27 47 ?_, ?_⟩ (h 7 ?_ 47 ?_) <;> first | norm_num | decide +kernel | simp
  · simp
  · refine absurd ⟨?_, ?_, ?_, cd 29 5 ?_, cd 29 53 ?_, ?_⟩ (h 5 ?_ 53 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 30 7 ?_, cd 30 53 ?_, ?_⟩ (h 7 ?_ 53 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 31 19 ?_, cd 31 43 ?_, ?_⟩ (h 19 ?_ 43 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 32 3 ?_, cd 32 61 ?_, ?_⟩ (h 3 ?_ 61 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 33 5 ?_, cd 33 61 ?_, ?_⟩ (h 5 ?_ 61 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 34 7 ?_, cd 34 61 ?_, ?_⟩ (h 7 ?_ 61 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 35 3 ?_, cd 35 67 ?_, ?_⟩ (h 3 ?_ 67 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 36 13 ?_, cd 36 59 ?_, ?_⟩ (h 13 ?_ 59 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 37 7 ?_, cd 37 67 ?_, ?_⟩ (h 7 ?_ 67 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 38 3 ?_, cd 38 73 ?_, ?_⟩ (h 3 ?_ 73 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 39 5 ?_, cd 39 73 ?_, ?_⟩ (h 5 ?_ 73 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 40 7 ?_, cd 40 73 ?_, ?_⟩ (h 7 ?_ 73 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 41 3 ?_, cd 41 79 ?_, ?_⟩ (h 3 ?_ 79 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 42 5 ?_, cd 42 79 ?_, ?_⟩ (h 5 ?_ 79 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 43 3 ?_, cd 43 83 ?_, ?_⟩ (h 3 ?_ 83 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 44 5 ?_, cd 44 83 ?_, ?_⟩ (h 5 ?_ 83 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 45 7 ?_, cd 45 83 ?_, ?_⟩ (h 7 ?_ 83 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 46 3 ?_, cd 46 89 ?_, ?_⟩ (h 3 ?_ 89 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 47 5 ?_, cd 47 89 ?_, ?_⟩ (h 5 ?_ 89 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 48 7 ?_, cd 48 89 ?_, ?_⟩ (h 7 ?_ 89 ?_) <;> first | norm_num | decide +kernel | simp
  · refine absurd ⟨?_, ?_, ?_, cd 49 19 ?_, cd 49 79 ?_, ?_⟩ (h 19 ?_ 79 ?_) <;> first | norm_num | decide +kernel | simp
