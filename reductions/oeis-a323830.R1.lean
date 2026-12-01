import OMAStatements.S_oeis_a323830
import Mathlib.Tactic

-- Reduction oeis-a323830.R1 of A323830: a(0) = 1; thereafter a(n) is obtained by doubling a(n-1) and repeatedly deleting any string of identical digits.
-- Credit: @hafidh561
-- Split: the base case n <= 1000 is proved here by kernel computation of the explicit decimal algorithm;
-- the two hypotheses cover the remaining numbers, split by the parity of n.

namespace OMA.R_oeis_a323830_R1

open OMA.S_oeis_a323830

-- hit k n is true when one of n, dad n, ..., dad^[k] n is 0, 1 or 5.
private def hit : ℕ → ℕ → Bool
  | 0, n => n == 0 || n == 1 || n == 5
  | (k+1), n => (n == 0 || n == 1 || n == 5) || hit k (dad n)

-- A true hit value exhibits an explicit iterate that reaches one of the three attractors.
private lemma hit_sound : ∀ k n, hit k n = true →
    ∃ i ≤ k, (dad^[i]) n = 0 ∨ (dad^[i]) n = 1 ∨ (dad^[i]) n = 5 := by
  intro k
  induction k with
  | zero =>
      intro n h
      simp only [hit, Bool.or_eq_true, beq_iff_eq] at h
      have h' : n = 0 ∨ n = 1 ∨ n = 5 := by tauto
      exact ⟨0, le_rfl, by simpa using h'⟩
  | succ k ih =>
      intro n h
      simp only [hit, Bool.or_eq_true, beq_iff_eq] at h
      have h' : n = 0 ∨ n = 1 ∨ n = 5 ∨ hit k (dad n) = true := by tauto
      rcases h' with h | h | h | h
      · exact ⟨0, Nat.zero_le _, Or.inl (by simpa using h)⟩
      · exact ⟨0, Nat.zero_le _, Or.inr (Or.inl (by simpa using h))⟩
      · exact ⟨0, Nat.zero_le _, Or.inr (Or.inr (by simpa using h))⟩
      · obtain ⟨j, hj, hh⟩ := ih (dad n) h
        exact ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact hh⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private lemma base_aux : ∀ n ∈ Finset.range 1001, hit 100 n = true := by decide

-- The base case of the conjecture: every n <= 1000 reaches 0, 1 or 5.
private lemma base : ∀ n ≤ 1000,
    ∃ i : ℕ, (dad^[i]) n = 0 ∨ (dad^[i]) n = 1 ∨ (dad^[i]) n = 5 := by
  intro n hn
  have h := base_aux n (Finset.mem_range.mpr (by omega))
  obtain ⟨i, -, hi⟩ := hit_sound 100 n h
  exact ⟨i, hi⟩

/-- The claim for even `n > 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n % 2 = 0 →
  ∃ i : ℕ, (dad^[i]) n = 0 ∨ (dad^[i]) n = 1 ∨ (dad^[i]) n = 5

/-- The claim for odd `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → n % 2 = 1 →
  ∃ i : ℕ, (dad^[i]) n = 0 ∨ (dad^[i]) n = 1 ∨ (dad^[i]) n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323830.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 1000
  · exact base n hn
  · have hn' : 1000 < n := by omega
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm | hm
    · exact h1 n hn' hm
    · exact h2 n hn' hm

end OMA.R_oeis_a323830_R1
