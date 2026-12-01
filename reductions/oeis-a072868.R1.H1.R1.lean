import OMAReductions.R_oeis_a072868_R1

/-!
Reduction oeis-a072868.R1.H1.R1 of step oeis-a072868.R1.H1.

The odd case of A072868 is split at `k = 1000`: the finite range `k ≤ 1000` is proved inside
the kernel (four chunks, `decide`), and what remains is the tail `1000 < k`, split into the
non-square and square odd `k` (two genuinely different arguments: for a square `k` the parity
of `sigma 1 k` differs from the non-square case).
-/

namespace OMA.R_oeis_a072868_R1_H1_R1

open ArithmeticFunction

set_option maxHeartbeats 500000 in
section
set_option maxRecDepth 300000 in
theorem chunk1 : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → Odd k → sigma 1 (sigma 1 k - k) ≠ k := by
  decide
end

set_option maxHeartbeats 500000 in
section
set_option maxRecDepth 300000 in
theorem chunk2 : ∀ k : ℕ, 251 ≤ k → k ≤ 500 → Odd k → sigma 1 (sigma 1 k - k) ≠ k := by
  decide
end

set_option maxHeartbeats 500000 in
section
set_option maxRecDepth 300000 in
theorem chunk3 : ∀ k : ℕ, 501 ≤ k → k ≤ 750 → Odd k → sigma 1 (sigma 1 k - k) ≠ k := by
  decide
end

set_option maxHeartbeats 500000 in
section
set_option maxRecDepth 300000 in
theorem chunk4 : ∀ k : ℕ, 751 ≤ k → k ≤ 1000 → Odd k → sigma 1 (sigma 1 k - k) ≠ k := by
  decide
end

/-- The finite base case, checked by the kernel in the four chunks above. -/
theorem finite : ∀ k : ℕ, 1 ≤ k → k ≤ 1000 → Odd k → sigma 1 (sigma 1 k - k) ≠ k := by
  intro k h1 hle ho
  by_cases hA : k ≤ 250
  · exact chunk1 k h1 hA ho
  · push Not at hA
    by_cases hB : k ≤ 500
    · exact chunk2 k (by omega) hB ho
    · push Not at hB
      by_cases hC : k ≤ 750
      · exact chunk3 k (by omega) hC ho
      · push Not at hC
        exact chunk4 k (by omega) hle ho

/-- Tail, odd non-square `k`: no solution. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → Odd k → ¬ (∃ b : ℕ, k = b ^ 2) →
    sigma 1 (sigma 1 k - k) ≠ k

/-- Tail, odd square `k`: no solution. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → Odd k → (∃ b : ℕ, k = b ^ 2) →
    sigma 1 (sigma 1 k - k) ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1.H1 := by
  intro h1 h2 k hk hodd
  by_cases hle : k ≤ 1000
  · exact finite k hk hle hodd
  · have hgt : 1000 < k := by omega
    by_cases hsq : ∃ b : ℕ, k = b ^ 2
    · exact h2 k hgt hodd hsq
    · exact h1 k hgt hodd hsq

end OMA.R_oeis_a072868_R1_H1_R1
