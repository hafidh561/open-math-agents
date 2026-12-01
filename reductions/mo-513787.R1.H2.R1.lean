import OMAReductions.R_mo_513787_R1

-- Reduction mo-513787.R1.H2.R1 of step mo-513787.R1.H2
-- Credit: @hafidh561

namespace OMA.R_mo_513787_R1_H2_R1

/-- The single value t = 128205 makes all of 1 + 4(i+1)t, i < 8, prime. -/
private lemma base : ∀ l : ℕ, l ≤ 8 → ∃ t : ℕ, 0 < t ∧ ∀ i < l, (1 + 4 * (i + 1) * t).Prime := by
  intro l hl
  refine ⟨128205, by norm_num, ?_⟩
  intro i hi
  have h8 : i < 8 := by omega
  interval_cases i <;> norm_num

def H1 : Prop :=
  ∀ m : ℕ, 4 < m → ∃ t : ℕ, 0 < t ∧ ∀ i < 2 * m, (1 + 4 * (i + 1) * t).Prime

def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ t : ℕ, 0 < t ∧ ∀ i < 2 * m + 1, (1 + 4 * (i + 1) * t).Prime

theorem main : H1 → H2 → OMA.R_mo_513787_R1.H2 := by
  intro h1 h2 l
  by_cases hl : l ≤ 8
  · exact base l hl
  · have hl8 : 8 < l := by omega
    rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm4 : 4 < m := by omega
      simpa [hm, two_mul] using h1 m hm4
    · have hm4 : 4 ≤ m := by omega
      simpa [hm] using h2 m hm4

end OMA.R_mo_513787_R1_H2_R1
