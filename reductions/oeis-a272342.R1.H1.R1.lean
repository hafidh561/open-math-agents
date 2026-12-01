import OMAReductions.R_oeis_a272342_R1
import Mathlib.Tactic

-- Reduction oeis-a272342.R1.H1.R1 of step oeis-a272342.R1.H1
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a272342_R1_H1_R1

/-- The remaining `R1.H1` case with lowest gap `b = 1`. -/
def H1 : Prop := ∀ y b c t : ℕ,
  Odd y → 0 < b → b < c → c < 3 * t → 2 * t + b + 2 ≤ c → b + 3 ≤ t →
  y ≠ 2 ^ t + 1 → b = 1 → y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t) → False

/-- The remaining `R1.H1` case with lowest gap `2 ≤ b`. -/
def H2 : Prop := ∀ y b c t : ℕ,
  Odd y → 0 < b → b < c → c < 3 * t → 2 * t + b + 2 ≤ c → b + 3 ≤ t →
  y ≠ 2 ^ t + 1 → 2 ≤ b → y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t) → False

-- Case y = 2^t + 1 of R1.H1 is impossible (would force b = t, contradicting b+3 <= t).
lemma no_shift_one (y b c t : ℕ) (hb : 0 < b) (hbc : b < c) (hct : c < 3 * t)
    (hbt : b + 3 ≤ t) (heq : y ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t))
    (hy : y = 2 ^ t + 1) : False := by
  have ht3 : 3 ≤ t := by omega
  have hp : (2 : ℕ) ^ (3 * t) = (2 ^ t) ^ 3 := by rw [← pow_mul]; congr 1; omega
  have hexp : (2 ^ t + 1) ^ 3 = (2 ^ t) ^ 3 + 3 * (2 ^ t) ^ 2 + 3 * 2 ^ t + 1 := by ring
  have h1 : (2 ^ t + 1) ^ 3 = 1 + 2 ^ b + 2 ^ c + 2 ^ (3 * t) := by rw [← hy]; exact heq
  rw [hexp, hp] at h1
  have h2 : 3 * (2 ^ t) ^ 2 + 3 * 2 ^ t = 2 ^ b + 2 ^ c := by omega
  have hLHS : 3 * (2 ^ t) ^ 2 + 3 * 2 ^ t = 2 ^ t * (3 * 2 ^ t + 3) := by ring
  have hKodd : Odd (3 * 2 ^ t + 3) := by
    have h1odd : Odd (2 ^ t + 1) := by
      simpa [add_comm] using odd_one.add_even (even_two.pow_of_ne_zero (by omega : t ≠ 0))
    have h3odd : Odd 3 := ⟨1, by norm_num⟩
    have := h3odd.mul h1odd
    simpa [mul_add, mul_one] using this
  have hK'odd : Odd (2 ^ (c - b) + 1) := by
    simpa [add_comm] using odd_one.add_even (even_two.pow_of_ne_zero (by omega : c - b ≠ 0))
  have h3 : 2 ^ t * (3 * 2 ^ t + 3) = 2 ^ b * (2 ^ (c - b) + 1) := by
    have e : 2 ^ b * (2 ^ (c - b) + 1) = 2 ^ b + 2 ^ c := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hbc)]
      omega
    rw [e, ← h2, hLHS]
  have ht : (2:ℕ) ^ t = 2 ^ b * 2 ^ (t - b) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : b ≤ t)]
  have h4 : 2 ^ (t - b) * (3 * 2 ^ t + 3) = 2 ^ (c - b) + 1 := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ b)
    calc 2 ^ b * (2 ^ (t - b) * (3 * 2 ^ t + 3))
        = (2 ^ b * 2 ^ (t - b)) * (3 * 2 ^ t + 3) := by rw [mul_assoc]
      _ = 2 ^ t * (3 * 2 ^ t + 3) := by rw [← ht]
      _ = 2 ^ b * (2 ^ (c - b) + 1) := h3
  have hev : Even (2 ^ (t - b) * (3 * 2 ^ t + 3)) :=
    Even.mul_right (even_two.pow_of_ne_zero (by omega : t - b ≠ 0)) _
  rw [h4] at hev
  exact (Nat.not_even_iff_odd.mpr hK'odd) hev

theorem main : H1 → H2 → OMA.R_oeis_a272342_R1.H1 := by
  intro h1 h2 y b c t hy hb hbc hct hgap hbt heq
  by_cases h : y = 2 ^ t + 1
  · exact no_shift_one y b c t hb hbc hct hbt heq h
  · by_cases hb1 : b = 1
    · exact h1 y b c t hy hb hbc hct hgap hbt h hb1 heq
    · exact h2 y b c t hy hb hbc hct hgap hbt h (by omega) heq

end OMA.R_oeis_a272342_R1_H1_R1
