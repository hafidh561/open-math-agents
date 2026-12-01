import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H1.R1.H1
-- Credit: @hafidh561

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1

/-- A square is `0`, `1` or `4` modulo eight. -/
private lemma sq_mod_eight (a : Nat) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := Nat.pow_mod a 2 8
  rw [h]
  have ha : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases a % 8 <;> norm_num

/-- An even power of a natural number is `0` or `1` modulo eight. -/
private lemma pow_mod_eight_of_even {a x : Nat} (hx : 2 ∣ x) (hx4 : 4 ≤ x) :
    a ^ x % 8 = 0 ∨ a ^ x % 8 = 1 := by
  obtain ⟨m, rfl⟩ := hx
  have hm : 2 ≤ m := by omega
  have h2 : a ^ (2 * m) = (a ^ 2) ^ m := Nat.pow_mul a 2 m
  rw [h2]
  have hmod : (a ^ 2) ^ m % 8 = (a ^ 2 % 8) ^ m % 8 := Nat.pow_mod (a ^ 2) m 8
  rw [hmod]
  rcases sq_mod_eight a with h | h | h
  · rw [h]
    rw [Nat.zero_pow (by omega : 0 < m)]
    left; norm_num
  · rw [h]; norm_num
  · rw [h]
    left
    have hd : 8 ∣ 4 ^ m := by
      have e : 4 ^ m = 2 ^ (2 * m) := by
        rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
      rw [e]
      have h8 : (8 : Nat) = 2 ^ 3 := by norm_num
      rw [h8]
      exact pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd hd

/-- A power that is divisible by eight has an even base. -/
private lemma even_of_pow_mod_eight_zero {a x : Nat} (_hx : 0 < x) (h : a ^ x % 8 = 0) :
    2 ∣ a := by
  by_contra h2
  have hodd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) h2
    · exact h1
  have h1 : a ^ x % 2 = 1 := by
    rw [Nat.pow_mod a x 2, hodd]
    simp
  have h0 : a ^ x % 2 = 0 := by
    have hd : 2 ∣ a ^ x := dvd_trans (by norm_num : 2 ∣ 8) (Nat.dvd_of_mod_eq_zero h)
    exact Nat.mod_eq_zero_of_dvd hd
  omega

/-- If the right-hand base is even and both left exponents are even, the equation fails. -/
private lemma not_both_even {a b c x y z : Nat} (hcop : Nat.Coprime a b)
    (hx2 : 2 ∣ x) (hy2 : 2 ∣ y) (hx4 : 4 ≤ x) (hy4 : 4 ≤ y)
    (h2c : 2 ∣ c) (hz : 2 < z) : a ^ x + b ^ y ≠ c ^ z := by
  intro he
  have hcz : c ^ z % 8 = 0 := by
    have hd : 8 ∣ c ^ z := by
      have h2z : 2 ^ z ∣ c ^ z := pow_dvd_pow_of_dvd h2c z
      have h8 : (8 : Nat) = 2 ^ 3 := by norm_num
      rw [h8]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) h2z
    exact Nat.mod_eq_zero_of_dvd hd
  have hsum : (a ^ x + b ^ y) % 8 = 0 := by rw [he]; exact hcz
  rw [Nat.add_mod] at hsum
  have ha := pow_mod_eight_of_even (a := a) hx2 hx4
  have hb := pow_mod_eight_of_even (a := b) hy2 hy4
  have hnotboth : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨h1, h2⟩
    have hdvd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
    rw [hcop] at hdvd
    have hone := Nat.dvd_one.mp hdvd
    omega
  rcases ha with h1 | h1
  · rcases hb with h2 | h2
    · rw [h1, h2] at hsum
      norm_num at hsum
      exact hnotboth ⟨even_of_pow_mod_eight_zero (by omega) h1,
        even_of_pow_mod_eight_zero (by omega) h2⟩
    · rw [h1, h2] at hsum
      norm_num at hsum
  · rcases hb with h2 | h2
    · rw [h1, h2] at hsum
      norm_num at hsum
    · rw [h1, h2] at hsum
      norm_num at hsum

/-- The case where the right-hand base is odd. -/
def H1 : Prop :=
  ∀ {a b c x y z p q : Nat}, 0 < a → 0 < b → 0 < c →
    2 < x → 2 < y → 2 < z → Nat.Coprime a b →
    (¬ ∃ j : Nat, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : Nat, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c → ¬ 2 ∣ c → a ^ x + b ^ y ≠ c ^ z

/-- The case where the right-hand base is even and at least one left exponent is odd. -/
def H2 : Prop :=
  ∀ {a b c x y z p q : Nat}, 0 < a → 0 < b → 0 < c →
    2 < x → 2 < y → 2 < z → Nat.Coprime a b →
    (¬ ∃ j : Nat, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : Nat, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c → 2 ∣ c → ¬ (2 ∣ x ∧ 2 ∣ y) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 a b c x y z p q ha hb hc hx hy hz hcop hna hnb hp hq hpq hpc hqc
  by_cases h2c : 2 ∣ c
  · by_cases hxy : 2 ∣ x ∧ 2 ∣ y
    · exact not_both_even hcop hxy.1 hxy.2 (by omega) (by omega) h2c hz
    · exact h2 ha hb hc hx hy hz hcop hna hnb hp hq hpq hpc hqc h2c hxy
  · exact h1 ha hb hc hx hy hz hcop hna hnb hp hq hpq hpc hqc h2c

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
