import OMAStatements.S_oeis_a365416

-- Reduction oeis-a365416.R2 of A365416: Numbers k such that 2*k-1 and 2*k+1 are both prime powers (A246655).
-- Credit: @hafidh561
-- Finite part + tail: every k <= 200 is settled inside this file (only k = 13 works), so the two
-- remaining steps are the tail k >= 201, split by the exponent on 2*k-1 (2 versus >= 3).

namespace OMA.R_oeis_a365416_R2

/-- Tail, `2*k-1` is a prime square. -/
def H1 : Prop :=
  ∀ k p q b : ℕ, 1 ≤ k → 201 ≤ k → p.Prime → q.Prime → 3 ≤ b →
    2 * k - 1 = p ^ 2 → 2 * k + 1 = q ^ b → False

/-- Tail, `2*k-1` is a prime power with exponent at least `3`. -/
def H2 : Prop :=
  ∀ k p a q b : ℕ, 1 ≤ k → 201 ≤ k → p.Prime → q.Prime → 3 ≤ a → 2 ≤ b →
    2 * k - 1 = p ^ a → 2 * k + 1 = q ^ b → False

/-- Two squares never differ by `2`. -/
theorem sq_add_two_ne_sq (p q : ℕ) (hp : 2 ≤ p) (h : p ^ 2 + 2 = q ^ 2) : False := by
  have hlt : p < q := by nlinarith
  have : (p + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hlt 2
  nlinarith

/-- If `p^a <= 401` with `a >= 2` and `p` prime, then `p <= 20`. -/
theorem bound_base {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h : p ^ a ≤ 401) : p ≤ 20 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpp : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega : 0 < p) ha
  have h2 : p * p ≤ 401 := by
    have h' : p ^ 2 ≤ 401 := le_trans hpp h
    simpa [pow_two] using h'
  by_contra hlt
  push_neg at hlt
  nlinarith

/-- If `p^a <= 401` with `a >= 2` and `p` prime, then `a <= 8`. -/
theorem bound_exp {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h : p ^ a ≤ 401) : a ≤ 8 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h2a : 2 ^ a ≤ 401 := le_trans (Nat.pow_le_pow_left hp2 a) h
  by_contra hlt
  push_neg at hlt
  have h9 : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
  norm_num at h9
  omega

/-- Below `401` the prime powers of exponent at least `2` are exactly those with base `< 21`
and exponent `< 9`. -/
theorem isPP_iff (n : ℕ) (hn : n ≤ 401) :
    (∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ n = p ^ a) ↔
      ∃ p ∈ Finset.range 21, ∃ a ∈ Finset.range 9, p.Prime ∧ 2 ≤ a ∧ n = p ^ a := by
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    have h1 : p ≤ 20 := bound_base hp ha (le_trans (le_of_eq rfl) hn)
    have h2 : a ≤ 8 := bound_exp hp ha (le_trans (le_of_eq rfl) hn)
    exact ⟨p, Finset.mem_range.mpr (by omega), a, Finset.mem_range.mpr (by omega), hp, ha, rfl⟩
  · rintro ⟨p, -, a, -, hp, ha, rfl⟩
    exact ⟨p, a, hp, ha, rfl⟩

set_option maxRecDepth 10000 in
theorem finite_check :
    ∀ k : Fin 201, (k : ℕ) = 13 ∨
      ¬((∃ p ∈ Finset.range 21, ∃ a ∈ Finset.range 9,
            p.Prime ∧ 2 ≤ a ∧ 2 * (k : ℕ) - 1 = p ^ a) ∧
        (∃ q ∈ Finset.range 21, ∃ b ∈ Finset.range 9,
            q.Prime ∧ 2 ≤ b ∧ 2 * (k : ℕ) + 1 = q ^ b)) := by
  decide

theorem finite (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ 200) :
    ((∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ 2 * k - 1 = p ^ a) ∧
        (∃ q b : ℕ, q.Prime ∧ 2 ≤ b ∧ 2 * k + 1 = q ^ b)) ↔ k = 13 := by
  have hle1 : 2 * k - 1 ≤ 401 := by omega
  have hle2 : 2 * k + 1 ≤ 401 := by omega
  rw [isPP_iff _ hle1, isPP_iff _ hle2]
  have hc := finite_check ⟨k, by omega⟩
  constructor
  · intro h
    exact hc.resolve_right (fun hn => hn h)
  · intro e
    subst e
    decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365416.main := by
  intro h1 h2 k hk
  constructor
  · rintro ⟨h1k, h2k⟩
    by_cases hk200 : k ≤ 200
    · exact (finite k hk hk200).mp ⟨h1k, h2k⟩
    · have hk201 : 201 ≤ k := by omega
      rcases h1k with ⟨p, a, hp, ha, he1⟩
      rcases h2k with ⟨q, b, hq, hb, he2⟩
      have hcontra : False := by
        by_cases ha2 : a = 2
        · subst ha2
          by_cases hb2 : b = 2
          · subst hb2
            exact sq_add_two_ne_sq p q hp.two_le (by omega)
          · exact h1 k p q b hk hk201 hp hq (by omega) he1 he2
        · exact h2 k p a q b hk hk201 hp hq (by omega) hb he1 he2
      exact hcontra.elim
  · rintro rfl
    exact ⟨⟨5, 2, by norm_num, by norm_num, by norm_num⟩,
           ⟨3, 3, by norm_num, by norm_num, by norm_num⟩⟩

end OMA.R_oeis_a365416_R2
