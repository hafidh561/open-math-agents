import OMAStatements.S_oeis_a396869

-- Reduction oeis-a396869.R1 of A396869: a(n) = 4*q - floor(2*sqrt(q))^2, where q = A246655(n).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A396869 (Jianing Song): for every `d ≡ 0, 3, 4 (mod 8)` the equation `x^2 + d = 4 p^n`
has only finitely many solutions with `p ≥ 3` prime and `n ≥ 3` odd.

The case `d = 0` is proved outright here: `x^2 = 4 p^n` forces `x = 2u` and `u^2 = p^n`,
but a square is never an odd power of a prime (repeat: `p ∣ u`, cancel `p^2`, descend).

The remaining cases split along the lines of the literature quoted in the OEIS entry:
`H1` is the case `d ≡ 0 (mod 4)`, `d > 0` (Muriefah et al., small `d ≡ 0 mod 4`;
general `d` by Schinzel–Tijdeman), and `H2` is the case `d ≡ 3 (mod 8)` (Luca et al.).
The values `d ≡ 4 (mod 8)` are positive multiples of `4` and go to `H1`; `d ≡ 3 (mod 8)`
is exactly the other residue class of the target.
-/

namespace OMA.R_oeis_a396869_R1

open OMA.S_oeis_a396869

/-- A square is never an odd power of a prime. -/
private theorem no_sq_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, Odd n → ¬ ∃ u : ℕ, u ^ 2 = p ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnodd hex
    obtain ⟨u, hu⟩ := hex
    have hn1 : 1 ≤ n := by obtain ⟨k, hk⟩ := hnodd; omega
    have hpu : p ∣ u := by
      apply hp.dvd_of_dvd_pow
      rw [hu]
      exact dvd_pow_self p (by omega)
    obtain ⟨v, rfl⟩ := hpu
    rw [mul_pow] at hu
    rcases Nat.eq_or_lt_of_le hn1 with h1 | h2
    · have hn : n = 1 := h1.symm
      subst hn
      simp only [pow_one] at hu
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos ⟨v ^ 2, hu.symm⟩
      have hle' : p * p ≤ p * 1 := by simpa [pow_two] using hle
      have hple : p ≤ 1 := Nat.le_of_mul_le_mul_left hle' hp.pos
      have := hp.two_le
      omega
    · have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hnodd; omega
      have hpow : p ^ 2 * p ^ (n - 2) = p ^ n := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [← hpow] at hu
      have hcancel : v ^ 2 = p ^ (n - 2) :=
        Nat.mul_left_cancel (pow_pos hp.pos 2) hu
      have hodd : Odd (n - 2) := by
        obtain ⟨k, hk⟩ := hnodd
        exact ⟨k - 1, by omega⟩
      exact ih (n - 2) (by omega) hodd ⟨v, hcancel⟩

/-- For `d = 0` the solution set is empty: `x^2 = 4 p^n` with `n` odd is impossible. -/
private theorem finite_zero :
    Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
      s.1 ^ 2 + ((0 : ℕ) : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2} := by
  refine Set.finite_empty.subset ?_
  rintro ⟨x, p, n⟩ ⟨hp, _hp3, _hn3, hodd, hx⟩
  simp only [Nat.cast_zero, add_zero] at hx
  have hx2 : x ^ 2 = (2 : ℤ) ^ 2 * (p : ℤ) ^ n := by
    rw [hx]; norm_num
  have h2dvd : (2 : ℤ) ∣ x := by
    have h4 : (2 : ℤ) ^ 2 ∣ x ^ 2 := ⟨(p : ℤ) ^ n, by rw [hx2]⟩
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨2, by norm_num⟩
    exact Int.prime_two.dvd_of_dvd_pow (h2.trans h4)
  obtain ⟨y, rfl⟩ := h2dvd
  have hy : y ^ 2 = (p : ℤ) ^ n := by
    have h : (2 : ℤ) ^ 2 * y ^ 2 = (2 : ℤ) ^ 2 * (p : ℤ) ^ n := by
      rw [← hx2]; ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by simpa using h)
  have hy3 : y.natAbs ^ 2 = p ^ n := by
    have h := congrArg Int.natAbs hy
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using h
  exact no_sq_prime_pow p hp n hodd ⟨y.natAbs, hy3⟩

/-- The `d ≡ 0 (mod 4)` case of the conjecture, for positive `d`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d % 4 = 0 →
    Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
      s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2}

/-- The `d ≡ 3 (mod 8)` case of the conjecture. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 8 = 3 →
    Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
      s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396869.main := by
  intro h1 h2 d hd
  rcases hd with h | h | h
  · by_cases h0 : d = 0
    · subst h0
      simpa using finite_zero
    · exact h1 d (Nat.pos_of_ne_zero h0) (by omega)
  · exact h2 d h
  · exact h1 d (by omega) (by omega)

end OMA.R_oeis_a396869_R1
