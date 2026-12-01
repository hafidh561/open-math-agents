import OMAStatements.S_oeis_a243958

-- Reduction oeis-a243958.R2 of A243958: Primes of the form 2*n^2+86*n+41.
-- Credit: @hafidh561
--
-- Split of the conjecture `∀ n ≥ 1, (f n).Prime → f n ≠ 521 → ¬(2 ^ f n - 1).Prime`
-- into a proved part and one hypothesis:
--  * finite range `1 ≤ n ≤ 12`: proved by an explicit prime divisor of `2 ^ f n - 1`
--    (9511 for n = 3, 6857 for n = 8, 867577 for n = 9, 36871 for n = 11, 8167 for n = 12;
--    for the other n ≤ 12 the value `f n` is composite, and n = 5 is the excluded 521);
--  * the three infinite classes `n ≡ 1 (mod 3)`, `n ≡ 7 (mod 19)`, `n ≡ 25 (mod 31)`:
--    in each of them `f n` is divisible by 3, 19, 31 respectively, so `f n` is composite
--    and the hypothesis `(f n).Prime` is impossible;
--  * H1, H2: the remaining tail `n > 12` with `n ≡ 0` and `n ≡ 2 (mod 3)` respectively
--    (the `n ≡ 1 (mod 3)` tail is already proved impossible in this file).
-- Each residue class is proved here in full (the divisibility holds for every n, no bound),
-- so only the tail remains open.

namespace OMA.R_oeis_a243958_R2

open OMA.S_oeis_a243958 (f)

theorem f_ge (n : ℕ) (hn : 1 ≤ n) : 129 ≤ f n := by
  unfold f
  nlinarith [sq_nonneg (n : ℤ), hn]

theorem three_dvd {n : ℕ} (h : n % 3 = 1) : 3 ∣ f n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
  refine ⟨6 * k ^ 2 + 90 * k + 43, ?_⟩
  unfold f
  ring

theorem nineteen_dvd {n : ℕ} (h : n % 19 = 7) : 19 ∣ f n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 19 * k + 7 := ⟨n / 19, by omega⟩
  refine ⟨38 * k ^ 2 + 114 * k + 39, ?_⟩
  unfold f
  ring

theorem thirtyone_dvd {n : ℕ} (h : n % 31 = 25) : 31 ∣ f n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 31 * k + 25 := ⟨n / 31, by omega⟩
  refine ⟨62 * k ^ 2 + 186 * k + 111, ?_⟩
  unfold f
  ring

theorem not_prime_of_dvd {m d : ℕ} (hd : d ∣ m) (h1 : d ≠ 1) (h2 : m ≠ d) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h
  · exact h1 h
  · exact h2 h.symm

theorem lt_two_pow_sub_one {p d k : ℕ} (hd : d < 2 ^ k) (hp : k + 1 ≤ p) : d < 2 ^ p - 1 := by
  have hk : 0 < 2 ^ k := pow_pos (by norm_num) k
  have h1 : 2 ^ k * 2 ≤ 2 ^ p := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hp
  have hle : 2 ^ k ≤ 2 ^ p - 1 := by omega
  exact lt_of_lt_of_le hd hle

set_option maxRecDepth 10000 in
theorem small (n : ℕ) (hn : 1 ≤ n) (h12 : n ≤ 12) (hp : (f n).Prime) (hne : f n ≠ 521) :
    ¬ (2 ^ f n - 1).Prime := by
  interval_cases n
  · exact absurd hp (by norm_num [f])
  · exact absurd hp (by norm_num [f])
  · intro h
    exact not_prime_of_dvd (m := 2 ^ f 3 - 1) (d := 9511)
      (by rw [Nat.dvd_iff_mod_eq_zero]; decide)
      (by norm_num)
      (by have := lt_two_pow_sub_one (p := f 3) (d := 9511) (k := 14) (by norm_num) (by norm_num [f]); omega) h
  · exact absurd hp (by norm_num [f])
  · exact absurd (by norm_num [f] : f 5 = 521) hne
  · exact absurd hp (by norm_num [f])
  · exact absurd hp (by norm_num [f])
  · intro h
    exact not_prime_of_dvd (m := 2 ^ f 8 - 1) (d := 6857)
      (by rw [Nat.dvd_iff_mod_eq_zero]; decide)
      (by norm_num)
      (by have := lt_two_pow_sub_one (p := f 8) (d := 6857) (k := 14) (by norm_num) (by norm_num [f]); omega) h
  · intro h
    exact not_prime_of_dvd (m := 2 ^ f 9 - 1) (d := 867577)
      (by rw [Nat.dvd_iff_mod_eq_zero]; decide)
      (by norm_num)
      (by have := lt_two_pow_sub_one (p := f 9) (d := 867577) (k := 20) (by norm_num) (by norm_num [f]); omega) h
  · exact absurd hp (by norm_num [f])
  · intro h
    exact not_prime_of_dvd (m := 2 ^ f 11 - 1) (d := 36871)
      (by rw [Nat.dvd_iff_mod_eq_zero]; decide)
      (by norm_num)
      (by have := lt_two_pow_sub_one (p := f 11) (d := 36871) (k := 16) (by norm_num) (by norm_num [f]); omega) h
  · intro h
    exact not_prime_of_dvd (m := 2 ^ f 12 - 1) (d := 8167)
      (by rw [Nat.dvd_iff_mod_eq_zero]; decide)
      (by norm_num)
      (by have := lt_two_pow_sub_one (p := f 12) (d := 8167) (k := 14) (by norm_num) (by norm_num [f]); omega) h

def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n % 3 = 0 →
    (f n).Prime → f n ≠ 521 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 12 < n → n % 3 = 2 →
    (f n).Prime → f n ≠ 521 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243958.main := by
  intro h1 h2 n hn hp hne
  by_cases hsmall : n ≤ 12
  · exact small n hn hsmall hp hne
  push Not at hsmall
  by_cases h3 : n % 3 = 1
  · exact absurd hp (not_prime_of_dvd (three_dvd h3) (by norm_num)
      (by have := f_ge n hn; omega))
  by_cases h19 : n % 19 = 7
  · exact absurd hp (not_prime_of_dvd (nineteen_dvd h19) (by norm_num)
      (by have := f_ge n hn; omega))
  by_cases h31 : n % 31 = 25
  · exact absurd hp (not_prime_of_dvd (thirtyone_dvd h31) (by norm_num)
      (by have := f_ge n hn; omega))
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hcases : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hcases with h0 | htwo
  · exact h1 n hsmall h0 hp hne
  · exact h2 n hsmall htwo hp hne

end OMA.R_oeis_a243958_R2
