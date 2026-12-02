import OMAStatements.S_oeis_a388012

-- Reduction oeis-a388012.R2 of A388012: Numbers k such that sigma(k)/k >= 5/3.
-- Credit: @hafidh561
--
-- The target claims there is no `k >= 1` with `3 * sigma 1 k = 5 * k`.
-- This reduction proves the finite range `k <= 1000` outright (only multiples of `3` need checking,
-- by `three_dvd`), and leaves the tail as two hypotheses split by the parity of `k`.
-- Everything below `1000` is checked by the kernel, nothing is assumed about it.

namespace OMA.R_oeis_a388012_R2

open ArithmeticFunction

/-- Any solution is divisible by 3: `3 * sigma 1 k = 5 * k` gives `3 | 5 * k`. -/
theorem three_dvd {k : ℕ} (h : 3 * ArithmeticFunction.sigma 1 k = 5 * k) : 3 ∣ k := by
  have h3 : 3 ∣ 5 * k := ⟨ArithmeticFunction.sigma 1 k, h.symm⟩
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3 with h5 | hk
  · norm_num at h5
  · exact hk

/-- The finite part: no multiple of 3 below 1001 has abundancy exactly 5/3. -/
theorem finite :
    ∀ k ∈ (Finset.Icc 1 1000).filter (fun k => 3 ∣ k),
      3 * ArithmeticFunction.sigma 1 k ≠ 5 * k := by
  decide +kernel

/-- Tail, even `k`. -/
def H1 : Prop := ∀ k : ℕ, 1000 < k → 3 ∣ k → k % 2 = 0 →
    3 * ArithmeticFunction.sigma 1 k ≠ 5 * k

/-- Tail, odd `k`. -/
def H2 : Prop := ∀ k : ℕ, 1000 < k → 3 ∣ k → k % 2 = 1 →
    3 * ArithmeticFunction.sigma 1 k ≠ 5 * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388012.main := by
  intro h1 h2
  rintro ⟨k, hk1, hk⟩
  have h3 := three_dvd hk
  by_cases hkK : k ≤ 1000
  · exact finite k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, h3⟩) hk
  · have hgt : 1000 < k := by omega
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact h1 k hgt h3 h hk
    · exact h2 k hgt h3 h hk

end OMA.R_oeis_a388012_R2
