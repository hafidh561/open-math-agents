import OMAStatements.S_oeis_a113604

-- Reduction oeis-a113604.R2 of A113604 (first prime reached by iterating
-- n ↦ n + sum of decimal digits of n).
-- Credit: @hafidh561
--
-- Split at N = 1000. The finitely many n <= 1000 are settled here by kernel
-- computation: `finite` exhibits, for every n <= 1000 not divisible by 3, a
-- step k < 20 with f^[k] n prime (checked by `decide`). What remains is the
-- tail n > 1000, split by the residue of n modulo 3 (classes 1 and 2; class 0
-- already satisfies the conclusion 3 | n).

namespace OMA.R_oeis_a113604_R2

open OMA.S_oeis_a113604

/-- Tail, class 1 mod 3: for `n > 1000` with `n ≡ 1 (mod 3)`, no iterate of `f` is prime. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n % 3 = 1 → ¬ vanishes n

/-- Tail, class 2 mod 3: for `n > 1000` with `n ≡ 2 (mod 3)`, no iterate of `f` is prime. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → n % 3 = 2 → ¬ vanishes n

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
private lemma finite :
    ∀ n : Fin 1001, ¬ 3 ∣ (n : ℕ) → ∃ k : Fin 20, ((f^[k.val]) (n : ℕ)).Prime := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113604.main := by
  intro h1 h2 n hn hv
  by_cases hN : n ≤ 1000
  · by_cases hd : 3 ∣ n
    · exact hd
    · obtain ⟨k, hk⟩ := finite ⟨n, by omega⟩ hd
      exact absurd hk (hv k.val)
  · have hN : 1000 < n := Nat.lt_of_not_le hN
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1' | h2'
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact absurd hv (h1 n hN h1')
    · exact absurd hv (h2 n hN h2')

end OMA.R_oeis_a113604_R2
