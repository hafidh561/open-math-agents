import OMAStatements.S_oeis_a338489

-- Reduction oeis-a338489.R2 of A338489: factorial numbers that are triangular.
-- Credit: @hafidh561
--
-- Split at N = 600.  The finitely many cases n <= 600 are settled here by kernel
-- computation: `finite` checks, for every n <= 600 with 8*n!+1 a perfect square,
-- that n is one of 0, 1, 3, 5.  What remains is the tail n > 600, additionally
-- split by the parity of n: H1 (even n) and H2 (odd n).

namespace OMA.R_oeis_a338489_R2

/-- Tail, even `n`: for `n > 600` even, `n!` is not triangular. -/
def H1 : Prop := ∀ n : ℕ, 600 < n → Even n → ¬ ∃ k : ℕ, n.factorial = k * (k + 1) / 2

/-- Tail, odd `n`: for `n > 600` odd, `n!` is not triangular. -/
def H2 : Prop := ∀ n : ℕ, 600 < n → Odd n → ¬ ∃ k : ℕ, n.factorial = k * (k + 1) / 2

/-- A triangular factorial makes `8 * n! + 1` a perfect square. -/
lemma tri_of_witness (n k : ℕ) (h : n.factorial = k * (k + 1) / 2) :
    ((Nat.sqrt (8 * n.factorial + 1)) ^ 2 == 8 * n.factorial + 1) = true := by
  have he : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have hd : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel he
  have h2 : k * (k + 1) = 2 * n.factorial := by omega
  have hx : 8 * n.factorial + 1 = (2 * k + 1) ^ 2 := by nlinarith [h2]
  simp only [hx, Nat.sqrt_eq', beq_iff_eq]

/-- All cases `n <= 600` are checked by the kernel. -/
lemma finite :
    ∀ n : Fin 601,
      ((Nat.sqrt (8 * (n : ℕ).factorial + 1)) ^ 2 == 8 * (n : ℕ).factorial + 1) = true →
        (n : ℕ) = 0 ∨ (n : ℕ) = 1 ∨ (n : ℕ) = 3 ∨ (n : ℕ) = 5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338489.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨k, hk⟩
    have ht := tri_of_witness n k hk
    by_cases hn : n ≤ 600
    · exact finite ⟨n, by omega⟩ ht
    · push_neg at hn
      rcases Nat.even_or_odd n with he | ho
      · exact absurd ⟨k, hk⟩ (h1 n hn he)
      · exact absurd ⟨k, hk⟩ (h2 n hn ho)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by norm_num [Nat.factorial]⟩
    · exact ⟨1, by norm_num [Nat.factorial]⟩
    · exact ⟨3, by norm_num [Nat.factorial]⟩
    · exact ⟨15, by norm_num [Nat.factorial]⟩

end OMA.R_oeis_a338489_R2
