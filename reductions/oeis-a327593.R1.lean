import OMAStatements.S_oeis_a327593
import Mathlib

/-!
Reduction of OEIS A327593: `m` is a base-`2^e` repdigit (`e ≥ 2`, `2^e < m`) for every `m` in the
range of the two conjectures of the entry.

Conjecture 1 quantifies over all Wieferich primes `p` (`p^2 ∣ 2^(p-1) - 1`); conjecture 2 over all
`k ≥ 1` with `2^k ≡ 1 (mod (k+1)^2)`, i.e. over `k = n - 1` where `n` is a Wieferich number. Only two
Wieferich primes are known, 1093 and 3511, so the only cases the kernel can decide are the small ones.

The split is at the bound 3511 (the largest known Wieferich prime):

* the finite part `p ≤ 3511` / `k ≤ 3511` is proved here outright: the kernel checks that the only
  solutions are `p = 1093, 3511` and `k = 1092, 3510`, and exhibits the repdigit representations
  `1092 = 444` in base 16 and `3510 = 6666` in base 8;
* `H1` is the first conjecture above the computed bound (`p > 3511`);
* `H2` is the second conjecture above the computed bound (`k > 3511`).

Both residual hypotheses are open: `H1` is the statement for Wieferich primes beyond the known ones
(no Wieferich prime below `2^64` is known besides 1093 and 3511), and `H2` is a statement about
Wieferich numbers `n = k + 1 > 3512`. Note that every prime divisor of a Wieferich number must itself be
a Wieferich prime (if `p ∣ n` and `p` is not Wieferich then `ord_{p^2}(2) = p * ord_p(2) ∣ n - 1`,
impossible since `p ∣ n`), so `H2` is really a statement about products of unknown Wieferich primes.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a327593_R1

open OMA.S_oeis_a327593

/-- The first conjecture for Wieferich primes above the kernel-checked bound 3511. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] → 3511 < p → InSeq (p - 1)

/-- The second conjecture above the kernel-checked bound 3511. -/
def H2 : Prop := ∀ k : ℕ, 3511 < k → 2 ^ k ≡ 1 [MOD (k + 1) ^ 2] → InSeq k

/-- The only `p` in `[2, 3511]` with `2^(p-1) ≡ 1 (mod p^2)` are 1093 and 3511. -/
lemma finite_p : ∀ p ∈ Finset.Icc 2 3511, 2 ^ (p - 1) % p ^ 2 = 1 → p = 1093 ∨ p = 3511 := by
  decide +kernel

/-- The only `k` in `[1, 3511]` with `2^k ≡ 1 (mod (k+1)^2)` are 1092 and 3510. -/
lemma finite_k : ∀ k ∈ Finset.Icc 1 3511, 2 ^ k % (k + 1) ^ 2 = 1 → k = 1092 ∨ k = 3510 := by
  decide +kernel

/-- `1092 = 444` in base `16 = 2^4`. -/
lemma inSeq_1092 : InSeq 1092 := ⟨4, by norm_num, by norm_num, ⟨4, by decide +kernel⟩⟩

/-- `3510 = 6666` in base `8 = 2^3`. -/
lemma inSeq_3510 : InSeq 3510 := ⟨3, by norm_num, by norm_num, ⟨6, by decide +kernel⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327593.main := by
  intro h1 h2
  constructor
  · intro p hp hmod
    by_cases hle : p ≤ 3511
    · have hpp : 2 ^ (p - 1) % p ^ 2 = 1 := by
        have h := hmod
        rw [Nat.ModEq] at h
        have h1 : 1 % p ^ 2 = 1 := Nat.mod_eq_of_lt (by nlinarith [hp.two_le])
        simpa [h1] using h
      rcases finite_p p (by simp [hle, hp.two_le]) hpp with rfl | rfl
      · exact inSeq_1092
      · exact inSeq_3510
    · exact h1 p hp hmod (by omega)
  · intro k hk hmod
    by_cases hle : k ≤ 3511
    · have hkk : 2 ^ k % (k + 1) ^ 2 = 1 := by
        have h := hmod
        rw [Nat.ModEq] at h
        have h1 : 1 % (k + 1) ^ 2 = 1 := Nat.mod_eq_of_lt (by nlinarith [hk])
        simpa [h1] using h
      rcases finite_k k (by simp [hle, hk]) hkk with rfl | rfl
      · exact inSeq_1092
      · exact inSeq_3510
    · exact h2 k (by omega) hmod

end OMA.R_oeis_a327593_R1
