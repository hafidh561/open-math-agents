import OMAStatements.S_oeis_a306400

-- Reduction oeis-a306400.R2 of A306400: For the n-th prime p of the form 6k-1, a(n) is the first prime q for which (p+q^2-1, p+q^2+1) is a twin prime pair.
-- Credit: @hafidh561
-- The finite range `p < 1000` is discharged by computation inside this file: for each of the 86
-- primes `p ≡ 5 (mod 6)` below 1000 an explicit witness `q` is given.  The infinite tail is split
-- by `p % 12 ∈ {5, 11}` (the two classes of primes `≡ 5 (mod 6)`).

namespace OMA.R_oeis_a306400_R2

/-- Every prime `p ≡ 5 (mod 6)` below `1000` has an explicit witness `q`. -/
private lemma small (p : ℕ) (hp : p < 1000) (hprime : Nat.Prime p) (h6 : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hklt : k < 166 := by omega
  rw [hk] at hprime ⊢
  clear hp h6 hk
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 6 = 5 → 1000 ≤ p → p % 12 = 5 →
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 6 = 5 → 1000 ≤ p → p % 12 = 11 →
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306400.main := by
  intro h1 h2 p hp h6
  by_cases hlt : p < 1000
  · exact small p hlt hp h6
  · have h12 : p % 12 = 5 ∨ p % 12 = 11 := by omega
    rcases h12 with h | h
    · exact h1 p hp h6 (by omega) h
    · exact h2 p hp h6 (by omega) h

end OMA.R_oeis_a306400_R2
