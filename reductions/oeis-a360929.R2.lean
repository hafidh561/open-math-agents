import OMAStatements.S_oeis_a360929

-- Reduction oeis-a360929.R2 of A360929: Odd numbers which cannot be expressed as p + q*(q+1)
-- where p and q are primes.
-- Credit: @hafidh561
--
-- `1446377` is not representable, and this is proved here by computation: `q * (q + 1) <= 1446375`
-- bounds `q <= 1202`, and `interval_cases` together with `norm_num` (trial division) refutes the
-- primality of `1446377 - q * (q + 1)` for every prime `q` in that range.
-- What remains is the infinite upper bound, split into the three residue classes of `n` modulo 3.

namespace OMA.R_oeis_a360929_R2

open OMA.S_oeis_a360929

/-- Every odd `n > 1446377` with `n % 3 = 0` is representable as `p + q * (q + 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1446377 < n → n % 3 = 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * (q + 1)

/-- Every odd `n > 1446377` with `n % 3 = 1` is representable as `p + q * (q + 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1446377 < n → n % 3 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * (q + 1)

/-- Every odd `n > 1446377` with `n % 3 = 2` is representable as `p + q * (q + 1)`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1446377 < n → n % 3 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * (q + 1)

/-- `1446377` is not representable: a finite computation over `q <= 1202`. -/
lemma base_not_representable : ¬ Representable 1446377 := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpv : p = 1446377 - q * (q + 1) := by omega
  subst hpv
  have hq2 : 2 ≤ q := hq.two_le
  have hqle : q ≤ 1202 := by nlinarith
  interval_cases q <;> first | (norm_num at hq; done) | norm_num at hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a360929.main := by
  intro h1 h2 h3
  refine ⟨⟨⟨723188, by norm_num⟩, base_not_representable⟩, ?_⟩
  rintro n ⟨hodd, hnr⟩
  by_contra hle
  push_neg at hle
  have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by norm_num : 0 < 3)
    omega
  rcases hn3 with h | h | h
  · exact hnr (h1 n hodd hle h)
  · exact hnr (h2 n hodd hle h)
  · exact hnr (h3 n hodd hle h)

end OMA.R_oeis_a360929_R2
