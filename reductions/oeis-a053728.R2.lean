import OMAStatements.S_oeis_a053728
import Mathlib

/-!
Reduction oeis-a053728.R2 of A053728: every prime p > 7 is the aliquot sum of some n.

Same route as R1 (Israel's remark in the entry): if q, r are distinct primes then the aliquot
sum of q * r is q + r + 1, so a representation p - 1 = q + r with distinct primes gives p.

What is new here: the finitely many primes p <= 300 are discharged inside this file, by a kernel
computation that finds, for each such prime, a pair of distinct primes q, r with q + r = p - 1
(the pair is then turned into the witness q * r by the lemma `aliquot_mul`). Only the tail
p >= 301 is left to the hypotheses, and the tail is split by the residue of p - 1 modulo 4.
Each hypothesis is therefore strictly weaker than R1's H1.
-/

namespace OMA.R_oeis_a053728_R2

open OMA.S_oeis_a053728

/-- Distinct binary Goldbach for even m ≡ 0 (mod 4), m ≥ 300. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 300 ≤ m → m % 4 = 0 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = m

/-- Distinct binary Goldbach for even m ≡ 2 (mod 4), m ≥ 300. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 300 ≤ m → m % 4 = 2 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = m

lemma aliquot_mul (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    aliquotSum (q * r) = q + r + 1 := by
  unfold OMA.S_oeis_a053728.aliquotSum
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q * r)
  have hc : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hne
  rw [Nat.Coprime.sum_divisors_mul hc] at h
  simp only [Nat.Prime.sum_divisors hq, Nat.Prime.sum_divisors hr] at h
  have e : (q + 1) * (r + 1) = q * r + (q + r + 1) := by ring
  linarith

-- For every prime p at most 300 there is a pair of distinct primes summing to p - 1.
-- This is a finite kernel check; the pairs are not needed explicitly.
set_option maxRecDepth 1000000 in
lemma goldbach_small :
    ∀ p ∈ Finset.range 301, Nat.Prime p → 7 < p →
      ∃ q ∈ Finset.range 301,
        q.Prime ∧ (p - 1 - q).Prime ∧ q ≠ p - 1 - q ∧ q + (p - 1 - q) = p - 1 := by
  decide

/-- Every prime p with 7 < p and p ≤ 300 is an aliquot sum. -/
lemma small (p : ℕ) (h300 : p ≤ 300) (hp : p.Prime) (h7 : 7 < p) :
    ∃ n : ℕ, 1 ≤ n ∧ aliquotSum n = p := by
  have hmem : p ∈ Finset.range 301 := Finset.mem_range.mpr (by omega)
  obtain ⟨q, -, hq, hr, hne, hs⟩ := goldbach_small p hmem hp h7
  exact ⟨q * (p - 1 - q), Nat.mul_pos hq.pos hr.pos,
    by rw [aliquot_mul q (p - 1 - q) hq hr hne]; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053728.main := by
  intro h1 h2 p hp h7
  by_cases h300 : p ≤ 300
  · exact small p h300 hp h7
  · have hp301 : 301 ≤ p := by omega
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    have hev : Even (p - 1) := ⟨t, by omega⟩
    have hm : 300 ≤ p - 1 := by omega
    have hmod : (p - 1) % 4 = 0 ∨ (p - 1) % 4 = 2 := by omega
    obtain ⟨q, r, hq, hr, hne, hsum⟩ :
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = p - 1 := by
      rcases hmod with hm0 | hm2
      · exact h1 (p - 1) hev hm hm0
      · exact h2 (p - 1) hev hm hm2
    exact ⟨q * r, Nat.mul_pos hq.pos hr.pos,
      by rw [aliquot_mul q r hq hr hne]; omega⟩

end OMA.R_oeis_a053728_R2
