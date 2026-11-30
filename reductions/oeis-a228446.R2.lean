import OMAStatements.S_oeis_a228446

/-!
Reduction of Sun's conjecture 1.4 (A228446) at the bound 1000.

The conjecture says that every odd `2*n+1` with `n >= 2` is a prime plus a
positive pronic number `x*(x+1)`.  We prove the range `2 <= n <= 1000` by
exhaustive search inside Lean (this is exactly the range of the OEIS b-file),
and leave the behaviour above 1000 as two hypotheses, split by the parity of
`n`.

`a228446 n` is Mathlib-free: it is `Nat.find` of the witness predicate, so the
finite check is done on the raw predicate `Nat.Prime p ∧ 2*n+1 = p + x*(x+1)`
(with the primality certificate `Nat.minFac p = p`, which the kernel evaluates
cheaply, bridged to `Nat.Prime` by `Nat.prime_def_minFac`).
-/

namespace OMA.R_oeis_a228446_R2

open OMA.S_oeis_a228446

/-- Tail with `2*n+1 ≡ 1 (mod 3)`: every such `n > 1000` has a prime witness. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → (2*n+1) % 3 = 1 → a228446 n ≠ 0

/-- Tail with `2*n+1 ≢ 1 (mod 3)`: every such `n > 1000` has a prime witness. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → (2*n+1) % 3 ≠ 1 → a228446 n ≠ 0

/- Exhaustive check for `2 <= n <= 1000`: there is `x > 0` with
`x*(x+1) <= 2*n+1` and `2*n+1 - x*(x+1)` certified prime by `Nat.minFac`. -/
set_option maxHeartbeats 2000000 in
lemma bounded_check : ∀ n : ℕ, 2 ≤ n → n ≤ 1000 → ∃ x : Fin (n+1), 0 < (x:ℕ) ∧
    (x:ℕ)*((x:ℕ)+1) ≤ 2*n+1 ∧
    2 ≤ 2*n+1 - (x:ℕ)*((x:ℕ)+1) ∧
    (2*n+1 - (x:ℕ)*((x:ℕ)+1)).minFac = 2*n+1 - (x:ℕ)*((x:ℕ)+1) := by
  intro n h2 hN
  interval_cases n <;> decide +kernel

/-- The finite range of the conjecture, `2 <= n <= 1000`. -/
lemma finite_range (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 1000) : ∃ p, goodPrime n p := by
  obtain ⟨x, hx, hle, hp2, hfac⟩ := bounded_check n h2 hN
  refine ⟨2*n+1 - (x:ℕ)*((x:ℕ)+1), Nat.prime_def_minFac.mpr ⟨hp2, hfac⟩, (x:ℕ), hx, ?_⟩
  exact (Nat.sub_add_cancel hle).symm

/-- Consequently `a228446 n` is nonzero on the finite range. -/
lemma finite_n (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 1000) : a228446 n ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := finite_range n h2 hN
  have hex : ∃ p, goodPrime n p := ⟨p, hp⟩
  unfold a228446
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1.ne_zero

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228446.main := by
  intro h1 h2 n hn2
  by_cases h : (2*n+1) % 3 = 1
  · by_cases hN : n ≤ 1000
    · exact finite_n n hn2 hN
    · exact h1 n (by omega) h
  · by_cases hN : n ≤ 1000
    · exact finite_n n hn2 hN
    · exact h2 n (by omega) h

end OMA.R_oeis_a228446_R2
