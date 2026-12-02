import OMAStatements.S_oeis_a217482

-- Reduction oeis-a217482.R2 of A217482: Quarter-square tetrahedrals: a(n) = k*(k - 1)*(k - 2)/6, k = A002620(n).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
With `m = n + 1` and `k = j + 2` the equation `(3/2) * tetra n + 2 = 2 ^ j` is the same as
`m ^ 3 - m + 8 = 2 ^ k` (`to_nat` below).  `tetra n > 84` forces `n ≥ 8`, i.e. `m ≥ 9`.

This reduction splits the remaining `m ≥ 9` by the parity of `m`:

* the finite range `9 ≤ m ≤ 25` is settled in this file by a kernel computation (`fin_check`);
* `H1` is the even branch `m ≥ 10` (only `m = 8` solves an even case: the 2-adic valuation
  forces `m = 8v` with `v` odd, and then `v (8v - 1)(8v + 1) = (2 ^ h - 1)(2 ^ h + 1)`;
  the coprime factors are all smaller than both `2 ^ h ± 1`, which forces `v = 1`);
* `H2` is the odd branch `m ≥ 26` (there `A = (m-1)/2`, `B = (m+1)/2`, `m` are pairwise
  coprime and `(u-1)(u+1) = A B m / 2` with `u = 2 ^ ((k-3)/2)`; `u ± 1` exceed all of
  `A, B, m`, so each is built from at least two of them, and the finitely many resulting
  shapes each give a quadratic with no square discriminant).

Both `H1` and `H2` are infinite but strictly more special than the target (a parity class plus
a small lower bound).  Every hypothesis is used in `main`.
-/

namespace OMA.R_oeis_a217482_R2

/-- The even branch: no solution `m ^ 3 - m + 8 = 2 ^ k` with even `m ≥ 10`. -/
def H1 : Prop := ∀ m k : ℕ, 10 ≤ m → m % 2 = 0 → m ^ 3 - m + 8 ≠ 2 ^ k

/-- The odd branch: no solution `m ^ 3 - m + 8 = 2 ^ k` with odd `m ≥ 26`. -/
def H2 : Prop := ∀ m k : ℕ, 26 ≤ m → m % 2 = 1 → m ^ 3 - m + 8 ≠ 2 ^ k

lemma polymod (M n c : ℕ) :
    (n * (n + 1) * (n + 2) + c) % M = ((n % M) * ((n % M) + 1) * ((n % M) + 2) + c) % M := by
  have h : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
  exact ((h.mul (h.add_right 1)).mul (h.add_right 2)).add_right c

lemma six_dvd (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  apply Nat.dvd_of_mod_eq_zero
  have e := polymod 6 n 0
  simp only [add_zero] at e
  rw [e]
  have key : ∀ r : ℕ, r < 6 → r * (r + 1) * (r + 2) % 6 = 0 := by decide
  exact key _ (Nat.mod_lt _ (by norm_num))

/-- The integer form of the equation. -/
lemma to_nat (n j : ℕ)
    (h : (3 / 2 : ℚ) * (OMA.S_oeis_a217482.tetra n : ℚ) + 2 = 2 ^ j) :
    n * (n + 1) * (n + 2) + 8 = 2 ^ (j + 2) := by
  have hT : 6 * OMA.S_oeis_a217482.tetra n = n * (n + 1) * (n + 2) :=
    Nat.mul_div_cancel' (six_dvd n)
  have h2 : (3 * OMA.S_oeis_a217482.tetra n + 4 : ℚ) = 2 * 2 ^ j := by linarith
  have h3 : 3 * OMA.S_oeis_a217482.tetra n + 4 = 2 * 2 ^ j := by exact_mod_cast h2
  rw [pow_add, ← hT, show (2 : ℕ) ^ 2 = 4 by norm_num]
  generalize OMA.S_oeis_a217482.tetra n = T at h3 ⊢
  generalize 2 ^ j = Q at h3 ⊢
  omega

/-- `n (n + 1) (n + 2) = m ^ 3 - m` for `m = n + 1`. -/
lemma shift_eq (n : ℕ) : n * (n + 1) * (n + 2) = (n + 1) ^ 3 - (n + 1) := by
  have h : (n + 1) ^ 3 = n * (n + 1) * (n + 2) + (n + 1) := by ring
  omega

/-- The finite range `9 ≤ m ≤ 25`, `k ≤ 13`: no power of two. -/
lemma fin_check : ∀ m : Fin 26, ∀ k : Fin 14, 9 ≤ (m : ℕ) → (m : ℕ) ^ 3 - m + 8 ≠ 2 ^ (k : ℕ) := by
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217482.main := by
  intro h1 h2 n h84 j h
  have e := to_nat n j h
  rw [shift_eq] at e
  have hn8 : 8 ≤ n := by
    by_contra hc
    rw [not_le] at hc
    have h1 : n ≤ 7 := by omega
    have h2 : n + 1 ≤ 8 := by omega
    have h3 : n + 2 ≤ 9 := by omega
    have hb : n * (n + 1) * (n + 2) ≤ 7 * 8 * 9 := by gcongr <;> omega
    have ht : OMA.S_oeis_a217482.tetra n ≤ 84 := by
      unfold OMA.S_oeis_a217482.tetra
      have hd : n * (n + 1) * (n + 2) / 6 ≤ 504 / 6 := Nat.div_le_div_right hb
      norm_num at hd ⊢
      exact hd
    omega
  by_cases hle : n + 1 ≤ 25
  · have hb : (n + 1) ^ 3 - (n + 1) + 8 ≤ 15608 := by
      rw [← shift_eq n]
      have h4' : n * (n + 1) * (n + 2) ≤ 24 * 25 * 26 := by
        have h2' : n + 1 ≤ 25 := by omega
        have h3' : n + 2 ≤ 26 := by omega
        gcongr <;> omega
      norm_num at h4' ⊢
      omega
    have h2k : 2 ^ (j + 2) ≤ 15608 := by rw [← e]; exact hb
    have hk : j + 2 ≤ 13 := by
      by_contra hc
      rw [not_le] at hc
      have h16 : 2 ^ 14 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h16
      omega
    have hm9 : 9 ≤ n + 1 := by omega
    have hk14 : j + 2 < 14 := by omega
    have hm26 : n + 1 < 26 := by omega
    exact fin_check ⟨n + 1, hm26⟩ ⟨j + 2, hk14⟩ hm9 e
  · rw [not_le] at hle
    by_cases hpar : (n + 1) % 2 = 0
    · exact h1 (n + 1) (j + 2) (by omega) hpar e
    · have hodd : (n + 1) % 2 = 1 := by omega
      exact h2 (n + 1) (j + 2) (by omega) hodd e

end OMA.R_oeis_a217482_R2
