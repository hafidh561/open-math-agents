import OMAReductions.R_oeis_a131614_R1

/-!
# A131614, step `oeis-a131614.R1.H2` (k > 10^9), second split: the lowest 124 digits

The parent reduction `oeis-a131614.R1` proves every `k < 40000` with `k > 100` has an `8` among the
lowest 124 decimal digits of `3 ^ k`. This file moves the whole tail `k > 10 ^ 9` onto the same
124-digit test: if the lowest 124 digits of `3 ^ k` contain an `8`, the target is immediate, because
a digit at a position below `124` is a digit of `3 ^ k` (`digits_mod`). The residual statement is the
open core: no `8` among the lowest 124 digits forces an `8` higher up. The residual is split by the
parity of `k`, the four last digits of `3 ^ k` being fixed by `k mod 4` (see `per` in the parent).

* `H1` is the residual for even `k`;
* `H2` is the residual for odd `k`.

The lemma `digits_mod` and its helpers are the same three lemmas that
`proofs/oeis-a131614.R1.H2.R1.H1.lean` and `proofs/oeis-a131614.R1.H2.R1.H2.lean` use (credit
@dogaozden); they are restated here so this file is self-contained.
-/

namespace OMA.R_oeis_a131614_R1_H2_R2

/-- A digit at position `i` of `x` is a decimal digit of `x`. -/
private lemma digit_mem (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

/-- Some decimal digit of `y` equals `8`. -/
private lemma ex_digit (y : ℕ) (h : 8 ∈ Nat.digits 10 y) : ∃ j, y / 10 ^ j % 10 = 8 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp at h
    · rw [Nat.digits_def' (by norm_num) hy, List.mem_cons] at h
      rcases h with h0 | h1
      · exact ⟨0, by simpa using h0.symm⟩
      · obtain ⟨j, hj⟩ := ih (y / 10) (by omega) h1
        exact ⟨j + 1, by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hj⟩

/-- The digit at position `p` is unchanged by reduction modulo a higher power of `10`. -/
private lemma digMod (x p K : ℕ) (hp : p < K) : x % 10 ^ K / 10 ^ p % 10 = x / 10 ^ p % 10 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = p + (d + 1) := ⟨K - p - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10 ^ d))]

/-- An `8` among the lowest `K` digits of `x` is a decimal digit of `x`. -/
private lemma digits_mod (x K : ℕ) (h : 8 ∈ Nat.digits 10 (x % 10 ^ K)) : 8 ∈ Nat.digits 10 x := by
  obtain ⟨j, hj⟩ := ex_digit _ h
  have hyK : x % 10 ^ K < 10 ^ K := Nat.mod_lt _ (by positivity)
  have h8 : 8 ≤ x % 10 ^ K / 10 ^ j := by
    rw [← hj]; exact Nat.mod_le _ _
  have hjK : j < K := by
    by_contra hcon
    have hKj : K ≤ j := by omega
    have hle : 10 ^ K ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hKj
    have hzero : x % 10 ^ K / 10 ^ j = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hyK hle)
    rw [hzero] at hj
    omega
  have hxj : x / 10 ^ j % 10 = 8 := by
    rw [← digMod x j K hjK]; exact hj
  have hpos : 0 < x / 10 ^ j := by
    have h8' : 8 ≤ x / 10 ^ j := by rw [← hxj]; exact Nat.mod_le _ _
    omega
  rw [← hxj]
  exact digit_mem j x hpos

/-- The residual for even exponents: no `8` among the lowest 124 digits forces an `8` higher up. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 8 ∉ Nat.digits 10 (3 ^ k % 10 ^ 124) → k % 2 = 0 →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- The residual for odd exponents. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 8 ∉ Nat.digits 10 (3 ^ k % 10 ^ 124) → k % 2 = 1 →
  8 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a131614_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : 8 ∈ Nat.digits 10 (3 ^ k % 10 ^ 124)
  · exact digits_mod (3 ^ k) 124 h
  · have hlt : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1'
    · exact h1 k hk h h0
    · exact h2 k hk h h1'

end OMA.R_oeis_a131614_R1_H2_R2
