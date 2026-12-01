import OMAStatements.S_oeis_a332018

-- Reduction oeis-a332018.R2 of A332018: a(n) = A038502(A000265(n)) if n is even or n == 0 (mod 3), a(n) = A038502(A000265(5*n + 1)) otherwise.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A332018: strong induction plus a residue-class split of the descent step

The map `a` is `removeTwoThree` on multiples of `2` or `3`, and
`removeTwoThree (5 * n + 1)` otherwise. The target is eventual periodicity of every
positive orbit. As in the Collatz decomposition, this follows from *descent*: for every
`n > 1` some positive iterate `a^[k] n` is strictly smaller than `n`. Indeed, strong
induction on `n` then transfers eventual periodicity from the smaller value back along
the finite prefix (and `a 1 = 1`, so `1` is already periodic).

The descent step is split by residue class. For `n > 1` coprime to `6`, writing
`5n+1 = 2^s * 3^t * m`, one has `a n < n` iff `5 + 1/n < 2^s * 3^t`. Since `5 + 1/n < 6`,
this holds whenever `2^s * 3^t >= 6`, and a short congruence computation shows that the
only exceptions are

* `s = 1, t = 0`, which is exactly `n ≡ 5 (mod 12)`, and
* `s = 2, t = 0`, which is exactly `n ≡ 23 (mod 24)`.

So `H1` is the one-step descent statement outside those two classes (it also covers
even `n` and multiples of `3`, where `a n ≤ n/2` respectively `a n ≤ n/3`), while `H2`
and `H3` are the multi-step descent statements inside the two exceptional classes.
-/

namespace OMA.R_oeis_a332018_R2

open OMA.S_oeis_a332018

/-- One-step descent for every `n > 1` outside the two exceptional residue classes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 12 ≠ 5 → n % 24 ≠ 23 → a^[1] n < n

/-- Multi-step descent for the exceptional class `n ≡ 5 (mod 12)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 12 = 5 → ∃ k : ℕ, 0 < k ∧ a^[k] n < n

/-- Multi-step descent for the exceptional class `n ≡ 23 (mod 24)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 24 = 23 → ∃ k : ℕ, 0 < k ∧ a^[k] n < n

lemma removeTwoThree_pos {n : ℕ} (hn : 0 < n) : 0 < removeTwoThree n := by
  unfold removeTwoThree
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n) (3 ^ padicValNat 3 n) := by
    have : Nat.Coprime (2 : ℕ) 3 := by decide
    simpa using this.pow (padicValNat 2 n) (padicValNat 3 n)
  have hdvd : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop pow_padicValNat_dvd pow_padicValNat_dvd
  exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero (by positivity))

lemma a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  unfold a
  split_ifs with h
  · exact removeTwoThree_pos hn
  · exact removeTwoThree_pos (by positivity)

lemma iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < a^[k] n := by
  induction k generalizing n with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (a_pos hn)

lemma padicValNat_two_six : padicValNat 2 6 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat_base (by norm_num)]
  have h0 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  simp [h0]

lemma padicValNat_three_six : padicValNat 3 6 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h : (6 : ℕ) = 3 * 2 := by norm_num
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat_base (by norm_num)]
  have h0 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  simp [h0]

lemma a_one : a 1 = 1 := by
  unfold a removeTwoThree
  norm_num [padicValNat_two_six, padicValNat_three_six]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a332018.main := by
  intro h1 h2 h3 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with hgt | hle
    · have hdesc : ∃ k : ℕ, 0 < k ∧ a^[k] n < n := by
        by_cases h12 : n % 12 = 5
        · exact h2 n hgt h12
        · by_cases h24 : n % 24 = 23
          · exact h3 n hgt h24
          · exact ⟨1, Nat.one_pos, h1 n hgt h12 h24⟩
      obtain ⟨k, hk, hlt⟩ := hdesc
      have hpos : 0 < a^[k] n := iterate_pos hn k
      obtain ⟨k', m', hm', heq⟩ := ih (a^[k] n) hlt hpos
      refine ⟨k + k', m', hm', ?_⟩
      have hL : a^[(k + k') + m'] n = a^[k' + m'] (a^[k] n) := by
        rw [show (k + k') + m' = (k' + m') + k by ring]
        rw [Function.iterate_add_apply]
      have hR : a^[k + k'] n = a^[k'] (a^[k] n) := by
        rw [show k + k' = k' + k by ring]
        rw [Function.iterate_add_apply]
      rw [hL, hR, heq]
    · have hn1 : n = 1 := by omega
      subst hn1
      exact ⟨0, 1, Nat.one_pos, by simp [a_one]⟩

end OMA.R_oeis_a332018_R2
