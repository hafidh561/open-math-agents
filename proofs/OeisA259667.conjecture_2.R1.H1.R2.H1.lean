import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


private lemma aux (d r j : ℕ) (hd4 : d ≤ 4) (hj : 3 ^ 15 ≤ j) (h : j % 81 = r)
    (hv : 4 ^ r % 243 / 3 ^ d % 3 = 2) : 2 ∈ Nat.digits 3 (4 ^ j) := by
  have ht : 4 ^ j % 243 = 4 ^ r % 243 := by
    rw [show j = 81 * (j / 81) + r by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
  generalize 4 ^ j = x at ht
  have hd : x / 3 ^ d % 3 = 2 := by interval_cases d <;> omega
  have hpos : 0 < x / 3 ^ d := Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hd; norm_num at hd)
  have := OMA.P89A259667.digit d x hpos
  rwa [hd] at this

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j hj _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact aux 1 2 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 3 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 5 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 6 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 7 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 8 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 9 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 11 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 14 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 15 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 16 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 17 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 18 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 19 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 20 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 21 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 22 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 23 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 24 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 25 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 26 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 29 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 30 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 32 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 33 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 34 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 35 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 38 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 41 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 42 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 43 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 44 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 45 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 46 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 47 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 49 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 50 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 51 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 52 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 53 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 54 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 55 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 56 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 57 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 58 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 59 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 60 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 61 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 62 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 64 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 65 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 66 j (by norm_num) hj h (by decide +kernel)
  · exact aux 4 67 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 68 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 69 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 70 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 71 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 72 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 73 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 74 j (by norm_num) hj h (by decide +kernel)
  · exact aux 3 76 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 77 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 78 j (by norm_num) hj h (by decide +kernel)
  · exact aux 2 79 j (by norm_num) hj h (by decide +kernel)
  · exact aux 1 80 j (by norm_num) hj h (by decide +kernel)
