import OMAStatements.S_oeis_a354971

-- Reduction oeis-a354971.R1 of A354971: a(1)=1, a(2)=0; for n > 2, a(n) is the number of times a(n - 1 - a(n-1)) has appeared in the sequence.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A354971: every positive integer eventually appears

`main` asks whether every `m ≥ 1` occurs as a value of the sequence.  The difference at step
`n` is only that the look-back index `n - 1 - a (n-1)` is sampled at an irregular time, so no
monotonicity is available; the infinite tail is left as the two hypotheses below.

What is proved here: every `1 ≤ m ≤ 40` occurs, with an explicit index of first occurrence for
each `m`, checked by the kernel (`decide +kernel` computes `pre` at each of those indices).  The
witness `w m` is the first index `n` with `a n = m`.

The remaining cases `m > 40` are split by the parity of `m` into `H1` (even) and `H2` (odd).
-/

namespace OMA.R_oeis_a354971_R1

open OMA.S_oeis_a354971

/-- `w m` is an index `n` with `a n = m`, for `1 ≤ m ≤ 40`. -/
private def w : ℕ → ℕ
  | 1 => 1
  | 2 => 34
  | 3 => 5
  | 4 => 33
  | 5 => 8
  | 6 => 15
  | 7 => 22
  | 8 => 28
  | 9 => 25
  | 10 => 35
  | 11 => 42
  | 12 => 54
  | 13 => 75
  | 14 => 111
  | 15 => 154
  | 16 => 139
  | 17 => 134
  | 18 => 180
  | 19 => 159
  | 20 => 145
  | 21 => 324
  | 22 => 208
  | 23 => 313
  | 24 => 307
  | 25 => 291
  | 26 => 299
  | 27 => 302
  | 28 => 453
  | 29 => 340
  | 30 => 378
  | 31 => 484
  | 32 => 353
  | 33 => 403
  | 34 => 412
  | 35 => 366
  | 36 => 488
  | 37 => 465
  | 38 => 522
  | 39 => 751
  | 40 => 576
  | _ => 0

/-- Every even `m > 40` occurs in the sequence. -/
def H1 : Prop := ∀ m : ℕ, 40 < m → Even m → ∃ n : ℕ, a n = m

/-- Every odd `m > 40` occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 40 < m → Odd m → ∃ n : ℕ, a n = m

-- the finite part: each `1 <= m <= 40` occurs, at the index `w m` (checked by the kernel)
set_option maxRecDepth 4000 in
theorem fin : ∀ i : Fin 40, a (w (i.1 + 1)) = i.1 + 1 := by decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354971.main := by
  intro h1 h2 m hm
  by_cases h40 : m ≤ 40
  · have hi : m - 1 < 40 := by omega
    have h := fin ⟨m - 1, hi⟩
    rw [show m - 1 + 1 = m by omega] at h
    exact ⟨w m, h⟩
  · have h41 : 40 < m := by omega
    rcases Nat.even_or_odd m with he | ho
    · exact h1 m h41 he
    · exact h2 m h41 ho

end OMA.R_oeis_a354971_R1
