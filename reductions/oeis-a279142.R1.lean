import OMAStatements.S_oeis_a279142

/-!
# A279142: from the axis front to the recurrence

A279142 reads the horizontal axis of the two-dimensional cellular automaton
with rule 137 (Wolfram code, von Neumann neighbourhood) from the origin to the
right edge.

This reduction splits the conjecture into two statements about the axis.

`H1` is the front shift: eight stages after a stage `t`, the digit that was at
position `x` has moved to position `x + 8` (for `1 <= x <= t`, `t >= 12`).
`H2` is the low word period: the nine digits nearest the origin repeat every
six stages (for `t >= 12`).

Together they give the recurrence of the conjecture.  For `m >= 20`, shifting
the far part of the axis by `H1` and the near part by `H2` yields

  a(m) - a(m-8) = 10^(m-8) * (word(m mod 6) - org((m+4) mod 6)),

where `word r` is the nine digit word at stage `12 + r` and `org r` the origin
digit at stage `12 + r`.  Both are evaluated below by a bit-packed simulation
of the first 23 stages.  The six residues satisfy
`Z r + Z (r-1) - Z (r-3) - Z (r-4) = 0` (checked at the six residues), which
turns the difference formula into the recurrence.  The four remaining stages
16 <= n <= 23 are checked directly.  Finally the recurrence and the first
sixteen values give the generating function by power-series algebra.
-/
namespace OMA.R_oeis_a279142_R1
open OMA.S_oeis_a279142

/-- Axis front shift: after eight stages the digit at position `x` is at `x + 8`. -/
def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 12 ≤ t → 1 ≤ x → x ≤ (t : ℤ) →
  cell 137 (t + 8) (x + 8) 0 = cell 137 t x 0

/-- The nine digits nearest the origin repeat every six stages. -/
def H2 : Prop := ∀ (t : ℕ) (x : ℤ), 12 ≤ t → 0 ≤ x → x ≤ 8 →
  cell 137 (t + 6) x 0 = cell 137 t x 0

open PowerSeries

private theorem adjacent_abs (u v : ℤ) (hl : u - 1 ≤ v) (hr : v ≤ u + 1) : |u| ≤ |v| + 1 := by
  have hv := abs_le.mp (le_refl |v|)
  exact abs_le.mpr (by omega)

private theorem mirrorX (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell, neg_eq_zero]
  | succ t ih =>
    simp only [cell, show -x + 1 = -(x - 1) by omega, show -x - 1 = -(x + 1) by omega, ih]
    ac_rfl

private theorem mirrorY (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell, neg_eq_zero]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by omega, show -y - 1 = -(y + 1) by omega, ih]
    ac_rfl

private theorem outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) :
    cell 137 t x y = decide (t % 2 = 1) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    apply decide_eq_false
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    have xp := adjacent_abs x (x + 1) (by omega) (by omega)
    have xm := adjacent_abs x (x - 1) (by omega) (by omega)
    have yp := adjacent_abs y (y + 1) (by omega) (by omega)
    have ym := adjacent_abs y (y - 1) (by omega) (by omega)
    simp only [cell, ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    rcases show t % 2 = 0 ∨ t % 2 = 1 by omega with hh | hh
    · simp [hh, show (t + 1) % 2 = 1 by omega]
    · simp [hh, show (t + 1) % 2 = 0 by omega]; decide

/-- Bit-packed states of the first 24 stages: bit `25 * x + y` (x, y >= 0) is the cell
`(x, y)` (the array is symmetric because the rule and the seed are). -/
private def tab : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x0
  | 2 => 0x4000000000005
  | 3 => 0x4000000
  | 4 => 0x10000000000004000000000015
  | 5 => 0x30000030000014000000
  | 6 => 0x40000000000050000010000044000010000055
  | 7 => 0x40000000000040000010000044000000
  | 8 => 0x10000000000004000000000005000001800004400001000015d
  | 9 => 0x300000300000340000310000350000314000154000014
  | 10 => 0x400000000000500000100000040000000000040000000000440000100000541
  | 11 => 0x400000000000c00000f00000f40000f1000075800011c00045c00001c
  | 12 => 0x10000000000004000000000015000001800001400000000010500000000005440001000015d5
  | 13 => 0x3000003000001400000100003500003c40001f40000700003550003010001554000140
  | 14 => 0x4000000000005000001000004400001000005400000000004100000100005050001100004544001000005415
  | 15 => 0x4000000000004000001000004400000100005580001c40005c400005000044500010100045540001c0
  | 16 => 0x10000000000004000000000005000001800004400001000005500001100004540001100005450001100004544001100015d55
  | 17 => 0x30000030000034000031000035000031400034400030000034400031000034440030100034450031010015454001400
  | 18 => 0x400000000000500000100000040000000000040000000000040000010000055000011800045400011000054500011000445440101000541d5
  | 19 => 0x400000000000c00000f00000f40000f10000f58000f1c000f44000f01000f45000f10400f44400f0100074450011010045d54001d40
  | 20 => 0x10000000000004000000000015000001800001400000000000500000000000540000140000540000100000450000110010545000110005554401040015d415
  | 21 => 0x3000003000001400000100003500003c40003f40003f00003f50003f00003f40003f01003f45803f10401f44400701003544503000101551540141c0
  | 22 => 0x400000000000500000100000440000100000540000000000010000010000005000000000005400001c00005500001100404540001100505450111100455d44100500541555
  | 23 => 0x400000000000400000100000440000010000d58000fc4000fc4000ff0000ff5000ff1000ff5400ff04007f44001f10005f444005010044545010141045545401c000
  | _ => 0

private def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (137 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
    (f x (y + 1)).toNat + (f x (y - 1)).toNat))

private def prev (t : ℕ) (x y : ℤ) : Bool :=
  if t = 0 then decide (x = 0 ∧ y = 0)
  else if (t : ℤ) < |x| + |y| then decide (t % 2 = 1)
  else (tab t).testBit (25 * x.natAbs + y.natAbs)

private theorem cell_step (t : ℕ) : cell 137 (t + 1) = step (cell 137 t) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ (t : Fin 23) (i j : Fin 25),
    step (prev t) (i : ℤ) (j : ℤ) = prev (↑t + 1) (i : ℤ) (j : ℤ) := by
  intro t
  fin_cases t <;> decide +kernel

private theorem seed_cell_abs (t : ℕ) (x y : ℤ) : cell 137 t |x| |y| = cell 137 t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, mirrorX, mirrorY]

private theorem prev_abs (t : ℕ) (x y : ℤ) : prev t |x| |y| = prev t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [prev, abs_of_nonneg, abs_of_nonpos, hx, hy]

private theorem cell_preview (t : ℕ) (ht : t ≤ 23) : cell 137 t = prev t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    rw [← seed_cell_abs (t + 1) x y, ← prev_abs (t + 1) x y]
    by_cases h : ((t + 1 : ℕ) : ℤ) < |x| + |y|
    · rw [outside (t + 1) _ _ (by simpa only [abs_abs] using h)]
      simp only [prev, Nat.succ_ne_zero, if_false, abs_abs, h, if_true]
    · have hx : x.natAbs < 25 := by
        have he := Int.natCast_natAbs x
        have hp := abs_nonneg y
        omega
      have hy : y.natAbs < 25 := by
        have he := Int.natCast_natAbs y
        have hp := abs_nonneg x
        omega
      rw [cell_step, ih (by omega)]
      simpa only [Int.natCast_natAbs] using checked ⟨t, by omega⟩ ⟨x.natAbs, hx⟩ ⟨y.natAbs, hy⟩

private def vals : List ℤ := [1, 0, 101, 0, 10101, 0, 1010101, 0, 101110101, 10100000, 10000010101, 1110000000, 1010101110101, 10100000, 101010000010101, 1110000000, 10101010101110101, 10100000, 1010101110000010101, 10101110000000, 101010000010101110101, 1110000010100000, 10101010101010000010101, 1110000000]

set_option maxHeartbeats 2000000 in
private theorem eval_a (n : ℕ) (hn : n ≤ 23) : a n = vals.getD n 0 := by
  unfold a
  rw [cell_preview n hn]
  interval_cases n <;> decide +kernel

private theorem low_period (h2 : H2) : ∀ (n : ℕ), 18 ≤ n → ∀ k : ℕ, k ≤ 8 →
    cell 137 n k 0 = cell 137 (12 + n % 6) k 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk
    have h6 : 12 ≤ n - 6 := by omega
    have hstep := h2 (n - 6) (k : ℤ) h6 (by exact_mod_cast Nat.zero_le k)
      (by exact_mod_cast hk)
    rw [show n - 6 + 6 = n by omega] at hstep
    rw [hstep]
    by_cases h : n < 24
    · congr 1
      omega
    · rw [ih (n - 6) (by omega) (by omega) k hk]
      congr 1
      omega

private theorem org_base (h2 : H2) (n : ℕ) (hn : 12 ≤ n) :
    cell 137 n 0 0 = cell 137 (12 + n % 6) 0 0 := by
  by_cases h : n < 18
  · interval_cases n <;> rfl
  · exact low_period h2 n (by omega) 0 (by omega)

private def word (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 9, if prev (12 + r) k 0 then (10 : ℤ) ^ (8 - k) else 0

private def org (r : ℕ) : ℤ := if prev (12 + r) 0 0 then 1 else 0

private def Z (m : ℕ) : ℤ := word (m % 6) - org ((m + 4) % 6)

set_option maxHeartbeats 800000 in
private theorem zrel6 : ∀ r : ℕ, r < 6 →
    word r + word ((r + 5) % 6) - word ((r + 3) % 6) - word ((r + 2) % 6)
      - org ((r + 4) % 6) - org ((r + 9) % 6) + org ((r + 7) % 6)
      + org ((r + 6) % 6) = 0 := by
  intro r hr
  interval_cases r <;> decide +kernel

private theorem org_link (h2 : H2) (m : ℕ) (hm : 20 ≤ m) :
    (if cell 137 (m - 8) 0 0 then (1 : ℤ) else 0) = org ((m + 4) % 6) := by
  have hb := org_base h2 (m - 8) (by omega)
  have he : 12 + (m - 8) % 6 = 12 + (m + 4) % 6 := by omega
  rw [he] at hb
  simp only [org]
  rw [hb, cell_preview (12 + (m + 4) % 6) (by omega)]

private theorem diff (h1 : H1) (h2 : H2) (m : ℕ) (hm : 20 ≤ m) :
    a m - a (m - 8) = (10 : ℤ) ^ (m - 8) * Z m := by
  let f : ℕ → ℤ := fun k => if cell 137 m k 0 then (10 : ℤ) ^ (m - k) else 0
  let g : ℕ → ℤ := fun i => if cell 137 (m - 8) i 0 then (10 : ℤ) ^ ((m - 8) - i) else 0
  have ha : a m = ∑ k ∈ Finset.range (m + 1), f k := by unfold a; rfl
  have hb : a (m - 8) = ∑ i ∈ Finset.range (m - 8 + 1), g i := by unfold a; rfl
  have hsplit : (∑ k ∈ Finset.range (m + 1), f k)
      = (∑ k ∈ Finset.range 9, f k) + ∑ k ∈ Finset.range (m - 8), f (9 + k) := by
    rw [show m + 1 = 9 + (m - 8) by omega, Finset.sum_range_add]
  have hlow : (∑ k ∈ Finset.range 9, f k) = (10 : ℤ) ^ (m - 8) * word (m % 6) := by
    simp only [word]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
    have hc : cell 137 m k 0 = cell 137 (12 + m % 6) k 0 := low_period h2 m (by omega) k hk8
    have hp : cell 137 (12 + m % 6) k 0 = prev (12 + m % 6) k 0 := by
      rw [cell_preview (12 + m % 6) (by omega)]
    simp only [f, hc, hp]
    split_ifs with hcell
    · rw [show m - k = (m - 8) + (8 - k) by omega, pow_add]
    · ring
  have hhigh : (∑ k ∈ Finset.range (m - 8), f (9 + k))
      = a (m - 8) - (10 : ℤ) ^ (m - 8) * org ((m + 4) % 6) := by
    have hterm : ∀ k ∈ Finset.range (m - 8), f (9 + k) = g (k + 1) := by
      intro k hk
      have hk' : k < m - 8 := Finset.mem_range.mp hk
      have hc : cell 137 m (((9 + k : ℕ) : ℤ)) 0 = cell 137 (m - 8) (((k + 1 : ℕ) : ℤ)) 0 := by
        have h := h1 (m - 8) ((k + 1 : ℕ) : ℤ) (by omega) (by omega) (by omega)
        rw [show m - 8 + 8 = m by omega] at h
        have key : (((9 + k : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) + 8 := by push_cast; ring
        rw [key]
        exact h
      simp only [f, g]
      rw [hc]
      by_cases hcell : cell 137 (m - 8) ((k + 1 : ℕ) : ℤ) 0
      · simp only [hcell, if_true]
        congr 1
        omega
      · simp only [hcell]
        rfl
    calc (∑ k ∈ Finset.range (m - 8), f (9 + k))
        = ∑ k ∈ Finset.range (m - 8), g (k + 1) := Finset.sum_congr rfl hterm
      _ = (∑ i ∈ Finset.range (m - 7), g i) - g 0 := by
        rw [show m - 7 = (m - 8) + 1 by omega, Finset.sum_range_succ' g (m - 8)]
        ring
      _ = a (m - 8) - g 0 := by
        rw [hb, show m - 8 + 1 = m - 7 by omega]
      _ = a (m - 8) - (10 : ℤ) ^ (m - 8) * org ((m + 4) % 6) := by
        congr 2
        simp only [g]
        rw [show (m - 8) - 0 = m - 8 by omega]
        have h0 : ((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
        rw [h0]
        by_cases hcell : cell 137 (m - 8) (0 : ℤ) 0
        · have ho : org ((m + 4) % 6) = 1 := by
            rw [← org_link h2 m hm, if_pos hcell]
          rw [ho, mul_one, if_pos hcell]
        · have ho : org ((m + 4) % 6) = 0 := by
            rw [← org_link h2 m hm, if_neg hcell]
          rw [ho, mul_zero, if_neg hcell]
  rw [ha, hsplit, hlow, hhigh]
  simp only [Z]
  ring

private theorem rec_large (h1 : H1) (h2 : H2) (n : ℕ) (hn : 24 ≤ n) :
    a n = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) + a (n - 8) + 10 * a (n - 9)
      - 1000 * a (n - 11) - 10000 * a (n - 12) := by
  have d0 := diff h1 h2 n (by omega)
  have d1 := diff h1 h2 (n - 1) (by omega)
  have d3 := diff h1 h2 (n - 3) (by omega)
  have d4 := diff h1 h2 (n - 4) (by omega)
  rw [show n - 1 - 8 = n - 9 by omega] at d1
  rw [show n - 3 - 8 = n - 11 by omega] at d3
  rw [show n - 4 - 8 = n - 12 by omega] at d4
  have zr : Z n + Z (n - 1) - Z (n - 3) - Z (n - 4) = 0 := by
    have h := zrel6 (n % 6) (Nat.mod_lt _ (by norm_num))
    simp only [Z]
    rw [show (n + 4) % 6 = (n % 6 + 4) % 6 by omega,
      show (n - 1) % 6 = (n % 6 + 5) % 6 by omega,
      show (n - 3) % 6 = (n % 6 + 3) % 6 by omega,
      show (n - 4) % 6 = (n % 6 + 2) % 6 by omega,
      show (n - 1 + 4) % 6 = (n % 6 + 9) % 6 by omega,
      show (n - 3 + 4) % 6 = (n % 6 + 7) % 6 by omega,
      show (n - 4 + 4) % 6 = (n % 6 + 6) % 6 by omega]
    linarith only [h]
  have key : a n - a (n - 8) + 10 * (a (n - 1) - a (n - 9)) - 1000 * (a (n - 3) - a (n - 11))
      - 10000 * (a (n - 4) - a (n - 12)) = 0 := by
    have h : a n - a (n - 8) + 10 * (a (n - 1) - a (n - 9)) - 1000 * (a (n - 3) - a (n - 11))
        - 10000 * (a (n - 4) - a (n - 12))
        = (10 : ℤ) ^ (n - 8) * (Z n + Z (n - 1) - Z (n - 3) - Z (n - 4)) := by
      rw [d0, d1, d3, d4]
      have e1 : 10 * (10 : ℤ) ^ (n - 9) = (10 : ℤ) ^ (n - 8) := by
        rw [show n - 8 = (n - 9) + 1 by omega, pow_succ]
        ring
      have e3 : 1000 * (10 : ℤ) ^ (n - 11) = (10 : ℤ) ^ (n - 8) := by
        rw [show (1000 : ℤ) = 10 ^ 3 by norm_num,
          show n - 8 = 3 + (n - 11) by omega, pow_add]
      have e4 : 10000 * (10 : ℤ) ^ (n - 12) = (10 : ℤ) ^ (n - 8) := by
        rw [show (10000 : ℤ) = 10 ^ 4 by norm_num,
          show n - 8 = 4 + (n - 12) by omega, pow_add]
      have f1 : 10 * ((10 : ℤ) ^ (n - 9) * Z (n - 1)) = (10 : ℤ) ^ (n - 8) * Z (n - 1) := by
        rw [← mul_assoc, e1]
      have f3 : 1000 * ((10 : ℤ) ^ (n - 11) * Z (n - 3))
          = (10 : ℤ) ^ (n - 8) * Z (n - 3) := by
        rw [← mul_assoc, e3]
      have f4 : 10000 * ((10 : ℤ) ^ (n - 12) * Z (n - 4))
          = (10 : ℤ) ^ (n - 8) * Z (n - 4) := by
        rw [← mul_assoc, e4]
      rw [f1, f3, f4]
      ring
    rw [h, zr]
    ring
  linarith only [key]

set_option maxHeartbeats 2000000 in
private theorem rec_small (n : ℕ) (h1 : 16 ≤ n) (h2 : n ≤ 23) :
    a n = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) + a (n - 8) + 10 * a (n - 9)
      - 1000 * a (n - 11) - 10000 * a (n - 12) := by
  have eq (i : ℕ) (h : i ≤ 23) : a i = vals.getD i 0 := eval_a i h
  simp (disch := omega) only [eq]
  interval_cases n <;> decide +kernel

private theorem rec_all (h1 : H1) (h2 : H2) (n : ℕ) (hn : 16 ≤ n) :
    (a n : ℚ) = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) + a (n - 8)
      + 10 * a (n - 9) - 1000 * a (n - 11) - 10000 * a (n - 12) := by
  have h : a n = -10 * a (n - 1) + 1000 * a (n - 3) + 10000 * a (n - 4) + a (n - 8)
      + 10 * a (n - 9) - 1000 * a (n - 11) - 10000 * a (n - 12) := by
    by_cases hlt : n ≤ 23
    · exact rec_small n hn hlt
    · exact rec_large h1 h2 n (by omega)
  exact_mod_cast h

private theorem gf
    (rec : ∀ n : ℕ, 16 ≤ n → (a n : ℚ) = -10 * a (n - 1) + 1000 * a (n - 3)
      + 10000 * a (n - 4) + a (n - 8) + 10 * a (n - 9) - 1000 * a (n - 11)
      - 10000 * a (n - 12)) :
    PowerSeries.mk (fun n => (a n : ℚ)) * (10000 * X ^ 12 + 1000 * X ^ 11 - 10 * X ^ 9 - X ^ 8
      - 10000 * X ^ 4 - 1000 * X ^ 3 + 10 * X + 1 : PowerSeries ℚ)
      = -11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13 + 100000 * X ^ 12
      + 11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6 + 10 * X ^ 5 + 101 * X ^ 4
      + 10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have den : F * (10000 * X ^ 12 + 1000 * X ^ 11 - 10 * X ^ 9 - X ^ 8 - 10000 * X ^ 4
      - 1000 * X ^ 3 + 10 * X + 1 : PowerSeries ℚ)
      = C 10000 * (F * X ^ 12) + C 1000 * (F * X ^ 11) - C 10 * (F * X ^ 9) - (F * X ^ 8)
        - C 10000 * (F * X ^ 4) - C 1000 * (F * X ^ 3) + C 10 * (F * X ^ 1) + F := by
    simp only [map_ofNat, pow_one]
    ring
  have num : (-11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13
      + 100000 * X ^ 12 + 11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6
      + 10 * X ^ 5 + 101 * X ^ 4 + 10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ)
      = C (-11100000000000) * X ^ 15 - C 100000000000 * X ^ 14 + C 11100000 * X ^ 13
        + C 100000 * X ^ 12 + C 11100000 * X ^ 9 + C 100100 * X ^ 8 + C 10 * X ^ 7
        + C 101 * X ^ 6 + C 10 * X ^ 5 + C 101 * X ^ 4 + C 10 * X ^ 3 + C 101 * X ^ 2
        + C 10 * X ^ 1 + C 1 := by
    simp only [map_neg, map_ofNat, map_one, pow_one]
  change F * _ = _
  rw [den, num]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, F, coeff_mk]
  by_cases hn : n < 16
  · interval_cases n <;> simp (disch := omega) only [eval_a] <;> norm_num [vals, List.getD]
  · have hr := rec n (by omega)
    simp (disch := omega) only [if_pos, if_neg, sub_zero, add_zero] at *
    linarith only [hr]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279142.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro n hn
    exact rec_all h1 h2 n hn
  · exact gf (fun n hn => rec_all h1 h2 n hn)

end OMA.R_oeis_a279142_R1
