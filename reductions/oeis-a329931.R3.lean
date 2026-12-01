import OMAStatements.S_oeis_a329931
import Mathlib

-- Reduction oeis-a329931.R3 of A329931: Reversal of base-n digits of largest prime < n^3.
-- Credit: @hafidh561
--
-- Since `P n < n^3` and `P n >= n^2` for `n >= 4`, `P n` has exactly three base-`n` digits,
-- say `d0, d1, d2` with `d2 = P n / (n*n)` the leading digit and `d0 = P n % n` the last one.
-- Then `a n = d0*n^2 + d1*n + d2` and `P n = d2*n^2 + d1*n + d0`, so the middle digit cancels
-- and the conjecture is exactly `d0 < d2`.  Two independent ingredients remain:
--
-- H1 the leading digit of `P n` is `n-1`: equivalently a prime lies in `((n-1)n^2, n^3)`.
--    This is true; it is a stronger form of known prime-gap results (gaps below `n^3` are
--    eventually `O(n^{3*0.525}) = O(n^1.575) << n^2` by Baker--Harman--Pintz, and the remaining
--    finite range is checked numerically).  Mathlib has no prime-gap theorem of this kind.
--
-- H2 the last digit of `P n` is never `n-1`, i.e. `prevprime(n^3)` is never `-1` modulo `n`.
--    This is the genuine remaining difficulty: a bad prime would have to be `n^3 - 1 - k*n`
--    with `0 <= k <= n-2` and be the largest prime below `n^3`.
--
-- Counterexample search (outside Lean): the conjecture holds for every 4 <= n <= 5000.

namespace OMA.R_oeis_a329931_R3

open OMA.S_oeis_a329931

/-- The leading base-`n` digit of `P n` is `n - 1`; equivalently `(n-1)*n^2 <= P n < n^3`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → P n / (n * n) = n - 1

/-- The last base-`n` digit of `P n` is not `n - 1`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → P n % n ≠ n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329931.main := by
  intro h1 h2 n hn
  have hn2 : 2 ≤ n := by omega
  have hgt : 1 < n := by omega
  have h1n : P n / (n * n) = n - 1 := h1 n hn
  have hlow : (n - 1) * (n * n) ≤ P n := by
    simpa only [h1n] using Nat.div_mul_le_self (P n) (n * n)
  have hle_n : n ≤ P n := by
    have h1' : 1 ≤ n - 1 := by omega
    have h2' : n ≤ n * n := by nlinarith [hn2]
    have ha : n ≤ (n - 1) * n := by
      calc n = 1 * n := by ring
        _ ≤ (n - 1) * n := Nat.mul_le_mul_right n h1'
    have hb : (n - 1) * n ≤ (n - 1) * (n * n) := Nat.mul_le_mul_left _ h2'
    exact le_trans ha (le_trans hb hlow)
  have hpos_nn : 0 < n * n := by positivity
  have hPlt : P n < n ^ 3 := by
    have h : P n / (n * n) < n := by rw [h1n]; omega
    have h2' := (Nat.div_lt_iff_lt_mul hpos_nn).mp h
    nlinarith
  have hpn : P n / n ≠ 0 := by
    have : 0 < P n / n := Nat.div_pos hle_n (by omega)
    omega
  have hpnn : (P n / n) / n ≠ 0 := by
    rw [Nat.div_div_eq_div_mul, h1n]
    omega
  -- the three base-`n` digits of `P n`, least significant first
  have hdig : Nat.digits n (P n) = [P n % n, (P n / n) % n, n - 1] := by
    rw [Nat.digits_eq_cons_digits_div hgt (by omega)]
    rw [Nat.digits_eq_cons_digits_div hgt hpn]
    rw [Nat.div_div_eq_div_mul, h1n]
    rw [Nat.digits_of_lt n (n - 1) (by omega) (by omega)]
  set d0 := P n % n with hd0
  set d1 := (P n / n) % n with hd1
  have hdig' : Nat.digits n (P n) = [d0, d1, n - 1] := hdig
  have hrev : (Nat.digits n (P n)).reverse = [n - 1, d1, d0] := by
    rw [hdig']; rfl
  have hd0lt : d0 < n - 1 := by
    have h2n := h2 n hn
    rw [← hd0] at h2n
    have hlt : P n % n < n := Nat.mod_lt _ (by omega)
    rw [← hd0] at hlt
    omega
  rw [a]
  rw [hrev]
  have hP : P n = d0 + n * d1 + (n * n) * (n - 1) := by
    have h := Nat.ofDigits_digits n (P n)
    rw [hdig'] at h
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at h
    rw [← h]
    ring
  rw [hP]
  have hid : Nat.ofDigits n [n - 1, d1, d0] = (n - 1) + n * d1 + (n * n) * d0 := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  rw [hid]
  nlinarith [hd0lt, hn2, Nat.zero_le d0]

end OMA.R_oeis_a329931_R3
