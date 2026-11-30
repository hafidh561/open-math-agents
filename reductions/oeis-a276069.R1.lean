import OMAStatements.S_oeis_a276069

/-!
Reduction oeis-a276069.R1 of A276069 (zero terms of A276034).

The conjecture `ZeroIndices = S` splits into

* `H2`: the finite range `n <= 958`; proved COMPLETELY in this file (`lemma fin`): explicit
  decompositions `p + q = 2*n` for every `n <= 958` outside `S`, and a complete check of the
  115 elements of A274987 below 1917 (`lemma memL`) excluding a decomposition for the 17
  elements of `S`;
* `H1`: the residual infinite tail `n > 958`, the Goldbach-type statement that no further
  zero term occurs.

After this file only the infinite tail `H1` remains.
-/

namespace OMA.R_oeis_a276069_R1

open OMA.S_oeis_a276069


private def mem17 (n : ℕ) : Prop :=
  n = 1 ∨
  n = 2 ∨
  n = 16 ∨
  n = 26 ∨
  n = 64 ∨
  n = 97 ∨
  n = 107 ∨
  n = 122 ∨
  n = 146 ∨
  n = 167 ∨
  n = 194 ∨
  n = 391 ∨
  n = 451 ∨
  n = 496 ∨
  n = 707 ∨
  n = 856 ∨
  n = 958

private lemma set_mem (n : ℕ) : n ∈ ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ) ↔ mem17 n := by
  simp [mem17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Every A274987 prime at most 1916 appears in the explicit list below (case check). -/
private lemma memL (p : ℕ) (hp : p ≤ 1916) (h2 : 2 ≤ p) (h : inA274987 p) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 23 ∨ p = 31 ∨ p = 37 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 101 ∨ p = 103 ∨ p = 109 ∨ p = 127 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 173 ∨ p = 179 ∨ p = 193 ∨ p = 223 ∨ p = 229 ∨ p = 257 ∨ p = 263 ∨ p = 293 ∨ p = 307 ∨ p = 313 ∨ p = 337 ∨ p = 347 ∨ p = 349 ∨ p = 359 ∨ p = 367 ∨ p = 389 ∨ p = 397 ∨ p = 409 ∨ p = 419 ∨ p = 439 ∨ p = 449 ∨ p = 461 ∨ p = 467 ∨ p = 487 ∨ p = 491 ∨ p = 521 ∨ p = 547 ∨ p = 571 ∨ p = 577 ∨ p = 599 ∨ p = 601 ∨ p = 619 ∨ p = 631 ∨ p = 647 ∨ p = 661 ∨ p = 701 ∨ p = 719 ∨ p = 739 ∨ p = 757 ∨ p = 797 ∨ p = 811 ∨ p = 827 ∨ p = 839 ∨ p = 857 ∨ p = 859 ∨ p = 881 ∨ p = 887 ∨ p = 911 ∨ p = 937 ∨ p = 967 ∨ p = 971 ∨ p = 991 ∨ p = 997 ∨ p = 1009 ∨ p = 1019 ∨ p = 1039 ∨ p = 1049 ∨ p = 1061 ∨ p = 1069 ∨ p = 1091 ∨ p = 1103 ∨ p = 1117 ∨ p = 1123 ∨ p = 1153 ∨ p = 1171 ∨ p = 1187 ∨ p = 1193 ∨ p = 1237 ∨ p = 1291 ∨ p = 1307 ∨ p = 1373 ∨ p = 1447 ∨ p = 1471 ∨ p = 1487 ∨ p = 1523 ∨ p = 1531 ∨ p = 1571 ∨ p = 1583 ∨ p = 1597 ∨ p = 1607 ∨ p = 1621 ∨ p = 1663 ∨ p = 1667 ∨ p = 1697 ∨ p = 1741 ∨ p = 1753 ∨ p = 1783 ∨ p = 1823 ∨ p = 1831 ∨ p = 1871 ∨ p = 1901 ∨ p = 1907 := by
  interval_cases p <;> (first | (exfalso; norm_num [inA274987, Nat.log, Nat.Prime] at h <;> assumption) | norm_num)

private lemma nd1 : ¬ HasDecomposition 1 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd2 : ¬ HasDecomposition 2 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd16 : ¬ HasDecomposition 16 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 29 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 27 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 25 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 19 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 9 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd26 : ¬ HasDecomposition 26 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 49 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 47 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 41 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 39 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 35 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 29 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd64 : ¬ HasDecomposition 64 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 125 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 123 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 121 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 117 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 115 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 97 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 91 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 75 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 69 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 67 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 55 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 49 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 39 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 27 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 25 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 19 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd97 : ¬ HasDecomposition 97 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 189 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 187 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 181 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 177 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 171 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 163 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 157 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 133 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 121 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 115 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 93 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 91 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 85 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 67 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 57 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 55 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd107 : ¬ HasDecomposition 107 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 211 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 209 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 207 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 203 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 201 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 197 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 177 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 161 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 155 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 153 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 131 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 125 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 113 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 87 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 77 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 75 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 65 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 41 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 35 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd122 : ¬ HasDecomposition 122 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 241 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 239 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 237 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 233 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 231 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 227 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 221 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 213 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 207 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 185 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 171 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 165 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 161 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 155 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 143 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 117 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 107 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 95 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 71 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 65 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 51 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd146 : ¬ HasDecomposition 146 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 289 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 287 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 285 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 281 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 279 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 275 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 269 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 261 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 255 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 239 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 233 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 231 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 219 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 213 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 209 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 203 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 189 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 165 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 155 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 153 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 143 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 119 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 113 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 99 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 69 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 63 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 35 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 29 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd167 : ¬ HasDecomposition 167 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 331 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 329 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 327 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 323 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 321 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 317 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 311 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 303 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 297 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 281 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 275 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 273 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 261 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 255 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 251 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 245 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 233 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 231 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 225 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 207 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 197 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 195 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 185 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 161 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 155 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 77 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 71 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 41 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 27 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd194 : ¬ HasDecomposition 194 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 385 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 383 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 381 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 377 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 375 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 371 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 365 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 357 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 351 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 335 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 329 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 327 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 315 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 309 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 305 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 299 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 287 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 285 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 279 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 261 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 251 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 249 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 239 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 215 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 209 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 195 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 165 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 159 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 131 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 125 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 95 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 81 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 75 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 51 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 41 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 39 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 29 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd391 : ¬ HasDecomposition 391 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 779 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 777 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 775 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 771 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 769 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 765 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 759 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 751 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 745 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 729 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 723 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 721 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 709 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 703 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 699 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 693 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 681 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 679 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 673 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 655 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 645 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 643 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 633 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 603 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 589 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 559 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 553 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 525 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 519 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 489 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 475 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 469 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 445 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 435 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 433 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 423 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 415 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 393 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 385 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 373 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 363 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 343 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 333 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 321 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 315 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 295 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 291 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 261 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 235 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 211 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 205 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 181 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 163 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 151 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 121 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 81 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 63 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 43 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 25 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd451 : ¬ HasDecomposition 451 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 899 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 897 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 895 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 891 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 889 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 885 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 879 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 871 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 865 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 849 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 843 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 841 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 829 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 823 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 819 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 813 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 801 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 799 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 793 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 775 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 765 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 763 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 753 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 729 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 723 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 709 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 679 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 673 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 645 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 639 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 595 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 589 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 565 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 555 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 553 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 543 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 535 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 513 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 505 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 493 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 483 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 463 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 453 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 441 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 435 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 415 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 411 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 381 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 355 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 331 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 325 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 303 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 301 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 283 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 271 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 255 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 241 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 201 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 183 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 163 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 145 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 91 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 75 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 63 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 43 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd496 : ¬ HasDecomposition 496 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 989 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 987 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 985 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 981 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 979 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 975 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 969 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 961 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 955 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 939 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 933 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 931 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 919 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 913 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 909 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 903 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 891 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 889 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 883 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 865 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 855 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 853 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 843 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 819 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 813 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 799 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 769 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 763 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 735 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 729 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 699 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 685 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 679 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 655 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 645 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 643 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 633 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 625 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 603 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 595 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 583 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 573 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 553 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 543 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 531 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 525 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 505 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 501 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 471 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 445 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 421 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 415 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 393 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 391 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 373 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 361 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 345 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 331 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 291 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 273 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 253 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 235 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 195 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 181 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 165 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 153 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 133 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 81 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 55 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 25 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 21 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd707 : ¬ HasDecomposition 707 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 1411 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1409 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1407 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1403 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1401 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1397 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1391 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1383 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1377 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1361 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1355 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1353 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1341 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1335 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1331 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1325 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1313 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1311 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1305 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1287 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1277 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1275 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1265 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1241 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1235 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1221 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1185 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1157 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1151 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1121 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1107 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1101 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1077 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1067 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1065 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1055 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1047 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1025 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1017 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1005 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 995 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 975 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 965 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 953 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 947 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 927 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 923 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 893 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 867 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 843 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 837 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 815 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 813 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 795 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 783 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 767 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 753 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 713 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 695 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 675 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 657 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 617 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 603 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 587 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 575 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 557 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 555 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 533 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 527 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 503 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 477 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 447 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 443 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 423 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 417 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 405 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 395 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 375 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 365 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 353 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 345 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 323 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 311 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 297 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 291 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 261 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 243 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 227 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 221 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 177 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 123 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 107 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 41 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd856 : ¬ HasDecomposition 856 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 1709 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1707 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1705 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1701 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1699 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1695 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1689 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1681 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1675 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1659 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1653 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1651 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1639 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1633 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1629 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1623 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1611 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1603 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1585 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1575 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1573 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1563 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1539 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1533 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1519 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1489 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1483 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1455 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1449 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1419 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1405 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1399 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1375 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1365 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1363 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1353 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1345 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1323 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1315 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1303 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1293 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1273 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1263 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1251 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1245 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1225 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1221 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1191 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1165 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1135 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1113 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1111 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1093 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1081 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1065 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1051 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1011 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 993 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 973 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 955 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 915 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 901 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 885 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 873 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 855 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 853 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 831 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 825 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 801 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 775 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 745 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 741 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 721 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 715 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 703 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 693 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 673 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 663 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 651 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 643 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 621 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 595 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 589 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 559 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 541 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 525 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 519 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 475 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 421 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 405 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 339 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 265 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 241 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 225 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 189 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 181 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 141 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 129 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 115 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 91 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 49 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega
  ·
    have hq2 : 2 ≤ q := hqA.1.two_le
    omega

private lemma nd958 : ¬ HasDecomposition 958 := by
  rintro ⟨p, q, hp, hqA, hsum⟩
  rcases memL p (by omega) hp.1.two_le hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hq : q = 1913 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1911 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1909 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1905 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1903 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1899 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1893 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1885 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1879 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1863 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1857 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1855 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1843 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1837 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1833 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1827 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1815 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1813 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1807 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1789 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1779 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1777 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1767 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1743 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1737 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1723 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1693 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1687 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1659 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1653 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1623 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1603 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1579 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1569 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1567 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1557 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1549 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1527 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1519 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1507 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1497 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1477 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1467 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1455 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1449 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1429 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1425 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1395 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1369 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1345 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1339 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1317 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1315 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1297 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1285 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1269 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1255 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1215 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1197 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1177 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1159 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1119 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1105 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1089 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1077 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1059 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1057 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1035 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1029 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 1005 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 979 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 949 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 945 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 925 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 919 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 907 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 897 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 877 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 867 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 855 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 847 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 825 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 813 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 799 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 793 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 763 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 745 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 729 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 723 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 679 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 625 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 609 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 543 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 469 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 445 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 429 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 393 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 385 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 345 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 333 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 319 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 309 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 295 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 253 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 249 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 219 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 175 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 163 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 133 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 93 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 85 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 45 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 15 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA
  ·
    have hq : q = 9 := by omega
    rw [hq] at hqA
    norm_num [inA274987, Nat.log] at hqA

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The finite part: the zero indices at most 958 are exactly the 17 listed values. -/
private lemma fin (n : ℕ) (hn : n ≤ 958) :
    (0 < n ∧ ¬ HasDecomposition n ↔ n ∈ ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ)) := by
  rw [set_mem]
  interval_cases n
  ·
    simp [mem17]
  ·
    simp [mem17, nd1]
  ·
    simp [mem17, nd2]
  ·
    simp [mem17]
    exact ⟨3, 3, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 5, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 7, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 7, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 11, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 13, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 13, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 17, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 17, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 17, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 23, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 23, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 23, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd16]
  ·
    simp [mem17]
    exact ⟨3, 31, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 31, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 31, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 23, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd26]
  ·
    simp [mem17]
    exact ⟨17, 37, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 53, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 53, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 53, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 59, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 59, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 73, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 73, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 73, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 79, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 79, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 83, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 83, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 83, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 89, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 89, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 89, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 61, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 89, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 89, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 101, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 101, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 101, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 109, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd64]
  ·
    simp [mem17]
    exact ⟨3, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 83, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 137, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 137, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 137, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 137, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 173, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 173, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 173, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 127, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd97]
  ·
    simp [mem17]
    exact ⟨3, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd107]
  ·
    simp [mem17]
    exact ⟨23, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 137, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 223, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 223, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 223, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd122]
  ·
    simp [mem17]
    exact ⟨17, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 149, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 223, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 173, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 257, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 257, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 257, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 139, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 223, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 257, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd146]
  ·
    simp [mem17]
    exact ⟨31, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 263, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 179, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 229, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd167]
  ·
    simp [mem17]
    exact ⟨23, 313, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 293, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 347, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 347, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd194]
  ·
    simp [mem17]
    exact ⟨23, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 367, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 359, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 461, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 461, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 461, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 397, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 389, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨193, 337, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 409, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 439, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 461, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨223, 349, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 449, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 461, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 599, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 599, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 599, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 467, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨257, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 599, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 599, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 521, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 547, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 631, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨347, 419, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 719, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd391]
  ·
    simp [mem17]
    exact ⟨83, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 701, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 577, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 797, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 647, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 757, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨193, 661, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 839, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 739, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 881, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 881, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 881, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd451]
  ·
    simp [mem17]
    exact ⟨17, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 827, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨307, 601, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 881, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨307, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨461, 491, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨337, 619, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 887, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 967, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 967, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 967, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 859, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 967, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd496]
  ·
    simp [mem17]
    exact ⟨3, 991, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 991, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 991, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 857, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 881, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1019, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1103, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨347, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨193, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨349, 937, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨389, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨257, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨337, 997, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨257, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨263, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨307, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨349, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨293, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 1153, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨349, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨307, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨491, 911, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨337, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨601, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd707]
  ·
    simp [mem17]
    exact ⟨109, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨359, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 1193, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨307, 1117, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨313, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨347, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨631, 811, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨409, 1039, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨229, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨419, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨349, 1123, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨487, 1009, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨139, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨223, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨467, 1049, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1447, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨467, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1523, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨257, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1487, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨547, 1069, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨631, 991, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨409, 1237, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨461, 1187, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1571, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨193, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨397, 1291, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1597, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd856]
  ·
    simp [mem17]
    exact ⟨17, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨547, 1171, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1621, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨647, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1663, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨53, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨179, 1583, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨467, 1307, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨409, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨419, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨101, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨137, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨337, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨719, 1091, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨149, 1667, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨347, 1471, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨449, 1373, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨79, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨109, 1741, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨881, 971, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨797, 1061, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨257, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨83, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨37, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨173, 1697, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨89, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨127, 1753, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨11, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨13, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨103, 1783, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨17, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨59, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨61, 1831, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨23, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨73, 1823, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨367, 1531, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨293, 1607, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨31, 1871, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1901, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1901, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1901, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨3, 1907, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨5, 1907, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17]
    exact ⟨7, 1907, by norm_num [inA274987, Nat.log], by norm_num [inA274987, Nat.log], by norm_num⟩
  ·
    simp [mem17, nd958]

/-- Membership in the 17-element set bounds `n`. -/
private lemma memS_le (n : ℕ) (h : n ∈ ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ)) : n ≤ 958 := by
  simp only [mem17, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  omega

/-- The residual infinite tail. -/
def H1 : Prop := ∀ n : ℕ, 958 < n → HasDecomposition n

/-- The finite range `n <= 958`, with exactly the 17 zero terms (proved below by `fin`). -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 958 → (0 < n ∧ ¬ HasDecomposition n ↔ n ∈ ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276069.main := by
  intro h1 h2
  ext n
  simp only [ZeroIndices, Set.mem_setOf_eq]
  by_cases hn : n ≤ 958
  · exact h2 n hn
  · have hgt : 958 < n := by omega
    constructor
    · rintro ⟨-, hnd⟩
      exact absurd (h1 n hgt) hnd
    · intro hmem
      exact absurd (memS_le n hmem) hn

end OMA.R_oeis_a276069_R1
