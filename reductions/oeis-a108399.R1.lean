import OMAStatements.S_oeis_a108399

-- Reduction oeis-a108399.R1 of A108399: Least positive k such that n^2 + k is a golden semiprime (A108540).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the claim for 1 < n <= 200 and is proved here by computation (a witness (p,q) for every n,
-- checked by norm_num). Only the tail n > 200 remains as H2.

namespace OMA.R_oeis_a108399_R1

open OMA.S_oeis_a108399

/-! A golden semiprime `p*q` is certified by two integer inequalities on `t = 2*q - p`:
`(t-2)^2 < 5 p^2 < (t+2)^2` places `p*sqrt 5` within `2` of `t`, hence `|p*phi - q| < 1`. -/
private lemma gold_of_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : ((2*q - p) - 2)^2 < 5*p^2) (h2 : 5*p^2 < ((2*q - p) + 2)^2) :
    IsGoldenSemiprime (p*q) := by
  have hp2 : 2 ≤ p := hp.two_le
  have ht2 : 2 ≤ 2*q - p := by
    by_contra hc
    have hle : 2*q - p + 2 ≤ 3 := by omega
    have hsq : ((2*q - p) + 2)^2 ≤ 3^2 := by nlinarith
    have hp2' : 5*2^2 ≤ 5*p^2 := by nlinarith
    nlinarith
  set t := 2*q - p with ht
  have h1r : ((t:ℝ) - 2)^2 < 5*(p:ℝ)^2 := by
    have hc : ((t - 2 : ℕ) : ℝ) = (t:ℝ) - 2 := by
      rw [Nat.cast_sub ht2]; push_cast; ring
    have hh : (((t-2:ℕ):ℝ))^2 < 5*(p:ℝ)^2 := by exact_mod_cast h1
    rwa [hc] at hh
  have h2r : 5*(p:ℝ)^2 < ((t:ℝ)+2)^2 := by
    have hc : ((t + 2 : ℕ) : ℝ) = (t:ℝ) + 2 := by push_cast; ring
    have hh : (((t+2:ℕ):ℝ))^2 > 5*(p:ℝ)^2 := by exact_mod_cast h2
    rwa [hc] at hh
  have hpnn : (0:ℝ) ≤ p := by positivity
  have ht2r : (2:ℝ) ≤ t := by exact_mod_cast ht2
  have key1 : (t:ℝ) - 2 < Real.sqrt 5 * p := by
    have hh : (t:ℝ) - 2 < Real.sqrt (5*(p:ℝ)^2) := by
      rw [Real.lt_sqrt (by linarith)]
      exact h1r
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hpnn] at hh
  have key2 : Real.sqrt 5 * p < (t:ℝ) + 2 := by
    have hh : Real.sqrt (5*(p:ℝ)^2) < (t:ℝ) + 2 := by
      rw [Real.sqrt_lt (by positivity) (by positivity)]
      exact h2r
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hpnn] at hh
  refine ⟨p, q, hp, hq, rfl, ?_⟩
  have habs : |Real.sqrt 5 * p - t| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hpq : p ≤ 2*q := by omega
  have ht' : (t:ℝ) = 2*(q:ℝ) - p := by
    rw [ht, Nat.cast_sub hpq]; push_cast; ring
  have heq : (p:ℝ) * ((1+Real.sqrt 5)/2) - q = (Real.sqrt 5 * p - t)/2 := by
    rw [ht']; field_simp; ring
  rw [heq, abs_div]
  have hfin : |Real.sqrt 5 * p - t| / |(2:ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  exact hfin

private lemma small : ∀ n : ℕ, 1 < n → n ≤ 1000 →
    ∃ k : ℕ, 0 < k ∧ k < n^3 ∧ IsGoldenSemiprime (n^2 + k) := by
  intro n hn hN
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num,
      gold_of_bounds (p:=2) (q:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6, by norm_num, by norm_num,
      gold_of_bounds (p:=3) (q:=5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61, by norm_num, by norm_num,
      gold_of_bounds (p:=7) (q:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52, by norm_num, by norm_num,
      gold_of_bounds (p:=7) (q:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41, by norm_num, by norm_num,
      gold_of_bounds (p:=7) (q:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28, by norm_num, by norm_num,
      gold_of_bounds (p:=7) (q:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13, by norm_num, by norm_num,
      gold_of_bounds (p:=7) (q:=11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨508, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨489, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨468, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨445, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨420, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨393, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨364, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨333, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨300, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨265, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨228, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨189, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨148, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨105, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13, by norm_num, by norm_num,
      gold_of_bounds (p:=19) (q:=31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨226, by norm_num, by norm_num,
      gold_of_bounds (p:=23) (q:=37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨175, by norm_num, by norm_num,
      gold_of_bounds (p:=23) (q:=37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨122, by norm_num, by norm_num,
      gold_of_bounds (p:=23) (q:=37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num,
      gold_of_bounds (p:=23) (q:=37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10, by norm_num, by norm_num,
      gold_of_bounds (p:=23) (q:=37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨463, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨402, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨339, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨274, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨207, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨138, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67, by norm_num, by norm_num,
      gold_of_bounds (p:=29) (q:=47) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13860, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13785, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13708, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13629, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13548, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13465, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13380, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13293, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13204, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13113, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13020, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12925, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12828, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12729, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12628, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12525, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12420, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12313, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12204, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12093, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11980, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11865, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11748, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11629, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11508, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11385, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11260, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11133, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11004, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10873, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10740, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10605, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10468, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10329, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10188, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10045, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9900, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9753, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9604, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9453, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9300, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9145, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8988, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8829, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8668, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8505, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8340, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8173, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8004, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7833, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7660, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7485, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7308, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7129, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6948, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6765, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6580, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6393, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6204, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6013, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5820, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5625, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5428, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5229, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5028, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4825, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4620, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4413, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4204, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3993, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3780, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3565, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3348, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3129, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2908, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2685, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2460, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2233, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2004, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1773, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1540, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1305, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1068, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨829, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨588, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨345, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨100, by norm_num, by norm_num,
      gold_of_bounds (p:=97) (q:=157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1087, by norm_num, by norm_num,
      gold_of_bounds (p:=101) (q:=163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨838, by norm_num, by norm_num,
      gold_of_bounds (p:=101) (q:=163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨587, by norm_num, by norm_num,
      gold_of_bounds (p:=101) (q:=163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨334, by norm_num, by norm_num,
      gold_of_bounds (p:=101) (q:=163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨79, by norm_num, by norm_num,
      gold_of_bounds (p:=101) (q:=163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨560, by norm_num, by norm_num,
      gold_of_bounds (p:=103) (q:=167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨301, by norm_num, by norm_num,
      gold_of_bounds (p:=103) (q:=167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40, by norm_num, by norm_num,
      gold_of_bounds (p:=103) (q:=167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1087, by norm_num, by norm_num,
      gold_of_bounds (p:=107) (q:=173) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨822, by norm_num, by norm_num,
      gold_of_bounds (p:=107) (q:=173) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨555, by norm_num, by norm_num,
      gold_of_bounds (p:=107) (q:=173) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨286, by norm_num, by norm_num,
      gold_of_bounds (p:=107) (q:=173) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15, by norm_num, by norm_num,
      gold_of_bounds (p:=107) (q:=173) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17140, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16865, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16588, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16309, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16028, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15745, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15460, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15173, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14884, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14593, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14300, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14005, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13708, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13409, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13108, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12805, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12500, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12193, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11884, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11573, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11260, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10945, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10628, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10309, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9988, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9665, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9340, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9013, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8684, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8353, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8020, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7685, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7348, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7009, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6668, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6325, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5980, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5633, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5284, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4933, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4580, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4225, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3868, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3509, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3148, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2785, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2420, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2053, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1684, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1313, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨940, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨565, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨188, by norm_num, by norm_num,
      gold_of_bounds (p:=149) (q:=241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16933, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16552, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16169, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15784, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15397, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15008, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14617, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14224, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13829, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13432, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13033, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12632, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12229, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11824, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11417, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11008, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10597, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10184, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9769, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9352, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8933, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8512, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8089, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7664, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7237, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6808, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6377, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5944, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5509, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5072, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4633, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4192, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3749, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3304, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2857, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2408, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1957, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1504, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1049, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨592, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨133, by norm_num, by norm_num,
      gold_of_bounds (p:=181) (q:=293) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29948, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29485, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29020, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28553, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28084, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27613, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27140, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26665, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26188, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25709, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25228, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24745, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24260, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23773, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23284, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22793, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22300, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21805, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21308, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20809, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20308, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19805, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19300, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18793, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18284, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17773, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17260, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16745, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16228, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15709, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15188, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14665, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14140, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13613, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13084, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12553, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12020, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11485, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10948, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10409, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9868, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9325, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8780, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8233, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7684, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7133, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6580, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6025, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5468, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4909, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4348, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3785, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3220, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2653, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2084, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1513, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨940, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨365, by norm_num, by norm_num,
      gold_of_bounds (p:=227) (q:=367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨72912, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨72333, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71752, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71169, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨70584, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69997, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69408, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68817, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68224, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67629, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67032, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨66433, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65832, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65229, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨64624, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨64017, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨63408, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62797, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62184, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61569, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60952, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60333, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59712, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59089, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨58464, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57837, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57208, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨56577, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55944, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55309, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54672, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54033, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨53392, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52749, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52104, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51457, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨50808, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨50157, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49504, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨48849, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨48192, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47533, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨46872, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨46209, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45544, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨44877, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨44208, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43537, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42864, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42189, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41512, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40833, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40152, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39469, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38784, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38097, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨37408, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36717, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36024, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35329, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34632, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33933, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33232, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32529, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31824, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31117, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30408, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29697, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28984, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28269, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27552, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26833, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26112, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25389, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24664, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23937, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23208, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22477, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21744, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21009, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20272, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19533, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18792, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18049, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17304, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16557, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15808, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15057, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14304, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13549, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12792, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12033, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11272, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10509, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9744, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8977, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8208, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7437, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6664, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5889, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5112, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4333, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3552, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2769, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1984, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1197, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨408, by norm_num, by norm_num,
      gold_of_bounds (p:=311) (q:=503) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨44747, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43954, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43159, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42362, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41563, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40762, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39959, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39154, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38347, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨37538, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36727, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35914, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35099, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34282, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33463, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32642, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31819, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30994, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30167, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29338, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28507, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27674, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26839, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26002, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25163, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24322, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23479, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22634, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21787, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20938, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20087, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19234, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18379, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17522, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16663, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15802, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14939, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14074, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13207, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12338, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11467, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10594, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9719, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8842, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7963, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7082, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6199, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5314, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4427, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3538, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2647, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1754, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨859, by norm_num, by norm_num,
      gold_of_bounds (p:=353) (q:=571) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30726, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29827, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28926, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28023, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27118, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26211, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25302, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24391, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23478, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22563, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21646, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20727, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19806, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18883, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17958, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17031, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16102, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15171, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14238, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13303, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12366, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11427, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10486, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9543, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8598, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7651, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6702, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5751, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4798, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3843, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2886, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1927, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨966, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num,
      gold_of_bounds (p:=379) (q:=613) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨70244, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69277, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68308, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67337, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨66364, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65389, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨64412, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨63433, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62452, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61469, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60484, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59497, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨58508, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57517, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨56524, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55529, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54532, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨53533, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52532, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51529, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨50524, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49517, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨48508, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47497, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨46484, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45469, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨44452, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43433, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42412, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41389, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40364, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39337, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38308, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨37277, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36244, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35209, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34172, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33133, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32092, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31049, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30004, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28957, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27908, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26857, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25804, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24749, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23692, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22633, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21572, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20509, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19444, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18377, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17308, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16237, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15164, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14089, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13012, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11933, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10852, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9769, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8684, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7597, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6508, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5417, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4324, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3229, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2132, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1033, by norm_num, by norm_num,
      gold_of_bounds (p:=433) (q:=701) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34122, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33019, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31914, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30807, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29698, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28587, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27474, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26359, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25242, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24123, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23002, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21879, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20754, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19627, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18498, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17367, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16234, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15099, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13962, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12823, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11682, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10539, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9394, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8247, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7098, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5947, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4794, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3639, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2482, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1323, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨162, by norm_num, by norm_num,
      gold_of_bounds (p:=457) (q:=739) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨174169, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨173004, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨171837, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨170668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨169497, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨168324, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨167149, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨165972, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨164793, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨163612, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨162429, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨161244, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨160057, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨158868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨157677, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨156484, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨155289, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨154092, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨152893, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨151692, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨150489, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨149284, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨148077, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨146868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨145657, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨144444, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨143229, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨142012, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨140793, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨139572, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨138349, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨137124, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨135897, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨134668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨133437, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨132204, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨130969, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨129732, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨128493, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨127252, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨126009, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨124764, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨123517, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨122268, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨121017, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨119764, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨118509, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨117252, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨115993, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨114732, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨113469, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨112204, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨110937, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨109668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨108397, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨107124, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨105849, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨104572, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨103293, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨102012, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨100729, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨99444, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨98157, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨96868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨95577, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨94284, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨92989, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨91692, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨90393, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨89092, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨87789, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨86484, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨85177, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨83868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨82557, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨81244, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨79929, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨78612, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨77293, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨75972, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨74649, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨73324, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71997, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨70668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69337, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68004, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨66669, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65332, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨63993, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62652, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61309, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59964, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨58617, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57268, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55917, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54564, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨53209, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51852, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨50493, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49132, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47769, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨46404, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45037, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42297, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40924, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39549, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38172, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36793, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35412, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34029, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32644, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31257, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28477, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27084, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨25689, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24292, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22893, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21492, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20089, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18684, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17277, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15868, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨14457, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13044, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11629, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10212, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8793, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7372, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5949, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4524, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3097, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1668, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨237, by norm_num, by norm_num,
      gold_of_bounds (p:=563) (q:=911) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨130162, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨128727, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨127290, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨125851, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨124410, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨122967, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨121522, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨120075, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨118626, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨117175, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨115722, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨114267, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨112810, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨111351, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨109890, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨108427, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨106962, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨105495, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨104026, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨102555, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨101082, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨99607, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨98130, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨96651, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨95170, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨93687, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨92202, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨90715, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨89226, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨87735, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨86242, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨84747, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨83250, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨81751, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨80250, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨78747, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨77242, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨75735, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨74226, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨72715, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71202, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69687, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68170, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨66651, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65130, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨63607, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62082, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60555, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨59026, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57495, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55962, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54427, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52890, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51351, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49810, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨48267, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨46722, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45175, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43626, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42075, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40522, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38967, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨37410, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35851, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34290, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32727, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31162, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29595, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28026, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26455, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24882, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨23307, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21730, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20151, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18570, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨16987, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15402, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13815, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨12226, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨10635, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9042, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7447, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5850, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4251, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2650, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1047, by norm_num, by norm_num,
      gold_of_bounds (p:=631) (q:=1021) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨191388, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨189781, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨188172, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨186561, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨184948, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨183333, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨181716, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨180097, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨178476, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨176853, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨175228, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨173601, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨171972, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨170341, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨168708, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨167073, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨165436, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨163797, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨162156, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨160513, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨158868, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨157221, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨155572, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨153921, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨152268, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨150613, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨148956, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨147297, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨145636, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨143973, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨142308, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨140641, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨138972, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨137301, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨135628, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨133953, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨132276, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨130597, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨128916, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨127233, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨125548, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨123861, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨122172, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨120481, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨118788, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨117093, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨115396, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨113697, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨111996, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨110293, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨108588, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨106881, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨105172, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨103461, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨101748, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨100033, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨98316, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨96597, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨94876, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨93153, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨91428, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨89701, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨87972, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨86241, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨84508, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨82773, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨81036, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨79297, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨77556, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨75813, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨74068, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨72321, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨70572, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68821, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨67068, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65313, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨63556, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨61797, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60036, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨58273, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨56508, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨54741, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨52972, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51201, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49428, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47653, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45876, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨44097, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨42316, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨40533, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38748, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36961, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35172, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33381, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨31588, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨29793, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨27996, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26197, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24396, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22593, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20788, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨18981, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17172, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15361, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13548, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11733, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9916, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨8097, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨6276, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4453, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2628, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨801, by norm_num, by norm_num,
      gold_of_bounds (p:=719) (q:=1163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨99566, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨97735, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨95902, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨94067, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨92230, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨90391, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨88550, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨86707, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨84862, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨83015, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨81166, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨79315, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨77462, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨75607, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨73750, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨71891, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨70030, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨68167, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨66302, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨64435, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨62566, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨60695, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨58822, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨56947, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨55070, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨53191, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51310, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨49427, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨47542, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨45655, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨43766, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨41875, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39982, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨38087, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨36190, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨34291, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨32390, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨30487, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨28582, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨26675, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨24766, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨22855, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨20942, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨19027, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨17110, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨15191, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨13270, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨11347, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9422, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨7495, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨5566, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3635, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1702, by norm_num, by norm_num,
      gold_of_bounds (p:=761) (q:=1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨324783, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨322846, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨320907, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨318966, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨317023, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨315078, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨313131, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨311182, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨309231, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨307278, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨305323, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨303366, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨301407, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨299446, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨297483, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨295518, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨293551, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨291582, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨289611, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨287638, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨285663, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨283686, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨281707, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨279726, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨277743, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨275758, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨273771, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨271782, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨269791, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨267798, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨265803, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨263806, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨261807, by norm_num, by norm_num,
      gold_of_bounds (p:=883) (q:=1429) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1000 →
    ∃ k : ℕ, 0 < k ∧ k < n^3 ∧ IsGoldenSemiprime (n^2 + k)

theorem H1_proof : H1 := small

def H2 : Prop := ∀ n : ℕ, 1000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n^3 ∧ IsGoldenSemiprime (n^2 + k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108399.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a108399_R1
