import OMAReductions.R_oeis_a392508_R1
import Mathlib.Tactic

/-!
Reduction oeis-a392508.R1.H1.R2 of step oeis-a392508.R1.H1.
Credit: @hafidh561

H1 of the parent reduction is the increasing case of A392508: p is a prime with
2p + nextPrime p prime. We prove the base case p < 300 inside this file, by
explicit iterates f^[k] p = 5 (each step verified through nextPrime and gpf).
The residual is split according to whether f p itself again satisfies the
parent H1 hypothesis (an escalating step) or not.
-/

namespace OMA.R_oeis_a392508_R1_H1_R2

open OMA.S_oeis_a392508
open OMA.R_oeis_a392508_R1

lemma nextPrime_eq {p p' : ℕ} (hpp' : p < p') (hp : p'.Prime)
    (h : ∀ m, p < m → m < p' → ¬ m.Prime) : nextPrime p = p' := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  exact ⟨⟨by omega, hp⟩, fun m hm hc => h m (by omega) hm hc.2⟩

lemma gpf_pow_mul {q c k : ℕ} (hq : q.Prime) (hc : c ≠ 0) (hk : 0 < k)
    (h : ∀ r : ℕ, r.Prime → r ∣ c → r ≤ q) : gpf (q ^ k * c) = q := by
  unfold gpf
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    simp only [id]
    rw [Nat.mem_primeFactors] at hr
    obtain ⟨hrp, hrd, -⟩ := hr
    rcases hrp.dvd_mul.mp hrd with h1 | h1
    · have h2 : r ∣ q := hrp.dvd_of_dvd_pow h1
      rw [Nat.prime_dvd_prime_iff_eq hrp hq] at h2
      exact le_of_eq h2
    · exact h r hrp h1
  · have h1 : q ∣ q ^ k := dvd_pow_self q hk.ne'
    have : q ∈ (q ^ k * c).primeFactors :=
      hq.mem_primeFactors (dvd_mul_of_dvd_left h1 c)
        (Nat.mul_ne_zero (pow_ne_zero k hq.ne_zero) hc)
    exact Finset.le_sup (f := id) this

lemma nst7 : ¬ (2 * 7 + nextPrime 7).Prime := by
  have hnp : nextPrime 7 = 11 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst11 : ¬ (2 * 11 + nextPrime 11).Prime := by
  have hnp : nextPrime 11 = 13 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst23 : ¬ (2 * 23 + nextPrime 23).Prime := by
  have hnp : nextPrime 23 = 29 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst31 : ¬ (2 * 31 + nextPrime 31).Prime := by
  have hnp : nextPrime 31 = 37 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst37 : ¬ (2 * 37 + nextPrime 37).Prime := by
  have hnp : nextPrime 37 = 41 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst41 : ¬ (2 * 41 + nextPrime 41).Prime := by
  have hnp : nextPrime 41 = 43 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst43 : ¬ (2 * 43 + nextPrime 43).Prime := by
  have hnp : nextPrime 43 = 47 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst47 : ¬ (2 * 47 + nextPrime 47).Prime := by
  have hnp : nextPrime 47 = 53 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst53 : ¬ (2 * 53 + nextPrime 53).Prime := by
  have hnp : nextPrime 53 = 59 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst61 : ¬ (2 * 61 + nextPrime 61).Prime := by
  have hnp : nextPrime 61 = 67 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst67 : ¬ (2 * 67 + nextPrime 67).Prime := by
  have hnp : nextPrime 67 = 71 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst71 : ¬ (2 * 71 + nextPrime 71).Prime := by
  have hnp : nextPrime 71 = 73 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst73 : ¬ (2 * 73 + nextPrime 73).Prime := by
  have hnp : nextPrime 73 = 79 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst83 : ¬ (2 * 83 + nextPrime 83).Prime := by
  have hnp : nextPrime 83 = 89 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst89 : ¬ (2 * 89 + nextPrime 89).Prime := by
  have hnp : nextPrime 89 = 97 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst97 : ¬ (2 * 97 + nextPrime 97).Prime := by
  have hnp : nextPrime 97 = 101 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst101 : ¬ (2 * 101 + nextPrime 101).Prime := by
  have hnp : nextPrime 101 = 103 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst107 : ¬ (2 * 107 + nextPrime 107).Prime := by
  have hnp : nextPrime 107 = 109 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst127 : ¬ (2 * 127 + nextPrime 127).Prime := by
  have hnp : nextPrime 127 = 131 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst131 : ¬ (2 * 131 + nextPrime 131).Prime := by
  have hnp : nextPrime 131 = 137 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst137 : ¬ (2 * 137 + nextPrime 137).Prime := by
  have hnp : nextPrime 137 = 139 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst139 : ¬ (2 * 139 + nextPrime 139).Prime := by
  have hnp : nextPrime 139 = 149 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst151 : ¬ (2 * 151 + nextPrime 151).Prime := by
  have hnp : nextPrime 151 = 157 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst157 : ¬ (2 * 157 + nextPrime 157).Prime := by
  have hnp : nextPrime 157 = 163 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst163 : ¬ (2 * 163 + nextPrime 163).Prime := by
  have hnp : nextPrime 163 = 167 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst167 : ¬ (2 * 167 + nextPrime 167).Prime := by
  have hnp : nextPrime 167 = 173 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst173 : ¬ (2 * 173 + nextPrime 173).Prime := by
  have hnp : nextPrime 173 = 179 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst179 : ¬ (2 * 179 + nextPrime 179).Prime := by
  have hnp : nextPrime 179 = 181 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst181 : ¬ (2 * 181 + nextPrime 181).Prime := by
  have hnp : nextPrime 181 = 191 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst191 : ¬ (2 * 191 + nextPrime 191).Prime := by
  have hnp : nextPrime 191 = 193 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst193 : ¬ (2 * 193 + nextPrime 193).Prime := by
  have hnp : nextPrime 193 = 197 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst199 : ¬ (2 * 199 + nextPrime 199).Prime := by
  have hnp : nextPrime 199 = 211 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst211 : ¬ (2 * 211 + nextPrime 211).Prime := by
  have hnp : nextPrime 211 = 223 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst233 : ¬ (2 * 233 + nextPrime 233).Prime := by
  have hnp : nextPrime 233 = 239 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst251 : ¬ (2 * 251 + nextPrime 251).Prime := by
  have hnp : nextPrime 251 = 257 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst257 : ¬ (2 * 257 + nextPrime 257).Prime := by
  have hnp : nextPrime 257 = 263 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst263 : ¬ (2 * 263 + nextPrime 263).Prime := by
  have hnp : nextPrime 263 = 269 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst271 : ¬ (2 * 271 + nextPrime 271).Prime := by
  have hnp : nextPrime 271 = 277 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst277 : ¬ (2 * 277 + nextPrime 277).Prime := by
  have hnp : nextPrime 277 = 281 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst281 : ¬ (2 * 281 + nextPrime 281).Prime := by
  have hnp : nextPrime 281 = 283 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma nst293 : ¬ (2 * 293 + nextPrime 293).Prime := by
  have hnp : nextPrime 293 = 307 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  rw [hnp]; norm_num

lemma st2 : f 2 = 7 := by
  have hnp : nextPrime 2 = 3 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*2 + 3) = 7 := by
    have hs : 2*2 + 3 = 7 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st3 : f 3 = 11 := by
  have hnp : nextPrime 3 = 5 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*3 + 5) = 11 := by
    have hs : 2*3 + 5 = 11 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st7 : f 7 = 5 := by
  have hnp : nextPrime 7 = 11 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*7 + 11) = 5 := by
    have hs : 2*7 + 11 = 5 ^ 2 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st11 : f 11 = 7 := by
  have hnp : nextPrime 11 = 13 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*11 + 13) = 7 := by
    have hs : 2*11 + 13 = 7 ^ 1 * 5 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 5 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st13 : f 13 = 43 := by
  have hnp : nextPrime 13 = 17 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*13 + 17) = 43 := by
    have hs : 2*13 + 17 = 43 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st17 : f 17 = 53 := by
  have hnp : nextPrime 17 = 19 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*17 + 19) = 53 := by
    have hs : 2*17 + 19 = 53 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st19 : f 19 = 61 := by
  have hnp : nextPrime 19 = 23 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*19 + 23) = 61 := by
    have hs : 2*19 + 23 = 61 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st23 : f 23 = 5 := by
  have hnp : nextPrime 23 = 29 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*23 + 29) = 5 := by
    have hs : 2*23 + 29 = 5 ^ 2 * 3 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 3 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st29 : f 29 = 89 := by
  have hnp : nextPrime 29 = 31 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*29 + 31) = 89 := by
    have hs : 2*29 + 31 = 89 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st37 : f 37 = 23 := by
  have hnp : nextPrime 37 = 41 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*37 + 41) = 23 := by
    have hs : 2*37 + 41 = 23 ^ 1 * 5 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 5 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st41 : f 41 = 5 := by
  have hnp : nextPrime 41 = 43 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*41 + 43) = 5 := by
    have hs : 2*41 + 43 = 5 ^ 3 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st43 : f 43 = 19 := by
  have hnp : nextPrime 43 = 47 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*43 + 47) = 19 := by
    have hs : 2*43 + 47 = 19 ^ 1 * 7 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 7 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st53 : f 53 = 11 := by
  have hnp : nextPrime 53 = 59 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*53 + 59) = 11 := by
    have hs : 2*53 + 59 = 11 ^ 1 * 15 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 15 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st59 : f 59 = 179 := by
  have hnp : nextPrime 59 = 61 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*59 + 61) = 179 := by
    have hs : 2*59 + 61 = 179 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st61 : f 61 = 7 := by
  have hnp : nextPrime 61 = 67 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*61 + 67) = 7 := by
    have hs : 2*61 + 67 = 7 ^ 1 * 27 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 27 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st71 : f 71 = 43 := by
  have hnp : nextPrime 71 = 73 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*71 + 73) = 43 := by
    have hs : 2*71 + 73 = 43 ^ 1 * 5 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 5 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st79 : f 79 = 241 := by
  have hnp : nextPrime 79 = 83 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*79 + 83) = 241 := by
    have hs : 2*79 + 83 = 241 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st89 : f 89 = 11 := by
  have hnp : nextPrime 89 = 97 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*89 + 97) = 11 := by
    have hs : 2*89 + 97 = 11 ^ 1 * 25 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 25 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st103 : f 103 = 313 := by
  have hnp : nextPrime 103 = 107 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*103 + 107) = 313 := by
    have hs : 2*103 + 107 = 313 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st109 : f 109 = 331 := by
  have hnp : nextPrime 109 = 113 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*109 + 113) = 331 := by
    have hs : 2*109 + 113 = 331 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st113 : f 113 = 353 := by
  have hnp : nextPrime 113 = 127 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*113 + 127) = 353 := by
    have hs : 2*113 + 127 = 353 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st149 : f 149 = 449 := by
  have hnp : nextPrime 149 = 151 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*149 + 151) = 449 := by
    have hs : 2*149 + 151 = 449 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st179 : f 179 = 11 := by
  have hnp : nextPrime 179 = 181 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*179 + 181) = 11 := by
    have hs : 2*179 + 181 = 11 ^ 1 * 49 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 49 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st197 : f 197 = 593 := by
  have hnp : nextPrime 197 = 199 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*197 + 199) = 593 := by
    have hs : 2*197 + 199 = 593 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st223 : f 223 = 673 := by
  have hnp : nextPrime 223 = 227 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*223 + 227) = 673 := by
    have hs : 2*223 + 227 = 673 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st227 : f 227 = 683 := by
  have hnp : nextPrime 227 = 229 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*227 + 229) = 683 := by
    have hs : 2*227 + 229 = 683 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st229 : f 229 = 691 := by
  have hnp : nextPrime 229 = 233 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*229 + 233) = 691 := by
    have hs : 2*229 + 233 = 691 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st239 : f 239 = 719 := by
  have hnp : nextPrime 239 = 241 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*239 + 241) = 719 := by
    have hs : 2*239 + 241 = 719 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st241 : f 241 = 733 := by
  have hnp : nextPrime 241 = 251 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*241 + 251) = 733 := by
    have hs : 2*241 + 251 = 733 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st269 : f 269 = 809 := by
  have hnp : nextPrime 269 = 271 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*269 + 271) = 809 := by
    have hs : 2*269 + 271 = 809 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st271 : f 271 = 13 := by
  have hnp : nextPrime 271 = 277 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*271 + 277) = 13 := by
    have hs : 2*271 + 277 = 13 ^ 1 * 63 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 63 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st283 : f 283 = 859 := by
  have hnp : nextPrime 283 = 293 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*283 + 293) = 859 := by
    have hs : 2*283 + 293 = 859 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st313 : f 313 = 41 := by
  have hnp : nextPrime 313 = 317 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*313 + 317) = 41 := by
    have hs : 2*313 + 317 = 41 ^ 1 * 23 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 23 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st331 : f 331 = 37 := by
  have hnp : nextPrime 331 = 337 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*331 + 337) = 37 := by
    have hs : 2*331 + 337 = 37 ^ 1 * 27 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 27 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st347 : f 347 = 149 := by
  have hnp : nextPrime 347 = 349 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*347 + 349) = 149 := by
    have hs : 2*347 + 349 = 149 ^ 1 * 7 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 7 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st353 : f 353 = 71 := by
  have hnp : nextPrime 353 = 359 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*353 + 359) = 71 := by
    have hs : 2*353 + 359 = 71 ^ 1 * 15 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 15 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st433 : f 433 = 29 := by
  have hnp : nextPrime 433 = 439 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*433 + 439) = 29 := by
    have hs : 2*433 + 439 = 29 ^ 1 * 45 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 45 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st449 : f 449 = 271 := by
  have hnp : nextPrime 449 = 457 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*449 + 457) = 271 := by
    have hs : 2*449 + 457 = 271 ^ 1 * 5 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 5 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st593 : f 593 = 17 := by
  have hnp : nextPrime 593 = 599 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*593 + 599) = 17 := by
    have hs : 2*593 + 599 = 17 ^ 1 * 105 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 105 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st673 : f 673 = 17 := by
  have hnp : nextPrime 673 = 677 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*673 + 677) = 17 := by
    have hs : 2*673 + 677 = 17 ^ 2 * 7 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 7 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st683 : f 683 = 17 := by
  have hnp : nextPrime 683 = 691 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*683 + 691) = 17 := by
    have hs : 2*683 + 691 = 17 ^ 1 * 121 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 121 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st691 : f 691 = 2083 := by
  have hnp : nextPrime 691 = 701 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*691 + 701) = 2083 := by
    have hs : 2*691 + 701 = 2083 ^ 1 * 1 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st719 : f 719 = 433 := by
  have hnp : nextPrime 719 = 727 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*719 + 727) = 433 := by
    have hs : 2*719 + 727 = 433 ^ 1 * 5 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 5 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st733 : f 733 = 7 := by
  have hnp : nextPrime 733 = 739 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*733 + 739) = 7 := by
    have hs : 2*733 + 739 = 7 ^ 2 * 45 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 45 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st809 : f 809 = 347 := by
  have hnp : nextPrime 809 = 811 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*809 + 811) = 347 := by
    have hs : 2*809 + 811 = 347 ^ 1 * 7 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 7 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st859 : f 859 = 89 := by
  have hnp : nextPrime 859 = 863 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*859 + 863) = 89 := by
    have hs : 2*859 + 863 = 89 ^ 1 * 29 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 29 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma st2083 : f 2083 = 37 := by
  have hnp : nextPrime 2083 = 2087 := nextPrime_eq (by norm_num) (by norm_num) (by intro m h1 h2 hmp; interval_cases m <;> norm_num at hmp)
  have hg : gpf (2*2083 + 2087) = 37 := by
    have hs : 2*2083 + 2087 = 37 ^ 1 * 169 := by norm_num
    rw [hs]; exact gpf_pow_mul (by norm_num) (by norm_num) (by norm_num) (by intro r hr hd; have h2 : r ≤ 169 := Nat.le_of_dvd (by norm_num) hd; interval_cases r <;> first | omega | (exfalso; norm_num at hr))
  unfold f
  rw [hnp, hg]

lemma ch2 : ∃ k, f^[k] 2 = 5 := ⟨2, by simp [Function.iterate_succ_apply', st2, st7]⟩

lemma ch3 : ∃ k, f^[k] 3 = 5 := ⟨3, by simp [Function.iterate_succ_apply', st3, st11, st7]⟩

lemma ch5 : ∃ k, f^[k] 5 = 5 := ⟨0, by simp⟩

lemma ch13 : ∃ k, f^[k] 13 = 5 := ⟨5, by simp [Function.iterate_succ_apply', st13, st43, st19, st61, st7]⟩

lemma ch17 : ∃ k, f^[k] 17 = 5 := ⟨4, by simp [Function.iterate_succ_apply', st17, st53, st11, st7]⟩

lemma ch19 : ∃ k, f^[k] 19 = 5 := ⟨3, by simp [Function.iterate_succ_apply', st19, st61, st7]⟩

lemma ch29 : ∃ k, f^[k] 29 = 5 := ⟨4, by simp [Function.iterate_succ_apply', st29, st89, st11, st7]⟩

lemma ch59 : ∃ k, f^[k] 59 = 5 := ⟨4, by simp [Function.iterate_succ_apply', st59, st179, st11, st7]⟩

lemma ch79 : ∃ k, f^[k] 79 = 5 := ⟨4, by simp [Function.iterate_succ_apply', st79, st241, st733, st7]⟩

lemma ch103 : ∃ k, f^[k] 103 = 5 := ⟨3, by simp [Function.iterate_succ_apply', st103, st313, st41]⟩

lemma ch109 : ∃ k, f^[k] 109 = 5 := ⟨4, by simp [Function.iterate_succ_apply', st109, st331, st37, st23]⟩

lemma ch113 : ∃ k, f^[k] 113 = 5 := ⟨7, by simp [Function.iterate_succ_apply', st113, st353, st71, st43, st19, st61, st7]⟩

lemma ch149 : ∃ k, f^[k] 149 = 5 := ⟨8, by simp [Function.iterate_succ_apply', st149, st449, st271, st13, st43, st19, st61, st7]⟩

lemma ch197 : ∃ k, f^[k] 197 = 5 := ⟨6, by simp [Function.iterate_succ_apply', st197, st593, st17, st53, st11, st7]⟩

lemma ch223 : ∃ k, f^[k] 223 = 5 := ⟨6, by simp [Function.iterate_succ_apply', st223, st673, st17, st53, st11, st7]⟩

lemma ch227 : ∃ k, f^[k] 227 = 5 := ⟨6, by simp [Function.iterate_succ_apply', st227, st683, st17, st53, st11, st7]⟩

lemma ch229 : ∃ k, f^[k] 229 = 5 := ⟨5, by simp [Function.iterate_succ_apply', st229, st691, st2083, st37, st23]⟩

lemma ch239 : ∃ k, f^[k] 239 = 5 := ⟨7, by simp [Function.iterate_succ_apply', st239, st719, st433, st29, st89, st11, st7]⟩

lemma ch241 : ∃ k, f^[k] 241 = 5 := ⟨3, by simp [Function.iterate_succ_apply', st241, st733, st7]⟩

lemma ch269 : ∃ k, f^[k] 269 = 5 := ⟨11, by simp [Function.iterate_succ_apply', st269, st809, st347, st149, st449, st271, st13, st43, st19, st61, st7]⟩

lemma ch283 : ∃ k, f^[k] 283 = 5 := ⟨5, by simp [Function.iterate_succ_apply', st283, st859, st89, st11, st7]⟩

lemma small : ∀ p : ℕ, p < 300 → p.Prime → (2 * p + nextPrime p).Prime → ∃ k : ℕ, f^[k] p = 5 := by
  intro p hpN hp hs
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | exact ch2 | exact ch3 | exact ch5 | exact ch13 | exact ch17 | exact ch19 | exact ch29 | exact ch59 | exact ch79 | exact ch103 | exact ch109 | exact ch113 | exact ch149 | exact ch197 | exact ch223 | exact ch227 | exact ch229 | exact ch239 | exact ch241 | exact ch269 | exact ch283 | exact absurd hs nst7 | exact absurd hs nst11 | exact absurd hs nst23 | exact absurd hs nst31 | exact absurd hs nst37 | exact absurd hs nst41 | exact absurd hs nst43 | exact absurd hs nst47 | exact absurd hs nst53 | exact absurd hs nst61 | exact absurd hs nst67 | exact absurd hs nst71 | exact absurd hs nst73 | exact absurd hs nst83 | exact absurd hs nst89 | exact absurd hs nst97 | exact absurd hs nst101 | exact absurd hs nst107 | exact absurd hs nst127 | exact absurd hs nst131 | exact absurd hs nst137 | exact absurd hs nst139 | exact absurd hs nst151 | exact absurd hs nst157 | exact absurd hs nst163 | exact absurd hs nst167 | exact absurd hs nst173 | exact absurd hs nst179 | exact absurd hs nst181 | exact absurd hs nst191 | exact absurd hs nst193 | exact absurd hs nst199 | exact absurd hs nst211 | exact absurd hs nst233 | exact absurd hs nst251 | exact absurd hs nst257 | exact absurd hs nst263 | exact absurd hs nst271 | exact absurd hs nst277 | exact absurd hs nst281 | exact absurd hs nst293

def H1 : Prop := ∀ p : ℕ, 300 ≤ p → p.Prime → (2 * p + nextPrime p).Prime →
  ¬ (2 * (f p) + nextPrime (f p)).Prime → ∃ k : ℕ, f^[k] p = 5

def H2 : Prop := ∀ p : ℕ, 300 ≤ p → p.Prime → (2 * p + nextPrime p).Prime →
  (2 * (f p) + nextPrime (f p)).Prime → ∃ k : ℕ, f^[k] p = 5

theorem main : H1 → H2 → OMA.R_oeis_a392508_R1.H1 := by
  intro h1 h2 p hp hs
  by_cases hlt : p < 300
  · exact small p hlt hp hs
  · have hpN : 300 ≤ p := by omega
    by_cases h : (2 * (f p) + nextPrime (f p)).Prime
    · exact h2 p hpN hp hs h
    · exact h1 p hpN hp hs h


end OMA.R_oeis_a392508_R1_H1_R2
