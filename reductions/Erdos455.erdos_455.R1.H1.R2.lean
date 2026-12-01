import OMAReductions.R_Erdos455_erdos_455_R1

-- Reduction Erdos455.erdos_455.R1.H1.R2 of step Erdos455.erdos_455.R1.H1
-- Credit: @hafidh561
--
-- The step H1 claims that the values of the differences `d n = q (n+1) - q n` that are not
-- divisible by 3 have density zero among the values `<= D`.  This file proves two extreme cases
-- of that claim outright, and splits the surviving middle range in two.
--
-- * Bounded gaps (`∃ B, ∀ n, d n <= B`): proved here.  Then only the values `d n` for `n < B` can
--   occur at all, so at most `B + 1` values are ever counted, and `B + 1 <= ε D` for large `D`.
-- * Superlinear gaps (`∀ K, ∃ N, ∀ n >= N, K n <= d n`): proved here.  A value `v <= D` that occurs
--   at an index `n >= N` forces `K n <= v <= D`, so `n <= D / K`; the first `N` indices contribute
--   at most `N` further values.  Hence the count is at most `N + D/K + 3`, which is `<= ε D` once
--   `K >= 4/ε` and `D` is large.  (No divisibility argument enters this case.)
-- * The remaining case -- gaps unbounded but not eventually superlinear -- is left as two steps,
--   separated by whether `q 0 = 2`.  The distinction is structural: `q 0 = 2` forces `q 1 = 3` and
--   `d 0 = 1` odd, while `q 0 ≠ 2` makes every gap even; in the even case every repeated value of
--   `d` is a multiple of `6` before the mod-3 argument of the parent file applies.
--
-- A counterexample search is not applicable: the step quantifies over all admissible prime
-- sequences and is not decidable; what is proved here is a genuine case analysis of H1.

namespace OMA.R_Erdos455_erdos_455_R1_H1_R2

open Filter

/-- Residual step: `q 0 ≠ 2` (all gaps even), gaps unbounded, not eventually superlinear. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) → q 0 ≠ 2 →
    (∀ B : ℕ, ∃ n : ℕ, B < q (n + 1) - q n) →
    ¬ (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ q (n + 1) - q n) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      ({v : ℕ | v ≤ D ∧ ¬ 3 ∣ v ∧ ∃ n, q (n + 1) - q n = v}.ncard : ℝ) ≤ ε * D

/-- Residual step: `q 0 = 2`, gaps unbounded, not eventually superlinear. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) → q 0 = 2 →
    (∀ B : ℕ, ∃ n : ℕ, B < q (n + 1) - q n) →
    ¬ (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ q (n + 1) - q n) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      ({v : ℕ | v ≤ D ∧ ¬ 3 ∣ v ∧ ∃ n, q (n + 1) - q n = v}.ncard : ℝ) ≤ ε * D

/-- Turn a ceiling bound on `D` into `x ≤ ε D`. -/
private lemma eps_mul_ge_of_ceil_le {ε : ℝ} (hε : 0 < ε) {x : ℝ} {D : ℕ}
    (hD : Nat.ceil (x / ε) + 1 ≤ D) : x ≤ ε * D := by
  have h1 : x / ε ≤ (Nat.ceil (x / ε) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (x / ε) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show Nat.ceil (x / ε) ≤ D by omega)
  have h3 : x / ε ≤ (D : ℝ) := le_trans h1 h2
  calc x = ε * (x / ε) := (mul_div_cancel₀ x hε.ne').symm
    _ ≤ ε * (D : ℝ) := mul_le_mul_of_nonneg_left h3 hε.le

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1.H1 := by
  intro h1 h2 q hq hp ε hε
  set d : ℕ → ℕ := fun n => q (n + 1) - q n with hd
  by_cases hb : ∀ B : ℕ, ∃ n : ℕ, B < d n
  · by_cases hs : ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * n ≤ d n
    · -- superlinear gaps: only the first `D / K` indices can contribute a value `<= D`
      rw [eventually_atTop]
      set K : ℕ := Nat.ceil ((4 : ℝ) / ε) + 1 with hK
      have hKpos : 0 < K := by omega
      have h4K : (4 : ℝ) ≤ (K : ℝ) * ε := by
        have hle : (4 : ℝ) / ε ≤ (Nat.ceil ((4 : ℝ) / ε) : ℝ) := Nat.le_ceil _
        have hleK : (Nat.ceil ((4 : ℝ) / ε) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (show Nat.ceil ((4 : ℝ) / ε) ≤ K by omega)
        have h45 : (4 : ℝ) / ε ≤ (K : ℝ) := le_trans hle hleK
        have hmul : (4 : ℝ) / ε * ε ≤ (K : ℝ) * ε :=
          mul_le_mul_of_nonneg_right h45 hε.le
        have h4 : (4 : ℝ) / ε * ε = 4 := by field_simp
        rwa [h4] at hmul
      obtain ⟨N, hN⟩ := hs K
      refine ⟨Nat.ceil (((N + 3 : ℝ) * 4) / ε) + 1, fun D hD => ?_⟩
      have hND : ((N : ℝ) + 3) ≤ ε * (D : ℝ) / 4 := by
        have := eps_mul_ge_of_ceil_le hε (x := ((N + 3 : ℝ) * 4)) (D := D) (by
          push_cast
          exact hD)
        push_cast at this
        linarith
      have hDK : ((D / K : ℕ) : ℝ) ≤ ε * (D : ℝ) / 4 := by
        have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
        have hKinv : (1 : ℝ) / (K : ℝ) ≤ ε / 4 := by
          rw [div_le_iff₀ hKposR]
          nlinarith [h4K]
        have h1 : ((D / K : ℕ) : ℝ) ≤ (D : ℝ) / (K : ℝ) := Nat.cast_div_le
        calc ((D / K : ℕ) : ℝ) ≤ (D : ℝ) / (K : ℝ) := h1
          _ = (D : ℝ) * ((1 : ℝ) / (K : ℝ)) := by ring
          _ ≤ (D : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hKinv (Nat.cast_nonneg D)
          _ = ε * (D : ℝ) / 4 := by ring
      set A : Set ℕ := {v : ℕ | v ≤ D ∧ ¬ 3 ∣ v ∧ ∃ n, d n = v} with hA
      change (A.ncard : ℝ) ≤ ε * (D : ℝ)
      set T : Finset ℕ := (Finset.range (max N (D / K + 1))).image d with hT
      have hsub : A ⊆ (↑(insert (d 0) (insert (d 1) T)) : Set ℕ) := by
        intro v hv
        obtain ⟨hvD, -, n, hn⟩ := hv
        simp only [Finset.coe_insert, Finset.mem_coe, Set.mem_insert_iff]
        rcases n with _ | _ | m
        · exact Or.inl hn.symm
        · exact Or.inr (Or.inl hn.symm)
        · right; right
          have hmem : m + 2 ∈ Finset.range (max N (D / K + 1)) := by
            rw [Finset.mem_range]
            by_cases hmN : m + 2 < N
            · exact lt_of_lt_of_le hmN (le_max_left _ _)
            · have hle : K * (m + 2) ≤ d (m + 2) := hN _ (by omega)
              have hleD : d (m + 2) ≤ D := by rw [hn]; exact hvD
              have hmul : K * (m + 2) ≤ D := le_trans hle hleD
              have hdiv : m + 2 ≤ D / K := by
                rw [Nat.le_div_iff_mul_le hKpos]
                calc (m + 2) * K = K * (m + 2) := Nat.mul_comm _ _
                  _ ≤ D := hmul
              exact lt_of_lt_of_le (Nat.lt_succ_of_le hdiv) (le_max_right _ _)
          have hTmem : d (m + 2) ∈ T := by
            rw [hT]
            exact Finset.mem_image_of_mem d hmem
          rwa [hn] at hTmem
      have hcardA : A.ncard ≤ T.card + 2 := by
        have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at h1
        have h2 : (insert (d 0) (insert (d 1) T)).card ≤ T.card + 2 := by
          have a := Finset.card_insert_le (d 0) (insert (d 1) T)
          have b := Finset.card_insert_le (d 1) T
          omega
        omega
      have hTcard : (T.card : ℝ) ≤ (N : ℝ) + ((D / K : ℕ) : ℝ) + 1 := by
        rw [hT]
        have h := Finset.card_image_le (s := Finset.range (max N (D / K + 1))) (f := d)
        rw [Finset.card_range] at h
        have hc : ((max N (D / K + 1) : ℕ) : ℝ) ≤ (N : ℝ) + ((D / K : ℕ) : ℝ) + 1 := by
          have h2 : max N (D / K + 1) ≤ N + D / K + 1 := by
            rw [max_le_iff]
            constructor
            · exact le_trans (Nat.le_add_right N (D / K)) (Nat.le_succ _)
            · exact Nat.add_le_add_right (Nat.le_add_left (D / K) N) 1
          have h3 : ((max N (D / K + 1) : ℕ) : ℝ) ≤ ((N + D / K + 1 : ℕ) : ℝ) :=
            Nat.cast_le.2 h2
          have h4 : ((N + D / K + 1 : ℕ) : ℝ) = (N : ℝ) + ((D / K : ℕ) : ℝ) + 1 := by
            push_cast
            ring
          rw [h4] at h3
          exact h3
        exact le_trans (Nat.cast_le.2 h) hc
      have hfin : (A.ncard : ℝ) ≤ (T.card : ℝ) + 2 := by exact_mod_cast hcardA
      calc (A.ncard : ℝ) ≤ (T.card : ℝ) + 2 := hfin
        _ ≤ ((N : ℝ) + ((D / K : ℕ) : ℝ) + 1) + 2 := by linarith
        _ ≤ ε * (D : ℝ) := by
          have hED : (0 : ℝ) ≤ ε * (D : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg D)
          linarith
    · by_cases h0 : q 0 = 2
      · exact h2 q hq hp h0 (by simpa [hd] using hb) (by simpa [hd] using hs) ε hε
      · exact h1 q hq hp h0 (by simpa [hd] using hb) (by simpa [hd] using hs) ε hε
  · -- bounded gaps: only finitely many values can ever be counted
    push Not at hb
    obtain ⟨B, hB⟩ := hb
    have hB' : ∀ n, d n ≤ B := by
      intro n
      simpa only [not_lt] using hB n
    rw [eventually_atTop]
    refine ⟨Nat.ceil (((B + 1 : ℕ) : ℝ) / ε) + 1, fun D hD => ?_⟩
    have hBD : ((B + 1 : ℕ) : ℝ) ≤ ε * (D : ℝ) :=
      eps_mul_ge_of_ceil_le hε (x := ((B + 1 : ℕ) : ℝ)) (D := D) hD
    set A : Set ℕ := {v : ℕ | v ≤ D ∧ ¬ 3 ∣ v ∧ ∃ n, d n = v} with hA
    change (A.ncard : ℝ) ≤ ε * (D : ℝ)
    have hsub : A ⊆ (↑(Finset.range (B + 1)) : Set ℕ) := by
      intro v hv
      obtain ⟨-, -, n, hn⟩ := hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have := hB' n
      omega
    have hcard : A.ncard ≤ B + 1 := by
      have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_range] at h1
      exact h1
    calc (A.ncard : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ ε * (D : ℝ) := hBD

end OMA.R_Erdos455_erdos_455_R1_H1_R2
