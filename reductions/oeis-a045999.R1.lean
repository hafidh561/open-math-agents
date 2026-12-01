import OMAStatements.S_oeis_a045999

-- Reduction oeis-a045999.R1 of A045999: Length of n-th term of binary Gleichniszahlen-Reihe (BGR)
-- sequence A045998.  The first 16 length-blocks of the conjectured formula (indices t < 37) are
-- verified here by computation; H1-H3 are the residual statements about the tail.

namespace OMA.R_oeis_a045999_R1

open OMA.S_oeis_a045999

/-- Every index from 37 on has an even length `2*m` with `m > 16`. -/
def H1 : Prop := ∀ t : ℕ, 37 ≤ t → ∃ m : ℕ, 16 < m ∧ (word (t + 1)).length = 2 * m

/-- The lengths from index 37 on are nondecreasing. -/
def H2 : Prop := ∀ a b : ℕ, 37 ≤ a → a ≤ b → (word (a + 1)).length ≤ (word (b + 1)).length

/-- The conjectured block formula holds for all block numbers `m > 16`. -/
def H3 : Prop := ∀ m : ℕ, 16 < m → ∃ start : ℕ, ∀ t : ℕ,
  ((word (t + 1)).length = 2 * m ↔ start ≤ t ∧ t < start + duration m)

lemma dur1 : duration 1 = 2 := by unfold duration; norm_num
lemma dur2 : duration 2 = 1 := by unfold duration; norm_num
lemma dur3 : duration 3 = 3 := by unfold duration; norm_num
lemma dur4 : duration 4 = 1 := by unfold duration; norm_num
lemma dur5 : duration 5 = 5 := by unfold duration; norm_num; exact ⟨1, by norm_num⟩
lemma dur6 : duration 6 = 1 := by unfold duration; norm_num
lemma dur7 : duration 7 = 3 := by unfold duration; norm_num
lemma dur8 : duration 8 = 1 := by unfold duration; norm_num
lemma dur9 : duration 9 = 3 := by unfold duration; norm_num
lemma dur10 : duration 10 = 1 := by unfold duration; norm_num
lemma dur11 : duration 11 = 7 := by unfold duration; norm_num; exact ⟨2, by norm_num⟩
lemma dur12 : duration 12 = 1 := by unfold duration; norm_num
lemma dur13 : duration 13 = 3 := by unfold duration; norm_num
lemma dur14 : duration 14 = 1 := by unfold duration; norm_num
lemma dur15 : duration 15 = 3 := by unfold duration; norm_num
lemma dur16 : duration 16 = 1 := by unfold duration; norm_num

lemma durD_eq (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ 16) :
    ([2,1,3,1,5,1,3,1,3,1,7,1,3,1,3,1] : List ℕ).getD (m - 1) 0 = duration m := by
  interval_cases m <;> simp [dur1, dur2, dur3, dur4, dur5, dur6, dur7, dur8, dur9, dur10, dur11, dur12, dur13, dur14, dur15, dur16]

lemma startA_bound (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ 16) :
    ([0,2,3,6,7,12,13,16,17,20,21,28,29,32,33,36] : List ℕ).getD (m - 1) 0 + duration m ≤ 37 := by
  interval_cases m <;> simp [dur1, dur2, dur3, dur4, dur5, dur6, dur7, dur8, dur9, dur10, dur11, dur12, dur13, dur14, dur15, dur16] <;> norm_num

lemma block_finite :
    ∀ m : Fin 17, 1 ≤ (m : ℕ) → ∀ t : Fin 37,
      ((word ((t : ℕ) + 1)).length = 2 * (m : ℕ) ↔
        ([0,2,3,6,7,12,13,16,17,20,21,28,29,32,33,36] : List ℕ).getD ((m : ℕ) - 1) 0 ≤ (t : ℕ) ∧
          (t : ℕ) < ([0,2,3,6,7,12,13,16,17,20,21,28,29,32,33,36] : List ℕ).getD ((m : ℕ) - 1) 0 +
            ([2,1,3,1,5,1,3,1,3,1,7,1,3,1,3,1] : List ℕ).getD ((m : ℕ) - 1) 0) := by
  decide +kernel

lemma mono_finite :
    ∀ a b : Fin 37, a ≤ b →
      (word ((a : ℕ) + 1)).length ≤ (word ((b : ℕ) + 1)).length := by
  decide +kernel

lemma even_finite :
    ∀ t : Fin 37, ∃ m : Fin 17, 0 < (m : ℕ) ∧ (word ((t : ℕ) + 1)).length = 2 * (m : ℕ) := by
  decide +kernel

lemma word_zero : (word 0).length = 1 := by decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a045999.main := by
  intro h1 h2 h3
  refine ⟨word_zero, ?_, ?_, ?_⟩
  · intro a b hab
    change (word (a + 1)).length ≤ (word (b + 1)).length
    by_cases hb : b < 37
    · exact mono_finite ⟨a, by omega⟩ ⟨b, hb⟩ hab
    · have hbT : 37 ≤ b := by omega
      by_cases ha : a < 37
      · obtain ⟨ma, hma0, hva⟩ := even_finite ⟨a, ha⟩
        obtain ⟨mb, hmb, hvb⟩ := h1 b hbT
        have hva' : (word (a + 1)).length = 2 * (ma : ℕ) := hva
        have hvb' : (word (b + 1)).length = 2 * (mb : ℕ) := hvb
        have hma : (ma : ℕ) ≤ 16 := by omega
        omega
      · have haT : 37 ≤ a := by omega
        exact h2 a b haT hab
  · intro t
    by_cases ht : t < 37
    · obtain ⟨m, hm0, hv⟩ := even_finite ⟨t, ht⟩
      refine ⟨m, by omega, ?_⟩
      simpa using hv
    · obtain ⟨m, hm, hv⟩ := h1 t (by omega)
      exact ⟨m, by omega, hv⟩
  · intro m hm0
    by_cases hmM : m ≤ 16
    · refine ⟨([0,2,3,6,7,12,13,16,17,20,21,28,29,32,33,36] : List ℕ).getD (m - 1) 0, ?_⟩
      intro t
      by_cases ht : t < 37
      · have hb := block_finite ⟨m, by omega⟩ hm0 ⟨t, ht⟩
        rw [durD_eq m hm0 hmM] at hb
        exact hb
      · have htT : 37 ≤ t := by omega
        obtain ⟨m', hm', he⟩ := h1 t htT
        have hbd : ([0,2,3,6,7,12,13,16,17,20,21,28,29,32,33,36] : List ℕ).getD (m - 1) 0 + duration m ≤ 37 := startA_bound m hm0 hmM
        constructor
        · intro h
          omega
        · rintro ⟨h1', h2'⟩
          omega
    · exact h3 m (by omega)

end OMA.R_oeis_a045999_R1
