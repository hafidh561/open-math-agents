import OMAReductions.R_oeis_a329263_R1

/-!
Reduction oeis-a329263.R1.H2.R1 of step oeis-a329263.R1.H2 (hypothesis H2 of
reduction oeis-a329263.R1).  The step asks for descent below the start for every
`y >= 2` with `y % 512` in a fixed list of 98 classes.

This reduction proves the finite part `y < 4096` outright by kernel computation
and splits the remaining tail by `y % 512` into the 49 classes congruent to 3
and the 49 classes congruent to 4 modulo 8.
-/

namespace OMA.R_oeis_a329263_R1_H2_R1

open OMA.S_oeis_a329263

/-- The 98 classes of the parent step. -/
private def L : List ℕ := [3, 4, 11, 19, 20, 27, 36, 44, 51, 52, 59, 60, 67, 68, 76, 83, 84, 91, 107, 108, 115, 116, 123, 124, 131, 139, 140, 147, 148, 155, 164, 171, 172, 179, 180, 187, 188, 196, 203, 204, 211, 212, 219, 228, 235, 236, 243, 244, 251, 259, 260, 267, 268, 275, 276, 283, 292, 299, 300, 307, 308, 316, 323, 324, 331, 332, 339, 340, 356, 363, 364, 371, 379, 380, 387, 388, 395, 396, 403, 411, 420, 427, 428, 436, 443, 444, 451, 452, 459, 460, 468, 475, 484, 491, 499, 500, 507, 508]

/-- The 49 classes congruent to 3 modulo 8. -/
private def L3 : List ℕ := [3, 11, 19, 27, 51, 59, 67, 83, 91, 107, 115, 123, 131, 139, 147, 155, 171, 179, 187, 203, 211, 219, 235, 243, 251, 259, 267, 275, 283, 299, 307, 323, 331, 339, 363, 371, 379, 387, 395, 403, 411, 427, 443, 451, 459, 475, 491, 499, 507]

/-- The 49 classes congruent to 4 modulo 8. -/
private def L4 : List ℕ := [4, 20, 36, 44, 52, 60, 68, 76, 84, 108, 116, 124, 140, 148, 164, 172, 180, 188, 196, 204, 212, 228, 236, 244, 260, 268, 276, 292, 300, 308, 316, 324, 332, 340, 356, 364, 380, 388, 396, 420, 428, 436, 444, 452, 460, 468, 484, 500, 508]

/-- Tail descent for the classes `3` modulo 8. -/
def H1 : Prop := ∀ y : ℕ, 4096 ≤ y → y % 512 ∈ L3 → ∃ k : ℕ, (f^[k]) y < y

/-- Tail descent for the classes `4` modulo 8. -/
def H2 : Prop := ∀ y : ℕ, 4096 ≤ y → y % 512 ∈ L4 → ∃ k : ℕ, (f^[k]) y < y
set_option maxRecDepth 4000 in
lemma fin_0 : ∀ z : Fin 512, 2 ≤ 512 * 0 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 0 + z.1) < 512 * 0 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_1 : ∀ z : Fin 512, 2 ≤ 512 * 1 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 1 + z.1) < 512 * 1 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_2 : ∀ z : Fin 512, 2 ≤ 512 * 2 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 2 + z.1) < 512 * 2 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_3 : ∀ z : Fin 512, 2 ≤ 512 * 3 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 3 + z.1) < 512 * 3 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_4 : ∀ z : Fin 512, 2 ≤ 512 * 4 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 4 + z.1) < 512 * 4 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_5 : ∀ z : Fin 512, 2 ≤ 512 * 5 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 5 + z.1) < 512 * 5 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_6 : ∀ z : Fin 512, 2 ≤ 512 * 6 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 6 + z.1) < 512 * 6 + z.1 := by decide
set_option maxRecDepth 4000 in
lemma fin_7 : ∀ z : Fin 512, 2 ≤ 512 * 7 + z.1 → z.1 ∈ L →
    ∃ k : Fin 180, (f^[↑k]) (512 * 7 + z.1) < 512 * 7 + z.1 := by decide
lemma finite (y : ℕ) (hy : 2 ≤ y) (hlt : y < 4096) (hm : y % 512 ∈ L) :
    ∃ k : ℕ, (f^[k]) y < y := by
  have hz : y % 512 < 512 := Nat.mod_lt _ (by norm_num)
  have hyy : 512 * (y / 512) + y % 512 = y := Nat.div_add_mod y 512
  have hq : y / 512 < 8 := by omega
  interval_cases h : y / 512
  · have h2 : 2 ≤ 512 * 0 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_0 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 1 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_1 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 2 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_2 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 3 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_3 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 4 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_4 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 5 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_5 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 6 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_6 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩
  · have h2 : 2 ≤ 512 * 7 + y % 512 := by
      have h2 := hy
      rw [← hyy] at h2
      exact h2
    obtain ⟨k, hk⟩ := fin_7 ⟨y % 512, hz⟩ h2 hm
    exact ⟨↑k, by rw [← hyy]; exact hk⟩

/-- The 98 classes split into `L3` and `L4`. -/
lemma partition (m : ℕ) (hm : m ∈ L) (hlt : m < 512) : m ∈ L3 ∨ m ∈ L4 := by
  interval_cases m <;>
    first
      | exact Or.inl (by decide)
      | exact Or.inr (by decide)
      | (exfalso; revert hm; decide)

theorem main : H1 → H2 → OMA.R_oeis_a329263_R1.H2 := by
  intro h1 h2 y hy hmem
  by_cases hbig : 4096 ≤ y
  · have hsplit : y % 512 ∈ L3 ∨ y % 512 ∈ L4 :=
      partition (y % 512) hmem (Nat.mod_lt _ (by norm_num))
    rcases hsplit with h | h
    · exact h1 y hbig h
    · exact h2 y hbig h
  · exact finite y hy (by omega) hmem

end OMA.R_oeis_a329263_R1_H2_R1
