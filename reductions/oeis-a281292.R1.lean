
import OMAStatements.S_oeis_a281292

namespace OMA.R_oeis_a281292_R1

open OMA.S_oeis_a281292

private def W (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m)

lemma mem_W_iff {m a b : ℕ} : (a, b) ∈ W m ↔ a ≤ b ∧ a ^ 2 + b ^ 2 = m := by
  constructor
  · intro h
    rw [W, Finset.mem_filter] at h
    simpa using h.2
  · rintro ⟨hab, h⟩
    have ha2 : a ^ 2 ≤ m := by omega
    have hb2 : b ^ 2 ≤ m := by omega
    have ha : a ≤ m := le_trans (Nat.le_sqrt'.mpr ha2) (Nat.sqrt_le_self m)
    have hb : b ≤ m := le_trans (Nat.le_sqrt'.mpr hb2) (Nat.sqrt_le_self m)
    rw [W, Finset.mem_filter]
    refine ⟨?_, hab, h⟩
    simp [Finset.mem_product, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb]

lemma inA_iff (m : ℕ) : InA281292 m ↔ Squarefree m ∧ (W m).card = 1 := by
  constructor
  · rintro ⟨hs, p, hp, huniq⟩
    refine ⟨hs, ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext q
    rw [mem_W_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hq1, hq2⟩
      exact huniq q ⟨hq1, hq2⟩
    · intro h
      subst h
      exact hp
  · rintro ⟨hs, hcard⟩
    rw [Finset.card_eq_one] at hcard
    obtain ⟨p, hp⟩ := hcard
    refine ⟨hs, p, ?_, ?_⟩
    · have hpm : p ∈ W m := by rw [hp]; exact Finset.mem_singleton_self p
      exact mem_W_iff.mp hpm
    · intro q hq
      have hq' : q ∈ W m := mem_W_iff.mpr hq
      rw [hp] at hq'
      exact Finset.mem_singleton.mp hq'

lemma inA_of {m : ℕ} (hm : Squarefree m) (hc : (W m).card = 1) : InA281292 m :=
  (inA_iff m).mpr ⟨hm, hc⟩

lemma sf2 {p : ℕ} (hp : Nat.Prime p) (h2 : Nat.Coprime 2 p) : Squarefree (2 * p) :=
  (Nat.squarefree_mul h2).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, hp.squarefree⟩

set_option maxRecDepth 100000 in
lemma c1 : (W 1).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c2 : (W 2).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c5 : (W 5).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c10 : (W 10).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c17 : (W 17).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c26 : (W 26).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c37 : (W 37).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c34 : (W 34).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c53 : (W 53).card = 1 := by decide
set_option maxRecDepth 100000 in
lemma c82 : (W 82).card = 1 := by decide

def H1 : Prop :=
  ∀ n : ℕ, 10 < n → Odd n → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → Even n → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281292.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 10
  · interval_cases n
    · refine ⟨0, 1, by norm_num, ?_⟩
      have hm : (((0 : ℤ) ^ 2 + (1 : ℤ) ^ 2).toNat) = 1 := by decide
      rw [hm]; exact inA_of (by norm_num) c1
    · refine ⟨1, 1, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (1 : ℤ) ^ 2).toNat) = 2 := by decide
      rw [hm]; exact inA_of (by norm_num : Nat.Prime 2).squarefree c2
    · refine ⟨1, 2, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (2 : ℤ) ^ 2).toNat) = 5 := by decide
      rw [hm]; exact inA_of (by norm_num : Nat.Prime 5).squarefree c5
    · refine ⟨1, 3, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (3 : ℤ) ^ 2).toNat) = 10 := by decide
      rw [hm]; exact inA_of (sf2 (by norm_num : Nat.Prime 5) (by norm_num)) c10
    · refine ⟨1, 4, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (4 : ℤ) ^ 2).toNat) = 17 := by decide
      rw [hm]; exact inA_of (by norm_num : Nat.Prime 17).squarefree c17
    · refine ⟨1, 5, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (5 : ℤ) ^ 2).toNat) = 26 := by decide
      rw [hm]; exact inA_of (sf2 (by norm_num : Nat.Prime 13) (by norm_num)) c26
    · refine ⟨1, 6, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (6 : ℤ) ^ 2).toNat) = 37 := by decide
      rw [hm]; exact inA_of (by norm_num : Nat.Prime 37).squarefree c37
    · refine ⟨3, 5, by norm_num, ?_⟩
      have hm : (((3 : ℤ) ^ 2 + (5 : ℤ) ^ 2).toNat) = 34 := by decide
      rw [hm]; exact inA_of (sf2 (by norm_num : Nat.Prime 17) (by norm_num)) c34
    · refine ⟨2, 7, by norm_num, ?_⟩
      have hm : (((2 : ℤ) ^ 2 + (7 : ℤ) ^ 2).toNat) = 53 := by decide
      rw [hm]; exact inA_of (by norm_num : Nat.Prime 53).squarefree c53
    · refine ⟨1, 9, by norm_num, ?_⟩
      have hm : (((1 : ℤ) ^ 2 + (9 : ℤ) ^ 2).toNat) = 82 := by decide
      rw [hm]; exact inA_of (sf2 (by norm_num : Nat.Prime 41) (by norm_num)) c82
  · have hN' : 10 < n := by omega
    rcases Nat.even_or_odd n with hev | hod
    · exact h2 n hN' hev
    · exact h1 n hN' hod

end OMA.R_oeis_a281292_R1
