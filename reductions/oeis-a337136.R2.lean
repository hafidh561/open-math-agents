import OMAStatements.S_oeis_a337136

-- Reduction oeis-a337136.R2 of A337136: a(1) = 1, a(2) = 2; for n > 1, a(n) = smallest positive number which has not yet appeared which has a common factor with a(n-2) + a(n-1).
-- Credit: @hafidh561
-- H1: every prime p >= 11 occurs. H2: occurring prime powers extend to higher powers.
-- main pins the first ten terms and then uses the greedy rule at prime powers: at an occurrence of p^k
-- every smaller positive multiple of p has appeared earlier.

namespace OMA.R_oeis_a337136_R2

open OMA.S_oeis_a337136

def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ p : ℕ, p.Prime → 11 ≤ p → ∃ n, 1 ≤ n ∧ a n = p

def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ p k : ℕ, p.Prime → 1 ≤ k →
  (∃ n, 1 ≤ n ∧ a n = p^k) → ∃ l, k < l ∧ ∃ n, 1 ≤ n ∧ a n = p^l

lemma a3_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 3 = 3 := by
  have hS := ha.2.2 3 (by norm_num)
  have hs : a 1 + a 2 = 3 := by norm_num [ha.1, ha.2.1]
  have hmem : (3:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 3, a i ≠ m) ∧
      Nat.gcd m (a (3 - 2) + a (3 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1]
    · change Nat.gcd 3 (a 1 + a 2) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 3 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 3 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  omega

lemma a4_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 4 = 5 := by
  have h3 : a 3 = 3 := a3_eq ha
  have hS := ha.2.2 4 (by norm_num)
  have hs : a 2 + a 3 = 5 := by norm_num [ha.2.1, h3]
  have hmem : (5:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 4, a i ≠ m) ∧
      Nat.gcd m (a (4 - 2) + a (4 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3]
    · change Nat.gcd 5 (a 2 + a 3) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 4 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 4 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 4 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have g4 : Nat.gcd 4 (a 2 + a 3) = 1 := by rw [hs]; decide
  have e4 : a 4 ≠ 4 := by intro h; exact hg (by rw [h]; change Nat.gcd 4 (a 2 + a 3) = 1; exact g4)
  omega

lemma a5_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 5 = 4 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have hS := ha.2.2 5 (by norm_num)
  have hs : a 3 + a 4 = 8 := by norm_num [h3, h4]
  have hmem : (4:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 5, a i ≠ m) ∧
      Nat.gcd m (a (5 - 2) + a (5 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4]
    · change Nat.gcd 4 (a 3 + a 4) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 5 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 5 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 5 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  omega

lemma a6_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 6 = 6 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have h5 : a 5 = 4 := a5_eq ha
  have hS := ha.2.2 6 (by norm_num)
  have hs : a 4 + a 5 = 9 := by norm_num [h4, h5]
  have hmem : (6:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 6, a i ≠ m) ∧
      Nat.gcd m (a (6 - 2) + a (6 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4, h5]
    · change Nat.gcd 6 (a 4 + a 5) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 6 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 6 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 6 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have e4 : a 6 ≠ 4 := by rw [← h5]; exact (hun 5 (by norm_num [Finset.mem_Ico])).symm
  have e5 : a 6 ≠ 5 := by rw [← h4]; exact (hun 4 (by norm_num [Finset.mem_Ico])).symm
  omega

lemma a7_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 7 = 8 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have h5 : a 5 = 4 := a5_eq ha
  have h6 : a 6 = 6 := a6_eq ha
  have hS := ha.2.2 7 (by norm_num)
  have hs : a 5 + a 6 = 10 := by norm_num [h5, h6]
  have hmem : (8:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 7, a i ≠ m) ∧
      Nat.gcd m (a (7 - 2) + a (7 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4, h5, h6]
    · change Nat.gcd 8 (a 5 + a 6) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 7 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 7 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 7 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have e4 : a 7 ≠ 4 := by rw [← h5]; exact (hun 5 (by norm_num [Finset.mem_Ico])).symm
  have e5 : a 7 ≠ 5 := by rw [← h4]; exact (hun 4 (by norm_num [Finset.mem_Ico])).symm
  have e6 : a 7 ≠ 6 := by rw [← h6]; exact (hun 6 (by norm_num [Finset.mem_Ico])).symm
  have g7 : Nat.gcd 7 (a 5 + a 6) = 1 := by rw [hs]; decide
  have e7 : a 7 ≠ 7 := by intro h; exact hg (by rw [h]; change Nat.gcd 7 (a 5 + a 6) = 1; exact g7)
  omega

lemma a8_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 8 = 7 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have h5 : a 5 = 4 := a5_eq ha
  have h6 : a 6 = 6 := a6_eq ha
  have h7 : a 7 = 8 := a7_eq ha
  have hS := ha.2.2 8 (by norm_num)
  have hs : a 6 + a 7 = 14 := by norm_num [h6, h7]
  have hmem : (7:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 8, a i ≠ m) ∧
      Nat.gcd m (a (8 - 2) + a (8 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4, h5, h6, h7]
    · change Nat.gcd 7 (a 6 + a 7) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 8 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 8 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 8 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have e4 : a 8 ≠ 4 := by rw [← h5]; exact (hun 5 (by norm_num [Finset.mem_Ico])).symm
  have e5 : a 8 ≠ 5 := by rw [← h4]; exact (hun 4 (by norm_num [Finset.mem_Ico])).symm
  have e6 : a 8 ≠ 6 := by rw [← h6]; exact (hun 6 (by norm_num [Finset.mem_Ico])).symm
  omega

lemma a9_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 9 = 9 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have h5 : a 5 = 4 := a5_eq ha
  have h6 : a 6 = 6 := a6_eq ha
  have h7 : a 7 = 8 := a7_eq ha
  have h8 : a 8 = 7 := a8_eq ha
  have hS := ha.2.2 9 (by norm_num)
  have hs : a 7 + a 8 = 15 := by norm_num [h7, h8]
  have hmem : (9:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 9, a i ≠ m) ∧
      Nat.gcd m (a (9 - 2) + a (9 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4, h5, h6, h7, h8]
    · change Nat.gcd 9 (a 7 + a 8) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 9 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 9 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 9 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have e4 : a 9 ≠ 4 := by rw [← h5]; exact (hun 5 (by norm_num [Finset.mem_Ico])).symm
  have e5 : a 9 ≠ 5 := by rw [← h4]; exact (hun 4 (by norm_num [Finset.mem_Ico])).symm
  have e6 : a 9 ≠ 6 := by rw [← h6]; exact (hun 6 (by norm_num [Finset.mem_Ico])).symm
  have e7 : a 9 ≠ 7 := by rw [← h8]; exact (hun 8 (by norm_num [Finset.mem_Ico])).symm
  have e8 : a 9 ≠ 8 := by rw [← h7]; exact (hun 7 (by norm_num [Finset.mem_Ico])).symm
  omega

lemma a10_eq {a : ℕ → ℕ} (ha : IsA337136 a) : a 10 = 10 := by
  have h3 : a 3 = 3 := a3_eq ha
  have h4 : a 4 = 5 := a4_eq ha
  have h5 : a 5 = 4 := a5_eq ha
  have h6 : a 6 = 6 := a6_eq ha
  have h7 : a 7 = 8 := a7_eq ha
  have h8 : a 8 = 7 := a8_eq ha
  have h9 : a 9 = 9 := a9_eq ha
  have hS := ha.2.2 10 (by norm_num)
  have hs : a 8 + a 9 = 16 := by norm_num [h8, h9]
  have hmem : (10:ℕ) ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 10, a i ≠ m) ∧
      Nat.gcd m (a (10 - 2) + a (10 - 1)) ≠ 1} := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      interval_cases i <;> simp_all [ha.1, ha.2.1, h3, h4, h5, h6, h7, h8, h9]
    · change Nat.gcd 10 (a 8 + a 9) ≠ 1
      rw [hs]; decide
  obtain ⟨h1, hun, hg⟩ := hS.1
  refine le_antisymm (hS.2 hmem) ?_
  have e1 : a 10 ≠ 1 := by rw [← ha.1]; exact (hun 1 (by norm_num [Finset.mem_Ico])).symm
  have e2 : a 10 ≠ 2 := by rw [← ha.2.1]; exact (hun 2 (by norm_num [Finset.mem_Ico])).symm
  have e3 : a 10 ≠ 3 := by rw [← h3]; exact (hun 3 (by norm_num [Finset.mem_Ico])).symm
  have e4 : a 10 ≠ 4 := by rw [← h5]; exact (hun 5 (by norm_num [Finset.mem_Ico])).symm
  have e5 : a 10 ≠ 5 := by rw [← h4]; exact (hun 4 (by norm_num [Finset.mem_Ico])).symm
  have e6 : a 10 ≠ 6 := by rw [← h6]; exact (hun 6 (by norm_num [Finset.mem_Ico])).symm
  have e7 : a 10 ≠ 7 := by rw [← h8]; exact (hun 8 (by norm_num [Finset.mem_Ico])).symm
  have e8 : a 10 ≠ 8 := by rw [← h7]; exact (hun 7 (by norm_num [Finset.mem_Ico])).symm
  have e9 : a 10 ≠ 9 := by rw [← h9]; exact (hun 9 (by norm_num [Finset.mem_Ico])).symm
  omega


lemma earlier_multiple {a : ℕ → ℕ} (ha : IsA337136 a) {p k n m : ℕ}
    (hp : p.Prime) (hn : 3 ≤ n) (he : a n = p^k)
    (hm : 1 ≤ m) (hd : p ∣ m) (hlt : m < p^k) :
    ∃ i ∈ Finset.Ico 1 n, a i = m := by
  have step := ha.2.2 n hn
  have hg := step.1.2.2
  rw [he] at hg
  have hs : p ∣ a (n - 2) + a (n - 1) := by
    by_contra h
    exact hg ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
  by_contra miss
  have unused : ∀ i ∈ Finset.Ico 1 n, a i ≠ m := fun i hi hi' => miss ⟨i, hi, hi'⟩
  have common : Nat.gcd m (a (n-2) + a (n-1)) ≠ 1 := by
    intro eq
    have h := Nat.dvd_gcd hd hs
    rw [eq] at h
    exact hp.ne_one (Nat.eq_one_of_dvd_one h)
  have minimal := step.2 (show m ∈ _ from ⟨hm, unused, common⟩)
  omega

lemma occurs_pow {a : ℕ → ℕ} (ha : IsA337136 a) (h1 : H1)
    {p : ℕ} (hp : p.Prime) : ∃ k, 1 ≤ k ∧ ∃ n, 1 ≤ n ∧ a n = p^k := by
  by_cases hbig : 11 ≤ p
  · obtain ⟨n, hn, he⟩ := h1 a ha p hp hbig
    exact ⟨1, by norm_num, n, hn, by rw [pow_one]; exact he⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hle : p ≤ 10 := by omega
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by norm_num)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hp (by norm_num)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, 2, by norm_num, by rw [pow_one]; exact ha.2.1⟩
    · exact ⟨1, by norm_num, 3, by norm_num, by rw [pow_one]; exact a3_eq ha⟩
    · exact ⟨1, by norm_num, 4, by norm_num, by rw [pow_one]; exact a4_eq ha⟩
    · exact ⟨1, by norm_num, 8, by norm_num, by rw [pow_one]; exact a8_eq ha⟩

lemma high_power {a : ℕ → ℕ} (ha : IsA337136 a) (h1 : H1) (h2 : H2)
    {p : ℕ} (hp : p.Prime) (b : ℕ) : ∃ k, b ≤ k ∧ 1 ≤ k ∧ ∃ n, 1 ≤ n ∧ a n = p^k := by
  induction b with
  | zero =>
    obtain ⟨k, hk, h⟩ := occurs_pow ha h1 hp
    exact ⟨k, by omega, hk, h⟩
  | succ b ih =>
    obtain ⟨k, hb, hk, h⟩ := ih
    obtain ⟨l, hl, h'⟩ := h2 a ha p k hp hk h
    exact ⟨l, by omega, by omega, h'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337136.main := by
  intro h1 h2 a ha m hm
  by_cases hsmall : m ≤ 10
  · interval_cases m
    · exact ⟨1, by norm_num, ha.1⟩
    · exact ⟨2, by norm_num, ha.2.1⟩
    · exact ⟨3, by norm_num, a3_eq ha⟩
    · exact ⟨5, by norm_num, a5_eq ha⟩
    · exact ⟨4, by norm_num, a4_eq ha⟩
    · exact ⟨6, by norm_num, a6_eq ha⟩
    · exact ⟨8, by norm_num, a8_eq ha⟩
    · exact ⟨7, by norm_num, a7_eq ha⟩
    · exact ⟨9, by norm_num, a9_eq ha⟩
    · exact ⟨10, by norm_num, a10_eq ha⟩
  · push_neg at hsmall
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨k, hk, hk1, n, hn, he⟩ := high_power ha h1 h2 hp m
    have hlt : m < p^k := by
      calc m < 2^m := Nat.lt_two_pow_self
        _ ≤ p^m := Nat.pow_le_pow_left hp.two_le m
        _ ≤ p^k := pow_le_pow_right' hp.one_le hk
    have hn3 : 3 ≤ n := by
      by_contra h
      push_neg at h
      interval_cases n
      · rw [ha.1] at he; rw [← he] at hlt; omega
      · rw [ha.2.1] at he; rw [← he] at hlt; omega
    obtain ⟨i, hi, hia⟩ := earlier_multiple ha hp hn3 he hm hd hlt
    exact ⟨i, (Finset.mem_Ico.mp hi).1, hia⟩

end OMA.R_oeis_a337136_R2
