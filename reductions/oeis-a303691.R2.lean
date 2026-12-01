import OMAStatements.S_oeis_a303691

-- Reduction oeis-a303691.R2 of A303691: a(n) is the number of 3-smooth numbers k such that prime(n)-k is also a prime number, where prime(n) stands for the n-th prime.
-- Credit: @hafidh561
-- This refines R1.  The finite base H1 (every prime 3 <= p <= 20000 has a 3-smooth k < p with
-- p - k prime) is proved in this file: a trial-division primality test is certified against
-- Nat.prime_def_le_sqrt, and one kernel computation per block of 2000 numbers checks the claim.
-- Only the tail H2 (p > 20000) remains open.

namespace OMA.R_oeis_a303691_R2

private abbrev isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

private lemma isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  rw [isPrimeB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨of_decide_eq_true h2, ?_⟩
  intro m hm2 hms
  have hmem : m ∈ List.range (Nat.sqrt n + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hms)
  have hd := of_decide_eq_true (hall m hmem)
  rcases hd with hlt | hnd
  · omega
  · exact hnd

private lemma isPrimeB_complete {n : ℕ} (h : n.Prime) : isPrimeB n = true := by
  rw [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.two_le, ?_⟩
  intro d hd
  rw [decide_eq_true_eq]
  by_cases hlt : d < 2
  · exact Or.inl hlt
  · refine Or.inr ?_
    have hds : d ≤ Nat.sqrt n := Nat.lt_succ_iff.mp (List.mem_range.mp hd)
    have hnn : n < n * n := by
      simpa using Nat.mul_lt_mul_of_pos_left h.one_lt h.pos
    have hdn : d < n := lt_of_le_of_lt hds (Nat.sqrt_lt.mpr hnn)
    rintro hdvd
    rcases h.eq_one_or_self_of_dvd d hdvd with h1 | hn
    · omega
    · omega

private abbrev P (p : ℕ) : Bool :=
  (List.range 15).any fun i => (List.range 10).any fun j =>
    2 ^ i * 3 ^ j < p && isPrimeB (p - 2 ^ i * 3 ^ j)

private lemma P_sound {p : ℕ} (h : P p = true) :
    ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime := by
  unfold P at h
  rw [List.any_eq_true] at h
  obtain ⟨i, hi, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, h⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlt, hp⟩ := h
  exact ⟨i, j, of_decide_eq_true hlt, isPrimeB_sound hp⟩

private abbrev Q (p : ℕ) : Bool := !isPrimeB p || P p

private lemma Q_sound {p : ℕ} (h : Q p = true) (hp : p.Prime) : P p = true := by
  unfold Q at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [isPrimeB_complete hp] at h
    simp at h
  · exact h

set_option maxHeartbeats 100000000 in
private lemma c1 : ∀ p ∈ Finset.Icc 3 2000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c2 : ∀ p ∈ Finset.Icc 2001 4000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c3 : ∀ p ∈ Finset.Icc 4001 6000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c4 : ∀ p ∈ Finset.Icc 6001 8000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c5 : ∀ p ∈ Finset.Icc 8001 10000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c6 : ∀ p ∈ Finset.Icc 10001 12000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c7 : ∀ p ∈ Finset.Icc 12001 14000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c8 : ∀ p ∈ Finset.Icc 14001 16000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c9 : ∀ p ∈ Finset.Icc 16001 18000, Q p = true := by decide +kernel

set_option maxHeartbeats 100000000 in
private lemma c10 : ∀ p ∈ Finset.Icc 18001 20000, Q p = true := by decide +kernel

private lemma table {p : ℕ} (hlo : 3 ≤ p) (hN : p ≤ 20000) : Q p = true := by
  by_cases h1 : p ≤ 2000
  · exact c1 p (Finset.mem_Icc.mpr ⟨hlo, h1⟩)
  by_cases h2 : p ≤ 4000
  · exact c2 p (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
  by_cases h3 : p ≤ 6000
  · exact c3 p (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
  by_cases h4 : p ≤ 8000
  · exact c4 p (Finset.mem_Icc.mpr ⟨by omega, h4⟩)
  by_cases h5 : p ≤ 10000
  · exact c5 p (Finset.mem_Icc.mpr ⟨by omega, h5⟩)
  by_cases h6 : p ≤ 12000
  · exact c6 p (Finset.mem_Icc.mpr ⟨by omega, h6⟩)
  by_cases h7 : p ≤ 14000
  · exact c7 p (Finset.mem_Icc.mpr ⟨by omega, h7⟩)
  by_cases h8 : p ≤ 16000
  · exact c8 p (Finset.mem_Icc.mpr ⟨by omega, h8⟩)
  by_cases h9 : p ≤ 18000
  · exact c9 p (Finset.mem_Icc.mpr ⟨by omega, h9⟩)
  · exact c10 p (Finset.mem_Icc.mpr ⟨by omega, hN⟩)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 20000 → p.Prime → 2 < p →
    ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime

def H2 : Prop :=
  ∀ p : ℕ, 20000 < p → p.Prime → 2 < p →
    ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime

theorem H1_proof : H1 := by
  intro p hp hprime hgt
  exact P_sound (Q_sound (table (by omega) hp) hprime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303691.main := by
  intro h1 h2 p hp hgt
  rcases Nat.lt_or_ge 20000 p with h | h
  · exact h2 p h hp hgt
  · exact h1 p h hp hgt

end OMA.R_oeis_a303691_R2
