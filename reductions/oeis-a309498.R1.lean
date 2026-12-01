import OMAStatements.S_oeis_a309498

-- Reduction oeis-a309498.R1 of A309498: Least number k > 0 such that 4*p^2*k^2 + 1 is prime, where p = prime(n) is the n-th prime.
-- Credit: @hafidh561
--
-- Elementary content proved here completely: for k >= 2 let T = (3k)! and, for each
-- 1 <= j < k, let q_j be a prime divisor of (2jT)^2 + 1.  Then q_j > 3k, so q_j does not
-- divide T, and every p with p = T (mod q_j) satisfies q_j | 4p^2j^2 + 1.
-- Hence any prime p > M = prod_j q_j with p % M = T % M has all 4p^2j^2 + 1 (1 <= j < k)
-- divisible by q_j and larger than q_j, i.e. composite.  What remains is the classical
-- Dickson / Schinzel Hypothesis H input in an arithmetic progression (H2 below), and its
-- k = 1 instance (H1).

namespace OMA.R_oeis_a309498_R1

/-- The k = 1 instance: infinitely many primes p with 4p^2 + 1 prime
(Dickson's conjecture for 4x^2 + 1 at prime arguments). -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ (4 * p ^ 2 * 1 ^ 2 + 1).Prime}.Infinite

/-- Dickson's conjecture (special case of Schinzel's Hypothesis H) for 4*k^2*x^2 + 1 in an
arithmetic progression, with the usual admissibility condition: no prime dividing the
modulus M divides the value 4k^2r^2 + 1 at the residue r. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ M r : ℕ, 0 < M → Nat.Coprime r M →
    (∀ q : ℕ, q.Prime → q ∣ M → ¬ q ∣ 4 * k ^ 2 * r ^ 2 + 1) →
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ p % M = r % M ∧ (4 * p ^ 2 * k ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309498.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- k = 1: the minimality clause is vacuous
    have hk1 : k = 1 := by omega
    subst hk1
    have hEq : {p : ℕ | p.Prime ∧ (4 * p ^ 2 * 1 ^ 2 + 1).Prime ∧
        ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ (4 * p ^ 2 * j ^ 2 + 1).Prime}
        = {p : ℕ | p.Prime ∧ (4 * p ^ 2 * 1 ^ 2 + 1).Prime} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, _⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, b, fun j hj1 hj2 => absurd hj2 (by omega)⟩
    rw [hEq]
    exact h1
  · -- k >= 2
    classical
    set T : ℕ := Nat.factorial (3 * k) with hT
    have hTpos : 0 < T := by rw [hT]; exact Nat.factorial_pos _
    have hex : ∀ j : ℕ, 1 ≤ j → ∃ q : ℕ, q.Prime ∧ q ∣ (2 * j * T) ^ 2 + 1 := by
      intro j hj
      have hm : 0 < 2 * j * T := Nat.mul_pos (by omega) hTpos
      have hsq : 0 < (2 * j * T) ^ 2 := pow_pos hm 2
      have hne : (2 * j * T) ^ 2 + 1 ≠ 1 := by omega
      exact Nat.exists_prime_and_dvd hne
    let q : ℕ → ℕ := fun j => if h : 1 ≤ j then (hex j h).choose else 2
    have hqps : ∀ j : ℕ, 1 ≤ j → (q j).Prime := by
      intro j hj
      simp only [q, dif_pos hj]
      exact (hex j hj).choose_spec.1
    have hqds : ∀ j : ℕ, 1 ≤ j → q j ∣ (2 * j * T) ^ 2 + 1 := by
      intro j hj
      simp only [q, dif_pos hj]
      exact (hex j hj).choose_spec.2
    set I : Finset ℕ := Finset.Icc 1 (k - 1) with hI
    set M : ℕ := (∏ j ∈ I, q j) with hM
    have hmem : ∀ j ∈ I, 1 ≤ j := by
      intro j hj
      rw [hI] at hj
      exact (Finset.mem_Icc.mp hj).1
    have hMpos : 0 < M := by
      rw [hM]
      exact Finset.prod_pos (fun j hj => (hqps j (hmem j hj)).pos)
    -- every q j is larger than 3k
    have hqgt : ∀ j ∈ I, 3 * k < q j := by
      intro j hj
      by_contra hle
      push_neg at hle
      have hqT : q j ∣ T := by
        rw [hT]
        exact Nat.dvd_factorial (hqps j (hmem j hj)).pos hle
      have hq2T : q j ∣ 2 * j * T := dvd_mul_of_dvd_right hqT (2 * j)
      have hsq : q j ∣ (2 * j * T) ^ 2 := by
        rw [pow_two]
        exact dvd_mul_of_dvd_left hq2T _
      have hsum : q j ∣ 1 + (2 * j * T) ^ 2 := by
        rw [Nat.add_comm]
        exact hqds j (hmem j hj)
      have hone : q j ∣ 1 := (Nat.dvd_add_iff_left (m := 1) hsq).mpr hsum
      have hle1 : q j ≤ 1 := Nat.le_of_dvd (by norm_num) hone
      have := (hqps j (hmem j hj)).two_le
      omega
    have hqnT : ∀ j ∈ I, ¬ q j ∣ T := by
      intro j hj hd
      have hle : q j ≤ 3 * k := by
        rw [hT] at hd
        exact (hqps j (hmem j hj)).dvd_factorial.mp hd
      have := hqgt j hj
      omega
    have hTM : Nat.Coprime T M := by
      rw [hM, Nat.coprime_prod_right_iff]
      intro j hj
      exact Nat.coprime_comm.mpr ((hqps j (hmem j hj)).coprime_iff_not_dvd.mpr (hqnT j hj))
    -- admissibility: no prime factor of M divides 4k^2T^2 + 1
    have hadm : ∀ w : ℕ, w.Prime → w ∣ M → ¬ w ∣ 4 * k ^ 2 * T ^ 2 + 1 := by
      intro w hw hdvdM hdvd
      rw [hM] at hdvdM
      obtain ⟨j, hj, hwj⟩ := (Prime.dvd_finsetProd_iff hw.prime q).mp hdvdM
      have hwqj : w = q j := by
        rcases (hqps j (hmem j hj)).eq_one_or_self_of_dvd w hwj with h | h
        · exact absurd h hw.ne_one
        · exact h
      rw [hwqj] at hdvd
      have hjle : j ≤ k := by
        rw [hI] at hj
        have := (Finset.mem_Icc.mp hj).2
        omega
      have h1d : q j ∣ 4 * T ^ 2 * j ^ 2 + 1 := by
        have := hqds j (hmem j hj)
        rwa [show (2 * j * T) ^ 2 + 1 = 4 * T ^ 2 * j ^ 2 + 1 by ring] at this
      have hdvd' : q j ∣ 4 * T ^ 2 * k ^ 2 + 1 := by
        rwa [show 4 * k ^ 2 * T ^ 2 + 1 = 4 * T ^ 2 * k ^ 2 + 1 by ring] at hdvd
      have hme : 4 * T ^ 2 * j ^ 2 + 1 ≡ 4 * T ^ 2 * k ^ 2 + 1 [MOD q j] := by
        have a1 : 4 * T ^ 2 * j ^ 2 + 1 ≡ 0 [MOD q j] := Nat.modEq_zero_iff_dvd.mpr h1d
        have a2 : 4 * T ^ 2 * k ^ 2 + 1 ≡ 0 [MOD q j] := Nat.modEq_zero_iff_dvd.mpr hdvd'
        exact a1.trans a2.symm
      have hjk : j ^ 2 ≤ k ^ 2 := by nlinarith
      have hstep : 4 * T ^ 2 * k ^ 2 + 1 - (4 * T ^ 2 * j ^ 2 + 1) =
          4 * T ^ 2 * k ^ 2 - 4 * T ^ 2 * j ^ 2 := Nat.add_sub_add_right ..
      have hdiffAB : q j ∣ 4 * T ^ 2 * k ^ 2 - 4 * T ^ 2 * j ^ 2 := by
        have := Nat.dvd_sub hdvd' h1d
        rwa [hstep] at this
      have hdiff : q j ∣ 4 * T ^ 2 * (k ^ 2 - j ^ 2) := by
        rwa [← Nat.mul_sub_left_distrib] at hdiffAB
      rw [Nat.sq_sub_sq k j] at hdiff
      have hq4 : ¬ q j ∣ 4 := by
        intro h4
        have := Nat.le_of_dvd (by norm_num) h4
        have h3 := hqgt j hj
        omega
      have hqT' : ¬ q j ∣ T := hqnT j hj
      have hqT2 : ¬ q j ∣ T ^ 2 := by
        intro h
        exact hqT' ((hqps j (hmem j hj)).dvd_of_dvd_pow h)
      rcases (hqps j (hmem j hj)).dvd_mul.mp hdiff with h | h
      · rcases (hqps j (hmem j hj)).dvd_mul.mp h with h | h
        · exact hq4 h
        · exact hqT2 h
      · rcases (hqps j (hmem j hj)).dvd_mul.mp h with h | h
        · rw [hI] at hj
          have hjle' := (Finset.mem_Icc.mp hj).2
          have := Nat.le_of_dvd (by omega : 0 < k + j) h
          have h3 := hqgt j hj
          omega
        · rw [hI] at hj
          have hjle' := (Finset.mem_Icc.mp hj).2
          have := Nat.le_of_dvd (by omega : 0 < k - j) h
          have h3 := hqgt j hj
          omega
    -- the missing classical input
    have hAP := h2 k hk2 M T hMpos hTM hadm
    have hset : ∀ N : ℕ, ∃ p ∈ {p : ℕ | p.Prime ∧ (4 * p ^ 2 * k ^ 2 + 1).Prime ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (4 * p ^ 2 * j ^ 2 + 1).Prime}, N < p := by
      intro N
      obtain ⟨p, hpN, hpp, hpmod, hpprime⟩ := hAP (max N M)
      have hNM : M < p := lt_of_le_of_lt (le_max_right N M) hpN
      refine ⟨p, ⟨hpp, hpprime, ?_⟩, lt_of_le_of_lt (le_max_left N M) hpN⟩
      intro j hj1 hjk
      have hjI : j ∈ I := by
        rw [hI]
        exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
      have hqM : q j ∣ M := by
        rw [hM]
        exact Finset.dvd_prod_of_mem q hjI
      have hmodq : p % q j = T % q j := by
        calc p % q j = p % M % q j := (Nat.mod_mod_of_dvd p hqM).symm
          _ = T % M % q j := by rw [hpmod]
          _ = T % q j := Nat.mod_mod_of_dvd T hqM
      have hcong : 4 * p ^ 2 * j ^ 2 + 1 ≡ 4 * T ^ 2 * j ^ 2 + 1 [MOD q j] := by
        have hp2 : p ^ 2 ≡ T ^ 2 [MOD q j] := Nat.ModEq.pow 2 hmodq
        have h4 : 4 * p ^ 2 ≡ 4 * T ^ 2 [MOD q j] := (Nat.ModEq.refl 4).mul hp2
        have hmul : 4 * p ^ 2 * j ^ 2 ≡ 4 * T ^ 2 * j ^ 2 [MOD q j] :=
          h4.mul (Nat.ModEq.refl (j ^ 2))
        exact hmul.add (Nat.ModEq.refl 1)
      have h1j : q j ∣ 4 * T ^ 2 * j ^ 2 + 1 := by
        have := hqds j hj1
        rwa [show (2 * j * T) ^ 2 + 1 = 4 * T ^ 2 * j ^ 2 + 1 by ring] at this
      have hdiv : q j ∣ 4 * p ^ 2 * j ^ 2 + 1 := by
        have hz : (4 * T ^ 2 * j ^ 2 + 1) % q j = 0 := Nat.mod_eq_zero_of_dvd h1j
        have h0 : (4 * p ^ 2 * j ^ 2 + 1) % q j = 0 := by rw [hcong, hz]
        exact Nat.dvd_of_mod_eq_zero h0
      have hlt : q j < 4 * p ^ 2 * j ^ 2 + 1 := by
        have hqle : q j ≤ M := Nat.le_of_dvd hMpos hqM
        have hp2 : 2 ≤ p := hpp.two_le
        have hjsq : 1 ≤ j ^ 2 := by nlinarith
        have hmid : p ≤ 4 * p ^ 2 * j ^ 2 + 1 := by nlinarith
        omega
      intro hprime
      rcases hprime.eq_one_or_self_of_dvd (q j) hdiv with h | h
      · have := (hqps j hj1).two_le
        omega
      · omega
    rw [Set.infinite_iff_exists_gt]
    exact hset

end OMA.R_oeis_a309498_R1
