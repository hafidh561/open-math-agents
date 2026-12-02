import OMAStatements.S_oeis_a065764
import Mathlib

-- Reduction oeis-a065764.R1 of A065764: Sum of divisors of square numbers.
-- Credit: @hafidh561
-- A prime value sigma(a^2) forces a to be a prime power q^e (proved below from Mathlib's
-- product formula), so sigma(a^2) = 1 + q + ... + q^(2e) is a repunit of odd length 2e+1 >= 3.
-- Two distinct arguments therefore give two repunit representations in distinct prime bases.
-- H1 is the case settled by Yuan (J. Number Theory 112, 2005): one representation has three
-- digits and the other an odd number of digits; its solutions are 31 and 8191.
-- H2 is the remaining (open) part of Goormaghtigh's conjecture.
-- main proves the target from these, and rules out 8191 in-file via its unique prime-base
-- representation 8191 = 1 + 2 + ... + 2^12.


namespace OMA.R_oeis_a065764_R1

/-- Yuan's case of Goormaghtigh's conjecture: a common value of two repunits, one with exactly
three digits (so one exponent is `3`) and the other with an odd number of digits, is `31` or
`8191`. Yuan, J. Number Theory 112 (2005), proves exactly the two solutions `(5,2,3,5)` and
`(90,2,3,13)`. -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n →
    ((m = 3 ∧ Odd n) ∨ (n = 3 ∧ Odd m)) →
    (∑ i ∈ Finset.range m, x ^ i) = (∑ i ∈ Finset.range n, y ^ i) →
      (∑ i ∈ Finset.range m, x ^ i) = 31 ∨ (∑ i ∈ Finset.range m, x ^ i) = 8191

/-- The remaining cases of Goormaghtigh's conjecture: neither exponent is `3` against an odd
number of digits. This is the open part (even second exponent, or at least four digits in both
bases); the only known common values are still `31` and `8191`. -/
def H2 : Prop :=
  ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n →
    ¬ ((m = 3 ∧ Odd n) ∨ (n = 3 ∧ Odd m)) →
    (∑ i ∈ Finset.range m, x ^ i) = (∑ i ∈ Finset.range n, y ^ i) →
      (∑ i ∈ Finset.range m, x ^ i) = 31 ∨ (∑ i ∈ Finset.range m, x ^ i) = 8191

/-- Sums of powers of a fixed base strictly increase with the number of terms. -/
lemma sum_range_lt_sum_range {b k l : ℕ} (hb : 1 ≤ b) (hkl : k < l) :
    (∑ i ∈ Finset.range k, b ^ i) < ∑ i ∈ Finset.range l, b ^ i :=
  Finset.sum_lt_sum_of_subset
    (fun i hi => Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hkl))
    (Finset.mem_range.mpr hkl) (by simp) (pow_pos (by omega) k)
    (fun _ _ _ => Nat.zero_le _)

/-- If `sigma 1 (a ^ 2)` is prime and `a > 0`, then `a` is a prime power. -/
lemma exists_prime_pow_of_prime_sigma {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (a ^ 2) = p) :
    ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ a = q ^ e := by
  have hs : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hprod : (∏ q ∈ (a ^ 2).primeFactors,
      ∑ k ∈ Finset.range ((a ^ 2).factorization q + 1), q ^ k) = p := by
    rw [← Nat.sum_divisors hs, ← ArithmeticFunction.sigma_one_apply]
    exact h
  let f : ℕ → ℕ := fun q => ∑ k ∈ Finset.range ((a ^ 2).factorization q + 1), q ^ k
  have key : ∀ q ∈ (a ^ 2).primeFactors, 1 < f q ∧ f q = p := by
    intro q hqmem
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqpos : 0 < (a ^ 2).factorization q :=
      hqprime.factorization_pos_of_dvd hs (Nat.dvd_of_mem_primeFactors hqmem)
    have hf1 : 1 < f q := by
      have hmem : 1 ∈ Finset.range ((a ^ 2).factorization q + 1) :=
        Finset.mem_range.mpr (by omega)
      have hle : q ≤ f q := by
        have := Finset.single_le_sum (f := fun k => q ^ k) (fun i _ => Nat.zero_le _) hmem
        simpa [f] using this
      have hq2 : 2 ≤ q := hqprime.two_le
      exact lt_of_lt_of_le (by omega : 1 < q) hle
    have hdvd : f q ∣ p := by
      have := Finset.dvd_prod_of_mem f hqmem
      rwa [hprod] at this
    have hfp : f q = p := (hp.eq_one_or_self_of_dvd (f q) hdvd).resolve_left (by omega)
    exact ⟨hf1, hfp⟩
  have hcard0 : (a ^ 2).primeFactors.card ≠ 0 := by
    intro hc
    have hempty : (a ^ 2).primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [hempty, Finset.prod_empty] at hprod
    exact hp.ne_one hprod.symm
  have hcard2 : ¬ 2 ≤ (a ^ 2).primeFactors.card := by
    intro hc
    obtain ⟨q, hqmem, r, hrmem, hqr⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ^ 2).primeFactors.card)
    obtain ⟨hq1, hqp⟩ := key q hqmem
    obtain ⟨hr1, hrp⟩ := key r hrmem
    have hsplit : (∏ x ∈ (a ^ 2).primeFactors, f x) =
        f q * ∏ x ∈ (a ^ 2).primeFactors.erase q, f x := by
      conv_lhs => rw [← Finset.insert_erase hqmem]
      rw [Finset.prod_insert (Finset.notMem_erase q _)]
    have hmul : p * (∏ x ∈ (a ^ 2).primeFactors.erase q, f x) = p := by
      calc p * (∏ x ∈ (a ^ 2).primeFactors.erase q, f x)
          = f q * (∏ x ∈ (a ^ 2).primeFactors.erase q, f x) := by rw [hqp]
        _ = ∏ x ∈ (a ^ 2).primeFactors, f x := hsplit.symm
        _ = p := hprod
    have hone : (∏ x ∈ (a ^ 2).primeFactors.erase q, f x) = 1 := by
      have := Nat.mul_left_cancel hp.pos (show p * (∏ x ∈ (a ^ 2).primeFactors.erase q, f x) = p * 1 by simpa using hmul)
      simpa using this
    have hrmem' : r ∈ (a ^ 2).primeFactors.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hrmem⟩
    have hdvd1 : f r ∣ (1 : ℕ) := by
      have := Finset.dvd_prod_of_mem f hrmem'
      rwa [hone] at this
    have := Nat.le_of_dvd (by omega : 0 < (1 : ℕ)) hdvd1
    omega
  have hcard1 : (a ^ 2).primeFactors.card = 1 := by omega
  have hpown : IsPrimePow (a ^ 2) := isPrimePow_iff_card_primeFactors_eq_one.mpr hcard1
  have hpow : IsPrimePow a := (isPrimePow_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hpown
  obtain ⟨q, e, hq, he, hqe⟩ := (isPrimePow_nat_iff a).mp hpow
  exact ⟨q, e, hq, he, hqe.symm⟩

/-- The unique representation of `8191` as a sum of at least three powers of a prime `q`. -/
lemma repunit_8191 {q m : ℕ} (hqp : q.Prime) (hm : 2 < m)
    (h : ∑ i ∈ Finset.range m, q ^ i = 8191) : q = 2 ∧ m = 13 := by
  have hq : 2 ≤ q := hqp.two_le
  have hq90 : q ≤ 90 := by
    by_contra hc
    push_neg at hc
    have hmem : 2 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hle : q ^ 2 ≤ ∑ i ∈ Finset.range m, q ^ i :=
      Finset.single_le_sum (f := fun k => q ^ k) (fun i _ => Nat.zero_le _) hmem
    have hpow : 91 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm13 : m ≤ 13 := by
    by_contra hc
    push_neg at hc
    have hmem : 13 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hle : q ^ 13 ≤ ∑ i ∈ Finset.range m, q ^ i :=
      Finset.single_le_sum (f := fun k => q ^ k) (fun i _ => Nat.zero_le _) hmem
    have hpow : 2 ^ 13 ≤ q ^ 13 := Nat.pow_le_pow_left hq 13
    have hbig : 8192 ≤ ∑ i ∈ Finset.range m, q ^ i := by
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ q ^ 13 := hpow
        _ ≤ ∑ i ∈ Finset.range m, q ^ i := hle
    omega
  have key1 : ∀ q ∈ Finset.Icc 2 20, ∀ m ∈ Finset.Icc 3 13, q.Prime →
      (∑ i ∈ Finset.range m, q ^ i = 8191) → q = 2 ∧ m = 13 := by
    decide
  by_cases hq20 : q ≤ 20
  · exact key1 q (by simp [Finset.mem_Icc]; omega) m (by simp [Finset.mem_Icc]; omega) hqp h
  · have hm3 : m = 3 := by
      by_contra hne
      have hm4 : 4 ≤ m := by omega
      have hmem : 3 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hle : q ^ 3 ≤ ∑ i ∈ Finset.range m, q ^ i :=
        Finset.single_le_sum (f := fun k => q ^ k) (fun i _ => Nat.zero_le _) hmem
      have hpow : 21 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hh : (∑ i ∈ Finset.range 3, q ^ i) = 8191 := by rw [← hm3]; exact h
    have key2 : ∀ q ∈ Finset.Icc 21 90,
        (∑ i ∈ Finset.range 3, q ^ i = 8191) → q = 90 := by
      decide
    have hq90' : q = 90 := key2 q (by simp [Finset.mem_Icc]; omega) hh
    subst hq90'
    norm_num at hqp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065764.main := by
  intro h1 h2
  ext p
  constructor
  · rintro ⟨hpp, a, b, ha, hb, hab, hpa, hpb⟩
    obtain ⟨q, e, hq, he, hae⟩ := exists_prime_pow_of_prime_sigma ha hpp hpa
    obtain ⟨r, f, hr, hf, hbf⟩ := exists_prime_pow_of_prime_sigma hb hpp hpb
    have heq_a : (q ^ e) ^ 2 = q ^ (2 * e) := by rw [← pow_mul, Nat.mul_comm e 2]
    have hsuma : (∑ i ∈ Finset.range (2 * e + 1), q ^ i) = p := by
      rw [← ArithmeticFunction.sigma_one_apply_prime_pow hq, ← heq_a, ← hpa, hae]
    have heq_b : (r ^ f) ^ 2 = r ^ (2 * f) := by rw [← pow_mul, Nat.mul_comm f 2]
    have hsumb : (∑ i ∈ Finset.range (2 * f + 1), r ^ i) = p := by
      rw [← ArithmeticFunction.sigma_one_apply_prime_pow hr, ← heq_b, ← hpb, hbf]
    have hqr : q ≠ r := by
      intro hqr
      subst hqr
      have hef : e = f := by
        rcases lt_trichotomy e f with hlt | heq | hgt
        · have := sum_range_lt_sum_range (b := q) hq.one_lt.le (by omega : 2 * e + 1 < 2 * f + 1)
          omega
        · exact heq
        · have := sum_range_lt_sum_range (b := q) hq.one_lt.le (by omega : 2 * f + 1 < 2 * e + 1)
          omega
      rw [hae, hbf, hef] at hab
      exact hab rfl
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · -- `q < r`: larger base is `r`
      have heq : (∑ i ∈ Finset.range (2 * f + 1), r ^ i) =
          ∑ i ∈ Finset.range (2 * e + 1), q ^ i := by rw [hsumb, hsuma]
      have hval : (∑ i ∈ Finset.range (2 * f + 1), r ^ i) = 31 ∨
          (∑ i ∈ Finset.range (2 * f + 1), r ^ i) = 8191 := by
        by_cases hc : ((2 * f + 1 = 3 ∧ Odd (2 * e + 1)) ∨ (2 * e + 1 = 3 ∧ Odd (2 * f + 1)))
        · exact h1 r q (2 * f + 1) (2 * e + 1) hq.one_lt hlt (by omega) (by omega) hc heq
        · exact h2 r q (2 * f + 1) (2 * e + 1) hq.one_lt hlt (by omega) (by omega) hc heq
      rw [hsumb] at hval
      rcases hval with h31 | h81
      · rw [Set.mem_singleton_iff]; exact h31
      · exfalso
        have ha81 : (∑ i ∈ Finset.range (2 * e + 1), q ^ i) = 8191 := by rw [hsuma, h81]
        obtain ⟨hq2, hme⟩ := repunit_8191 hq (by omega) ha81
        have hb81 : (∑ i ∈ Finset.range (2 * f + 1), r ^ i) = 8191 := by rw [hsumb, h81]
        obtain ⟨hr2, hmf⟩ := repunit_8191 hr (by omega) hb81
        have ha64 : a = 64 := by
          rw [hae, hq2]
          have he6 : e = 6 := by omega
          rw [he6]; norm_num
        have hb64 : b = 64 := by
          rw [hbf, hr2]
          have hf6 : f = 6 := by omega
          rw [hf6]; norm_num
        rw [ha64, hb64] at hab
        exact hab rfl
    · -- `r < q`: larger base is `q`
      have heq : (∑ i ∈ Finset.range (2 * e + 1), q ^ i) =
          ∑ i ∈ Finset.range (2 * f + 1), r ^ i := by rw [hsuma, hsumb]
      have hval : (∑ i ∈ Finset.range (2 * e + 1), q ^ i) = 31 ∨
          (∑ i ∈ Finset.range (2 * e + 1), q ^ i) = 8191 := by
        by_cases hc : ((2 * e + 1 = 3 ∧ Odd (2 * f + 1)) ∨ (2 * f + 1 = 3 ∧ Odd (2 * e + 1)))
        · exact h1 q r (2 * e + 1) (2 * f + 1) hr.one_lt hgt (by omega) (by omega) hc heq
        · exact h2 q r (2 * e + 1) (2 * f + 1) hr.one_lt hgt (by omega) (by omega) hc heq
      rw [hsuma] at hval
      rcases hval with h31 | h81
      · rw [Set.mem_singleton_iff]; exact h31
      · exfalso
        have ha81 : (∑ i ∈ Finset.range (2 * e + 1), q ^ i) = 8191 := by rw [hsuma, h81]
        obtain ⟨hq2, hme⟩ := repunit_8191 hq (by omega) ha81
        have hb81 : (∑ i ∈ Finset.range (2 * f + 1), r ^ i) = 8191 := by rw [hsumb, h81]
        obtain ⟨hr2, hmf⟩ := repunit_8191 hr (by omega) hb81
        have ha64 : a = 64 := by
          rw [hae, hq2]
          have he6 : e = 6 := by omega
          rw [he6]; norm_num
        have hb64 : b = 64 := by
          rw [hbf, hr2]
          have hf6 : f = 6 := by omega
          rw [hf6]; norm_num
        rw [ha64, hb64] at hab
        exact hab rfl
  · rw [Set.mem_singleton_iff]
    rintro rfl
    exact ⟨by norm_num, 4, 5, by norm_num, by norm_num, by norm_num, by decide, by decide⟩

end OMA.R_oeis_a065764_R1
