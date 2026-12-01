import OMAStatements.S_oeis_a030057

-- Problem: OEIS A030057: Coleman's conjecture (every highly abundant number != 3, 10 is practical)
-- Upstream: formal-conjectures statements/oeis-a030057.lean:0 (declaration OMA.S_oeis_a030057.main)
-- Credit: Daniel Whorlow (@draonbioetl)

namespace OMA.P_oeis_a030057

open Finset
open OMA.S_oeis_a030057 (sigma IsHighlyAbundant IsPractical)

private def q25 (m B : ℕ) : Prop :=
  ∀ x ≤ B, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ i ∈ s, i = x

private def q3 (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (· < p), q ^ n.factorization q

private def q14 (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (p < ·), q ^ n.factorization q

private def q21 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p.Prime → p ∣ n → p ≤ sigma (q3 n p) + 1

private lemma q28 {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private lemma q13 {n : ℕ} (hn : 0 < n) : 1 ≤ sigma n :=
  le_trans hn (q28 hn)

private lemma q20 {x y : ℕ} (hy : 0 < y) : y * sigma x ≤ sigma (x * y) := by
  by_cases hx : x = 0
  · subst hx; simp [sigma]
  unfold sigma
  rw [Finset.mul_sum]
  have hsub : x.divisors.image (fun d => y * d) ⊆ (x * y).divisors := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    have hd1 := (Nat.mem_divisors.mp hd).1
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hx hy.ne'⟩
    rw [mul_comm y d]
    exact mul_dvd_mul_right hd1 y
  calc ∑ d ∈ x.divisors, y * d
      = ∑ a ∈ x.divisors.image (fun d => y * d), a := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact mul_left_cancel₀ hy.ne' hab
    _ ≤ ∑ a ∈ (x * y).divisors, a := Finset.sum_le_sum_of_subset hsub

private lemma q18 {d a b : ℕ} (h : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have h2 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hcop : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  have z139 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have z140 : d ∣ Nat.gcd d a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_left d a))
      (Nat.dvd_gcd (dvd_mul_right d b) hd)
  exact Nat.dvd_antisymm z139 z140

private lemma q0 {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  by_cases ha : a = 0
  · subst ha; simp [sigma]
  by_cases hb : b = 0
  · subst hb; simp [sigma]
  unfold sigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero ha hb⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hx₁ : x₁ ∣ a := (Nat.mem_divisors.mp h₁'.1).1
    have hy₁ : y₁ ∣ b := (Nat.mem_divisors.mp h₁'.2).1
    have hx₂ : x₂ ∣ a := (Nat.mem_divisors.mp h₂'.1).1
    have hy₂ : y₂ ∣ b := (Nat.mem_divisors.mp h₂'.2).1
    have z136 : Nat.Coprime x₁ y₂ := (h.coprime_dvd_left hx₁).coprime_dvd_right hy₂
    have z137 : Nat.Coprime x₂ y₁ := (h.coprime_dvd_left hx₂).coprime_dvd_right hy₁
    have hx12 : x₁ ∣ x₂ := z136.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
    have hx21 : x₂ ∣ x₁ := z137.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
    have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    have z138 : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ (Nat.pos_of_ne_zero ha)
    have hy : y₁ = y₂ := mul_left_cancel₀ z138.ne' (by simpa [hx] using heq)
    exact Prod.ext hx hy
  · intro d hd
    have hd1 : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · exact q18 h hd1
  · intro _ _; rfl

private lemma q7 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma q6 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma (p ^ (k + 1)) = p * sigma (p ^ k) + 1 := by
  rw [q7 hp (k + 1), q7 hp k]
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']

private lemma q8 {p : ℕ} (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    sigma (p ^ e) ≤ (p + 1) * sigma (p ^ (e - 1)) := by
  have heq : e = (e - 1) + 1 := by omega
  conv_lhs => rw [heq]
  rw [q6 hp (e - 1)]
  have h1 : 1 ≤ sigma (p ^ (e - 1)) := q13 (pow_pos hp.pos _)
  nlinarith

private lemma q10 (k : ℕ) : sigma (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [q7 Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    omega

private lemma q19 {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  unfold sigma
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : (1 : ℕ) ≠ n := by omega
  calc n + 1 = 1 + n := by omega
    _ = ∑ d ∈ ({1, n} : Finset ℕ), d := by rw [Finset.sum_pair hne]
    _ ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma q26 (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 = p ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
    rw [one_mul, Nat.sub_add_cancel hp] at h1
    have h2 : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by ring
    omega

private lemma q33 : q25 1 1 := by
  intro x hx
  interval_cases x
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma q22 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ m)
    (hcov : q25 m (sigma m)) (hle : p ≤ sigma m + 1) (e : ℕ) :
    q25 (m * p ^ e) (sigma (m * p ^ e)) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have z122 : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
    have z123 : Nat.Coprime m (p ^ (e + 1)) :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (e + 1)
    have z129 : sigma (m * p ^ e) = sigma m * sigma (p ^ e) := q0 z122
    have z130 : sigma (m * p ^ (e + 1)) = sigma (m * p ^ e) + p ^ (e + 1) * sigma m := by
      rw [q0 z123, z129, q7 hp (e + 1), q7 hp e,
        Finset.sum_range_succ, mul_add, mul_comm (sigma m) (p ^ (e + 1))]
    have hpe1_le : p ^ (e + 1) ≤ sigma (m * p ^ e) + 1 := by
      rw [z129, q7 hp e]
      have h1 : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤
          sigma m * (∑ i ∈ Finset.range (e + 1), p ^ i) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := q26 p e hp.one_lt.le
      omega
    intro x hx
    rw [z130] at hx
    let q := min (sigma m) (x / p ^ (e + 1))
    let r := x - q * p ^ (e + 1)
    have z126 : 0 < p ^ (e + 1) := pow_pos hp.pos _
    have z127 : q ≤ sigma m := min_le_left _ _
    have hqp_le : q * p ^ (e + 1) ≤ x := by
      calc q * p ^ (e + 1) ≤ (x / p ^ (e + 1)) * p ^ (e + 1) :=
            Nat.mul_le_mul_right _ (min_le_right _ _)
        _ ≤ x := Nat.div_mul_le_self x _
    have z128 : r ≤ sigma (m * p ^ e) := by
      by_cases hdiv : x / p ^ (e + 1) ≤ sigma m
      · have hqeq : q = x / p ^ (e + 1) := min_eq_right hdiv
        have hdm := Nat.div_add_mod x (p ^ (e + 1))
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * (x / p ^ (e + 1)) := by rw [hqeq, mul_comm]
        have hreq : r = x % p ^ (e + 1) := by
          change x - q * p ^ (e + 1) = x % p ^ (e + 1)
          omega
        rw [hreq]
        have hlt := Nat.mod_lt x z126
        omega
      · have hqeq : q = sigma m := min_eq_left (by omega)
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * sigma m := by rw [hqeq, mul_comm]
        change x - q * p ^ (e + 1) ≤ sigma (m * p ^ e)
        omega
    obtain ⟨sq, z131, z132⟩ := hcov q z127
    obtain ⟨sr, z133, z134⟩ := ih r z128
    let sq' := sq.image (fun d => d * p ^ (e + 1))
    have z124 : Disjoint sq' sr := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [sq', Finset.mem_image] at ha1
      obtain ⟨d, _, rfl⟩ := ha1
      have hdvd : d * p ^ (e + 1) ∣ m * p ^ e := (Nat.mem_divisors.mp (z133 ha2)).1
      have z125 : p ^ (e + 1) ∣ m * p ^ e := dvd_trans (dvd_mul_left _ _) hdvd
      have : p ^ (e + 1) ∣ p ^ e := z123.symm.dvd_of_dvd_mul_left z125
      have hle' := Nat.le_of_dvd (pow_pos hp.pos e) this
      have hlt' : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
      omega
    refine ⟨sq' ∪ sr, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp only [sq', Finset.mem_image] at ha
        obtain ⟨d, hd, rfl⟩ := ha
        have hd' := (Nat.mem_divisors.mp (z131 hd)).1
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hd' _, mul_ne_zero hm.ne' z126.ne'⟩
      · have hd' := (Nat.mem_divisors.mp (z133 ha)).1
        have hpow : p ^ e ∣ p ^ (e + 1) := pow_dvd_pow p (Nat.le_succ e)
        exact Nat.mem_divisors.mpr
          ⟨dvd_trans hd' (mul_dvd_mul_left m hpow), mul_ne_zero hm.ne' z126.ne'⟩
    · rw [Finset.sum_union z124]
      have z135 : ∑ i ∈ sq', i = q * p ^ (e + 1) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_mul, z132]
        · intro a _ b _ hab
          exact mul_right_cancel₀ z126.ne' hab
      rw [z135, z134]
      change q * p ^ (e + 1) + (x - q * p ^ (e + 1)) = x
      omega

private lemma q5 {n : ℕ} (hn : 0 < n) :
    ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
  have h := Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma q16 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma q12 {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma q29 (n p : ℕ) (hn : 0 < n) : q3 n p ∣ n := by
  unfold q3
  conv_rhs => rw [← q5 hn]
  exact Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (· < p)) n.primeFactors
    (fun q => q ^ n.factorization q) (Finset.filter_subset _ _)

private lemma q23 (n p : ℕ) : 0 < q3 n p := by
  unfold q3
  apply q16
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

private lemma q15 (n p : ℕ) : 0 < q14 n p := by
  unfold q14
  apply q16
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

private lemma q4 {n p q : ℕ} (hq : q.Prime) (hd : q ∣ q3 n p) : q < p := by
  obtain ⟨r, hr, hqr⟩ := q12 hq _ _ hd
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hqr)
  omega

private lemma q2 {n p q : ℕ} (hq : q.Prime) (hd : q ∣ q14 n p) : p < q := by
  obtain ⟨r, hr, hqr⟩ := q12 hq _ _ hd
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hqr)
  omega

private lemma q1 {a b c : ℕ}
    (ha : ∀ q, q.Prime → q ∣ a → q < c)
    (hb : ∀ q, q.Prime → q ∣ b → c ≤ q) : Nat.Coprime a b := by
  by_contra hnc
  have hne : Nat.gcd a b ≠ 1 := hnc
  let q := (Nat.gcd a b).minFac
  have hqp : q.Prime := Nat.minFac_prime hne
  have hqd : q ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hqa := ha q hqp (dvd_trans hqd (Nat.gcd_dvd_left a b))
  have hqb := hb q hqp (dvd_trans hqd (Nat.gcd_dvd_right a b))
  omega

private lemma q9 {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    n = q3 n p * p ^ n.factorization p * q14 n p := by
  have z119 : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  have z121 := q5 hn
  have z120 : n.primeFactors =
      (n.primeFactors.filter (· < p) ∪ {p}) ∪ n.primeFactors.filter (p < ·) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hq
      rcases lt_trichotomy q p with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hq, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hq, hgt⟩
    · rintro ((⟨hq, _⟩ | rfl) | ⟨hq, _⟩)
      · exact hq
      · exact z119
      · exact hq
  have hd1 : Disjoint (n.primeFactors.filter (· < p)) {p} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hd2 : Disjoint (n.primeFactors.filter (· < p) ∪ {p}) (n.primeFactors.filter (p < ·)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with ⟨_, hlt⟩ | rfl <;> omega
  conv_lhs =>
    rw [← z121, z120, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
  rfl

private lemma q32 : ∀ k n : ℕ, n.primeFactors.card = k → q21 n → q25 n (sigma n) := by
  intro k
  induction k with
  | zero =>
    intro n z103 ⟨hn, _⟩
    have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp z103
    have hn1 : n = 1 := by
      have z115 := q5 hn
      rw [hemp, Finset.prod_empty] at z115
      exact z115.symm
    subst hn1
    simpa [sigma] using q33
  | succ k ih =>
    intro n z103 ⟨hn, hst⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := n.primeFactors.max' hne
    have z113 : p ∈ n.primeFactors := Finset.max'_mem _ hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors z113
    have z112 : p ∣ n := Nat.dvd_of_mem_primeFactors z113
    let m := q3 n p
    have z109 : 0 < m := q23 n p
    have z104 : n.primeFactors.filter (· < p) = n.primeFactors.erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hq, hlt⟩; exact ⟨hlt.ne, hq⟩
      · intro ⟨hne', hq⟩; exact ⟨hq, lt_of_le_of_ne (Finset.le_max' _ q hq) hne'⟩
    have z111 : n = m * p ^ n.factorization p := by
      have z115 := q5 hn
      rw [← Finset.mul_prod_erase _ _ z113, mul_comm] at z115
      dsimp only [m, q3]
      rw [z104]
      exact z115.symm
    have hnd : ¬ p ∣ m := fun hdvd => absurd (q4 hp hdvd) (lt_irrefl p)
    have z108 : m.primeFactors = n.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · intro ⟨hq, hqm, _⟩
        have hqn : q ∣ n := dvd_trans hqm (q29 n p hn)
        have hqne : q ≠ p := by rintro rfl; exact hnd hqm
        exact ⟨hqne, hq, hqn, hn.ne'⟩
      · intro ⟨hqne, hq, hqn, _⟩
        have z118 : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
        have z117 : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqne, z118⟩
        have hfac : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
        have hqm : q ∣ m := by
          dsimp only [m, q3]
          rw [z104]
          exact dvd_trans (dvd_pow_self q hfac.ne') (Finset.dvd_prod_of_mem _ z117)
        exact ⟨hq, hqm, z109.ne'⟩
    have z105 : m.primeFactors.card = k := by
      rw [z108, Finset.card_erase_of_mem z113, z103]; simp
    have z107 : ∀ q ∈ m.primeFactors, m.factorization q = n.factorization q := by
      intro q hq
      have hq' := Finset.mem_erase.mp (z108 ▸ hq)
      have hqn : n.factorization q = (m * p ^ n.factorization p).factorization q :=
        congrArg (fun t => t.factorization q) z111
      rw [Nat.factorization_mul z109.ne' (pow_pos hp.pos _).ne'] at hqn
      have hqp0 : (p ^ n.factorization p).factorization q = 0 := by
        rw [Nat.Prime.factorization_pow hp]
        simp [hq'.1.symm]
      simp only [Finsupp.coe_add, Pi.add_apply, hqp0, add_zero] at hqn
      exact hqn.symm
    have z110 : q21 m := by
      refine ⟨z109, fun q hq hqm => ?_⟩
      have z118 : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, z109.ne'⟩
      have z116 := Finset.mem_erase.mp (z108 ▸ z118)
      have hq_lt : q < p := lt_of_le_of_ne (Finset.le_max' _ q z116.2) z116.1
      have z114 : q3 m q = q3 n q := by
        unfold q3
        have hset : m.primeFactors.filter (· < q) = n.primeFactors.filter (· < q) := by
          rw [z108]
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨⟨_, hr⟩, hlt⟩; exact ⟨hr, hlt⟩
          · intro ⟨hr, hlt⟩; exact ⟨⟨by omega, hr⟩, hlt⟩
        rw [hset]
        apply Finset.prod_congr rfl
        intro r hr
        have hr_m : r ∈ m.primeFactors := (Finset.mem_filter.mp (hset ▸ hr)).1
        rw [z107 r hr_m]
      rw [z114]
      exact hst q hq (dvd_trans hqm (q29 n p hn))
    have z106 : q25 m (sigma m) := ih m z105 z110
    have hple : p ≤ sigma m + 1 := hst p hp z112
    rw [z111]
    exact q22 z109 hp hnd z106 hple (n.factorization p)

private lemma q27 {n : ℕ} (h : q21 n) : IsPractical n := by
  refine ⟨h.1, fun k _ hk => ?_⟩
  obtain ⟨s, hs, hsum⟩ := q32 n.primeFactors.card n rfl h k (le_trans hk (q28 h.1))
  exact ⟨s, Finset.mem_powerset.mpr hs, hsum⟩

private lemma q17 {n p k : ℕ} (hha : IsHighlyAbundant n) (hp : p.Prime)
    (hpn : p ∣ n) (hk_pos : 0 < k) (hk_lt : k < p)
    (hsig : (p + 1) * sigma (q3 n p) ≤ sigma (q3 n p * k)) : False := by
  have hn := hha.1
  let A := q3 n p
  let e := n.factorization p
  let B := q14 n p
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.ne' hpn
  have z91 : 0 < A := q23 n p
  have z92 : 0 < B := q15 n p
  have z99 : n = A * p ^ e * B := q9 hn hp hpn
  let m := A * k * p ^ (e - 1) * B
  have z98 : 0 < m := mul_pos (mul_pos (mul_pos z91 hk_pos) (pow_pos hp.pos _)) z92
  have z97 : m < n := by
    have hpe : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have h1 : A * k * p ^ (e - 1) < A * p * p ^ (e - 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hk_lt z91) (pow_pos hp.pos _)
    have h2 : A * k * p ^ (e - 1) * B < A * p * p ^ (e - 1) * B :=
      Nat.mul_lt_mul_of_pos_right h1 z92
    rw [z99, hpe]
    have : A * (p * p ^ (e - 1)) * B = A * p * p ^ (e - 1) * B := by ring
    omega
  have z95 : Nat.Coprime A (p ^ e) := by
    apply q1 (c := p)
    · intro q hq hd; exact q4 hq hd
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      omega
  have z96 : Nat.Coprime (A * p ^ e) B := by
    apply q1 (c := p + 1)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have := q4 hq h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h2); omega
    · intro q hq hd
      have := q2 hq hd; omega
  have z93 : Nat.Coprime (A * k) (p ^ (e - 1)) := by
    apply q1 (c := p)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · exact q4 hq h1
      · exact lt_of_le_of_lt (Nat.le_of_dvd hk_pos h2) hk_lt
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd); omega
  have z94 : Nat.Coprime (A * k * p ^ (e - 1)) B := by
    apply q1 (c := p + 1)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · have := q4 hq h1; omega
        · have := Nat.le_of_dvd hk_pos h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h3); omega
    · intro q hq hd
      have := q2 hq hd; omega
  have z102 : sigma n = sigma A * sigma (p ^ e) * sigma B := by
    rw [z99, q0 z96, q0 z95]
  have z101 : sigma m = sigma (A * k) * sigma (p ^ (e - 1)) * sigma B := by
    dsimp only [m]
    rw [q0 z94, q0 z93]
  have z100 : sigma (p ^ e) ≤ (p + 1) * sigma (p ^ (e - 1)) := q8 hp e he
  have hsig_ge : sigma n ≤ sigma m := by
    rw [z102, z101]
    apply Nat.mul_le_mul_right
    calc sigma A * sigma (p ^ e)
        ≤ sigma A * ((p + 1) * sigma (p ^ (e - 1))) := Nat.mul_le_mul_left _ z100
      _ = ((p + 1) * sigma A) * sigma (p ^ (e - 1)) := by ring
      _ ≤ sigma (A * k) * sigma (p ^ (e - 1)) := Nat.mul_le_mul_right _ hsig
  have hlt := hha.2 m z98 z97
  omega

private lemma q11 {x : ℕ} (hx : 0 < x) :
    ∃ a u : ℕ, 0 < u ∧ ¬ 2 ∣ u ∧ x = 2 ^ a * u := by
  let a := x.factorization 2
  have z87 : 2 ^ a ∣ x := Nat.ordProj_dvd x 2
  let u := x / 2 ^ a
  have z90 : x = 2 ^ a * u := (Nat.mul_div_cancel' z87).symm
  have z89 : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
    have : x = 0 := by rw [z90, hu0, mul_zero]
    omega
  have z88 : ¬ 2 ∣ u := by
    intro h2u
    have hpow : 2 ^ (a + 1) ∣ x := by
      rw [z90, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2u
    have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne' |>.mp hpow
    omega
  exact ⟨a, u, z89, z88, z90⟩

private lemma q24 {A p : ℕ} (hA : 0 < A) (hp : p.Prime) (hgap : sigma A + 2 ≤ p)
    (hne13 : ¬ (A = 1 ∧ p = 3)) (hne25 : ¬ (A = 2 ∧ p = 5)) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p + 1) * sigma A ≤ sigma (A * k) := by
  obtain ⟨a, Aodd, hAo_pos, z64, z60⟩ := q11 hA
  by_cases ha0 : a = 0
  · have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := by have := q13 hA; omega
      have hp3 : p ≠ 3 := by
        intro hp3
        have hs1 : sigma A ≤ 1 := by omega
        have hA1 : A ≤ 1 := le_trans (q28 hA) hs1
        exact hne13 ⟨by omega, hp3⟩
      have hp4 : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
      omega
    have z73 : 0 < p - 1 := by omega
    obtain ⟨b, u, z86, z85, z70⟩ := q11 z73
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, one_mul] at z70
      have h2k : 2 ∣ p - 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · omega
      rw [z70] at h2k
      exact z85 h2k
    have hcop : Nat.Coprime (2 ^ b) (A * u) := by
      have z61 : ¬ 2 ∣ A := by rw [z60, ha0, pow_zero, one_mul]; exact z64
      have h2Au : ¬ 2 ∣ A * u := by
        intro hd
        rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
        · exact z61 h1
        · exact z85 h2
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2Au).pow_left b
    refine ⟨p - 1, z73, by omega, ?_⟩
    have hAk : A * (p - 1) = 2 ^ b * (A * u) := by rw [z70]; ring
    rw [hAk, q0 hcop]
    have z79 : sigma (2 ^ b) = 2 ^ (b + 1) - 1 := by
      have := q10 b; omega
    have z69 : u * sigma A ≤ sigma (A * u) := q20 z86
    have z57 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
    have hbu_ge : 2 ≤ (2 ^ b - 1) * u := by
      by_cases hb2 : 2 ≤ b
      · have h4 : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
        calc 2 ≤ 3 * 1 := by decide
          _ ≤ (2 ^ b - 1) * u := Nat.mul_le_mul (by omega) z86
      · have hb1' : b = 1 := by omega
        rw [hb1'] at z70
        have hu3 : 3 ≤ u := by
          have : 2 ≤ u := by omega
          have : u ≠ 2 := by intro h; rw [h] at z85; exact z85 (by decide)
          omega
        rw [hb1']; omega
    have hfac : p + 1 ≤ (2 ^ (b + 1) - 1) * u := by
      have z58 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      have hsub : (2 ^ (b + 1) - 1) * u = 2 ^ b * u + (2 ^ b - 1) * u := by
        rw [z58]
        zify [show 1 ≤ 2 * 2 ^ b by omega, show 1 ≤ 2 ^ b by omega]
        ring
      omega
    calc (p + 1) * sigma A
        ≤ ((2 ^ (b + 1) - 1) * u) * sigma A := Nat.mul_le_mul_right _ hfac
      _ = (2 ^ (b + 1) - 1) * (u * sigma A) := by ring
      _ ≤ sigma (2 ^ b) * sigma (A * u) := by
          rw [z79]; exact Nat.mul_le_mul_left _ z69
  · have ha1 : 1 ≤ a := by omega
    by_cases hAo1 : 1 < Aodd
    · have hAo3 : 3 ≤ Aodd := by
        have : Aodd ≠ 2 := by intro h; rw [h] at z64; exact z64 (by decide)
        omega
      have z81 : 4 ≤ sigma Aodd := by
        have := q19 hAo1; omega
      have z67 : Nat.Coprime (2 ^ a) Aodd :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr z64).pow_left a
      have z80 : sigma A = sigma (2 ^ a) * sigma Aodd := by
        rw [z60, q0 z67]
      have z77 : sigma (2 ^ a) + 1 = 2 ^ (a + 1) := q10 a
      have hp_ge : 14 ≤ p := by
        have : 3 ≤ sigma (2 ^ a) := by
          have : 4 ≤ 2 ^ (a + 1) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        nlinarith
      have z73 : 0 < p - 1 := by omega
      obtain ⟨b, u, z86, z85, z70⟩ := q11 z73
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at z70
        have h2k : 2 ∣ p - 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · omega
        rw [z70] at h2k
        exact z85 h2k
      have z68 : Nat.Coprime (2 ^ (a + b)) (Aodd * u) := by
        have h2Au : ¬ 2 ∣ Aodd * u := by
          intro hd
          rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
          · exact z64 h1
          · exact z85 h2
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2Au).pow_left (a + b)
      refine ⟨p - 1, z73, by omega, ?_⟩
      have hAk : A * (p - 1) = 2 ^ (a + b) * (Aodd * u) := by
        rw [z60, z70, pow_add]; ring
      rw [hAk, q0 z68, z80]
      have z69 : u * sigma Aodd ≤ sigma (Aodd * u) := q20 z86
      have z78 : sigma (2 ^ (a + b)) + 1 = 2 ^ (a + b + 1) := q10 (a + b)
      have h2ab : 2 ^ (a + b + 1) = 2 ^ b * 2 ^ (a + 1) := by
        rw [show a + b + 1 = b + (a + 1) by omega, pow_add]
      have z57 : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
      have z56 : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have z59 : 4 * (2 ^ (a + 1) - 1) < 2 ^ b * u := by
        have : sigma (2 ^ a) * 4 ≤ sigma (2 ^ a) * sigma Aodd := Nat.mul_le_mul_left _ z81
        omega
      have z75 : (p + 1) * sigma (2 ^ a) ≤ sigma (2 ^ (a + b)) * u := by
        have hp1 : p + 1 = 2 ^ b * u + 2 := by omega
        rw [hp1]
        zify [show 1 ≤ 2 ^ (a + 1) by omega, show 1 ≤ 2 ^ (a + b + 1) by omega] at z77 z78 z59 ⊢
        have h1 : (sigma (2 ^ a) : ℤ) = (2 ^ (a + 1) : ℤ) - 1 := by omega
        have h2 : (sigma (2 ^ (a + b)) : ℤ) = (2 ^ (a + b + 1) : ℤ) - 1 := by omega
        have h3 : (2 ^ (a + b + 1) : ℤ) = (2 ^ b : ℤ) * (2 ^ (a + 1) : ℤ) := by exact_mod_cast h2ab
        rw [h1, h2, h3]
        nlinarith
      calc (p + 1) * (sigma (2 ^ a) * sigma Aodd)
          = ((p + 1) * sigma (2 ^ a)) * sigma Aodd := by ring
        _ ≤ (sigma (2 ^ (a + b)) * u) * sigma Aodd := Nat.mul_le_mul_right _ z75
        _ = sigma (2 ^ (a + b)) * (u * sigma Aodd) := by ring
        _ ≤ sigma (2 ^ (a + b)) * sigma (Aodd * u) := Nat.mul_le_mul_left _ z69
    · have z63 : Aodd = 1 := by omega
      have z62 : A = 2 ^ a := by rw [z60, z63, mul_one]
      have z80 : sigma A + 1 = 2 ^ (a + 1) := by rw [z62]; exact q10 a
      have z56 : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp5 : 5 ≤ p := by omega
      have z73 : 0 < p - 1 := by omega
      obtain ⟨b, u, z86, z85, z70⟩ := q11 z73
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at z70
        have h2k : 2 ∣ p - 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · omega
        rw [z70] at h2k
        exact z85 h2k
      by_cases hu1 : 1 < u
      · refine ⟨p - 1, z73, by omega, ?_⟩
        have hcop : Nat.Coprime (2 ^ (a + b)) u :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr z85).pow_left (a + b)
        have hAk : A * (p - 1) = 2 ^ (a + b) * u := by rw [z62, z70, pow_add]; ring
        rw [hAk, q0 hcop]
        have z82 : u + 1 ≤ sigma u := q19 hu1
        have z78 : sigma (2 ^ (a + b)) + 1 = 2 ^ (a + b + 1) := q10 (a + b)
        have h2ab : 2 ^ (a + b + 1) = 2 ^ b * 2 ^ (a + 1) := by
          rw [show a + b + 1 = b + (a + 1) by omega, pow_add]
        have z57 : 2 ≤ 2 ^ b := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
        have z74 : (p + 1) * sigma A ≤ sigma (2 ^ (a + b)) * (u + 1) := by
          have hp1 : p + 1 = 2 ^ b * u + 2 := by omega
          rw [hp1]
          zify [show 1 ≤ 2 ^ (a + 1) by omega, show 1 ≤ 2 ^ (a + b + 1) by omega] at z80 z78 ⊢
          have h1 : (sigma A : ℤ) = (2 ^ (a + 1) : ℤ) - 1 := by omega
          have h2 : (sigma (2 ^ (a + b)) : ℤ) = (2 ^ (a + b + 1) : ℤ) - 1 := by omega
          have h3 : (2 ^ (a + b + 1) : ℤ) = (2 ^ b : ℤ) * (2 ^ (a + 1) : ℤ) := by exact_mod_cast h2ab
          rw [h1, h2, h3]
          nlinarith
        exact le_trans z74 (Nat.mul_le_mul_left _ z82)
      · have z84 : u = 1 := by omega
        have z76 : p = 2 ^ b + 1 := by rw [z84, mul_one] at z70; omega
        have hb_ge2 : 2 ≤ b := by
          by_contra hlt
          have : b = 1 := by omega
          rw [this] at z76; omega
        by_cases hb2 : b = 2
        · have hp5' : p = 5 := by rw [hb2] at z76; omega
          have ha1' : a = 1 := by
            by_contra hne
            have ha2 : 2 ≤ a := by omega
            have : 8 ≤ 2 ^ (a + 1) := by
              calc 8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [ha1'] at z62
          exact absurd ⟨by simpa using z62, hp5'⟩ hne25
        · have hb3 : 3 ≤ b := by omega
          have z66 : 2 ∣ b := by
            by_contra hodd
            have hmod : 2 ^ b % 3 = 2 := by
              have hrem : b % 2 = 1 := by omega
              have h2k : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
                intro m
                induction m with
                | zero => decide
                | succ m ih =>
                  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
                  omega
              have := h2k (b / 2)
              rw [show 2 * (b / 2) + 1 = b by omega] at this
              exact this
            have h3p : 3 ∣ p := by rw [z76]; omega
            have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
            have : 8 ≤ 2 ^ b := by
              calc 8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
            omega
          have hb4 : 4 ≤ b := by omega
          let k := p - 2
          have z71 : k = 2 ^ b - 1 := by dsimp only [k]; omega
          have z57 : 16 ≤ 2 ^ b := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb4
          have hk15 : 15 ≤ k := by omega
          have h3k : 3 ∣ k := by
            obtain ⟨m, rfl⟩ := z66
            have hmod : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1 := by
              intro m
              induction m with
              | zero => decide
              | succ m ih =>
                rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; omega
            have := hmod m
            omega
          have z72 : ¬ 2 ∣ k := by
            rw [z71]
            have h2dvd : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
            omega
          have hcop : Nat.Coprime A k := by
            rw [z62]
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr z72).pow_left a
          refine ⟨k, by omega, by omega, ?_⟩
          rw [q0 hcop, mul_comm (sigma A) (sigma k)]
          apply Nat.mul_le_mul_right
          let v := k / 3
          have h3v : 3 * v = k := Nat.mul_div_cancel' h3k
          have hv5 : 5 ≤ v := by omega
          have z65 : ({1, 3, v, k} : Finset ℕ) ⊆ k.divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨h3k, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨⟨3, by omega⟩, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
          have z83 : ∑ d ∈ ({1, 3, v, k} : Finset ℕ), d = 1 + 3 + v + k := by
            rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp; omega), Finset.sum_singleton]
            ring
          have hsig_k : 1 + 3 + v + k ≤ sigma k := by
            rw [← z83]
            exact Finset.sum_le_sum_of_subset z65
          omega

private lemma q31 {n : ℕ} (hha : IsHighlyAbundant n) (hne3 : n ≠ 3)
    (h3n : 3 ∣ n) (hA1 : q3 n 3 = 1) : False := by
  have hn := hha.1
  let e := n.factorization 3
  let B := q14 n 3
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' h3n
  have z34 : 0 < B := q15 n 3
  have z47 : n = 3 ^ e * B := by
    have := q9 hn Nat.prime_three h3n
    rwa [hA1, one_mul] at this
  have z39 : Nat.Coprime (3 ^ e) B := by
    apply q1 (c := 4)
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd); omega
    · intro q hq hd
      have := q2 hq hd; omega
  by_cases he2 : 2 ≤ e
  · let m := 8 * 3 ^ (e - 2) * B
    have z46 : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) z34
    have h3e : 3 ^ e = 9 * 3 ^ (e - 2) := by
      conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add]
      ring
    have z45 : m < n := by
      rw [z47, h3e]
      dsimp only [m]
      nlinarith [pow_pos (by decide : 0 < 3) (e - 2)]
    have z40 : Nat.Coprime 8 (3 ^ (e - 2)) := (by decide : Nat.Coprime 8 3).pow_right _
    have z41 : Nat.Coprime (8 * 3 ^ (e - 2)) B := by
      apply q1 (c := 4)
      · intro q hq hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · have : q ∣ 2 ^ 3 := h1
          have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this)
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h2)
          omega
      · intro q hq hd; have := q2 hq hd; omega
    have z54 : sigma 8 = 15 := by decide
    have hsig3e : sigma (3 ^ e) ≤ 13 * sigma (3 ^ (e - 2)) := by
      have h1 := q6 Nat.prime_three (e - 1)
      have h2 := q6 Nat.prime_three (e - 2)
      rw [show e - 1 + 1 = e by omega] at h1
      rw [show e - 2 + 1 = e - 1 by omega] at h2
      have hpos := q13 (pow_pos (by decide : 0 < 3) (e - 2))
      omega
    have z55 : sigma n ≤ sigma m := by
      rw [z47, q0 z39]
      dsimp only [m]
      rw [q0 z41, q0 z40, z54]
      exact Nat.mul_le_mul_right _ (by omega)
    have hlt := hha.2 m z46 z45
    omega
  · have he1 : e = 1 := by omega
    rw [he1, pow_one] at z47
    have hB1 : 1 < B := by omega
    let q := B.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqB : q ∣ B := Nat.minFac_dvd B
    have z51 : 3 < q := q2 hq hqB
    have hq_ge5 : 5 ≤ q := by
      have : q ≠ 4 := by intro h; rw [h] at hq; exact absurd hq (by decide)
      omega
    have hqn : q ∣ n := dvd_trans hqB (by rw [z47]; exact dvd_mul_left B 3)
    have z50 : q3 n q = 3 := by
      have hset : n.primeFactors.filter (· < q) = {3} := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · intro ⟨⟨hrp, hrn, _⟩, hrlt⟩
          rw [z47] at hrn
          rcases hrp.dvd_mul.mp hrn with h3 | hB
          · exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp h3
          · have hmin := Nat.minFac_le_of_dvd hrp.two_le hB
            omega
        · rintro rfl
          exact ⟨⟨Nat.prime_three, h3n, hn.ne'⟩, z51⟩
      have he1' : n.factorization 3 = 1 := he1
      unfold q3
      rw [hset, Finset.prod_singleton, he1', pow_one]
    by_cases hq5 : q = 5
    · let f := n.factorization 5
      let B' := q14 n 5
      have h5n : 5 ∣ n := hq5 ▸ hqn
      have hf : 1 ≤ f := Nat.Prime.factorization_pos_of_dvd (by decide) hn.ne' h5n
      have z33 : 0 < B' := q15 n 5
      have z49 : q3 n 5 = 3 := hq5 ▸ z50
      have z48 : n = 3 * 5 ^ f * B' := by
        have := q9 hn (by decide : Nat.Prime 5) h5n
        rwa [z49] at this
      let m := 12 * 5 ^ (f - 1) * B'
      have z46 : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) z33
      have h5f : 5 ^ f = 5 * 5 ^ (f - 1) := by
        conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
      have z45 : m < n := by
        rw [z48, h5f]
        dsimp only [m]
        nlinarith [pow_pos (by decide : 0 < 5) (f - 1)]
      have z37 : Nat.Coprime 3 (5 ^ f) := (by decide : Nat.Coprime 3 5).pow_right f
      have z38 : Nat.Coprime (3 * 5 ^ f) B' := by
        apply q1 (c := 6)
        · intro r hr hd
          rcases hr.dvd_mul.mp hd with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h1; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
              (hr.dvd_of_dvd_pow h2); omega
        · intro r hr hd; have := q2 hr hd; omega
      have z35 : Nat.Coprime 12 (5 ^ (f - 1)) := (by decide : Nat.Coprime 12 5).pow_right _
      have z36 : Nat.Coprime (12 * 5 ^ (f - 1)) B' := by
        apply q1 (c := 6)
        · intro r hr hd
          rcases hr.dvd_mul.mp hd with h1 | h2
          · have : r ∣ 2 ^ 2 * 3 := h1
            rcases hr.dvd_mul.mp this with h2' | h3'
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2'); omega
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3'; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
              (hr.dvd_of_dvd_pow h2); omega
        · intro r hr hd; have := q2 hr hd; omega
      have z53 : sigma 3 = 4 := by decide
      have z52 : sigma 12 = 28 := by decide
      have hsig5f := q8 (by decide : Nat.Prime 5) f hf
      have z55 : sigma n ≤ sigma m := by
        rw [z48, q0 z38, q0 z37, z53]
        dsimp only [m]
        rw [q0 z36, q0 z35, z52]
        apply Nat.mul_le_mul_right
        omega
      have hlt := hha.2 m z46 z45
      omega
    · have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by intro h; rw [h] at hq; exact absurd hq (by decide)
        omega
      have z53 : sigma 3 = 4 := by decide
      obtain ⟨k, z43, z42, z44⟩ := q24 (A := 3) (p := q) (by decide) hq
        (by omega) (by omega) (by omega)
      rw [← z50] at z44
      exact q17 hha hq hqn z43 z42 z44

private lemma q30 {n : ℕ} (hha : IsHighlyAbundant n) (hne10 : n ≠ 10)
    (h5n : 5 ∣ n) (hA2 : q3 n 5 = 2) : False := by
  have hn := hha.1
  let e := n.factorization 5
  let B := q14 n 5
  have h5p : Nat.Prime 5 := by decide
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd h5p hn.ne' h5n
  have z7 : 0 < B := q15 n 5
  have z19 : n = 2 * 5 ^ e * B := by
    have := q9 hn h5p h5n
    rwa [hA2] at this
  have z12 : Nat.Coprime 2 (5 ^ e) := (by decide : Nat.Coprime 2 5).pow_right e
  have z13 : Nat.Coprime (2 * 5 ^ e) B := by
    apply q1 (c := 6)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq h5p).mp (hq.dvd_of_dvd_pow h2); omega
    · intro q hq hd; have := q2 hq hd; omega
  by_cases he2 : 2 ≤ e
  · let m := 48 * 5 ^ (e - 2) * B
    have z18 : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) z7
    have h5e : 5 ^ e = 25 * 5 ^ (e - 2) := by
      conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add]
      ring
    have z17 : m < n := by
      rw [z19, h5e]
      dsimp only [m]
      nlinarith [pow_pos (by decide : 0 < 5) (e - 2)]
    have z14 : Nat.Coprime 48 (5 ^ (e - 2)) := (by decide : Nat.Coprime 48 5).pow_right _
    have z15 : Nat.Coprime (48 * 5 ^ (e - 2)) B := by
      apply q1 (c := 6)
      · intro q hq hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · have : q ∣ 2 ^ 4 * 3 := h1
          rcases hq.dvd_mul.mp this with h2' | h3'
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2'); omega
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq h5p).mp (hq.dvd_of_dvd_pow h2); omega
      · intro q hq hd; have := q2 hq hd; omega
    have z27 : sigma 2 = 3 := by decide
    have z28 : sigma 48 = 124 := by decide
    have hsig5e : sigma (5 ^ e) ≤ 31 * sigma (5 ^ (e - 2)) := by
      have h1 := q6 h5p (e - 1)
      have h2 := q6 h5p (e - 2)
      rw [show e - 1 + 1 = e by omega] at h1
      rw [show e - 2 + 1 = e - 1 by omega] at h2
      have hpos := q13 (pow_pos (by decide : 0 < 5) (e - 2))
      omega
    have z29 : sigma n ≤ sigma m := by
      rw [z19, q0 z13, q0 z12, z27]
      dsimp only [m]
      rw [q0 z15, q0 z14, z28]
      apply Nat.mul_le_mul_right
      omega
    have hlt := hha.2 m z18 z17
    omega
  · have he1 : e = 1 := by omega
    rw [he1, pow_one] at z19
    have hB1 : 1 < B := by omega
    let q := B.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqB : q ∣ B := Nat.minFac_dvd B
    have z22 : 5 < q := q2 hq hqB
    have hq7 : 7 ≤ q := by
      have : q ≠ 6 := by intro h; rw [h] at hq; exact absurd hq (by decide)
      omega
    have hqn : q ∣ n := dvd_trans hqB (by rw [z19]; exact dvd_mul_left B (2 * 5))
    have z21 : q3 n q = 10 := by
      have hset : n.primeFactors.filter (· < q) = {2, 5} := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨⟨hrp, hrn, _⟩, hrlt⟩
          rw [z19] at hrn
          rcases hrp.dvd_mul.mp hrn with h10 | hB
          · rcases hrp.dvd_mul.mp h10 with h2 | h5
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2)
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp h5p).mp h5)
          · have hmin := Nat.minFac_le_of_dvd hrp.two_le hB
            omega
        · rintro (rfl | rfl)
          · exact ⟨⟨Nat.prime_two, by rw [z19]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 5) B,
              hn.ne'⟩, by omega⟩
          · exact ⟨⟨h5p, h5n, hn.ne'⟩, z22⟩
      have z16 : n.factorization 2 = 1 := by
        have h21 : (2 * 5).factorization 2 = 1 := by
          rw [Nat.factorization_mul (by decide) (by decide)]
          simp [Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
        have hB2 : B.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => by have := q2 Nat.prime_two h; omega)
        rw [z19, Nat.factorization_mul (by decide) z7.ne']
        simp only [Finsupp.coe_add, Pi.add_apply, h21, hB2, add_zero]
      have he1' : n.factorization 5 = 1 := he1
      unfold q3
      rw [hset, Finset.prod_pair (by decide), z16, he1']
      decide
    let f := n.factorization q
    let B' := q14 n q
    have hf : 1 ≤ f := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
    have z6 : 0 < B' := q15 n q
    have z20 : n = 10 * q ^ f * B' := by
      have := q9 hn hq hqn
      rwa [z21] at this
    have z8 : Nat.Coprime 10 (q ^ f) := by
      apply q1 (c := 6)
      · intro r hr hd
        have : r ∣ 2 * 5 := hd
        rcases hr.dvd_mul.mp this with h2 | h5
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr h5p).mp h5; omega
      · intro r hr hd
        have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd); omega
    have z9 : Nat.Coprime (10 * q ^ f) B' := by
      apply q1 (c := q + 1)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h10 | hqf
        · have : r ∣ 2 * 5 := h10
          rcases hr.dvd_mul.mp this with h2 | h5
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr h5p).mp h5; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqf); omega
      · intro r hr hd; have := q2 hr hd; omega
    have z24 : sigma 10 = 18 := by decide
    have z30 := q8 hq f hf
    let t := (10 * q - 1) / 12
    have z5 : 12 * t < 10 * q := by dsimp only [t]; omega
    have z31 : t < q := by omega
    have z32 : 0 < t := by dsimp only [t]; omega
    let m := (12 * t) * q ^ (f - 1) * B'
    have z18 : 0 < m := mul_pos (mul_pos (mul_pos (by decide) z32) (pow_pos hq.pos _)) z6
    have z23 : q ^ f = q * q ^ (f - 1) := by
      conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
    have z17 : m < n := by
      rw [z20, z23]
      dsimp only [m]
      have h1 : 12 * t * q ^ (f - 1) < 10 * q * q ^ (f - 1) :=
        Nat.mul_lt_mul_of_pos_right z5 (pow_pos hq.pos _)
      have h2 := Nat.mul_lt_mul_of_pos_right h1 z6
      have : 10 * (q * q ^ (f - 1)) * B' = 10 * q * q ^ (f - 1) * B' := by ring
      omega
    have z10 : Nat.Coprime (12 * t) (q ^ (f - 1)) := by
      apply q1 (c := q)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h12 | ht
        · have : r ∣ 2 ^ 2 * 3 := h12
          rcases hr.dvd_mul.mp this with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2); omega
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3; omega
        · exact lt_of_le_of_lt (Nat.le_of_dvd z32 ht) z31
      · intro r hr hd
        have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd); omega
    have z11 : Nat.Coprime (12 * t * q ^ (f - 1)) B' := by
      apply q1 (c := q + 1)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h12t | hqf
        · rcases hr.dvd_mul.mp h12t with h12 | ht
          · have : r ∣ 2 ^ 2 * 3 := h12
            rcases hr.dvd_mul.mp this with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2); omega
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3; omega
          · have := Nat.le_of_dvd z32 ht; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqf); omega
      · intro r hr hd; have := q2 hr hd; omega
    have z26 : 18 * (q + 1) ≤ sigma (12 * t) := by
      by_cases hq7' : q = 7
      · have z4 : 12 * t = 60 := by dsimp only [t]; omega
        rw [z4, hq7']
        decide
      · have hq9 : 9 ≤ q := by
          have : q ≠ 8 := by intro h; rw [h] at hq; exact absurd hq (by decide)
          omega
        have h12t_lb : 10 * q - 12 ≤ 12 * t := by dsimp only [t]; omega
        have z25 : sigma 12 = 28 := by decide
        have hge : t * sigma 12 ≤ sigma (12 * t) := q20 z32
        rw [z25] at hge
        omega
    have z29 : sigma n ≤ sigma m := by
      rw [z20, q0 z9, q0 z8, z24]
      dsimp only [m]
      rw [q0 z11, q0 z10]
      apply Nat.mul_le_mul_right
      calc 18 * sigma (q ^ f)
          ≤ 18 * ((q + 1) * sigma (q ^ (f - 1))) := Nat.mul_le_mul_left _ z30
        _ = (18 * (q + 1)) * sigma (q ^ (f - 1)) := by ring
        _ ≤ sigma (12 * t) * sigma (q ^ (f - 1)) := Nat.mul_le_mul_right _ z26
    have hlt := hha.2 m z18 z17
    omega

theorem main :
    ∀ n : ℕ, IsHighlyAbundant n → n ≠ 3 → n ≠ 10 → IsPractical n := by
  intro n hha hne3 z3
  by_contra hnp
  have hnst : ¬ q21 n := fun hst => hnp (q27 hst)
  unfold q21 at hnst
  push Not at hnst
  obtain ⟨p, hp, hpn, hgap⟩ := hnst hha.1
  by_cases h13 : q3 n p = 1 ∧ p = 3
  · exact q31 hha hne3 (h13.2 ▸ hpn) (h13.2 ▸ h13.1)
  · by_cases h25 : q3 n p = 2 ∧ p = 5
    · exact q30 hha z3 (h25.2 ▸ hpn) (h25.2 ▸ h25.1)
    · obtain ⟨k, z1, z0, z2⟩ :=
        q24 (q23 n p) hp (by omega) h13 h25
      exact q17 hha hp hpn z1 z0 z2

end OMA.P_oeis_a030057

theorem OMA.solution : type_of% @OMA.S_oeis_a030057.main :=
  OMA.P_oeis_a030057.main
