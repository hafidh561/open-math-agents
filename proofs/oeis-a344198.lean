import OMAStatements.S_oeis_a344198
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a344198

open Polynomial OMA.S_oeis_a344198

lemma D {R : Type*} [Ring R] [Algebra (ZMod 2) R] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := by
    have h : algebraMap (ZMod 2) R (2 : ZMod 2) = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    rw [map_ofNat] at h
    omega
  calc x + x = (2 : R) * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma q1 {R : Type*} [Ring R] [Algebra (ZMod 2) R] (x y : R) :
    x - y = x + y := by
  have hy : -y = y := by
    have h := D y
    calc -y = -y + (y + y) := by rw [h, add_zero]
      _ = (-y + y) + y := by rw [add_assoc]
      _ = y := by simp
  rw [sub_eq_add_neg, hy]

lemma E {R : Type*} [Ring R] [Algebra (ZMod 2) R] {x y : R}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [D, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]


lemma q2 (P : Polynomial (ZMod 2)) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (P.comp (X ^ p)).coeff n = if p ∣ n then P.coeff (n / p) else 0 := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp, coeff_add, hf, hg, coeff_add]
    split_ifs <;> simp
  | monomial i a =>
    rw [monomial_comp, coeff_C_mul, ← pow_mul, coeff_X_pow, coeff_monomial]
    by_cases h : n = p * i
    · aesop
    · rw [if_neg h, mul_zero]
      split_ifs with hd hi
      · obtain ⟨q, hq⟩ := hd
        rw [hq, Nat.mul_div_cancel_left q hp] at hi
        exact absurd (hi ▸ hq) h
      · rfl
      · rfl

lemma O {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m) :
    (PolyA e r k m).natDegree = m ∧ (PolyA e r k m).Monic := by
  unfold PolyA
  have q7 : 0 < 2 ^ e * r := by
    obtain ⟨r', rfl⟩ := hr
    simp
  have q20 : ((X ^ k + 1 : Polynomial (ZMod 2)) ^ (2 ^ e * r)).natDegree < m := by
    have h1 : (X ^ k + 1 : Polynomial (ZMod 2)).natDegree ≤ k := by
      refine le_trans (natDegree_add_le _ _) ?_
      simp
    calc ((X ^ k + 1 : Polynomial (ZMod 2)) ^ (2 ^ e * r)).natDegree
        ≤ (2 ^ e * r) * (X ^ k + 1 : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
      _ ≤ (2 ^ e * r) * k := Nat.mul_le_mul_left _ h1
      _ < m := hm
  have q4 : ((X ^ k + 1 : Polynomial (ZMod 2)) ^ (2 ^ e * r)).natDegree <
      (X ^ m : Polynomial (ZMod 2)).natDegree := by
    rwa [natDegree_X_pow]
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt q4, natDegree_X_pow]
  · exact (monic_X_pow m).add_of_left (degree_lt_degree q4)

lemma Y {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m) :
    (PolyB e r k m).natDegree = m ∧ (PolyB e r k m).Monic := by
  unfold PolyB
  have q7 : 0 < 2 ^ e * r * k := by
    obtain ⟨r', rfl⟩ := hr
    obtain ⟨k', rfl⟩ := hk
    simp
  have q20 : (X ^ (2 ^ e * r * k) + 1 : Polynomial (ZMod 2)).natDegree < m := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    simp only [natDegree_X_pow, natDegree_one]
    omega
  have q4 : (X ^ (2 ^ e * r * k) + 1 : Polynomial (ZMod 2)).natDegree <
      (X ^ m : Polynomial (ZMod 2)).natDegree := by
    rwa [natDegree_X_pow]
  rw [add_assoc]
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt q4, natDegree_X_pow]
  · exact (monic_X_pow m).add_of_left (degree_lt_degree q4)

lemma q0 {P : Polynomial (ZMod 2)} (hdeg : 2 ≤ P.natDegree)
    (hred : ¬ Irreducible P) :
    ∃ f : Polynomial (ZMod 2), Irreducible f ∧ f ∣ P ∧ 1 ≤ f.natDegree ∧ f.natDegree < P.natDegree := by
  have q157 : P ≠ 0 := by grind
  have q43 : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨a, b, q50, q90, q108⟩ := hred q43
  have q85 : a ≠ 0 := fun h => q157 (by rw [q50, h, zero_mul])
  have q119 : b ≠ 0 := fun h => q157 (by rw [q50, h, mul_zero])
  have q148 : 1 ≤ b.natDegree := by
    by_contra h0
    have q65 : b.natDegree = 0 := by omega
    have q91 := Polynomial.eq_C_of_natDegree_eq_zero q65
    have q31 : b.coeff 0 ≠ 0 := fun h => q119 (by rw [q91, h, map_zero])
    exact q108 (q91 ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31))
  have q106 : P.natDegree = a.natDegree + b.natDegree := by
    rw [q50, natDegree_mul q85 q119]
  obtain ⟨f, Z, q154⟩ := WfDvdMonoid.exists_irreducible_factor q90 q85
  have q17 : 1 ≤ f.natDegree := by
    by_contra h0
    have q75 : f.natDegree = 0 := by omega
    have q152 := Polynomial.eq_C_of_natDegree_eq_zero q75
    have q31 : f.coeff 0 ≠ 0 := fun h => Z.ne_zero (by rw [q152, h, map_zero])
    exact Z.not_isUnit (q152 ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31))
  have q116 : f.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd q154 q85
  refine ⟨f, Z, dvd_trans q154 ⟨b, q50⟩, q17, by omega⟩

lemma F {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {A P : Polynomial (ZMod 2)} (hA : Irreducible A) {z : L}
    (q114 : aeval z A = 0) (hzP : aeval z P = 0) : A ∣ P := by
  obtain ⟨g, hg⟩ : ∃ g, g = EuclideanDomain.gcd P A := ⟨_, rfl⟩
  have q167 : g ∣ A := hg ▸ EuclideanDomain.gcd_dvd_right P A
  have q180 : g ∣ P := hg ▸ EuclideanDomain.gcd_dvd_left P A
  obtain ⟨q, hq⟩ := q167
  rcases hA.isUnit_or_isUnit hq with hgu | hqu
  · exfalso
    have q145 : g = P * EuclideanDomain.gcdA P A + A * EuclideanDomain.gcdB P A :=
      hg.trans (EuclideanDomain.gcd_eq_gcd_ab P A)
    have q24 := congrArg (aeval z) q145
    rw [map_add, map_mul, map_mul, hzP, q114, zero_mul, zero_mul, add_zero] at q24
    obtain ⟨u, hu⟩ := hgu
    have h1 := congrArg (aeval z)
      (show (u : Polynomial (ZMod 2)) * (u⁻¹ : (Polynomial (ZMod 2))ˣ) = 1 from u.mul_inv)
    rw [map_mul, map_one, hu, q24, zero_mul] at h1
    exact zero_ne_one h1
  · obtain ⟨u, hu⟩ := hqu
    have q87 : A ∣ g := ⟨((u⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)), by
      calc g = g * ((u : Polynomial (ZMod 2)) * ((u⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2))) := by
              rw [Units.mul_inv, mul_one]
        _ = (g * q) * ((u⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) := by rw [hu]; ring
        _ = A * ((u⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) := by rw [← hq]⟩
    exact dvd_trans q87 q180

lemma H {f : Polynomial (ZMod 2)} (hf : Irreducible f) :
    have : Fact (Irreducible f) := ⟨hf⟩
    Nat.card (AdjoinRoot f) = 2 ^ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have q142 : Module.finrank (ZMod 2) (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have : Module.Finite (ZMod 2) (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis hf.ne_zero).finite
  have q57 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot f)
  rw [q142, Nat.card_zmod] at q57
  exact q57

lemma q81 {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m)
    (hA : Irreducible (PolyA e r k m)) : Irreducible (PolyB e r k m) := by
  have ⟨hdegA, _⟩ := O hr hk hm
  have ⟨hdegB, _⟩ := Y hr hk hm
  have q7 : 0 < 2 ^ e * r * k := by
    obtain ⟨r', rfl⟩ := hr; obtain ⟨k', rfl⟩ := hk
    simp
  by_contra hBred
  obtain ⟨f, Z, q184, q17, q163⟩ := q0 (by omega : 2 ≤ (PolyB e r k m).natDegree) hBred
  have : Fact (Irreducible f) := ⟨Z⟩
  let L := AdjoinRoot f
  let y : L := AdjoinRoot.root f
  have q82 : aeval y (PolyB e r k m) = 0 := by aesop
  have q8 : y ^ m = y ^ (2 ^ e * r * k) + 1 := by
    have h0 : y ^ m + (y ^ (2 ^ e * r * k) + 1) = 0 := by
      simpa [PolyB, add_assoc] using q82
    exact E h0
  let q := 2 ^ e * r
  let z : L := y ^ q
  have q114 : aeval z (PolyA e r k m) = 0 := by
    have q28 : z ^ m = (z ^ k + 1) ^ q := by
      calc z ^ m = (y ^ q) ^ m := rfl
        _ = (y ^ m) ^ q := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (y ^ (q * k) + 1) ^ q := by rw [q8]
        _ = (z ^ k + 1) ^ q := by simp only [z, pow_mul]
    simp only [PolyA, map_add, map_pow, aeval_X, map_one]
    rw [q28]
    exact D _
  -- Pigeonhole: maps (Fin m → ZMod 2) → L has domain size 2^m > 2^(f.natDegree) = card L
  have q16 : Nat.card L = 2 ^ f.natDegree := H Z
  have : Module.Finite (ZMod 2) L := (AdjoinRoot.powerBasis Z.ne_zero).finite
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let q3 : (Fin m → ZMod 2) → L := fun c => ∑ i : Fin m, algebraMap (ZMod 2) L (c i) * z ^ i.1
  have q5 : ¬ Function.Injective q3 := by
    intro hinj
    have q100 := Nat.card_le_card_of_injective q3 hinj
    rw [q16, Nat.card_pi] at q100
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at q100
    have q78 : 2 ^ f.natDegree < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [Function.Injective] at q5
  push Not at q5
  obtain ⟨c₁, c₂, q176, q179⟩ := q5
  let P : Polynomial (ZMod 2) := ∑ i : Fin m, C (c₁ i - c₂ i) * X ^ i.1
  have q37 : ∀ j : ℕ, P.coeff j = if hj : j < m then c₁ ⟨j, hj⟩ - c₂ ⟨j, hj⟩ else 0 := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hj : j < m
    · rw [dif_pos hj, Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · grind
      · simp
    · grind [Finset.sum_eq_zero]
  have q25 : P ≠ 0 := by
    intro h0
    apply q179
    funext i
    have hc := congrArg (fun Q : Polynomial (ZMod 2) => Q.coeff i.1) h0
    rw [q37 i.1, dif_pos i.2, coeff_zero] at hc
    grind
  have q133 : P.natDegree < m := by
    by_contra q135
    have q160 : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr q25
    grind
  have q49 : aeval z P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X, map_sub]
    have q120 : (∑ i : Fin m, (algebraMap (ZMod 2) L (c₁ i) - algebraMap (ZMod 2) L (c₂ i)) * z ^ i.1) =
        q3 c₁ - q3 c₂ := by
      simp only [q3, sub_mul, Finset.sum_sub_distrib]
    rw [q120, q176, sub_self]
  have q63 : PolyA e r k m ∣ P := F hA q114 q49
  have q110 := Polynomial.natDegree_le_of_dvd q63 q25
  omega

lemma q9 {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m)
    (hB : Irreducible (PolyB e r k m)) (he : 0 < e) : Odd m := by
  by_contra hnotodd
  rw [Nat.not_odd_iff_even] at hnotodd
  obtain ⟨m', q156⟩ := hnotodd
  have q173 : m = 2 * m' := by omega
  have q140 : 2 ∣ 2 ^ e * r * k := by grind
  obtain ⟨s, hs⟩ := q140
  have q86 : PolyB e r k m = (X ^ m' + X ^ s + 1) ^ 2 := by
    have q54 : ∀ u v : Polynomial (ZMod 2), (u + v) ^ 2 = u ^ 2 + v ^ 2 := by grind
    unfold PolyB
    rw [q54, q54, one_pow, ← pow_mul, ← pow_mul, mul_comm m' 2, mul_comm s 2, ← q173, ← hs]
  have q7 : 0 < 2 ^ e * r * k := by
    obtain ⟨r', rfl⟩ := hr; obtain ⟨k', rfl⟩ := hk
    simp
  have q144 : (X ^ m' + X ^ s + 1 : Polynomial (ZMod 2)).natDegree = m' := by grind [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow, natDegree_one]
  have q92 : ¬ IsUnit (X ^ m' + X ^ s + 1 : Polynomial (ZMod 2)) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [sq] at q86
  rcases hB.isUnit_or_isUnit q86 with hu | hu <;> exact q92 hu

lemma q22 {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m)
    (hB : Irreducible (PolyB e r k m)) (hAn : ¬ Irreducible (PolyA e r k m)) :
    1 < Nat.gcd m r := by
  have ⟨hdegA, hmonA⟩ := O hr hk hm
  have ⟨hdegB, hmonB⟩ := Y hr hk hm
  have q7 : 0 < 2 ^ e * r * k := by
    obtain ⟨r', rfl⟩ := hr; obtain ⟨k', rfl⟩ := hk
    simp
  by_contra hle1
  have q59 : 0 < r := by grind
  have q34 : Nat.gcd m r = 1 := by
    have q172 : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_right m q59
    omega
  set q := 2 ^ e * r
  have q76 : Nat.gcd m q = 1 := by
    by_cases he : e = 0
    · simpa [q, he] using q34
    · have q162 : Odd m := q9 hr hk hm hB (by omega)
      have q99 : Nat.Coprime m (2 ^ e) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (by decide : Nat.Prime 2).coprime_iff_not_dvd]
        grind
      exact q99.mul_right q34
  -- Work in L = AdjoinRoot B (field of cardinality 2^m)
  have : Fact (Irreducible (PolyB e r k m)) := ⟨hB⟩
  let L := AdjoinRoot (PolyB e r k m)
  let y : L := AdjoinRoot.root (PolyB e r k m)
  have q82 : aeval y (PolyB e r k m) = 0 := AdjoinRoot.aeval_eq (PolyB e r k m) ▸ AdjoinRoot.mk_self
  have q8 : y ^ m = y ^ (q * k) + 1 := by
    have h0 : y ^ m + (y ^ (q * k) + 1) = 0 := by simpa [PolyB, q, add_assoc] using q82
    exact E h0
  have q136 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : m ≠ 0), zero_pow (by omega : q * k ≠ 0), zero_add] at q8
    grind
  let z : L := y ^ q
  have q114 : aeval z (PolyA e r k m) = 0 := by
    have q28 : z ^ m = (z ^ k + 1) ^ q := by
      calc z ^ m = (y ^ q) ^ m := rfl
        _ = (y ^ m) ^ q := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (y ^ (q * k) + 1) ^ q := by rw [q8]
        _ = (z ^ k + 1) ^ q := by simp only [z, pow_mul]
    simp only [PolyA, map_add, map_pow, aeval_X, map_one]
    rw [q28]
    exact D _
  -- Express y as a polynomial in z over ZMod 2!
  have q27 : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  let a := q ^ (Nat.totient m - 1)
  have q41 : a * q ≡ 1 [MOD m] := by
    have q139 : a * q = q ^ Nat.totient m := by aesop
    rw [q139]
    exact Nat.ModEq.pow_totient (Nat.coprime_comm.mp q76)
  have q73 : a * q = m * (a * q / m) + 1 := by
    have q15 := Nat.div_add_mod (a * q) m
    have q84 : a * q % m = 1 := Eq.trans q41 (Nat.mod_eq_of_lt (by omega))
    omega
  set b := a * q / m
  have : Module.Finite (ZMod 2) L := (AdjoinRoot.powerBasis hB.ne_zero).finite
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let : Fintype L := Fintype.ofFinite L
  have q16 : Fintype.card L = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, H hB, hdegB]
  have q36 : z ^ k + 1 ≠ 0 := by
    have q150 : z ^ k + 1 = y ^ m := by simpa [z, pow_mul] using q8.symm
    rw [q150]
    positivity
  have q26 : (z ^ k + 1) ^ b ≠ 0 := pow_ne_zero b q36
  have q46 : ((z ^ k + 1) ^ b) ^ (2 ^ m - 2) * (z ^ k + 1) ^ b = 1 := by
    have q186 : 2 ≤ 2 ^ m := by grind
    rw [← pow_succ, show 2 ^ m - 2 + 1 = Fintype.card L - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one _ q26
  let R : Polynomial (ZMod 2) := X ^ a * ((X ^ k + 1) ^ b) ^ (2 ^ m - 2)
  have q40 : y = aeval z R := by
    have q165 : z ^ a = (z ^ k + 1) ^ b * y := by
      calc z ^ a = y ^ (a * q) := by simp only [z, ← pow_mul, mul_comm q a]
        _ = y ^ (m * b + 1) := by rw [q73]
        _ = (y ^ m) ^ b * y := by rw [pow_add, pow_one, pow_mul]
        _ = (z ^ k + 1) ^ b * y := by
            have q150 : y ^ m = z ^ k + 1 := by simpa [z, pow_mul] using q8
            grind
    simp only [R, map_mul, map_pow, map_add, aeval_X, map_one]
    rw [q165]
    calc y = 1 * y := (one_mul y).symm
      _ = (((z ^ k + 1) ^ b) ^ (2 ^ m - 2) * (z ^ k + 1) ^ b) * y := by rw [q46]
      _ = (z ^ k + 1) ^ b * y * ((z ^ k + 1) ^ b) ^ (2 ^ m - 2) := by ring
  -- Since A is reducible of degree m, it factors as A = g1 * g2 with 1 ≤ deg g1, deg g2 < m
  have q138 : ¬ IsUnit (PolyA e r k m) := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hAn
  push Not at hAn
  obtain ⟨g₁, g₂, q87, q68, q67⟩ := hAn q138
  have q56 : g₁ ≠ 0 := fun h => hmonA.ne_zero (by rw [q87, h, zero_mul])
  have q51 : g₂ ≠ 0 := fun h => hmonA.ne_zero (by rw [q87, h, mul_zero])
  have q117 : 1 ≤ g₁.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g₁.natDegree = 0)
    have q31 : g₁.coeff 0 ≠ 0 := fun h => q56 (by rw [hC, h, map_zero])
    exact q68 (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31))
  have q111 : 1 ≤ g₂.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g₂.natDegree = 0)
    have q31 : g₂.coeff 0 ≠ 0 := fun h => q51 (by rw [hC, h, map_zero])
    exact q67 (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31))
  have q103 : g₁.natDegree + g₂.natDegree = m := by
    rw [← natDegree_mul q56 q51, ← q87, hdegA]
  have q66 : aeval z g₁ * aeval z g₂ = 0 := by grind
  obtain ⟨g, q166, q155, q96⟩ : ∃ g : Polynomial (ZMod 2), aeval z g = 0 ∧ g ≠ 0 ∧ g.natDegree < m := by
    rcases mul_eq_zero.mp q66 with h1 | h2
    · grind
    · grind
  -- Every element of L is aeval z Q for some Q with deg Q < g.natDegree!
  -- Normalize g to be monic (over ZMod 2, every nonzero polynomial is ALREADY monic!)
  have q35 : g.Monic := by
    have q160 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr q155
    have h1 : g.leadingCoeff = 1 := by
      have q185 : g.leadingCoeff = 0 ∨ g.leadingCoeff = 1 := by
        generalize g.leadingCoeff = c
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      grind
    exact h1
  let q10 : (Fin g.natDegree → ZMod 2) → L := fun c => ∑ i : Fin g.natDegree, algebraMap (ZMod 2) L (c i) * z ^ i.1
  have q98 : Function.Surjective q10 := by
    intro w
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective w
    let Q := (P.comp R) %ₘ g
    have q18 : aeval z Q = AdjoinRoot.mk (PolyB e r k m) P := by
      have q15 := Polynomial.modByMonic_add_div (P.comp R) g
      have q24 := congrArg (aeval z) q15
      rw [map_add, map_mul, q166, zero_mul, add_zero] at q24
      rw [q24, aeval_comp, ← q40]
      exact AdjoinRoot.aeval_eq P
    have q77 : ∀ j : ℕ, g.natDegree ≤ j → Q.coeff j = 0 := by
      intro j hj
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have q78 : Q.natDegree < g.natDegree := by
          have := Polynomial.degree_modByMonic_lt (P.comp R) q35
          rwa [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree q155,
            Nat.cast_lt] at this
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨fun i => Q.coeff i.1, ?_⟩
    rw [← q18]
    have q62 : Q = ∑ i : Fin g.natDegree, C (Q.coeff i.1) * X ^ i.1 := by
      ext j
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      by_cases hj : j < g.natDegree
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hij; have : j ≠ i.1 := fun h => hij (Fin.ext h.symm); simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [q77 j (by omega)]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have : j ≠ i.1 := by omega
        simp [this]
    conv_rhs => rw [q62]
    simp [q10]
  have q11 := Fintype.card_le_of_surjective q10 q98
  rw [q16, Fintype.card_pi] at q11
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at q11
  have q78 : 2 ^ g.natDegree < 2 ^ m := Nat.pow_lt_pow_right (by decide) q96
  omega

lemma q23 {e r k m p : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m)
    (hB : Irreducible (PolyB e r k m)) (hp : p.Prime) (hpdvd : p ∣ Nat.gcd m (r * k)) :
    p * orderOf (2 : ZMod p) ∣ m := by
  have ⟨hdegB, _⟩ := Y hr hk hm
  have q175 : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m (r * k))
  have q125 : p ∣ r * k := dvd_trans hpdvd (Nat.gcd_dvd_right m (r * k))
  have q147 : p ≠ 2 := by
    intro h2
    rw [h2] at q125
    obtain ⟨t, ht⟩ := hr.mul hk
    omega
  have q151 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨d, q53⟩ := q175
  have q146 : p ∣ 2 ^ e * r * k := by grind [mul_assoc]
  obtain ⟨s, q164⟩ := q146
  have q131 : 0 < s := by
    have q7 : 0 < 2 ^ e * r * k := by
      obtain ⟨r', rfl⟩ := hr; obtain ⟨k', rfl⟩ := hk
      simp
    grind
  have q118 : s < d := by nlinarith
  have q70 : 1 ≤ d := by omega
  -- B(X) = C(X^p) where C(T) = T^d + T^s + 1
  let I : Polynomial (ZMod 2) := X ^ d + X ^ s + 1
  have N : I.natDegree = d ∧ I.Monic := by
    unfold I
    have q78 : (X ^ s + 1 : Polynomial (ZMod 2)).natDegree < (X ^ d : Polynomial (ZMod 2)).natDegree := by
      rw [natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      simp only [natDegree_X_pow, natDegree_one]; omega
    rw [add_assoc]
    exact ⟨by rw [natDegree_add_eq_left_of_natDegree_lt q78, natDegree_X_pow],
      (monic_X_pow d).add_of_left (degree_lt_degree q78)⟩
  have q113 : PolyB e r k m = I.comp (X ^ p) := by simp_all [PolyB, I, pow_mul]
  have q6 : Irreducible I := by
    have q121 : ¬ IsUnit I := by
      intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨q121, fun a b hab => ?_⟩
    have q93 : PolyB e r k m = a.comp (X ^ p) * b.comp (X ^ p) := by aesop
    rcases hB.isUnit_or_isUnit q93 with hua | hub
    · left
      have q85 : a ≠ 0 := fun h => N.2.ne_zero (by rw [hab, h, zero_mul])
      have q38 : (a.comp (X ^ p)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
      rw [natDegree_comp, natDegree_X_pow] at q38
      have q45 : a.natDegree = 0 := by aesop
      have q161 := Polynomial.eq_C_of_natDegree_eq_zero q45
      have q31 : a.coeff 0 ≠ 0 := fun h => q85 (by rw [q161, h, map_zero])
      exact q161 ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31)
    · right
      have q119 : b ≠ 0 := fun h => N.2.ne_zero (by rw [hab, h, mul_zero])
      have q38 : (b.comp (X ^ p)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [natDegree_comp, natDegree_X_pow] at q38
      have q48 : b.natDegree = 0 := by aesop
      have q91 := Polynomial.eq_C_of_natDegree_eq_zero q48
      have q31 : b.coeff 0 ≠ 0 := fun h => q119 (by rw [q91, h, map_zero])
      exact q91 ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr q31)
  -- Suffices to show orderOf (2 : ZMod p) ∣ d
  suffices q32 : orderOf (2 : ZMod p) ∣ d by
    rw [q53]; exact mul_dvd_mul_left p q32
  rw [orderOf_dvd_iff_pow_eq_one]
  by_contra hpow_ne1
  have q29 : ¬ p ∣ 2 ^ d - 1 := by
    intro q30
    apply hpow_ne1
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have q130 : 2 ^ d ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' h1).mpr q30).symm
    have hz := (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 p).mpr q130
    grind
  have q122 : Nat.Coprime p (2 ^ d - 1) := hp.coprime_iff_not_dvd.mpr q29
  -- Work in K = AdjoinRoot I (cardinality 2^d)
  have : Fact (Irreducible I) := ⟨q6⟩
  let K := AdjoinRoot I
  have : Module.Finite (ZMod 2) K := (AdjoinRoot.powerBasis q6.ne_zero).finite
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let : Fintype K := Fintype.ofFinite K
  have q79 : Fintype.card K = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, H q6, N.1]
  let α₀ : K := AdjoinRoot.root I
  have q44 : α₀ ≠ 0 := by
    intro h0
    have q24 : aeval α₀ I = 0 := AdjoinRoot.aeval_eq I ▸ AdjoinRoot.mk_self
    simp only [I, map_add, map_pow, aeval_X, map_one, h0,
      zero_pow (by omega : d ≠ 0), zero_pow (by omega : s ≠ 0), zero_add] at q24
    grind
  have q109 : α₀ ^ (2 ^ d - 1) = 1 := by
    rw [← q79]
    exact FiniteField.pow_card_sub_one_eq_one α₀ q44
  have q112 : 2 ≤ 2 ^ d := by grind
  -- Find w with p * w = 1 + (2^d - 1) * t
  have q94 : ∃ w t : ℕ, p * w = 1 + (2 ^ d - 1) * t := by
    by_cases h2d2 : 2 ^ d - 1 = 1
    · exact ⟨1, p - 1, by rw [h2d2]; omega⟩
    · have q64 : 1 < 2 ^ d - 1 := by omega
      have q27 : 0 < Nat.totient (2 ^ d - 1) := Nat.totient_pos.mpr (by omega)
      let w := p ^ (Nat.totient (2 ^ d - 1) - 1)
      have q129 : p * w ≡ 1 [MOD (2 ^ d - 1)] := by
        have h1 : p * w = p ^ Nat.totient (2 ^ d - 1) := by
          simp only [w]
          conv_rhs => rw [show Nat.totient (2 ^ d - 1) = (Nat.totient (2 ^ d - 1) - 1) + 1 by omega, pow_succ']
        rw [h1]
        exact Nat.ModEq.pow_totient q122
      have q84 : p * w % (2 ^ d - 1) = 1 := Eq.trans q129 (Nat.mod_eq_of_lt q64)
      have q15 := Nat.div_add_mod (p * w) (2 ^ d - 1)
      exact ⟨w, p * w / (2 ^ d - 1), by omega⟩
  obtain ⟨w, t, q129⟩ := q94
  let γ₀ : K := α₀ ^ w
  have q97 : γ₀ ^ p = α₀ := by
    calc γ₀ ^ p = α₀ ^ (p * w) := by simp only [γ₀, ← pow_mul, mul_comm w p]
      _ = α₀ ^ (1 + (2 ^ d - 1) * t) := by rw [q129]
      _ = α₀ * (α₀ ^ (2 ^ d - 1)) ^ t := by rw [pow_add, pow_one, pow_mul]
      _ = α₀ := by simp_all
  -- Pick representative polynomial G of degree < d for γ₀
  obtain ⟨G0, q137⟩ := AdjoinRoot.mk_surjective γ₀
  let G : Polynomial (ZMod 2) := G0 %ₘ I
  have q105 : AdjoinRoot.mk I G = γ₀ := by
    have q15 := Polynomial.modByMonic_add_div G0 I
    have q174 := congrArg (AdjoinRoot.mk I) q15
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, q137] at q174
    omega
  have q21 : G = 0 ∨ G.natDegree < d := by
    by_cases hG_zero : G = 0
    · exact Or.inl hG_zero
    · right
      have q78 := Polynomial.degree_modByMonic_lt G0 N.2
      rwa [Polynomial.degree_eq_natDegree hG_zero, Polynomial.degree_eq_natDegree N.2.ne_zero,
        N.1, Nat.cast_lt] at q78
  have q19 : I ∣ G ^ p + X := by
    have q141 : AdjoinRoot.mk I (G ^ p + X) = 0 := by
      rw [map_add, map_pow, q105, q97]
      exact D α₀
    exact AdjoinRoot.mk_eq_zero.mp q141
  -- Work in L = AdjoinRoot B: let y = root B, γ = aeval (y^p) G, then γ^p = y^p!
  have : Fact (Irreducible (PolyB e r k m)) := ⟨hB⟩
  let L := AdjoinRoot (PolyB e r k m)
  let y : L := AdjoinRoot.root (PolyB e r k m)
  have q82 : aeval y (PolyB e r k m) = 0 := AdjoinRoot.aeval_eq (PolyB e r k m) ▸ AdjoinRoot.mk_self
  have q149 : aeval (y ^ p) I = 0 := by aesop
  let γ : L := aeval (y ^ p) G
  have q132 : γ ^ p = y ^ p := by
    obtain ⟨U, hU⟩ := q19
    have q24 := congrArg (aeval (y ^ p)) hU
    rw [map_add, map_pow, aeval_X, map_mul, q149, zero_mul] at q24
    exact E q24
  -- Define Q j = (G ^ (p - 1 - j)) %ₘ I (deg < d) and R = ∑ j < p, (Q j).comp (X^p) * X^j
  let Q : ℕ → Polynomial (ZMod 2) := fun j => (G ^ (p - 1 - j)) %ₘ I
  let R : Polynomial (ZMod 2) := ∑ j ∈ Finset.range p, (Q j).comp (X ^ p) * X ^ j
  have q18 : ∀ j : ℕ, aeval (y ^ p) (Q j) = γ ^ (p - 1 - j) := by
    intro j
    have q15 := Polynomial.modByMonic_add_div (G ^ (p - 1 - j)) I
    have q24 := congrArg (aeval (y ^ p)) q15
    rw [map_add, map_mul, q149, zero_mul, add_zero] at q24
    grind
  have q47 : aeval y R = ∑ j ∈ Finset.range p, γ ^ (p - 1 - j) * y ^ j := by simp_all [R, aeval_comp]
  have q14 : (y - γ) * aeval y R = 0 := by
    rw [q47]
    have q104 : (y - γ) * ∑ j ∈ Finset.range p, γ ^ (p - 1 - j) * y ^ j = y ^ p - γ ^ p := by
      have q88 : ∑ j ∈ Finset.range p, γ ^ (p - 1 - j) * y ^ j =
          ∑ j ∈ Finset.range p, y ^ j * γ ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [q88]
      exact (geom_sum₂_mul y γ p).symm ▸ by ring
    rw [q104, q132, sub_self]
  rcases mul_eq_zero.mp q14 with hlin | hR0
  · -- Case y = γ: then aeval y (G.comp (X^p) + X) = 0 with 0 < deg < m!
    let S : Polynomial (ZMod 2) := G.comp (X ^ p) + X
    have q42 : aeval y S = 0 := by
      have q169 : y = γ := sub_eq_zero.mp hlin
      simp only [S, map_add, aeval_comp, map_pow, aeval_X]
      rw [show aeval (y ^ p) G = γ from rfl, q169]
      exact D γ
    have q83 : S.coeff 1 = 1 := by
      have q12 : (G.comp (X ^ p)).coeff 1 = 0 := by
        rw [q2 G hp.pos 1, if_neg hp.not_dvd_one]
      simp [S, q12]
    have q74 : S ≠ 0 := fun h0 => by simp_all
    have q143 : S.natDegree < m := by
      have q69 : (G.comp (X ^ p)).natDegree < m := by
        rcases q21 with q137 | hGlt
        · rw [q137, zero_comp, natDegree_zero]; omega
        · rw [natDegree_comp, natDegree_X_pow]
          have h1 : G.natDegree * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
          have h2 : (d - 1) * p < d * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
          have h3 : d * p = m := by grind
          omega
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      rw [natDegree_X]
      have q127 : 1 < m := by
        rw [q53]
        exact lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_right p q70)
      omega
    have q71 : PolyB e r k m ∣ S := F hB q82 q42
    have q100 := Polynomial.natDegree_le_of_dvd q71 q74
    omega
  · -- Case aeval y R = 0: coeff (p - 1) of R is 1 (so R ≠ 0), and deg R < p * d = m!
    have q107 : R.coeff (p - 1) = 1 := by
      simp only [R, finsetSum_coeff]
      rw [Finset.sum_eq_single (p - 1)]
      · have q126 : Q (p - 1) = 1 := by
          simp only [Q, Nat.sub_self, pow_zero]
          exact Polynomial.modByMonic_eq_self_iff N.2 |>.mpr (by
            rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree N.2.ne_zero, N.1]
            exact_mod_cast (by omega : 0 < d))
        rw [q126, one_comp, one_mul, coeff_X_pow]
        simp
      · intro j hj hjne
        rw [Finset.mem_range] at hj
        rw [coeff_mul_X_pow', if_pos (by omega : j ≤ p - 1), q2 (Q j) hp.pos]
        have q29 : ¬ p ∣ p - 1 - j := by
          intro q30
          have q100 := Nat.le_of_dvd (by omega) q30
          omega
        rw [if_neg q29]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have q33 : R ≠ 0 := fun h0 => by simp_all
    have q124 : R.natDegree < m := by
      have q39 : ∀ j ∈ Finset.range p, ((Q j).comp (X ^ p) * X ^ j).natDegree < m := by
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hQj0 : Q j = 0
        · rw [hQj0, zero_comp, zero_mul, natDegree_zero]; omega
        · have q182 : (Q j).natDegree < d := by
            have := Polynomial.degree_modByMonic_lt (G ^ (p - 1 - j)) N.2
            rwa [Polynomial.degree_eq_natDegree hQj0, Polynomial.degree_eq_natDegree N.2.ne_zero,
              N.1, Nat.cast_lt] at this
          have h1 : (Q j).natDegree * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
          have h2 : (d - 1) * p + p = d * p := by
            rw [← add_one_mul, show d - 1 + 1 = d by omega]
          have h3 : d * p = m := by grind
          have h4 : ((Q j).comp (X ^ p) * X ^ j).natDegree ≤ (Q j).natDegree * p + j := by
            calc ((Q j).comp (X ^ p) * X ^ j).natDegree
                ≤ ((Q j).comp (X ^ p)).natDegree + (X ^ j).natDegree := natDegree_mul_le
              _ = (Q j).natDegree * p + j := by rw [natDegree_comp, natDegree_X_pow, natDegree_X_pow]
          omega
      have q55 : ∀ t : ℕ, m ≤ t → R.coeff t = 0 := by
        intro t ht
        simp only [R, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j hj => ?_
        exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (q39 j hj) ht)
      by_contra q135
      have q160 : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr q33
      grind
    have q80 : PolyB e r k m ∣ R := F hB q82 hR0
    have q100 := Polynomial.natDegree_le_of_dvd q80 q33
    omega

lemma M {e r k m : ℕ} (hr : Odd r) (hk : Odd k) (hm : 2 ^ e * r * k < m)
    (q13 : 1 < Nat.gcd m r) : ¬ Irreducible (PolyA e r k m) := by
  have ⟨hdegA, hmonA⟩ := O hr hk hm
  set g := Nat.gcd m r
  have q178 : g ∣ m := Nat.gcd_dvd_left m r
  have q177 : g ∣ r := Nat.gcd_dvd_right m r
  obtain ⟨m', q156⟩ := q178
  obtain ⟨r', q183⟩ := q177
  set q' := 2 ^ e * r'
  have q95 : 2 ^ e * r = g * q' := by grind
  let u : Polynomial (ZMod 2) := X ^ m'
  let v : Polynomial (ZMod 2) := (X ^ k + 1) ^ q'
  have q102 : PolyA e r k m = u ^ g + v ^ g := by
    unfold PolyA
    simp only [u, v, ← pow_mul, mul_comm m' g, mul_comm q' g, ← q156, ← q95]
  have q30 : u + v ∣ PolyA e r k m := by
    rw [q102, ← q1 u v, ← q1 (u ^ g) (v ^ g)]
    exact sub_dvd_pow_sub_pow u v g
  have q61 : q' * k < m' := by nlinarith
  have q123 : v.natDegree < m' := by
    have h1 : (X ^ k + 1 : Polynomial (ZMod 2)).natDegree ≤ k := by
      refine le_trans (natDegree_add_le _ _) ?_; simp
    calc v.natDegree ≤ q' * (X ^ k + 1 : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
      _ ≤ q' * k := Nat.mul_le_mul_left q' h1
      _ < m' := q61
  have q115 : (u + v).natDegree = m' := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  have q101 : m' < m := by nlinarith
  obtain ⟨W, hW⟩ := q30
  intro hAirred
  rcases hAirred.isUnit_or_isUnit hW with huv | hWu
  · have := Polynomial.natDegree_eq_zero_of_isUnit huv
    omega
  · have q181 : W ≠ 0 := hWu.ne_zero
    have q134 : u + v ≠ 0 := fun h => by grind
    have q158 := Polynomial.natDegree_eq_zero_of_isUnit hWu
    have q171 : (PolyA e r k m).natDegree = (u + v).natDegree + W.natDegree := by
      rw [hW, natDegree_mul q134 q181]
    omega

lemma J :
    ∀ e r k m : ℕ, Odd r → Odd k → 2 ^ e * r * k < m →
      (Irreducible (PolyA e r k m) → Irreducible (PolyB e r k m)) ∧
      (Irreducible (PolyB e r k m) →
        (¬ Irreducible (PolyA e r k m) ↔
          1 < Nat.gcd m r ∧
          (∀ p : ℕ, p.Prime → p ∣ Nat.gcd m (r * k) → p * orderOf (2 : ZMod p) ∣ m) ∧
          (0 < e → Odd m))) := by
  intro e r k m hr hk hm
  refine ⟨q81 hr hk hm, fun hB => ⟨fun hAn => ?_, fun ⟨q13, _, _⟩ => M hr hk hm q13⟩⟩
  exact ⟨q22 hr hk hm hB hAn, fun p hp hp_dvd => q23 hr hk hm hB hp hp_dvd,
    q9 hr hk hm hB⟩

theorem prove_main : type_of% @OMA.S_oeis_a344198.main := by
  refine ⟨J, fun m hm => ?_⟩
  have q60 := J 0 3 3 m (by decide) (by decide) (by simpa using hm)
  have q58 := J 0 9 1 m (by decide) (by decide) (by simpa using hm)
  have q52 : orderOf (2 : ZMod 3) = 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 2) (by decide)
    intro q hq hqdvd
    have q168 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp hqdvd
    subst q168; decide
  have q159 : PolyB 0 3 3 m = PolyB 0 9 1 m := by aesop
  have h1 : (Irreducible (PolyB 0 3 3 m) ∧ ¬ Irreducible (PolyA 0 3 3 m)) ↔
      (Irreducible (PolyB 0 3 3 m) ∧ 6 ∣ m) := by
    constructor
    · intro ⟨hB, hAn⟩
      refine ⟨hB, ?_⟩
      obtain ⟨q13, q32, _⟩ := (q60.2 hB).mp hAn
      have q72 : 3 ∣ m := by
        have q89 : Nat.gcd m 3 ∣ 3 := Nat.gcd_dvd_right m 3
        have q135 : Nat.gcd m 3 = 3 := by
          rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ q89 with h1' | h3
          · omega
          · exact h3
        rw [← q135]; exact Nat.gcd_dvd_left m 3
      have q128 : 3 ∣ Nat.gcd m (3 * 3) := Nat.dvd_gcd q72 (by decide)
      have h6 := q32 3 (by decide) q128
      rwa [q52] at h6
    · intro ⟨hB, h6⟩
      refine ⟨hB, ?_⟩
      have q72 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) h6
      have q13 : 1 < Nat.gcd m 3 := by
        have : 3 ∣ Nat.gcd m 3 := Nat.dvd_gcd q72 (dvd_refl 3)
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by decide)) this
        omega
      exact M (by decide) (by decide) (by simpa using hm) q13
  have h2 : (Irreducible (PolyB 0 9 1 m) ∧ ¬ Irreducible (PolyA 0 9 1 m)) ↔
      (Irreducible (PolyB 0 9 1 m) ∧ 6 ∣ m) := by
    constructor
    · intro ⟨hB, hAn⟩
      refine ⟨hB, ?_⟩
      obtain ⟨q13, q32, _⟩ := (q58.2 hB).mp hAn
      have q72 : 3 ∣ m := by
        set p := (Nat.gcd m 9).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have q153 : p ∣ Nat.gcd m 9 := Nat.minFac_dvd _
        have q170 : p ∣ 3 ^ 2 := dvd_trans q153 (Nat.gcd_dvd_right m 9)
        have q151 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow q170)
        rw [← q151]; exact dvd_trans q153 (Nat.gcd_dvd_left m 9)
      have q128 : 3 ∣ Nat.gcd m (9 * 1) := Nat.dvd_gcd q72 (by decide)
      have h6 := q32 3 (by decide) q128
      rwa [q52] at h6
    · intro ⟨hB, h6⟩
      refine ⟨hB, ?_⟩
      have q72 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) h6
      have q13 : 1 < Nat.gcd m 9 := by
        have : 3 ∣ Nat.gcd m 9 := Nat.dvd_gcd q72 (by decide)
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by decide)) this
        omega
      exact M (by decide) (by decide) (by simpa using hm) q13
  grind

end OMA.P_oeis_a344198

theorem OMA.solution : type_of% @OMA.S_oeis_a344198.main :=
  OMA.P_oeis_a344198.prove_main
