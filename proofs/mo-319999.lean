import OMAStatements.S_mo_319999
import Mathlib

namespace OMA.P_mo_319999

open OMA.S_mo_319999 Set Finset
open scoped ENNReal

/-! ### Part 1: Fourier characters on `ℓ¹(ℤ)` and constancy on idempotents -/

private noncomputable def q3 (n : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)

private lemma q12 (n : ℤ) (θ : ℝ) : ‖q3 n θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma q37 (k m : ℤ) (θ : ℝ) : q3 (k + m) θ = q3 k θ * q3 m θ := by
  unfold q3
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private noncomputable def q0 (θ : ℝ) (a : ℤ → ℂ) : ℂ :=
  ∑' n : ℤ, a n * q3 n θ

private lemma q4 {a : ℤ → ℂ} (ha : IsL1 a) (θ : ℝ) :
    Summable (fun n : ℤ => a n * q3 n θ) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, q12, mul_one] using (show Summable (fun n => ‖a n‖) from ha)

private lemma q18 {a b : ℤ → ℂ} (ha : IsL1 a) (hb : IsL1 b) (θ : ℝ) :
    q0 θ (a + b) = q0 θ a + q0 θ b := by
  unfold q0
  simp only [Pi.add_apply, add_mul]
  exact (q4 ha θ).tsum_add (q4 hb θ)

private lemma q14 (c : ℂ) (a : ℤ → ℂ) (θ : ℝ) :
    q0 θ (c • a) = c * q0 θ a := by
  unfold q0
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

private lemma q6 {a b : ℤ → ℂ} (ha : IsL1 a) (hb : IsL1 b) (θ : ℝ) :
    q0 θ (conv a b) = q0 θ a * q0 θ b := by
  let u : ℤ × ℤ → ℂ := fun p => (a p.1 * q3 p.1 θ) * (b p.2 * q3 p.2 θ)
  have q56 : Summable (fun p : ℤ × ℤ => ‖u p‖) := by
    have q60 : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖) :=
      ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    convert q60 using 1
    ext p
    simp only [u, norm_mul, q12, mul_one]
  have hu : Summable u := q56.of_norm
  have q44 : q0 θ a * q0 θ b = ∑' p : ℤ × ℤ, u p := by
    unfold q0
    exact (q4 ha θ).tsum_mul_tsum (q4 hb θ) hu
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun ⟨n, k⟩ => by simp
      right_inv := fun ⟨k, m⟩ => by simp }
  have q43 : (∑' p : ℤ × ℤ, u p) = ∑' p : ℤ × ℤ, u (σ p) :=
    (σ.tsum_eq u).symm
  have huσ : Summable (fun p : ℤ × ℤ => u (σ p)) := hu.comp_injective σ.injective
  rw [q44, q43, huσ.tsum_prod]
  unfold q0 conv
  refine tsum_congr (fun n => ?_)
  rw [← tsum_mul_right]
  refine tsum_congr (fun k => ?_)
  dsimp only [u, σ]
  have he : q3 k θ * q3 (n - k) θ = q3 n θ := by
    rw [← q37]; simp
  calc a k * b (n - k) * q3 n θ
      = a k * b (n - k) * (q3 k θ * q3 (n - k) θ) := by rw [he]
    _ = (a k * q3 k θ) * (b (n - k) * q3 (n - k) θ) := by ring

private lemma q8 {a : ℤ → ℂ} (ha : IsL1 a) :
    Continuous (fun θ : ℝ => q0 θ a) := by
  refine continuous_tsum (u := fun n : ℤ => ‖a n‖) (fun n => ?_) ha (fun n θ => ?_)
  · unfold q3
    fun_prop
  · simp only [norm_mul, q12, mul_one, le_rfl]

private lemma q5 {a : ℤ → ℂ} (ha : IsL1 a) (hid : conv a a = a) :
    (∀ θ : ℝ, q0 θ a = 0) ∨ (∀ θ : ℝ, q0 θ a = 1) := by
  have h01 : ∀ θ : ℝ, q0 θ a = 0 ∨ q0 θ a = 1 := by
    intro θ
    have hsq : q0 θ a * q0 θ a = q0 θ a := by
      rw [← q6 ha ha θ, hid]
    have q104 : q0 θ a * (q0 θ a - 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp q104 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have q35 := q8 ha
  by_cases h0 : q0 0 a = 0
  · left
    have q27 : IsClopen {θ : ℝ | q0 θ a = 0} := by
      refine ⟨isClosed_eq q35 continuous_const, ?_⟩
      have heq : {θ : ℝ | q0 θ a = 0} = {θ : ℝ | q0 θ a ≠ 1} := by
        ext θ
        simp only [mem_ofPred_eq]
        constructor
        · intro h h1; rw [h] at h1; norm_num at h1
        · intro hne; rcases h01 θ with h | h; exact h; exact absurd h hne
      rw [heq]
      exact isOpen_ne_fun q35 continuous_const
    have q40 : {θ : ℝ | q0 θ a = 0} = Set.univ :=
      isClopen_iff.mp q27 |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    intro θ
    exact (Set.eq_univ_iff_forall.mp q40) θ
  · right
    have h1 : q0 0 a = 1 := (h01 0).resolve_left h0
    have q27 : IsClopen {θ : ℝ | q0 θ a = 1} := by
      refine ⟨isClosed_eq q35 continuous_const, ?_⟩
      have heq : {θ : ℝ | q0 θ a = 1} = {θ : ℝ | q0 θ a ≠ 0} := by
        ext θ
        simp only [mem_ofPred_eq]
        constructor
        · intro h h0'; rw [h] at h0'; norm_num at h0'
        · intro hne; rcases h01 θ with h | h; exact absurd h hne; exact h
      rw [heq]
      exact isOpen_ne_fun q35 continuous_const
    have q40 : {θ : ℝ | q0 θ a = 1} = Set.univ :=
      isClopen_iff.mp q27 |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h1⟩)
    intro θ
    exact (Set.eq_univ_iff_forall.mp q40) θ

/-! ### Part 2: Elementary `BV(𝕋)` closure properties and periodic indicators -/

private lemma q55 (c : ℂ) : IsBVCircle (fun _ => c) := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [BoundedVariationOn, eVariationOn]
  simp

private lemma q23 {f : ℝ → ℂ} (hf : IsBVCircle f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M := by
  have q76 : eVariationOn f (Set.Icc 0 1) ≠ ⊤ := hf.2
  refine ⟨‖f 0‖ + (eVariationOn f (Set.Icc 0 1)).toReal, by positivity, ?_⟩
  intro x hx
  have hed : edist (f x) (f 0) ≤ eVariationOn f (Set.Icc 0 1) :=
    eVariationOn.edist_le f hx (Set.left_mem_Icc.mpr zero_le_one)
  have q111 : ‖f x - f 0‖ ≤ (eVariationOn f (Set.Icc 0 1)).toReal := by
    rw [← dist_eq_norm, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
    exact ENNReal.toReal_mono q76 hed
  have q58 : ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := by
    calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
  linarith

private lemma q15 {f g : ℝ → ℂ} (hf : IsBVCircle f) (hg : IsBVCircle g) :
    IsBVCircle (f + g) := by
  refine ⟨fun x => by simp [hf.1 x, hg.1 x], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [Pi.add_apply, edist_dist, dist_eq_norm]
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc ‖f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i))‖
            = ‖(f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i))‖ := by ring_nf
          _ ≤ ‖f (u (i + 1)) - f (u i)‖ + ‖g (u (i + 1)) - g (u i)‖ := norm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f (Set.Icc 0 1) + eVariationOn g (Set.Icc 0 1) :=
        add_le_add (eVariationOn.sum_le hmono hmem) (eVariationOn.sum_le hmono hmem)

private lemma q9 (c : ℂ) {f : ℝ → ℂ} (hf : IsBVCircle f) : IsBVCircle (c • f) := by
  refine ⟨fun x => by simp [hf.1 x], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖c‖)) hf.2) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal ‖c‖ * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, edist_dist, dist_eq_norm, ← mul_sub, norm_mul,
          ENNReal.ofReal_mul (norm_nonneg c)]
    _ = ENNReal.ofReal ‖c‖ * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ‖c‖ * eVariationOn f (Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le

private lemma q54 {f g : ℝ → ℂ} (hf : IsBVCircle f) (hg : IsBVCircle g) :
    IsBVCircle (f * g) := by
  refine ⟨fun x => by simp [hf.1 x, hg.1 x], ?_⟩
  obtain ⟨Mf, hMf, hfb⟩ := q23 hf
  obtain ⟨Mg, hMg, hgb⟩ := q23 hg
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Mf)) hg.2,
      ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Mg)) hf.2⟩) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist ((f * g) (u (i + 1))) ((f * g) (u i))
      ≤ ∑ i ∈ Finset.range n,
          (ENNReal.ofReal Mf * edist (g (u (i + 1))) (g (u i)) +
           ENNReal.ofReal Mg * edist (f (u (i + 1))) (f (u i))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [Pi.mul_apply, edist_dist, dist_eq_norm,
          ← ENNReal.ofReal_mul hMf, ← ENNReal.ofReal_mul hMg,
          ← ENNReal.ofReal_add (mul_nonneg hMf (norm_nonneg _)) (mul_nonneg hMg (norm_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        have h1 : f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i) =
            f (u (i + 1)) * (g (u (i + 1)) - g (u i)) + (f (u (i + 1)) - f (u i)) * g (u i) := by ring
        rw [h1]
        have q58 := norm_add_le (f (u (i + 1)) * (g (u (i + 1)) - g (u i)))
          ((f (u (i + 1)) - f (u i)) * g (u i))
        rw [norm_mul, norm_mul] at q58
        have hb1 := mul_le_mul_of_nonneg_right (hfb _ (hmem (i + 1))) (norm_nonneg (g (u (i + 1)) - g (u i)))
        have hb2 := mul_le_mul_of_nonneg_left (hgb _ (hmem i)) (norm_nonneg (f (u (i + 1)) - f (u i)))
        linarith
    _ = ENNReal.ofReal Mf * (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) +
        ENNReal.ofReal Mg * (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal Mf * eVariationOn g (Set.Icc 0 1) +
        ENNReal.ofReal Mg * eVariationOn f (Set.Icc 0 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le)
          (mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le)

private lemma q84 {f : ℝ → ℂ} (hf : IsBVCircle f) {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ ‖f x‖) : IsBVCircle (fun x => (f x)⁻¹) := by
  refine ⟨fun x => by simp [hf.1 x], ?_⟩
  have q61 : 0 ≤ (1 / ε ^ 2 : ℝ) := by positivity
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / ε ^ 2)) hf.2) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)))⁻¹ (f (u i))⁻¹
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (1 / ε ^ 2) * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul q61]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ε ≤ ‖f (u (i + 1))‖ := hge _ (hmem (i + 1))
        have h2 : ε ≤ ‖f (u i)‖ := hge _ (hmem i)
        have q99 : f (u (i + 1)) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε h1)
        have q98 : f (u i) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε h2)
        have q42 : (f (u (i + 1)))⁻¹ - (f (u i))⁻¹ =
            -(f (u (i + 1)) - f (u i)) / (f (u (i + 1)) * f (u i)) := by
          field_simp [q99, q98]; ring
        rw [q42, norm_div, norm_neg, norm_mul]
        have q106 : ε ^ 2 ≤ ‖f (u (i + 1))‖ * ‖f (u i)‖ := by nlinarith
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) q106
    _ = ENNReal.ofReal (1 / ε ^ 2) * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (1 / ε ^ 2) * eVariationOn f (Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_left (eVariationOn.sum_le hmono hmem) zero_le

private noncomputable def q1 (a b : ℝ) (x : ℝ) : ℂ :=
  if a ≤ Int.fract x ∧ Int.fract x < b then 1 else 0

private lemma q16 (a b : ℝ) : q1 a b * q1 a b = q1 a b := by
  ext x
  simp only [Pi.mul_apply, q1]
  split_ifs <;> simp

private lemma q10 {a b : ℝ} (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ 1) :
    IsBVCircle (q1 a b) := by
  refine ⟨fun x => by simp [q1, Int.fract_add_one], ?_⟩
  unfold BoundedVariationOn
  refine ne_top_of_le_ne_top (show (3 : ℝ≥0∞) ≠ ⊤ by norm_num) ?_
  unfold eVariationOn
  refine iSup_le (fun ⟨n, u, hmono, hmem⟩ => ?_)
  -- At most 3 indices i < n can have q1 a b (u (i+1)) ≠ q1 a b (u i):
  -- crossing a, crossing b, or reaching 1!
  let S := (Finset.range n).filter (fun i => q1 a b (u (i + 1)) ≠ q1 a b (u i))
  let S1 := (Finset.range n).filter (fun i => u i < a ∧ a ≤ u (i + 1))
  let S2 := (Finset.range n).filter (fun i => u i < b ∧ b ≤ u (i + 1))
  let S3 := (Finset.range n).filter (fun i => u i < 1 ∧ u (i + 1) = 1)
  have q42 : S ⊆ S1 ∪ S2 ∪ S3 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hir, hne⟩
    have h0 : 0 ≤ u i := (hmem i).1
    have h1 : u (i + 1) ≤ 1 := (hmem (i + 1)).2
    have hle : u i ≤ u (i + 1) := hmono (Nat.le_succ i)
    by_cases hu1 : u (i + 1) = 1
    · by_cases hui : u i = 1
      · rw [hui, hu1] at hne; exact absurd rfl hne
      · have q100 : u i < 1 := lt_of_le_of_ne (hmem i).2 hui
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, q100, hu1⟩)
    · have q45 : u (i + 1) < 1 := lt_of_le_of_ne h1 hu1
      have q90 : u i < 1 := lt_of_le_of_lt hle q45
      have hfi : Int.fract (u i) = u i := Int.fract_eq_self.mpr ⟨h0, q90⟩
      have q103 : Int.fract (u (i + 1)) = u (i + 1) := Int.fract_eq_self.mpr ⟨le_trans h0 hle, q45⟩
      simp only [q1, hfi, q103] at hne
      by_cases hca : u i < a ∧ a ≤ u (i + 1)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hca⟩))
      · by_cases hcb : u i < b ∧ b ≤ u (i + 1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hcb⟩))
        · exfalso
          apply hne
          have q102 : (a ≤ u (i + 1) ∧ u (i + 1) < b) ↔ (a ≤ u i ∧ u i < b) := by
            constructor
            · rintro ⟨ha1, hb1⟩
              exact ⟨by by_contra h; exact hca ⟨lt_of_not_ge h, ha1⟩, lt_of_le_of_lt hle hb1⟩
            · rintro ⟨ha0, hb0⟩
              exact ⟨le_trans ha0 hle, by by_contra h; exact hcb ⟨hb0, le_of_not_gt h⟩⟩
          simp [q102]
  have q109 : S1.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S1, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have q108 : S2.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S2, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have q107 : S3.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    simp only [S3, Finset.mem_filter] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : u (i + 1) ≤ u j := hmono h
      linarith [hi.2.2, hj.2.1]
    · have : u (j + 1) ≤ u i := hmono h
      linarith [hj.2.2, hi.2.1])
  have q79 : S.card ≤ 3 := by
    calc S.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card q42
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 3 := by omega
  calc ∑ i ∈ Finset.range n, edist (q1 a b (u (i + 1))) (q1 a b (u i))
      = ∑ i ∈ S, edist (q1 a b (u (i + 1))) (q1 a b (u i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hni => ?_)
        simp only [S, Finset.mem_filter, hi, true_and, not_not] at hni
        simp [hni]
    _ ≤ ∑ _i ∈ S, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        unfold q1
        split_ifs <;> simp [edist_dist]
    _ = (S.card : ℝ≥0∞) := by simp
    _ ≤ 3 := by exact_mod_cast q79

/-! ### Part 3: Disproof of existence of surjective algebra hom `BV(𝕋) → ℓ¹(ℤ)` -/

private lemma q24 :
    ¬ (∃ Φ : (ℝ → ℂ) → (ℤ → ℂ),
        (∀ f, IsBVCircle f → IsL1 (Φ f)) ∧
        (∀ a, IsL1 a → ∃ f, IsBVCircle f ∧ Φ f = a) ∧
        (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f + g) = Φ f + Φ g) ∧
        (∀ (c : ℂ) f, IsBVCircle f → Φ (c • f) = c • Φ f) ∧
        (∀ f g, IsBVCircle f → IsBVCircle g → Φ (f * g) = conv (Φ f) (Φ g))) := by
  rintro ⟨Φ, hL1, hsurj, hadd, hsmul, q60⟩
  let ψ : ℝ → (ℝ → ℂ) → ℂ := fun θ f => q0 θ (Φ f)
  have q26 : ∀ θ f g, IsBVCircle f → IsBVCircle g → ψ θ (f + g) = ψ θ f + ψ θ g := by
    intro θ f g hf hg
    simp only [ψ, hadd f g hf hg]
    exact q18 (hL1 f hf) (hL1 g hg) θ
  have q25 : ∀ θ c f, IsBVCircle f → ψ θ (c • f) = c * ψ θ f := by
    intro θ c f hf
    simp only [ψ, hsmul c f hf]
    exact q14 c (Φ f) θ
  have q31 : ∀ θ f g, IsBVCircle f → IsBVCircle g → ψ θ (f * g) = ψ θ f * ψ θ g := by
    intro θ f g hf hg
    simp only [ψ, q60 f g hf hg]
    exact q6 (hL1 f hf) (hL1 g hg) θ
  -- Obtain g ∈ BV(𝕋) mapping to δ_1 ∈ ℓ¹(ℤ)
  let δ1 : ℤ → ℂ := fun n => if n = 1 then 1 else 0
  have q71 : IsL1 δ1 := by
    refine summable_of_ne_finset_zero (s := {1}) (fun n hn => ?_)
    simp only [Finset.mem_singleton] at hn
    simp [δ1, hn]
  obtain ⟨g, hg_bv, hΦg⟩ := hsurj δ1 q71
  have hψg : ∀ θ : ℝ, ψ θ g = q3 1 θ := by
    intro θ
    simp only [ψ, hΦg, q0, δ1]
    rw [tsum_eq_single (1 : ℤ)]
    · simp
    · intro n hn; simp [hn]
  -- Unit element 1 ∈ BV(𝕋) maps to 1 under ψ θ
  have q11 : IsBVCircle (fun _ => (1 : ℂ)) := q55 1
  have hψ1 : ∀ θ : ℝ, ψ θ (fun _ => 1) = 1 := by
    intro θ
    have q89 : (fun _ => (1 : ℂ)) * g = g := by ext x; simp
    have h1 := q31 θ (fun _ => 1) g q11 hg_bv
    rw [q89, hψg θ] at h1
    have hne : q3 1 θ ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hne (by simpa using h1.symm)
  have q85 : ∀ θ (c : ℂ), ψ θ (fun _ => c) = c := by
    intro θ c
    have heq : (fun _ : ℝ => c) = c • (fun _ : ℝ => (1 : ℂ)) := by ext x; simp
    rw [heq, q25 θ c _ q11, hψ1 θ, mul_one]
  -- Any f ∈ BV(𝕋) bounded away from 0 on [0, 1] has ψ θ f ≠ 0
  have q30 : ∀ θ f, IsBVCircle f → ∀ ε : ℝ, 0 < ε →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ ‖f x‖) → ψ θ f ≠ 0 := by
    intro θ f hf ε hε hge h0
    have q62 := q84 hf hε hge
    have q44 : f * (fun x => (f x)⁻¹) = (fun _ => 1) := by
      ext x
      have q72 : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      have q97 : ∀ (k : ℤ) (y : ℝ), f (y + k) = f y := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          have : y + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
          rw [this, hf.1, ih]
        | pred k ih =>
          intro y
          have : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [← hf.1, this, ih]
      have hfx : f x = f (Int.fract x) := by
        have q42 : x = Int.fract x + (⌊x⌋ : ℤ) := by unfold Int.fract; ring
        conv_lhs => rw [q42]
        exact q97 ⌊x⌋ (Int.fract x)
      have hne : f x ≠ 0 := by
        rw [hfx]; exact norm_pos_iff.mp (lt_of_lt_of_le hε (hge _ q72))
      simp [hne]
    have q34 := q31 θ f (fun x => (f x)⁻¹) hf q62
    rw [q44, hψ1 θ, h0, zero_mul] at q34
    norm_num at q34
  -- Every q1 a b is an idempotent, so ψ θ (q1 a b) is constant in θ and ∈ {0, 1}
  have q22 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ θ, ψ θ (q1 a b) = 0) ∨ (∀ θ, ψ θ (q1 a b) = 1) := by
    intro a b ha hab hb
    have hbv := q10 ha hab hb
    have hid : conv (Φ (q1 a b)) (Φ (q1 a b)) = Φ (q1 a b) := by
      rw [← q60 _ _ hbv hbv, q16]
    exact q5 (hL1 _ hbv) hid
  -- Build nested bisection sequence directly via Nat.rec:
  let q28 : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
    let mid := (p.1 + p.2) / 2
    if ψ 0 (q1 p.1 mid) = 1 then (p.1, mid) else (mid, p.2)
  let seq : ℕ → ℝ × ℝ := fun n => q28^[n] (0, 1)
  have q17 : ∀ n : ℕ,
      0 ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ 1 ∧
      (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n ∧
      (∀ θ, ψ θ (q1 (seq n).1 (seq n).2) = 1) ∧
      (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    have q101 : ∀ n : ℕ,
        0 ≤ (seq n).1 ∧ (seq n).1 < (seq n).2 ∧ (seq n).2 ≤ 1 ∧
        (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n ∧
        (∀ θ, ψ θ (q1 (seq n).1 (seq n).2) = 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨le_rfl, zero_lt_one, le_rfl, by simp [seq], fun θ => ?_⟩
        have heq : q1 0 1 = (fun _ => 1) := by
          ext x; simp [q1, Int.fract_nonneg, Int.fract_lt_one]
        simp only [seq, Function.iterate_zero, id_eq, heq, hψ1]
      | succ n ih =>
        rcases ih with ⟨ha, hab, hb, hlen, hψab⟩
        have q13 : seq (n + 1) = q28 (seq n) := Function.iterate_succ_apply' q28 n (0, 1)
        rw [q13]
        dsimp only [q28]
        set a := (seq n).1
        set b := (seq n).2
        set mid := (a + b) / 2
        have q112 : mid = (a + b) / 2 := rfl
        have ham : a < mid := by linarith
        have hmb : mid < b := by linarith
        split_ifs with hL
        · refine ⟨ha, ham, le_trans hmb.le hb, by dsimp only; rw [pow_succ]; linarith, ?_⟩
          rcases q22 ha ham.le (le_trans hmb.le hb) with h0 | h1
          · exfalso; have := h0 0; rw [hL] at this; norm_num at this
          · exact h1
        · refine ⟨le_trans ha ham.le, hmb, hb, by dsimp only; rw [pow_succ]; linarith, ?_⟩
          have q75 : ∀ θ, ψ θ (q1 a mid) = 0 :=
            (q22 ha ham.le (le_trans hmb.le hb)).resolve_right (fun h1 => hL (h1 0))
          have q41 : q1 a mid + q1 mid b = q1 a b := by
            ext x; simp only [Pi.add_apply, q1]
            by_cases h1 : a ≤ Int.fract x ∧ Int.fract x < mid
            · have h2 : ¬ (mid ≤ Int.fract x ∧ Int.fract x < b) := fun h => by linarith [h1.2, h.1]
              have h3 : a ≤ Int.fract x ∧ Int.fract x < b := ⟨h1.1, lt_trans h1.2 hmb⟩
              simp [h1, h3]
            · by_cases h2 : mid ≤ Int.fract x ∧ Int.fract x < b
              · have h3 : a ≤ Int.fract x ∧ Int.fract x < b := ⟨le_trans ham.le h2.1, h2.2⟩
                simp [h2, h3]
              · have h3 : ¬ (a ≤ Int.fract x ∧ Int.fract x < b) := by
                  rintro ⟨h3a, h3b⟩
                  by_cases hm : Int.fract x < mid
                  · exact h1 ⟨h3a, hm⟩
                  · exact h2 ⟨le_of_not_gt hm, h3b⟩
                simp [h1, h2, h3]
          intro θ
          have := q26 θ (q1 a mid) (q1 mid b)
            (q10 ha ham.le (le_trans hmb.le hb)) (q10 (le_trans ha ham.le) hmb.le hb)
          rw [q41, hψab θ, q75 θ, zero_add] at this
          exact this.symm
    intro n
    rcases q101 n with ⟨ha, hab, hb, hlen, hψab⟩
    have q13 : seq (n + 1) = q28 (seq n) := Function.iterate_succ_apply' q28 n (0, 1)
    refine ⟨ha, hab, hb, hlen, hψab, ?_, ?_⟩
    · rw [q13]; dsimp only [q28]; split_ifs <;> linarith
    · rw [q13]; dsimp only [q28]; split_ifs <;> linarith
  -- Common limit point x0 ∈ [0, 1] with (seq n).1 ≤ x0 ≤ (seq n).2 for all n
  have q20 : Monotone (fun n => (seq n).1) := monotone_nat_of_le_succ (fun n => (q17 n).2.2.2.2.2.1)
  have q19 : Antitone (fun n => (seq n).2) := antitone_nat_of_succ_le (fun n => (q17 n).2.2.2.2.2.2)
  have q82 : ∀ n m : ℕ, (seq n).1 ≤ (seq m).2 := fun n m => by
    calc (seq n).1 ≤ (seq (max n m)).1 := q20 (le_max_left n m)
      _ ≤ (seq (max n m)).2 := (q17 (max n m)).2.1.le
      _ ≤ (seq m).2 := q19 (le_max_right n m)
  let x0 : ℝ := ⨆ n : ℕ, (seq n).1
  have q39 : ∀ n : ℕ, (seq n).1 ≤ x0 := fun n =>
    le_ciSup ⟨1, Set.forall_mem_range.mpr (fun m => le_trans (q17 m).2.1.le (q17 m).2.2.1)⟩ n
  have q38 : ∀ n : ℕ, x0 ≤ (seq n).2 := fun n =>
    ciSup_le (fun m => q82 m n)
  -- For any n and any θ, g hits within 1/4 of q3 1 θ inside [(seq n).1, (seq n).2)
  have q63 : ∀ (n : ℕ) (θ : ℝ),
      ∃ x ∈ Set.Ico (seq n).1 (seq n).2, ‖g x - q3 1 θ‖ < 1 / 4 := by
    intro n θ
    rcases q17 n with ⟨ha, hab, hb, _, hψab, _, _⟩
    let ind := q1 (seq n).1 (seq n).2
    have q7 : IsBVCircle ind := q10 ha hab.le hb
    let c := q3 1 θ
    let h : ℝ → ℂ := (g + (-c) • (fun _ => 1)) * ind + ((fun _ => 1) + (-1 : ℂ) • ind)
    have q91 : IsBVCircle h :=
      q15 (q54 (q15 hg_bv (q9 (-c) q11)) q7)
        (q15 q11 (q9 (-1 : ℂ) q7))
    have hψh : ψ θ h = 0 := by
      simp only [h]
      rw [q26 θ _ _ (q54 (q15 hg_bv (q9 (-c) q11)) q7)
            (q15 q11 (q9 (-1 : ℂ) q7)),
          q31 θ _ _ (q15 hg_bv (q9 (-c) q11)) q7,
          q26 θ _ _ hg_bv (q9 (-c) q11),
          q25 θ (-c) _ q11,
          q26 θ _ _ q11 (q9 (-1 : ℂ) q7),
          q25 θ (-1 : ℂ) _ q7,
          hψg θ, hψ1 θ, hψab θ]
      ring
    by_contra hall
    push Not at hall
    have hge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ ‖h x‖ := by
      intro x hx
      by_cases h1x : x = 1
      · subst h1x
        by_cases h0in : (seq n).1 ≤ 0 ∧ 0 < (seq n).2
        · have hfx : Int.fract (1 : ℝ) = 0 := by simp
          have q46 : ind 1 = 1 := by simp [ind, q1, hfx, h0in]
          have hh1 : h 1 = g 1 - c := by simp [h, q46]; ring
          have hg1 : g 1 = g 0 := by simpa using hg_bv.1 0
          rw [hh1, hg1]
          exact hall 0 ⟨h0in.1, h0in.2⟩
        · have hfx : Int.fract (1 : ℝ) = 0 := by simp
          have q47 : ind 1 = 0 := by simp [ind, q1, hfx, h0in]
          have hh1 : h 1 = 1 := by simp [h, q47]
          rw [hh1]; norm_num
      · have q96 : x < 1 := lt_of_le_of_ne hx.2 h1x
        have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, q96⟩
        by_cases hxin : x ∈ Set.Ico (seq n).1 (seq n).2
        · have q46 : ind x = 1 := by simp [ind, q1, hfx, hxin.1, hxin.2]
          have hhx : h x = g x - c := by simp [h, q46]; ring
          rw [hhx]
          exact hall x hxin
        · have q47 : ind x = 0 := by
            simp only [ind, q1, hfx]
            rw [if_neg]; exact hxin
          have hhx : h x = 1 := by simp [h, q47]
          rw [hhx]; norm_num
    exact q30 θ h q91 (1 / 4) (by norm_num) hge hψh
  -- The 4 values q3 1 (0), q3 1 (1/4), q3 1 (1/2), q3 1 (3/4) are pairwise ≥ 1 apart!
  have q83 : ∀ (n : ℕ), ∃ u v : ℝ,
      u ∈ Set.Ico (seq n).1 (seq n).2 ∧ v ∈ Set.Ico (seq n).1 (seq n).2 ∧
      u < v ∧ (v < x0 ∨ x0 < u) ∧ (1 / 2 : ℝ) ≤ ‖g v - g u‖ := by
    intro n
    obtain ⟨p0, hp0, h0⟩ := q63 n 0
    obtain ⟨p1, hp1, h1⟩ := q63 n (1 / 4)
    obtain ⟨p2, hp2, h2⟩ := q63 n (1 / 2)
    obtain ⟨p3, hp3, h3⟩ := q63 n (3 / 4)
    have he0 : q3 1 0 = 1 := by simp [q3]
    have he1 : q3 1 (1 / 4) = Complex.I := by
      unfold q3
      have : ((2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 4) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    have he2 : q3 1 (1 / 2) = -1 := by
      unfold q3
      have : ((2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    have he3 : q3 1 (3 / 4) = -Complex.I := by
      unfold q3
      have : ((2 * Real.pi * ((1 : ℤ) : ℝ) * (3 / 4) : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
    have q32 : ∀ (x y : ℝ) (cx cy : ℂ), ‖g x - cx‖ < 1 / 4 → ‖g y - cy‖ < 1 / 4 →
        (1 : ℝ) ≤ ‖cx - cy‖ → (1 / 2 : ℝ) ≤ ‖g x - g y‖ := by
      intro x y cx cy hgx hgy hcc
      have q58 : ‖cx - cy‖ ≤ ‖cx - g x‖ + ‖g x - g y‖ + ‖g y - cy‖ := by
        calc ‖cx - cy‖ = ‖(cx - g x) + (g x - g y) + (g y - cy)‖ := by ring_nf
          _ ≤ ‖(cx - g x) + (g x - g y)‖ + ‖g y - cy‖ := norm_add_le _ _
          _ ≤ ‖cx - g x‖ + ‖g x - g y‖ + ‖g y - cy‖ := add_le_add (norm_add_le _ _) le_rfl
      rw [norm_sub_rev cx (g x)] at q58
      linarith
    have q2 : ∀ (x y : ℝ) (cx cy : ℂ),
        x ∈ Set.Ico (seq n).1 (seq n).2 → y ∈ Set.Ico (seq n).1 (seq n).2 →
        ‖g x - cx‖ < 1 / 4 → ‖g y - cy‖ < 1 / 4 → (1 : ℝ) ≤ ‖cx - cy‖ →
        ((x < x0 ∧ y < x0) ∨ (x0 < x ∧ x0 < y)) →
        ∃ u v : ℝ, u ∈ Set.Ico (seq n).1 (seq n).2 ∧ v ∈ Set.Ico (seq n).1 (seq n).2 ∧
          u < v ∧ (v < x0 ∨ x0 < u) ∧ (1 / 2 : ℝ) ≤ ‖g v - g u‖ := by
      intro x y cx cy hx hy hgx hgy hcc hside
      have hge := q32 x y cx cy hgx hgy hcc
      have hne : x ≠ y := by intro heq; subst heq; simp at hge; linarith
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨x, y, hx, hy, hlt, ?_, ?_⟩
        · rcases hside with ⟨_, hyl⟩ | ⟨hxr, _⟩
          · exact Or.inl hyl
          · exact Or.inr hxr
        · rwa [norm_sub_rev]
      · refine ⟨y, x, hy, hx, hlt, ?_, hge⟩
        rcases hside with ⟨hxl, _⟩ | ⟨_, hyr⟩
        · exact Or.inl hxl
        · exact Or.inr hyr
    have q80 : (1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I‖ := by
      have : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.I)]
    have q53 : (1 : ℝ) ≤ ‖(1 : ℂ) - (-1 : ℂ)‖ := by norm_num
    have q52 : (1 : ℝ) ≤ ‖(1 : ℂ) - (-Complex.I)‖ := by
      have : ‖(1 : ℂ) - (-Complex.I)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg ((1 : ℂ) - (-Complex.I))]
    have q51 : (1 : ℝ) ≤ ‖Complex.I - (-1 : ℂ)‖ := by
      have : ‖Complex.I - (-1 : ℂ)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg (Complex.I - (-1 : ℂ))]
    have q50 : (1 : ℝ) ≤ ‖Complex.I - (-Complex.I)‖ := by
      have : ‖Complex.I - (-Complex.I)‖ = 2 := by
        rw [show Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I by ring, norm_mul]; norm_num
      linarith
    have q49 : (1 : ℝ) ≤ ‖(-1 : ℂ) - (-Complex.I)‖ := by
      have : ‖(-1 : ℂ) - (-Complex.I)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg ((-1 : ℂ) - (-Complex.I))]
    -- Pigeonhole on p0, p1, p2, p3 relative to x0: at most 1 equals x0, so 2 are on the same side!
    have q88 : p0 ≠ p1 := fun heq => by
      have := q32 p0 p1 1 Complex.I h0 h1 q80; rw [heq] at this; simp at this; linarith
    have q69 : p0 ≠ p2 := fun heq => by
      have := q32 p0 p2 1 (-1) h0 h2 q53; rw [heq] at this; simp at this; linarith
    have q68 : p0 ≠ p3 := fun heq => by
      have := q32 p0 p3 1 (-Complex.I) h0 h3 q52; rw [heq] at this; simp at this; linarith
    have q67 : p1 ≠ p2 := fun heq => by
      have := q32 p1 p2 Complex.I (-1) h1 h2 q51; rw [heq] at this; simp at this; linarith
    have q66 : p1 ≠ p3 := fun heq => by
      have := q32 p1 p3 Complex.I (-Complex.I) h1 h3 q50; rw [heq] at this; simp at this; linarith
    have q65 : p2 ≠ p3 := fun heq => by
      have := q32 p2 p3 (-1) (-Complex.I) h2 h3 q49; rw [heq] at this; simp at this; linarith
    rcases lt_trichotomy p0 x0 with h0l | h0e | h0r
    · rcases lt_trichotomy p1 x0 with h1l | h1e | h1r
      · exact q2 p0 p1 1 Complex.I hp0 hp1 h0 h1 q80 (Or.inl ⟨h0l, h1l⟩)
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · exact q2 p0 p2 1 (-1) hp0 hp2 h0 h2 q53 (Or.inl ⟨h0l, h2l⟩)
        · exact absurd (h1e.trans h2e.symm) q67
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p0 p3 1 (-Complex.I) hp0 hp3 h0 h3 q52 (Or.inl ⟨h0l, h3l⟩)
          · exact absurd (h1e.trans h3e.symm) q66
          · exact q2 p2 p3 (-1) (-Complex.I) hp2 hp3 h2 h3 q49 (Or.inr ⟨h2r, h3r⟩)
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · exact q2 p0 p2 1 (-1) hp0 hp2 h0 h2 q53 (Or.inl ⟨h0l, h2l⟩)
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p0 p3 1 (-Complex.I) hp0 hp3 h0 h3 q52 (Or.inl ⟨h0l, h3l⟩)
          · exact absurd (h2e.trans h3e.symm) q65
          · exact q2 p1 p3 Complex.I (-Complex.I) hp1 hp3 h1 h3 q50 (Or.inr ⟨h1r, h3r⟩)
        · exact q2 p1 p2 Complex.I (-1) hp1 hp2 h1 h2 q51 (Or.inr ⟨h1r, h2r⟩)
    · rcases lt_trichotomy p1 x0 with h1l | h1e | h1r
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · exact q2 p1 p2 Complex.I (-1) hp1 hp2 h1 h2 q51 (Or.inl ⟨h1l, h2l⟩)
        · exact absurd (h0e.trans h2e.symm) q69
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p1 p3 Complex.I (-Complex.I) hp1 hp3 h1 h3 q50 (Or.inl ⟨h1l, h3l⟩)
          · exact absurd (h0e.trans h3e.symm) q68
          · exact q2 p2 p3 (-1) (-Complex.I) hp2 hp3 h2 h3 q49 (Or.inr ⟨h2r, h3r⟩)
      · exact absurd (h0e.trans h1e.symm) q88
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p2 p3 (-1) (-Complex.I) hp2 hp3 h2 h3 q49 (Or.inl ⟨h2l, h3l⟩)
          · exact absurd (h0e.trans h3e.symm) q68
          · exact q2 p1 p3 Complex.I (-Complex.I) hp1 hp3 h1 h3 q50 (Or.inr ⟨h1r, h3r⟩)
        · exact absurd (h0e.trans h2e.symm) q69
        · exact q2 p1 p2 Complex.I (-1) hp1 hp2 h1 h2 q51 (Or.inr ⟨h1r, h2r⟩)
    · rcases lt_trichotomy p1 x0 with h1l | h1e | h1r
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · exact q2 p1 p2 Complex.I (-1) hp1 hp2 h1 h2 q51 (Or.inl ⟨h1l, h2l⟩)
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p1 p3 Complex.I (-Complex.I) hp1 hp3 h1 h3 q50 (Or.inl ⟨h1l, h3l⟩)
          · exact absurd (h2e.trans h3e.symm) q65
          · exact q2 p0 p3 1 (-Complex.I) hp0 hp3 h0 h3 q52 (Or.inr ⟨h0r, h3r⟩)
        · exact q2 p0 p2 1 (-1) hp0 hp2 h0 h2 q53 (Or.inr ⟨h0r, h2r⟩)
      · rcases lt_trichotomy p2 x0 with h2l | h2e | h2r
        · rcases lt_trichotomy p3 x0 with h3l | h3e | h3r
          · exact q2 p2 p3 (-1) (-Complex.I) hp2 hp3 h2 h3 q49 (Or.inl ⟨h2l, h3l⟩)
          · exact absurd (h1e.trans h3e.symm) q66
          · exact q2 p0 p3 1 (-Complex.I) hp0 hp3 h0 h3 q52 (Or.inr ⟨h0r, h3r⟩)
        · exact absurd (h1e.trans h2e.symm) q67
        · exact q2 p0 p2 1 (-1) hp0 hp2 h0 h2 q53 (Or.inr ⟨h0r, h2r⟩)
      · exact q2 p0 p1 1 Complex.I hp0 hp1 h0 h1 q80 (Or.inr ⟨h0r, h1r⟩)
  -- Build arbitrarily many disjoint pairs on one side of x0, contradicting finite variation!
  have q81 : ∀ k : ℕ, ∃ (L R : List (ℝ × ℝ)),
      L.length + R.length = k ∧
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < x0 ∧ (1 / 2 : ℝ) ≤ ‖g p.2 - g p.1‖) ∧
      (∀ p ∈ R, x0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ (1 / 2 : ℝ) ≤ ‖g p.2 - g p.1‖) ∧
      L.Pairwise (fun p q => p.2 < q.1) ∧
      R.Pairwise (fun p q => q.2 < p.1) := by
    intro k
    induction k with
    | zero => exact ⟨[], [], rfl, by simp, by simp, List.Pairwise.nil, List.Pairwise.nil⟩
    | succ k ih =>
      obtain ⟨L, R, hlen, hL, hR, hLp, hRp⟩ := ih
      -- Choose n large enough that (seq n).1 > every p.2 in L and (seq n).2 < every p.1 in R
      have q93 : ∃ n : ℕ, (∀ p ∈ L, p.2 < (seq n).1) ∧ (∀ p ∈ R, (seq n).2 < p.1) := by
        have q78 : ∀ p ∈ L, ∃ n : ℕ, p.2 < (seq n).1 := by
          intro p hp
          have hlt : p.2 < x0 := (hL p hp).2.2.1
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨n, ?_⟩
          have hle := q38 n
          have q94 := (q17 n).2.2.2.1
          linarith
        have q77 : ∀ p ∈ R, ∃ n : ℕ, (seq n).2 < p.1 := by
          intro p hp
          have hlt : x0 < p.1 := (hR p hp).1
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨n, ?_⟩
          have hge := q39 n
          have q94 := (q17 n).2.2.2.1
          linarith
        -- Take max over finite lists L and R
        have q70 : ∃ nL : ℕ, ∀ p ∈ L, p.2 < (seq nL).1 := by
          clear hlen hR hLp hRp q77
          induction L with
          | nil => exact ⟨0, by simp⟩
          | cons p ps ihL =>
            obtain ⟨n1, hn1⟩ := q78 p List.mem_cons_self
            obtain ⟨n2, hn2⟩ := ihL (fun q hq => hL q (List.mem_cons_of_mem p hq))
              (fun q hq => q78 q (List.mem_cons_of_mem p hq))
            refine ⟨max n1 n2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact lt_of_lt_of_le hn1 (q20 (le_max_left n1 n2))
            · exact lt_of_lt_of_le (hn2 q hqs) (q20 (le_max_right n1 n2))
        have q95 : ∃ nR : ℕ, ∀ p ∈ R, (seq nR).2 < p.1 := by
          clear hlen hL hLp hRp q78 q70
          induction R with
          | nil => exact ⟨0, by simp⟩
          | cons p ps ihR =>
            obtain ⟨n1, hn1⟩ := q77 p List.mem_cons_self
            obtain ⟨n2, hn2⟩ := ihR (fun q hq => hR q (List.mem_cons_of_mem p hq))
              (fun q hq => q77 q (List.mem_cons_of_mem p hq))
            refine ⟨max n1 n2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact lt_of_le_of_lt (q19 (le_max_left n1 n2)) hn1
            · exact lt_of_le_of_lt (q19 (le_max_right n1 n2)) (hn2 q hqs)
        obtain ⟨nL, hnL⟩ := q70
        obtain ⟨nR, hnR⟩ := q95
        exact ⟨max nL nR,
          fun p hp => lt_of_lt_of_le (hnL p hp) (q20 (le_max_left nL nR)),
          fun p hp => lt_of_le_of_lt (q19 (le_max_right nL nR)) (hnR p hp)⟩
      obtain ⟨n, hnL, hnR⟩ := q93
      obtain ⟨u, v, hu, hv, huv, hside, hnorm⟩ := q83 n
      rcases hside with hv_lt | hu_gt
      · refine ⟨L ++ [(u, v)], R, by simp; omega, ?_, hR, ?_, hRp⟩
        · intro p hp
          rcases List.mem_append.mp hp with hpL | hps
          · exact hL p hpL
          · simp only [List.mem_singleton] at hps; subst hps
            exact ⟨le_trans (q17 n).1 hu.1, huv, hv_lt, hnorm⟩
        · exact List.pairwise_append.mpr ⟨hLp, List.pairwise_singleton _ _, fun p hp q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            exact lt_of_lt_of_le (hnL p hp) hu.1⟩
      · refine ⟨L, R ++ [(u, v)], by simp; omega, hL, ?_, hLp, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hpR | hps
          · exact hR p hpR
          · simp only [List.mem_singleton] at hps; subst hps
            exact ⟨hu_gt, huv, le_trans hv.2.le (q17 n).2.2.1, hnorm⟩
        · exact List.pairwise_append.mpr ⟨hRp, List.pairwise_singleton _ _, fun p hp q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            exact lt_trans hv.2 (hnR p hp)⟩
  -- Helper: a strictly increasing list of m disjoint pairs in [0, 1] with jumps ≥ 1/2 gives variation ≥ m/2
  have q33 : ∀ (P : List (ℝ × ℝ)),
      (∀ p ∈ P, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ (1 / 2 : ℝ) ≤ ‖g p.2 - g p.1‖) →
      P.Pairwise (fun p q => p.2 < q.1) →
      (P.length : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ eVariationOn g (Set.Icc 0 1) := by
    intro P hP hPp
    by_cases hne : P.length = 0
    · simp [hne]
    · have q87 : 0 < P.length := Nat.pos_of_ne_zero hne
      let q21 : ℝ := (P[P.length - 1]'(Nat.sub_lt q87 Nat.one_pos)).2
      let u : ℕ → ℝ := fun i =>
        if h : i / 2 < P.length then
          if i % 2 = 0 then (P[i / 2]'h).1 else (P[i / 2]'h).2
        else q21
      have q73 : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i
        dsimp only [u]
        split_ifs with h h2
        · have hm := hP _ (List.getElem_mem h)
          exact ⟨hm.1, le_trans hm.2.1.le hm.2.2.1⟩
        · have hm := hP _ (List.getElem_mem h)
          exact ⟨le_trans hm.1 hm.2.1.le, hm.2.2.1⟩
        · have hm := hP _ (List.getElem_mem (Nat.sub_lt q87 Nat.one_pos))
          exact ⟨le_trans hm.1 hm.2.1.le, hm.2.2.1⟩
      have q57 : Monotone u := monotone_nat_of_le_succ (fun i => by
        dsimp only [u]
        have q74 : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a < b →
            (P[a]'ha).2 < (P[b]'hb).1 := List.pairwise_iff_getElem.mp hPp
        by_cases h1 : i / 2 < P.length
        · simp only [h1, ↓reduceDIte]
          by_cases h1' : (i + 1) / 2 < P.length
          · simp only [h1', ↓reduceDIte]
            by_cases h2 : i % 2 = 0
            · have h2' : (i + 1) % 2 ≠ 0 := by omega
              have q105 : (i + 1) / 2 = i / 2 := by omega
              simp only [h2, h2', ↓reduceIte, q105]
              exact (hP _ (List.getElem_mem h1)).2.1.le
            · have h2' : (i + 1) % 2 = 0 := by omega
              simp only [h2, h2', ↓reduceIte]
              exact (q74 (i / 2) ((i + 1) / 2) h1 h1' (by omega)).le
          · simp only [h1', ↓reduceDIte]
            have heq : i / 2 = P.length - 1 := by omega
            have hm := hP _ (List.getElem_mem h1)
            have q114 : (P[i / 2]'h1).1 ≤ q21 := by
              dsimp only [q21]; simp only [← heq]; exact hm.2.1.le
            have q113 : (P[i / 2]'h1).2 ≤ q21 := by
              dsimp only [q21]; simp only [← heq]; exact le_rfl
            split_ifs <;> assumption
        · have h1' : ¬ (i + 1) / 2 < P.length := by omega
          simp only [h1, h1', ↓reduceDIte, le_rfl])
      have q59 : ∑ i ∈ Finset.range (2 * P.length), edist (g (u (i + 1))) (g (u i)) ≤
          eVariationOn g (Set.Icc 0 1) := eVariationOn.sum_le q57 q73
      have q48 : (P.length : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
          ∑ i ∈ Finset.range (2 * P.length), edist (g (u (i + 1))) (g (u i)) := by
        have q36 : ∀ m : ℕ, m ≤ P.length →
            (m : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
              ∑ i ∈ Finset.range (2 * m), edist (g (u (i + 1))) (g (u i)) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ]
            have q86 : ENNReal.ofReal (1 / 2) ≤ edist (g (u (2 * m + 1))) (g (u (2 * m))) := by
              have hlt : m < P.length := by omega
              have hu1 : u (2 * m) = (P[m]'hlt).1 := by
                simp only [u, show (2 * m) / 2 = m by omega, hlt, ↓reduceDIte, show (2 * m) % 2 = 0 by omega, ↓reduceIte]
              have hu2 : u (2 * m + 1) = (P[m]'hlt).2 := by
                simp only [u, show (2 * m + 1) / 2 = m by omega, hlt, ↓reduceDIte, show (2 * m + 1) % 2 = 1 by omega,
                  show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
              rw [hu1, hu2, edist_dist, dist_eq_norm]
              exact ENNReal.ofReal_le_ofReal (hP _ (List.getElem_mem hlt)).2.2.2
            have hih := ihm (by omega)
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            calc (m : ℝ≥0∞) * ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
                ≤ (∑ i ∈ Finset.range (2 * m), edist (g (u (i + 1))) (g (u i))) +
                  edist (g (u (2 * m + 1))) (g (u (2 * m))) := add_le_add hih q86
              _ ≤ _ := le_self_add
        exact q36 P.length le_rfl
      exact le_trans q48 q59
  -- Now contradict hg_bv.2 : eVariationOn g (Icc 0 1) ≠ ⊤!
  have q76 : eVariationOn g (Set.Icc 0 1) ≠ ⊤ := hg_bv.2
  obtain ⟨M, hM⟩ := exists_nat_gt ((eVariationOn g (Set.Icc 0 1)).toReal)
  obtain ⟨L, R, hlen, hL, hR, hLp, hRp⟩ := q81 (4 * (M + 1))
  have q92 : ((M + 1 : ℕ) : ℝ≥0∞) ≤ eVariationOn g (Set.Icc 0 1) := by
    have q29 : (2 * (M + 1) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = ((M + 1 : ℕ) : ℝ≥0∞) := by
      rw [show (2 * (M + 1) : ℝ≥0∞) = ENNReal.ofReal (2 * ((M + 1 : ℕ) : ℝ)) by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
              Nat.cast_add, Nat.cast_one],
          ← ENNReal.ofReal_mul (by positivity)]
      have : 2 * ((M + 1 : ℕ) : ℝ) * (1 / 2) = ((M + 1 : ℕ) : ℝ) := by ring
      rw [this, ENNReal.ofReal_natCast]
    by_cases hLge : 2 * (M + 1) ≤ L.length
    · have hv := q33 L
        (fun p hp => ⟨(hL p hp).1, (hL p hp).2.1, le_trans (hL p hp).2.2.1.le (le_trans (q38 0) (q17 0).2.2.1), (hL p hp).2.2.2⟩)
        hLp
      calc ((M + 1 : ℕ) : ℝ≥0∞) = (2 * (M + 1) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := q29.symm
        _ ≤ (L.length : ℝ≥0∞) * ENNReal.ofReal (1 / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hLge) zero_le
        _ ≤ eVariationOn g (Set.Icc 0 1) := hv
    · have q110 : 2 * (M + 1) ≤ R.length := by omega
      have hv := q33 R.reverse
        (fun p hp => by
          have hp' := List.mem_reverse.mp hp
          exact ⟨le_trans (le_trans (q17 0).1 (q39 0)) (hR p hp').1.le, (hR p hp').2.1, (hR p hp').2.2.1, (hR p hp').2.2.2⟩)
        (List.pairwise_reverse.mpr hRp)
      calc ((M + 1 : ℕ) : ℝ≥0∞) = (2 * (M + 1) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := q29.symm
        _ ≤ (R.reverse.length : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
            rw [List.length_reverse]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast q110) zero_le
        _ ≤ eVariationOn g (Set.Icc 0 1) := hv
  have q64 := ENNReal.toReal_mono q76 q92
  rw [ENNReal.toReal_natCast] at q64
  push_cast at q64
  linarith

end OMA.P_mo_319999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319999.main) :=
  OMA.P_mo_319999.q24
