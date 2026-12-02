import OMAStatements.S_mo_394185

open MeasureTheory Filter Topology

namespace OMA.M_mo_394185

section Helpers

/-- Conjugation by `x : G` as a continuous multiplicative equivalence on a normal subgroup `N`. -/
private def ad {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (x : G) : N ≃ₜ* N where
  toFun n := ⟨x * (n : G) * x⁻¹, hN.conj_mem n.1 n.2 x⟩
  invFun n := ⟨x⁻¹ * (n : G) * x, by simpa using hN.conj_mem n.1 n.2 x⁻¹⟩
  left_inv n := by ext; simp [mul_assoc]
  right_inv n := by ext; simp [mul_assoc]
  map_mul' a b := by ext; simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma ad_coe {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (x : G) (n : N) :
    ((ad N hN x n : N) : G) = x * (n : G) * x⁻¹ := rfl

private lemma ad_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (n : N) :
    ad N hN 1 n = n := by
  ext; simp [ad_coe]

private lemma ad_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (x z : G) (n : N) :
    ad N hN (x * z) n = ad N hN x (ad N hN z n) := by
  ext; simp [ad_coe, mul_assoc]

private lemma ad_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (x : G) (n : N) :
    ad N hN x⁻¹ (ad N hN x n) = n := by
  rw [← ad_mul, inv_mul_cancel, ad_one]

private lemma cad {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) :
    Continuous (fun p : G × N => ad N hN p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

private lemma cac {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) {α : Type*} [TopologicalSpace α]
    {f : α → G} {g : α → N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => ad N hN (f a) (g a)) :=
  (cad N hN).comp (hf.prodMk hg)

/-- Normalized commutator kernel `A y x u := (Ad_x u)⁻¹ * Ad_{y⁻¹} (Ad_x (Ad_y u))` in `N`. -/
private def CK {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y x : G) (u : N) : N :=
  (ad N hN x u)⁻¹ * ad N hN y⁻¹ (ad N hN x (ad N hN y u))

private lemma cck {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G) {α : Type*} [TopologicalSpace α]
    {f : α → G} {g : α → N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => CK N hN y (f a) (g a)) := by
  unfold CK
  refine Continuous.mul (cac N hN hf hg).inv ?_
  refine cac N hN continuous_const ?_
  exact cac N hN hf (cac N hN continuous_const hg)

private lemma ck1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y x : G) (u : N) :
    CK N hN y x u = 1 ↔
      OMA.S_mo_394185.comm (OMA.S_mo_394185.comm x y) (u : G) = 1 := by
  have hconj : ((CK N hN y x u : N) : G) =
      (y⁻¹ * x * y) * OMA.S_mo_394185.comm (OMA.S_mo_394185.comm x y) (u : G) *
        (y⁻¹ * x * y)⁻¹ := by
    simp only [CK, Subgroup.coe_mul, Subgroup.coe_inv, ad_coe, OMA.S_mo_394185.comm]
    group
  rw [← Subtype.coe_inj, Subgroup.coe_one, hconj]
  constructor
  · intro h
    have h1 := congrArg (fun z => (y⁻¹ * x * y)⁻¹ * z * (y⁻¹ * x * y)) h
    simpa [mul_assoc] using h1
  · intro h
    simp [h]

private lemma imr {A : Type*} [Group A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    (μA : Measure A) [μA.IsHaarMeasure] [IsProbabilityMeasure μA]
    (f : A → ℝ) (hf : Continuous f) (x : A) :
    ∫ a : A, f (a * x) ∂μA = ∫ a : A, f a ∂μA := by
  have hmap : Measure.map (· * x) μA = μA := by
    have hmod := Measure.map_right_mul_eq_modularCharacterFun_smul μA x
    have huniv : (Measure.map (· * x) μA) Set.univ = 1 := by
      rw [Measure.map_apply (continuous_mul_const x).measurable MeasurableSet.univ]
      simp
    have hmod1 : Measure.modularCharacterFun x = 1 := by
      have h' := congrArg (fun m : Measure A => m Set.univ) hmod
      simpa [huniv] using h'.symm
    simpa [hmod1] using hmod
  exact (integral_map (continuous_mul_const x).measurable.aemeasurable
    hf.aestronglyMeasurable).symm.trans (by rw [hmap])

private lemma ice {A : Type*} [Group A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    (μA : Measure A) [μA.IsHaarMeasure] [IsProbabilityMeasure μA]
    (e : A ≃ₜ* A) (f : A → ℝ) (hf : Continuous f) :
    ∫ a : A, f (e a) ∂μA = ∫ a : A, f a ∂μA := by
  have : (μA.map e).IsHaarMeasure := e.isHaarMeasure_map μA
  have : IsProbabilityMeasure (μA.map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have heq : μA.map e = μA := Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μA.map e) μA
  exact (integral_map (φ := (e : A → A)) e.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable).symm.trans (by rw [heq])

private lemma ipi {N : Type*} [Group N] [TopologicalSpace N]
    [CompactSpace N] [T2Space N] [IsTopologicalGroup N]
    [MeasurableSpace (N × N)] [BorelSpace (N × N)]
    (μ : Measure (N × N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] [IsProbabilityMeasure μN]
    (f : N × N → ℝ) (hf : Continuous f) :
    ∫ p : N × N, f p ∂μ = ∫ x : N, ∫ y : N, f (x, y) ∂μN ∂μN := by
  have hSES : TopologicalGroup.IsSES (MonoidHom.inr N N) (MonoidHom.fst N N) := by
    refine ⟨?_, isOpenQuotientMap_fst, ?_⟩
    · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (Continuous.prodMk continuous_const continuous_id)
        (fun a b h => by simpa using congrArg Prod.snd h) ?_
      intro s hs
      have heq : MonoidHom.inr N N '' s = ({1} : Set N) ×ˢ s := by
        ext ⟨a, b⟩
        simp only [MonoidHom.inr, MonoidHom.coe_mk, OneHom.coe_mk, Set.mem_image,
          Prod.mk.injEq, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨fun ⟨y, hy, ha, hb⟩ => ⟨ha.symm, hb ▸ hy⟩,
          fun ⟨ha, hb⟩ => ⟨b, hb, ha.symm, rfl⟩⟩
      rw [heq]
      exact isClosed_singleton.prod hs
    · intro ⟨a, b⟩
      simp only [MonoidHom.coe_fst, Set.mem_range, MonoidHom.inr_apply, Prod.mk.injEq]
      exact ⟨fun ha => ⟨b, ha.symm, rfl⟩, fun ⟨y, ha, _⟩ => ha.symm⟩
  let ν := hSES.inducedMeasure μN μN
  have hν_int : ∀ g : N × N → ℝ, Continuous g →
      ∫ p : N × N, g p ∂ν = ∫ x : N, ∫ y : N, g (x, y) ∂μN ∂μN := by
    intro g hg
    let gc : CompactlySupportedContinuousMap (N × N) ℝ :=
      ⟨⟨g, hg⟩, HasCompactSupport.of_compactSpace g⟩
    have h1 : ∫ p : N × N, g p ∂ν = hSES.integrate μN μN gc :=
      hSES.integral_inducedMeasure μN μN gc
    rw [h1, hSES.integrate_apply]
    congr 1 with x
    have hpx : (MonoidHom.fst N N) (x, (1 : N)) = x := rfl
    conv_lhs => rw [← hpx, hSES.pushforward_apply_apply]
    congr 1 with y
    simp [TopologicalGroup.IsSES.pullback_def, gc]
  have : ν.IsHaarMeasure := hSES.isHaarMeasure_inducedMeasure μN μN
  have hν_univ_real : ν.real Set.univ = 1 := by
    have := hν_int (fun _ => (1 : ℝ)) continuous_const
    simpa [measureReal_def] using this
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hfin : ν Set.univ ≠ ⊤ := isCompact_univ.measure_ne_top
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hν_univ_real, ENNReal.ofReal_one]
  have heq : μ = ν := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ ν
  rw [heq]
  exact hν_int f hf

private lemma isw {N : Type*} [Group N] [TopologicalSpace N]
    [CompactSpace N] [T2Space N] [IsTopologicalGroup N]
    [MeasurableSpace (N × N)] [BorelSpace (N × N)]
    (μ : Measure (N × N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] [IsProbabilityMeasure μN]
    (f : N → N → ℝ) (hf : Continuous f.uncurry) :
    ∫ x : N, ∫ y : N, f x y ∂μN ∂μN = ∫ y : N, ∫ x : N, f x y ∂μN ∂μN := by
  let e : N × N ≃ₜ* N × N :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  have h1 := ipi μ μN f.uncurry hf
  have h2 := ipi μ μN (fun p => f p.2 p.1) (hf.comp continuous_swap)
  have h3 := ice μ e f.uncurry hf
  have he : (fun p : N × N => f.uncurry (e p)) = fun p : N × N => f p.2 p.1 := rfl
  rw [he] at h3
  simpa [Function.uncurry] using h1.symm.trans (h3.symm.trans h2)

private lemma cip {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μY : Measure Y) [IsFiniteMeasure μY]
    {f : X → Y → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y : Y, f x y ∂μY) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support isCompact_univ hf.continuousOn
    (fun _ _ _ h => (h (Set.mem_univ _)).elim))

private lemma cint {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μY : Measure Y) [IsFiniteMeasure μY]
    {f : Y → ℝ} (hf : Continuous f) :
    Integrable f μY :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def KA {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G) (χ : N → ℝ) (u v : N) : ℝ :=
  χ (u⁻¹ * ad N hN y⁻¹ v)

private lemma cA {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G) {χ : N → ℝ} (hχ : Continuous χ)
    {α : Type*} [TopologicalSpace α] {f g : α → N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => KA N hN y χ (f a) (g a)) :=
  hχ.comp (hf.inv.mul (cac N hN continuous_const hg))

private noncomputable def K {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [MeasurableSpace N] (μN : Measure N) (χ : N → ℝ) (u v : N) : ℝ :=
  ∫ ξ : N, KA N hN y χ (ad N hN ξ u) (ad N hN ξ v) ∂μN

private lemma cK {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N] (μN : Measure N) [IsFiniteMeasure μN]
    {χ : N → ℝ} (hχ : Continuous χ)
    {α : Type*} [TopologicalSpace α] {f g : α → N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => K N hN y μN χ (f a) (g a)) := by
  change Continuous (fun a => ∫ ξ : N, KA N hN y χ (ad N hN ξ (f a)) (ad N hN ξ (g a)) ∂μN)
  refine cip μN ?_
  exact cA N hN y hχ
    (cac N hN (continuous_subtype_val.comp continuous_snd) (hf.comp continuous_fst))
    (cac N hN (continuous_subtype_val.comp continuous_snd) (hg.comp continuous_fst))

private noncomputable def F {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [MeasurableSpace N] (μN : Measure N) (χ : N → ℝ) (h : G) (ξ u : N) : ℝ :=
  ∫ w : N, χ w * χ (CK N hN y ((ξ : G) * h) u * ad N hN (y⁻¹ * (ξ : G) * h * y) w) ∂μN

private lemma cF {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N] (μN : Measure N) [IsFiniteMeasure μN]
    {χ : N → ℝ} (hχ : Continuous χ) (h : G) :
    Continuous (F N hN y μN χ h).uncurry := by
  refine cip μN ?_
  refine (hχ.comp continuous_snd).mul (hχ.comp (Continuous.mul ?_ ?_))
  · exact cck N hN y
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_const)
      (continuous_snd.comp continuous_fst)
  · exact cac N hN
      (((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
        continuous_const).mul continuous_const)
      continuous_snd

private lemma ikf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [CompactSpace N] [T2Space N]
    [MeasurableSpace (N × N)] [BorelSpace (N × N)]
    (μ : Measure (N × N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] [IsProbabilityMeasure μN]
    {χ : N → ℝ} (hχ : Continuous χ) (h : G) :
    ∫ p : N × N, K N hN y μN χ p.1 p.2 *
      K N hN y μN χ (ad N hN h p.1) (ad N hN h p.2) ∂μ =
        ∫ p : N × N, F N hN y μN χ h p.1 p.2 ∂μ := by
  have hKE_prod : Continuous (fun p : N × N =>
      K N hN y μN χ p.1 p.2 * K N hN y μN χ (ad N hN h p.1) (ad N hN h p.2)) :=
    (cK N hN y μN hχ continuous_fst continuous_snd).mul
      (cK N hN y μN hχ
        (cac N hN continuous_const continuous_fst)
        (cac N hN continuous_const continuous_snd))
  rw [ipi μ μN _ hKE_prod]
  let Φ : N → N → N → N → ℝ := fun u v ξ₁ ξ₂ =>
    KA N hN y χ (ad N hN ξ₁ u) (ad N hN ξ₁ v) *
      KA N hN y χ (ad N hN ((ξ₂ : G) * h) u) (ad N hN ((ξ₂ : G) * h) v)
  have hΦ_cont : Continuous (fun p : N × N × N × N => Φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    refine Continuous.mul ?_ ?_
    · exact cA N hN y hχ
        (cac N hN (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
          continuous_fst)
        (cac N hN (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
          (continuous_fst.comp continuous_snd))
    · exact cA N hN y hχ
        (cac N hN
          ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul continuous_const)
          continuous_fst)
        (cac N hN
          ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul continuous_const)
          (continuous_fst.comp continuous_snd))
  have hstep1 : ∀ u v : N,
      K N hN y μN χ u v * K N hN y μN χ (ad N hN h u) (ad N hN h v) =
        ∫ ξ₁ : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN := by
    intro u v
    dsimp only [K]
    have hKE_eq : ∫ ξ₂ : N, KA N hN y χ (ad N hN ξ₂ (ad N hN h u))
        (ad N hN ξ₂ (ad N hN h v)) ∂μN =
        ∫ ξ₂ : N, KA N hN y χ (ad N hN ((ξ₂ : G) * h) u) (ad N hN ((ξ₂ : G) * h) v) ∂μN := by
      congr 1 with ξ₂
      simp only [ad_mul]
    rw [hKE_eq, ← integral_mul_const _ _]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ => by
      simpa [Φ] using (integral_const_mul _ _).symm)
  simp_rw [hstep1]
  have hΦ_34 : Continuous (fun p : N × N × N => ∫ ξ₂ : N, Φ p.1 p.2.1 p.2.2 ξ₂ ∂μN) := by
    refine cip μN ?_
    exact hΦ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (Continuous.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)) continuous_snd)))
  have hswap1 : ∀ u : N,
      (∫ v : N, ∫ ξ₁ : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN) =
        ∫ ξ₁ : N, ∫ v : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN := by
    intro u
    refine isw μ μN _ ?_
    exact hΦ_34.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk continuous_fst continuous_snd))
  simp_rw [hswap1]
  have hΦ_234 : Continuous (fun p : N × N => ∫ v : N, ∫ ξ₂ : N, Φ p.1 v p.2 ξ₂ ∂μN ∂μN) := by
    refine cip μN ?_
    exact hΦ_34.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
  rw [isw μ μN (fun u ξ₁ => ∫ v : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN) hΦ_234]
  have hswap3 : ∀ ξ₁ u : N,
      (∫ v : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN) =
        ∫ ξ₂ : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN := by
    intro ξ₁ u
    refine isw μ μN _ ?_
    exact hΦ_cont.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_const continuous_snd)))
  have hswap4 : ∀ ξ₁ : N,
      (∫ u : N, ∫ ξ₂ : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN) =
        ∫ ξ₂ : N, ∫ u : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN := by
    intro ξ₁
    refine isw μ μN _ ?_
    refine cip μN ?_
    exact hΦ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk continuous_snd (Continuous.prodMk continuous_const (continuous_snd.comp continuous_fst))))
  have houter : (∫ ξ₁ : N, ∫ u : N, ∫ v : N, ∫ ξ₂ : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN ∂μN) =
      ∫ ξ₁ : N, ∫ ξ₂ : N, ∫ u : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN ∂μN := by
    congr 1 with ξ₁
    simp_rw [hswap3 ξ₁]
    exact hswap4 ξ₁
  rw [houter]
  have hcov_uv : ∀ ξ₁ ξ₂ : N,
      (∫ u : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN) =
        ∫ u : N, ∫ v : N, KA N hN y χ u v *
          KA N hN y χ (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) u)
             (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) v) ∂μN ∂μN := by
    intro ξ₁ ξ₂
    have hcont_u : Continuous (fun u : N => ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN) := by
      refine cip μN ?_
      exact hΦ_cont.comp (Continuous.prodMk continuous_fst
        (Continuous.prodMk continuous_snd (Continuous.prodMk continuous_const continuous_const)))
    rw [← ice μN (ad N hN (ξ₁ : G)⁻¹) _ hcont_u]
    congr 1 with u
    have hcont_v : Continuous (fun v : N => Φ (ad N hN (ξ₁ : G)⁻¹ u) v ξ₁ ξ₂) :=
      hΦ_cont.comp (Continuous.prodMk continuous_const
        (Continuous.prodMk continuous_id (Continuous.prodMk continuous_const continuous_const)))
    rw [← ice μN (ad N hN (ξ₁ : G)⁻¹) _ hcont_v]
    congr 1 with v
    simp only [Φ, ← ad_mul, mul_inv_cancel, ad_one]
  have hcov_ξ₂ : ∀ ξ₁ : N,
      (∫ ξ₂ : N, ∫ u : N, ∫ v : N, KA N hN y χ u v *
        KA N hN y χ (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) u)
           (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) v) ∂μN ∂μN ∂μN) =
        ∫ ξ : N, ∫ u : N, ∫ v : N, KA N hN y χ u v *
          KA N hN y χ (ad N hN ((ξ : G) * h) u)
             (ad N hN ((ξ : G) * h) v) ∂μN ∂μN ∂μN := by
    intro ξ₁
    have hcont_ξ₂ : Continuous (fun ξ₂ : N => ∫ u : N, ∫ v : N, KA N hN y χ u v *
        KA N hN y χ (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) u)
           (ad N hN ((ξ₂ : G) * h * (ξ₁ : G)⁻¹) v) ∂μN ∂μN) := by
      refine cip μN (cip μN ?_)
      refine (cA N hN y hχ (continuous_snd.comp continuous_fst) continuous_snd).mul ?_
      exact cA N hN y hχ
        (cac N hN
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_const).mul
            continuous_const)
          (continuous_snd.comp continuous_fst))
        (cac N hN
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_const).mul
            continuous_const)
          continuous_snd)
    rw [← imr μN _ hcont_ξ₂ (ad N hN h ξ₁)]
    congr 1 with ξ
    congr 1 with u
    congr 1 with v
    have hgroup : (((ξ * ad N hN h ξ₁ : N) : G) * h * (ξ₁ : G)⁻¹) = (ξ : G) * h := by
      simp [ad_coe, mul_assoc]
    rw [hgroup]
  have hinner : (∫ ξ₁ : N, ∫ ξ₂ : N, ∫ u : N, ∫ v : N, Φ u v ξ₁ ξ₂ ∂μN ∂μN ∂μN ∂μN) =
      ∫ ξ : N, ∫ u : N, ∫ v : N, KA N hN y χ u v *
        KA N hN y χ (ad N hN ((ξ : G) * h) u)
           (ad N hN ((ξ : G) * h) v) ∂μN ∂μN ∂μN := by
    simp_rw [hcov_uv, hcov_ξ₂, integral_const]
    simp
  rw [hinner, ipi μ μN (fun p : N × N => F N hN y μN χ h p.1 p.2)
    (cF N hN y μN hχ h)]
  congr 1 with ξ
  congr 1 with u
  have hcont_v1 : Continuous (fun v : N =>
      KA N hN y χ u v * KA N hN y χ (ad N hN ((ξ : G) * h) u) (ad N hN ((ξ : G) * h) v)) :=
    (cA N hN y hχ continuous_const continuous_id).mul
      (cA N hN y hχ continuous_const
        (cac N hN continuous_const continuous_id))
  rw [← ice μN (ad N hN y) _ hcont_v1]
  rw [← integral_mul_left_eq_self (μ := μN) _ u]
  congr 1 with w
  dsimp only [KA]
  have harg1 : u⁻¹ * ad N hN y⁻¹ (ad N hN y (u * w)) = w := by
    rw [ad_inv, inv_mul_cancel_left]
  have harg2 : (ad N hN ((ξ : G) * h) u)⁻¹ *
      ad N hN y⁻¹ (ad N hN ((ξ : G) * h) (ad N hN y (u * w))) =
      CK N hN y ((ξ : G) * h) u * ad N hN (y⁻¹ * (ξ : G) * h * y) w := by
    ext
    simp [CK, ad_coe, mul_assoc]
  rw [harg1, harg2]

private lemma iks
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [CompactSpace N] [T2Space N]
    [MeasurableSpace (N × N)] [BorelSpace (N × N)]
    (μ : Measure (N × N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] [IsProbabilityMeasure μN]
    {χ : N → ℝ} (hχ : Continuous χ) (g : G) :
    ∫ p : N × N, K N hN y μN χ p.1 p.2 *
      K N hN y μN χ (ad N hN g p.1) (ad N hN g p.2) ∂μ ≤
        ∫ p : N × N, K N hN y μN χ p.1 p.2 ^ 2 ∂μ := by
  let e_g : N × N ≃ₜ* N × N :=
    { toFun := fun p => (ad N hN g p.1, ad N hN g p.2)
      invFun := fun p => (ad N hN g⁻¹ p.1, ad N hN g⁻¹ p.2)
      left_inv := fun p => Prod.ext (ad_inv N hN g p.1) (ad_inv N hN g p.2)
      right_inv := fun p => by
        ext <;> simp only [← ad_mul, mul_inv_cancel, ad_one]
      map_mul' := fun p q => Prod.ext (map_mul _ _ _) (map_mul _ _ _)
      continuous_toFun := Continuous.prodMk
        (cac N hN continuous_const continuous_fst)
        (cac N hN continuous_const continuous_snd)
      continuous_invFun := Continuous.prodMk
        (cac N hN continuous_const continuous_fst)
        (cac N hN continuous_const continuous_snd) }
  have hKE_sq_cont : Continuous (fun p : N × N => K N hN y μN χ p.1 p.2 ^ 2) :=
    (cK N hN y μN hχ continuous_fst continuous_snd).pow 2
  have hcov_g : ∫ p : N × N, K N hN y μN χ (ad N hN g p.1) (ad N hN g p.2) ^ 2 ∂μ =
      ∫ p : N × N, K N hN y μN χ p.1 p.2 ^ 2 ∂μ :=
    ice μ e_g (fun p => K N hN y μN χ p.1 p.2 ^ 2) hKE_sq_cont
  have hKE_prod_cont : Continuous (fun p : N × N =>
      2 * (K N hN y μN χ p.1 p.2 * K N hN y μN χ (ad N hN g p.1) (ad N hN g p.2))) :=
    continuous_const.mul
      ((cK N hN y μN hχ continuous_fst continuous_snd).mul
        (cK N hN y μN hχ
          (cac N hN continuous_const continuous_fst)
          (cac N hN continuous_const continuous_snd)))
  have hKE_sq_g_cont : Continuous (fun p : N × N =>
      K N hN y μN χ (ad N hN g p.1) (ad N hN g p.2) ^ 2) :=
    (cK N hN y μN hχ
      (cac N hN continuous_const continuous_fst)
      (cac N hN continuous_const continuous_snd)).pow 2
  have hKE_sum_cont : Continuous (fun p : N × N =>
      K N hN y μN χ p.1 p.2 ^ 2 +
        K N hN y μN χ (ad N hN g p.1) (ad N hN g p.2) ^ 2) :=
    hKE_sq_cont.add hKE_sq_g_cont
  have h2 := integral_mono (cint μ hKE_prod_cont)
    (cint μ hKE_sum_cont)
    (fun p => (mul_assoc 2 _ _).symm.trans_le (two_mul_le_add_sq _ _))
  rw [integral_const_mul, integral_add (cint μ hKE_sq_cont)
    (cint μ hKE_sq_g_cont), hcov_g] at h2
  linarith

private lemma f1l
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : N.Normal) (y : G)
    [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] [IsProbabilityMeasure μN]
    {χ : N → ℝ} (hχ : Continuous χ) (p : N × N) :
    F N hN y μN χ 1 p.1 p.2 ≤ ∫ w : N, χ w ^ 2 ∂μN := by
  have hf1 : Continuous (fun w : N => χ w ^ 2) := hχ.pow 2
  have hf2 : Continuous (fun w : N =>
      χ (CK N hN y ((p.1 : G) * 1) p.2 *
        ad N hN (y⁻¹ * (p.1 : G) * 1 * y) w) ^ 2) :=
    (hχ.comp (continuous_const.mul (cac N hN continuous_const continuous_id))).pow 2
  have h2_le : ∫ w : N, 2 * (χ w * χ (CK N hN y ((p.1 : G) * 1) p.2 *
        ad N hN (y⁻¹ * (p.1 : G) * 1 * y) w)) ∂μN ≤
      ∫ w : N, χ w ^ 2 + χ (CK N hN y ((p.1 : G) * 1) p.2 *
        ad N hN (y⁻¹ * (p.1 : G) * 1 * y) w) ^ 2 ∂μN :=
    integral_mono
      (cint μN (continuous_const.mul (hχ.mul
        (hχ.comp (continuous_const.mul (cac N hN continuous_const continuous_id))))))
      (cint μN (hf1.add hf2))
      (fun w => (mul_assoc 2 _ _).symm.trans_le (two_mul_le_add_sq _ _))
  have hcov_w : ∫ w : N, χ (CK N hN y ((p.1 : G) * 1) p.2 *
        ad N hN (y⁻¹ * (p.1 : G) * 1 * y) w) ^ 2 ∂μN = ∫ w : N, χ w ^ 2 ∂μN := by
    have hf_left : Continuous (fun w : N =>
        χ (CK N hN y ((p.1 : G) * 1) p.2 * w) ^ 2) :=
      (hχ.comp (continuous_const.mul continuous_id)).pow 2
    rw [ice μN (ad N hN (y⁻¹ * (p.1 : G) * 1 * y)) _ hf_left,
      integral_mul_left_eq_self (μ := μN) (fun w => χ w ^ 2) _]
  rw [integral_const_mul, integral_add (cint μN hf1)
    (cint μN hf2), hcov_w] at h2_le
  dsimp only [F] at h2_le ⊢
  linarith

end Helpers

end OMA.M_mo_394185

open OMA.M_mo_394185 in
theorem OMA.solution : type_of% @OMA.S_mo_394185.main := by
  intro G _ _ _ _ _ N hc hN _ _ μ _ _ y g
  classical
  have : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
  borelize G
  let μG : Measure G :=
    MeasureTheory.Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩
  have : μG.IsHaarMeasure := MeasureTheory.Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure μG := ⟨MeasureTheory.Measure.haarMeasure_self⟩
  borelize ↥N
  let μN : Measure N :=
    MeasureTheory.Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩
  have : μN.IsHaarMeasure := MeasureTheory.Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure μN := ⟨MeasureTheory.Measure.haarMeasure_self⟩
  let S : G → Set (N × N) := fun h =>
    {p : N × N | OMA.S_mo_394185.comm (OMA.S_mo_394185.comm ((p.1 : G) * h) y) (p.2 : G) = 1}
  have hS_closed : ∀ h : G, IsClosed (S h) := by
    intro h
    refine isClosed_eq ?_ continuous_const
    simp only [OMA.S_mo_394185.comm]
    fun_prop
  by_contra! hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hS1_eq :
      {p : N × N | OMA.S_mo_394185.comm (OMA.S_mo_394185.comm (p.1 : G) y) (p.2 : G) = 1} =
        S 1 := by
    simp [S]
  rw [hS1_eq] at hr1
  obtain ⟨W, hSW, hW_open, hWr⟩ :=
    MeasureTheory.Measure.OuterRegular.outerRegular (μ := μ) (hS_closed 1).measurableSet r hr1
  have key : (μ (S g)).toReal ≤ (μ W).toReal := by
    let V : Set N := ((fun p : N × N => CK N hN y (p.1 : G) p.2) '' Wᶜ)ᶜ
    have hV_open : IsOpen V := by
      refine isOpen_compl_iff.mpr (IsCompact.isClosed ?_)
      refine hW_open.isClosed_compl.isCompact.image ?_
      exact cck N hN y
        (continuous_subtype_val.comp continuous_fst) continuous_snd
    have h1V : (1 : N) ∈ V := by
      rintro ⟨p, hpW, hp1⟩
      apply hpW
      apply hSW
      change OMA.S_mo_394185.comm (OMA.S_mo_394185.comm ((p.1 : G) * 1) y) (p.2 : G) = 1
      rw [mul_one, ← ck1 N hN y (p.1 : G) p.2]
      exact hp1
    have hVW : ∀ p : N × N, CK N hN y (p.1 : G) p.2 ∈ V → p ∈ W := by
      intro p hpV
      by_contra hpW
      exact hpV ⟨p, hpW, rfl⟩
    have hmul1 : Filter.Tendsto (fun q : N × N => q.1 * q.2) (𝓝 ((1 : N), (1 : N))) (𝓝 1) := by
      simpa using (continuous_mul : Continuous (fun q : N × N => q.1 * q.2)).tendsto ((1 : N), (1 : N))
    obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := mem_nhds_prod_iff.mp (hmul1 (hV_open.mem_nhds h1V))
    let W₀ : Set N := interior (A₀ ∩ B₀)
    let U₀ : Set N := W₀ ∩ W₀⁻¹
    have hU₀_open : IsOpen U₀ := isOpen_interior.inter isOpen_interior.inv
    have h1U₀ : (1 : N) ∈ U₀ := by
      have h1W₀ : (1 : N) ∈ W₀ := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hA₀ hB₀)
      exact ⟨h1W₀, by simpa using h1W₀⟩
    have hU₀_mul : ∀ a ∈ U₀, ∀ b ∈ U₀, a * b ∈ V := by
      intro a ha b hb
      exact hAB (Set.mk_mem_prod (interior_subset ha.1).1 (interior_subset hb.1).2)
    have hGx : ∀ x : G, ∃ Gx : Set G, ∃ Nx : Set N,
        IsOpen Gx ∧ IsOpen Nx ∧ x ∈ Gx ∧ (1 : N) ∈ Nx ∧
          ∀ z ∈ Gx, ∀ m ∈ Nx, ad N hN z m ∈ U₀ := by
      intro x
      have ht : Filter.Tendsto (fun p : G × N => ad N hN p.1 p.2)
          (𝓝 (x, 1)) (𝓝 1) := by
        simpa [ad_coe] using (cad N hN).tendsto (x, 1)
      obtain ⟨G', hG', N', hN', hGN'⟩ := mem_nhds_prod_iff.mp (ht (hU₀_open.mem_nhds h1U₀))
      refine ⟨interior G', interior N', isOpen_interior, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hG', mem_interior_iff_mem_nhds.mpr hN', ?_⟩
      intro z hz m hm
      exact hGN' (Set.mk_mem_prod (interior_subset hz) (interior_subset hm))
    choose Gx Nx hGx_open hNx_open hxGx h1Nx hGxNx using hGx
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Gx hGx_open (fun x _ => Set.mem_iUnion.mpr ⟨x, hxGx x⟩)
    let M : Set N := ⋂ x ∈ s, Nx x
    have hM_open : IsOpen M := isOpen_biInter_finset (fun x _ => hNx_open x)
    have h1M : (1 : N) ∈ M := Set.mem_iInter₂.mpr (fun x _ => h1Nx x)
    let U₁ : Set N := M ∩ M⁻¹
    have hU₁_open : IsOpen U₁ := hM_open.inter hM_open.inv
    have h1U₁ : (1 : N) ∈ U₁ := ⟨h1M, by simpa using h1M⟩
    have hU₁_ad : ∀ z : G, ∀ m ∈ U₁, ad N hN z m ∈ U₀ := by
      intro z m hm
      obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
      exact hGxNx x z hzx m (Set.mem_iInter₂.mp hm.1 x hxs)
    let U : Set N := ⋃ x : G, (ad N hN x⁻¹) ⁻¹' U₁
    have hU_open : IsOpen U := isOpen_iUnion (fun x => hU₁_open.preimage (ad N hN x⁻¹).continuous)
    have h1U : (1 : N) ∈ U := Set.mem_iUnion.mpr ⟨1, by simpa using h1U₁⟩
    have hU_inv : ∀ n ∈ U, n⁻¹ ∈ U := by
      intro n hn
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hn
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      rw [Set.mem_preimage, map_inv]
      exact ⟨by simpa using hx.2, by simpa using hx.1⟩
    have hU_ad : ∀ (z : G) (n : N), n ∈ U → ad N hN z n ∈ U := by
      intro z n hn
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hn
      refine Set.mem_iUnion.mpr ⟨z * x, ?_⟩
      rw [Set.mem_preimage, mul_inv_rev, ad_mul, ad_inv]
      exact hx
    have hU_sub : U ⊆ U₀ := by
      intro n hn
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hn
      have h := hU₁_ad x (ad N hN x⁻¹ n) hx
      rwa [← ad_mul, mul_inv_cancel, ad_one] at h
    obtain ⟨χ₀, hχ₀_compl, hχ₀_one, hχ₀_Icc⟩ :=
      exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (by simpa using h1U))
    let χ : N → ℝ := fun w => ∫ x : G, χ₀ (ad N hN x w) ∂μG
    have hχ_cont : Continuous χ := by
      refine cip μG ?_
      exact χ₀.continuous.comp (cac N hN continuous_snd continuous_fst)
    have hχ_nonneg : ∀ w : N, 0 ≤ χ w := fun w => integral_nonneg (fun x => (hχ₀_Icc _).1)
    have hχ_one : χ 1 = 1 := by
      have hconst : (fun x : G => χ₀ (ad N hN x 1)) = fun _ => (1 : ℝ) := by
        ext x
        rw [map_one]
        exact hχ₀_one (Set.mem_singleton (1 : N))
      dsimp only [χ]
      rw [hconst]
      simp
    have hχ_supp : ∀ w ∉ U, χ w = 0 := by
      intro w hw
      have h0 : ∀ x : G, χ₀ (ad N hN x w) = 0 := by
        intro x
        apply hχ₀_compl
        intro hmem
        apply hw
        have h' := hU_ad x⁻¹ (ad N hN x w) hmem
        rwa [ad_inv] at h'
      simp [χ, h0]
    have hχ_ad : ∀ (z : G) (w : N), χ (ad N hN z w) = χ w := by
      intro z w
      have hfun : (fun x : G => χ₀ (ad N hN x (ad N hN z w))) =
          fun x : G => χ₀ (ad N hN (x * z) w) := by
        ext x
        rw [ad_mul]
      dsimp only [χ]
      rw [hfun]
      exact imr μG (fun x => χ₀ (ad N hN x w))
        (χ₀.continuous.comp (cac N hN continuous_id continuous_const)) z
    let c : ℝ := ∫ w : N, χ w ^ 2 ∂μN
    have hc_pos : 0 < c := by
      have hsq : Continuous (fun w : N => χ w ^ 2) := hχ_cont.pow 2
      exact hsq.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) (fun w => sq_nonneg _)
        (by rw [hχ_one]; norm_num)
    have hlower : c * (μ (S g)).toReal ≤ ∫ p : N × N, F N hN y μN χ g p.1 p.2 ∂μ := by
      have hind_eq : ∫ p : N × N, (S g).indicator (fun _ => c) p ∂μ = c * (μ (S g)).toReal := by
        rw [integral_indicator (hS_closed g).measurableSet, setIntegral_const, smul_eq_mul,
          mul_comm, measureReal_def]
      rw [← hind_eq]
      refine integral_mono ?_ (cint μ (cF N hN y μN hχ_cont g)) ?_
      · exact (integrable_const c).indicator (hS_closed g).measurableSet
      · intro p
        by_cases hp : p ∈ S g
        · rw [Set.indicator_of_mem hp]
          have hker1 : CK N hN y ((p.1 : G) * g) p.2 = 1 :=
            (ck1 N hN y ((p.1 : G) * g) p.2).mpr hp
          have hFeq : F N hN y μN χ g p.1 p.2 = c := by
            dsimp only [F, c]
            congr 1 with w
            rw [hker1, one_mul, hχ_ad, sq]
          exact hFeq.ge
        · rw [Set.indicator_of_notMem hp]
          exact integral_nonneg (fun w => mul_nonneg (hχ_nonneg _) (hχ_nonneg _))
    have hI_g := ikf N hN y μ μN hχ_cont g
    have hcs_g := iks N hN y μ μN hχ_cont g
    have hI_1 : ∫ p : N × N, K N hN y μN χ p.1 p.2 ^ 2 ∂μ =
        ∫ p : N × N, F N hN y μN χ 1 p.1 p.2 ∂μ := by
      have h1 := ikf N hN y μ μN hχ_cont 1
      simpa [ad_one, sq] using h1
    have hupper : ∫ p : N × N, F N hN y μN χ 1 p.1 p.2 ∂μ ≤ c * (μ W).toReal := by
      have hind_eq : ∫ p : N × N, W.indicator (fun _ => c) p ∂μ = c * (μ W).toReal := by
        rw [integral_indicator hW_open.measurableSet, setIntegral_const, smul_eq_mul,
          mul_comm, measureReal_def]
      rw [← hind_eq]
      refine integral_mono (cint μ (cF N hN y μN hχ_cont 1)) ?_ ?_
      · exact (integrable_const c).indicator hW_open.measurableSet
      · intro p
        by_cases hp : p ∈ W
        · rw [Set.indicator_of_mem hp]
          exact f1l N hN y μN hχ_cont p
        · rw [Set.indicator_of_notMem hp]
          have hzero : ∀ w : N,
              χ w * χ (CK N hN y (p.1 : G) p.2 *
                ad N hN (y⁻¹ * (p.1 : G) * y) w) = 0 := by
            intro w
            by_cases hw : w ∈ U
            · have hw_ad : ad N hN (y⁻¹ * (p.1 : G) * y) w ∈ U := hU_ad _ w hw
              by_cases hw2 : CK N hN y (p.1 : G) p.2 *
                  ad N hN (y⁻¹ * (p.1 : G) * y) w ∈ U
              · exfalso
                have hmemV : CK N hN y (p.1 : G) p.2 ∈ V := by
                  have := hU₀_mul _ (hU_sub hw2) _ (hU_sub (hU_inv _ hw_ad))
                  simpa [mul_assoc] using this
                exact hp (hVW p hmemV)
              · rw [hχ_supp _ hw2, mul_zero]
            · rw [hχ_supp _ hw, zero_mul]
          dsimp only [F]
          simp only [mul_one, hzero, integral_zero, le_rfl]
    have hcomb : c * (μ (S g)).toReal ≤ c * (μ W).toReal :=
      hlower.trans (hI_g.symm.trans_le (hcs_g.trans (hI_1.trans_le hupper)))
    exact (mul_le_mul_iff_right₀ hc_pos).mp hcomb
  have hle : μ (S g) ≤ μ W := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S g)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ W)]
    exact ENNReal.ofReal_le_ofReal key
  exact not_lt_of_ge (hle.trans hWr.le) hr2
