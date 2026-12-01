import OMAStatements.S_arxiv_2601_19592
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
The two-element set {1, x} identifies the element x inside the reduced power monoid.
The two-element, power preservation, and torsion arguments follow Tringali and Yan
(arXiv:2601.19592, Sections 3–4). The cardinality argument with separated translates
follows Bhowmik and Tringali (arXiv:2607.23301, Proposition 2.4).

For the infinite-order case, center the four translates so that the optional middle
slice contains the identity. The size of this slice and the size of its product
with {1, z} detect membership up to inversion. A product identity then determines
which orientation gives the group multiplication.
-/

namespace Proof_S_arxiv_2601_19592

open scoped Pointwise
open OMA.S_arxiv_2601_19592

variable {G H : Type*} [Group G] [DecidableEq G] [Group H] [DecidableEq H]

private def ab (x : G) : reducedPowerMonoid G := ⟨{1, x}, by change 1 ∈ ({1, x} : Finset G); simp⟩

private lemma one_mem (A : reducedPowerMonoid G) : (1 : G) ∈ A.val := A.property

private lemma aj (x t : G) : t ∈ (ab x).val ↔ t = 1 ∨ t = x := by
  simp [ab]

private lemma cd : ab (1 : G) = 1 := by
  apply Subtype.ext
  change ({1, (1 : G)} : Finset G) = {1}
  simp

private lemma ce : Function.Injective (ab (G := G)) := by
  intro x y h
  have hx : x = 1 ∨ x = y := (aj y x).mp (h ▸ (aj x x).mpr (Or.inr rfl))
  have hy : y = 1 ∨ y = x := (aj x y).mp (h.symm ▸ (aj y y).mpr (Or.inr rfl))
  rcases hx with rfl | hxy
  · rcases hy with h | h <;> exact h.symm
  · exact hxy

private lemma ah (A B : reducedPowerMonoid G) (z : G) :
    z ∈ (A * B).val ↔ ∃ a ∈ A.val, ∃ b ∈ B.val, a * b = z := Finset.mem_mul

private lemma as (A B : reducedPowerMonoid G) {x : G} (h : x ∈ A.val) :
    x ∈ (A * B).val :=
  (ah A B x).mpr ⟨x, h, 1, one_mem B, mul_one x⟩

private lemma a5 (A B : reducedPowerMonoid G) {x : G} (h : x ∈ B.val) :
    x ∈ (A * B).val :=
  (ah A B x).mpr ⟨1, one_mem A, x, h, one_mul x⟩

private lemma an (x t : G) (A : reducedPowerMonoid G) :
    t ∈ (ab x * A).val ↔ t ∈ A.val ∨ x⁻¹ * t ∈ A.val := by
  simp only [ah, aj]
  constructor
  · rintro ⟨a, rfl | rfl, b, hb, rfl⟩ <;> simp_all
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, t, h, one_mul t⟩
    · exact ⟨x, Or.inr rfl, x⁻¹ * t, h, by simp⟩

private lemma ak (x t : G) (A : reducedPowerMonoid G) :
    t ∈ (A * ab x).val ↔ t ∈ A.val ∨ t * x⁻¹ ∈ A.val := by
  simp only [ah, aj]
  constructor
  · rintro ⟨a, ha, b, rfl | rfl, rfl⟩ <;> simp_all
  · rintro (h | h)
    · exact ⟨t, h, 1, Or.inl rfl, mul_one t⟩
    · exact ⟨t * x⁻¹, h, x, Or.inr rfl, by simp⟩

private lemma ai (x y t : G) :
    t ∈ (ab x * ab y).val ↔ t = 1 ∨ t = x ∨ t = y ∨ t = x * y := by
  simp only [an, aj, inv_mul_eq_iff_eq_mul, mul_one]
  tauto

@[simp] private lemma val_pow (A : reducedPowerMonoid G) (n : ℕ) :
    (A ^ n).val = A.val ^ n := (reducedPowerMonoid G).subtype.map_pow A n

private lemma ad (x z : G) (n : ℕ) :
    z ∈ ((ab x) ^ n).val ↔ ∃ i ≤ n, z = x ^ i := by
  induction n generalizing z with
  | zero => change z ∈ ({1} : Finset G) ↔ _; simp
  | succ n ih =>
    rw [pow_succ, ak, ih, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨i + 1, by omega, by rw [pow_succ, ← he]; simp⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, h, rfl⟩
      · have : i = n + 1 := by omega
        exact Or.inr ⟨n, le_rfl, by simp [this, pow_succ]⟩

private lemma bb (A : reducedPowerMonoid G) {n m : ℕ} (h : n ≤ m) :
    (A ^ n).val ⊆ (A ^ m).val := by
  intro x hx
  rw [← Nat.add_sub_of_le h, pow_add]
  exact as _ _ hx

/-- Removing nonidentity elements of the first power leaves the next product unchanged. -/
private lemma bt (A : reducedPowerMonoid G) (T : Finset G)
    (hT : T ⊆ A.val) (h1 : 1 ∉ T) {n : ℕ} (hn : 2 ≤ n) :
    let B : reducedPowerMonoid G := ⟨(A ^ n).val \ T, Finset.mem_sdiff.mpr ⟨one_mem _, h1⟩⟩
    B * A = A ^ (n + 1) := by
  dsimp only
  apply Subtype.ext
  ext z
  rw [pow_succ]
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := (ah _ _ _).mp hz
    exact (ah _ _ _).mpr ⟨a, (Finset.mem_sdiff.mp ha).1, b, hb, rfl⟩
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := (ah _ _ _).mp hz
    by_cases ht : a ∈ T
    · by_cases hz : a * b ∈ T
      · exact a5 _ _ (hT hz)
      · have hm : a * b ∈ (A ^ 2).val := by
          rw [pow_two]
          exact (ah _ _ _).mpr ⟨a, hT ht, b, hb, rfl⟩
        exact as _ _ (Finset.mem_sdiff.mpr ⟨bb A hn hm, hz⟩)
    · exact (ah _ _ _).mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, ht⟩, b, hb, rfl⟩

private lemma bx (x : G) (n : ℕ) :
    (ab x) ^ (n + 1) = (ab x) ^ n ↔ ∃ i ≤ n, x ^ (n + 1) = x ^ i := by
  constructor
  · intro h
    apply (ad x _ n).mp
    rw [← h]
    exact (ad x _ _).mpr ⟨n + 1, le_rfl, rfl⟩
  · rintro ⟨i, hi, he⟩
    apply Subtype.ext
    ext z
    simp only [ad]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j ≤ n
      · exact ⟨j, hj',rfl⟩
      · have : j = n + 1 := by omega
        exact ⟨i, hi, this ▸ he⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩

private lemma ag (x : G) (n : ℕ) :
    (ab x) ^ (n + 1) = (ab x) ^ n ↔ 0 < orderOf x ∧ orderOf x ≤ n + 1 := by
  rw [bx]
  constructor
  · rintro ⟨i, hi, he⟩
    have hp : x ^ (n + 1 - i) = 1 := by
      apply mul_left_cancel (a := x ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_of_le (by omega : i ≤ n + 1), he]
    exact ⟨by have := orderOf_dvd_of_pow_eq_one hp; by_contra! h; simp [show orderOf x = 0 by omega] at this; omega,
      le_trans (Nat.le_of_dvd (by omega : 0 < n + 1 - i) (orderOf_dvd_of_pow_eq_one hp)) (by omega)⟩
  · rintro ⟨hp, hl⟩
    refine ⟨n + 1 - orderOf x, by omega, ?_⟩
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_add, pow_orderOf_eq_one, mul_one]

private lemma bz (x : G) (A : reducedPowerMonoid G)
    (h : A * ab x = (ab x) ^ 3) :
    A.val ⊆ ((ab x) ^ 3).val := by
  intro z hz
  exact h ▸ as A (ab x) hz

private lemma b3 (A : reducedPowerMonoid G)
    (h : ¬ ∃ x y : G, x ∈ A.val ∧ y ∈ A.val ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y) :
    ∃ a, A = ab a := by
  by_cases he : ∃ x ∈ A.val, x ≠ 1
  · obtain ⟨a, ha, hn⟩ := he
    refine ⟨a, Subtype.ext (Finset.ext fun x => ?_)⟩
    rw [aj]
    constructor
    · intro hx
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (by by_contra hc; exact h ⟨x, a, hx, ha, h1, hn, hc⟩)
    · rintro (rfl | rfl)
      · exact one_mem A
      · exact ha
  · refine ⟨1, Subtype.ext (Finset.ext fun x => ?_)⟩
    simp only [aj, or_self]
    exact ⟨fun hx ↦ by_contra fun h' ↦ he ⟨x, hx, h'⟩, fun hx ↦ hx ▸ one_mem A⟩

private def a2 (A : reducedPowerMonoid G) :=
  {B : reducedPowerMonoid G // B * A = A ^ 3}

private def b2 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (A : reducedPowerMonoid G) : a2 A ≃ a2 (f A) where
  toFun B := ⟨f B.val, by rw [← map_mul, B.property, map_pow]⟩
  invFun B := ⟨f.symm B.val, f.injective (by simpa [map_mul, map_pow] using B.property)⟩
  left_inv B := Subtype.ext (f.symm_apply_apply B.val)
  right_inv B := Subtype.ext (f.apply_symm_apply B.val)

private def a9 (A : reducedPowerMonoid G) (n : ℕ) (T : Finset G) (h1 : 1 ∉ T) :
    reducedPowerMonoid G :=
  ⟨(A ^ n).val \ T, Finset.mem_sdiff.mpr ⟨one_mem _, h1⟩⟩

private lemma bj (A : reducedPowerMonoid G) {n : ℕ} (hn : 1 ≤ n)
    {T U : Finset G} (hT : T ⊆ A.val) (hU : U ⊆ A.val)
    (h1 : 1 ∉ T) (h2 : 1 ∉ U)
    (h : a9 A n T h1 = a9 A n U h2) : T = U := by
  ext z
  have e : z ∈ (A ^ n).val \ T ↔ z ∈ (A ^ n).val \ U := by
    change z ∈ (a9 A n T h1).val ↔ z ∈ (a9 A n U h2).val
    rw [h]
  simp only [Finset.mem_sdiff] at e
  have aux : A.val ⊆ (A ^ n).val := by simpa using bb A hn
  constructor
  · intro hz
    by_contra hnz
    exact ((e.mpr ⟨aux (hT hz), hnz⟩).2 hz)
  · intro hz
    by_contra hnz
    exact ((e.mp ⟨aux (hU hz), hnz⟩).2 hz)

private lemma cm {A : reducedPowerMonoid G} {x y : G}
    (hx : x ∈ A.val) (hy : y ∈ A.val) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    Nonempty (Fin 4 ↪ a2 A) := by
  let T := ({x, y} : Finset G).powerset
  have hc : T.card = 4 := by simp [T, Finset.card_pair hxy]
  let f : T → a2 A := fun t =>
    have ht := Finset.mem_powerset.mp t.property
    have hs : t.val ⊆ A.val := ht.trans (by simpa [Finset.insert_subset_iff] using And.intro hx hy)
    have h1 : 1 ∉ t.val := fun h => by simpa [Ne.symm hx1, Ne.symm hy1] using ht h
    ⟨a9 A 2 t.val h1, bt A t.val hs h1 (by decide)⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    refine bj A (n := 2) (by decide) (by
      intro z hz
      have := Finset.mem_powerset.mp a.property hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption) (by
      intro z hz
      have := Finset.mem_powerset.mp b.property hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption) ?_ ?_ (congrArg Subtype.val h)
    all_goals
      intro hm
      first | have hh := Finset.mem_powerset.mp a.property hm | have hh := Finset.mem_powerset.mp b.property hm
      simp [Ne.symm hx1, Ne.symm hy1] at hh
  exact ⟨(T.equivFin.trans (finCongr hc)).symm.toEmbedding.trans ⟨f, hi⟩⟩

private lemma a3 {x : G} {k : ℕ} (e : Fin k ↪ a2 (ab x))
    (S : Finset (Finset G)) (hS : ∀ A : a2 (ab x), A.val.val.erase 1 ∈ S) :
    k ≤ S.card := by
  let E : Fin k ↪ S := ⟨fun i => ⟨(e i).val.val.erase 1, hS (e i)⟩, by
    intro i j h
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    have d := congrArg Subtype.val h
    simpa [Finset.insert_erase (one_mem (e i).val), Finset.insert_erase (one_mem (e j).val)]
      using congrArg (insert (1 : G)) d⟩
  simpa using Fintype.card_le_of_injective E E.injective

private lemma aw {x : G} {k m : ℕ} (e : Fin k ↪ a2 (ab x))
    (hs : (ab x) ^ 3 = (ab x) ^ m) (strict : Prop) [Decidable strict]
    (hne : strict → ∀ A : a2 (ab x), A.val ≠ 1) :
    k ≤ 2 ^ m - if strict then 1 else 0 := by
  let S := (Finset.range m).image (fun i => x ^ (i + 1))
  have hC : S.card ≤ m := (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hs' (A : a2 (ab x)) : A.val.val.erase 1 ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (ad x z m).mp (hs ▸ bz x A.val A.property
      (Finset.mem_of_mem_erase hz))
    have ip : i ≠ 0 := by
      rintro rfl
      exact Finset.ne_of_mem_erase hz (pow_zero x)
    exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
      congr 1; omega⟩
  split_ifs with h
  · have hb := a3 e (S.powerset.erase ∅) (by
      intro A
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (hs' A)⟩
      intro he
      apply hne h A
      apply Subtype.ext
      change A.val.val = {1}
      simpa [Finset.insert_erase (one_mem A.val)] using congrArg (insert (1 : G)) he)
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset] at hb
    exact hb.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hC) _)
  · simpa using (a3 e S.powerset
      (fun A => Finset.mem_powerset.mpr (hs' A))).trans
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hC)

private lemma b5 {x : G} {k : ℕ} (e : Fin k ↪ a2 (ab x))
    (hord : orderOf x = 0 ∨ 4 < orderOf x) : k ≤ 2 := by
  have inj (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (he : x ^ i = x ^ j) : i = j := by
    rcases hord with h | h
    · exact (pow_inj_iff_of_orderOf_eq_zero h).mp he
    · have he' : i % orderOf x = j % orderOf x := pow_eq_pow_iff_modEq.mp he
      exact (Nat.mod_eq_of_lt (by omega : i < orderOf x)).symm.trans <|
        he'.trans (Nat.mod_eq_of_lt (by omega : j < orderOf x))
  apply (a3 e ({({x ^ 2} : Finset G), {x, x ^ 2}} : Finset (Finset G)) ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  intro A
  have hsub (t : G) (ht : t ∈ A.val.val) : t = 1 ∨ t = x ∨ t = x ^ 2 := by
    obtain ⟨i, hi, rfl⟩ := (ad x t 3).mp (bz x A.val A.property ht)
    interval_cases i
    · simp
    · simp
    · simp
    · exfalso
      have hm : x ^ 4 ∈ (A.val * ab x).val :=
        (ah _ _ _).mpr ⟨x ^ 3, ht, x, (aj _ _).mpr (Or.inr rfl), by rw [← pow_succ]⟩
      rw [A.property] at hm
      obtain ⟨j, hj, he⟩ := (ad x _ 3).mp hm
      have := inj 4 j (by decide) (by omega) he
      omega
  have h2 : x ^ 2 ∈ A.val.val := by
    have h3 := (ad x (x ^ 3) 3).mpr ⟨3, le_rfl, rfl⟩
    rw [← A.property, ak] at h3
    rcases h3 with h3 | h3
    · rcases hsub _ h3 with h | h | h
      · have := inj 3 0 (by decide) (by decide) (by simpa using h); omega
      · have := inj 3 1 (by decide) (by decide) (by simpa using h); omega
      · have := inj 3 2 (by decide) (by decide) h; omega
    · simpa [pow_succ x 2] using h3
  have h21 : x ^ 2 ≠ 1 := fun h => by
    have := inj 2 0 (by decide) (by decide) (by simpa using h); omega
  have h1 : x ≠ 1 := fun h => by
    have := inj 1 0 (by decide) (by decide) (by simpa using h); omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x ∈ A.val.val
  · right
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  · left
    ext t
    simp only [Finset.mem_erase, Finset.mem_singleton]
    grind

private lemma cl {A : reducedPowerMonoid G} {x y : G}
    (hx : x ∈ A.val) (hy : y ∈ A.val) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (hstep : A ^ 3 = A ^ 4) (hne : A ^ 2 ≠ A ^ 3) : Nonempty (Fin 8 ↪ a2 A) := by
  let T := ({x, y} : Finset G).powerset
  have hc : T.card = 4 := by simp [T, Finset.card_pair hxy]
  have hs (t : T) : t.val ⊆ A.val := (Finset.mem_powerset.mp t.property).trans (by
    simpa [Finset.insert_subset_iff] using And.intro hx hy)
  have h1 (t : T) : 1 ∉ t.val := fun h => by
    simpa [T, Ne.symm hx1, Ne.symm hy1] using Finset.mem_powerset.mp t.property h
  let low (t : T) : a2 A := ⟨a9 A 2 t.val (h1 t), bt A t.val (hs t) (h1 t) (by decide)⟩
  let high (t : T) : a2 A := ⟨a9 A 3 t.val (h1 t), (bt A t.val (hs t) (h1 t) (by decide)).trans hstep.symm⟩
  have hl : Function.Injective low := by
    intro a b h
    exact Subtype.ext (bj A (by decide) (hs a) (hs b) (h1 a) (h1 b) (congrArg Subtype.val h))
  have hh : Function.Injective high := by
    intro a b h
    exact Subtype.ext (bj A (by decide) (hs a) (hs b) (h1 a) (h1 b) (congrArg Subtype.val h))
  have notsub : ¬ (A ^ 3).val ⊆ (A ^ 2).val := fun h =>
    hne (Subtype.ext (Finset.Subset.antisymm (bb A (by decide)) h))
  obtain ⟨z, hz, hn⟩ := Finset.not_subset.mp notsub
  have dis (a b : T) : low a ≠ high b := by
    intro e
    have hz' : z ∈ (high b).val.val :=
      Finset.mem_sdiff.mpr ⟨hz, fun ht => hn (bb A (n := 1) (by decide) (by simpa only [pow_one] using hs b ht))⟩
    rw [← e] at hz'
    exact hn (Finset.mem_sdiff.mp hz').1
  let E : T ⊕ T ↪ a2 A := ⟨Sum.elim low high, by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hl h)
    · exact False.elim (dis a b h)
    · exact False.elim (dis b a h.symm)
    · exact congrArg Sum.inr (hh h)⟩
  have hc' : Fintype.card (T ⊕ T) = 8 := by simp [Fintype.card_sum, hc]
  exact ⟨((Fintype.equivFin _).trans (finCongr hc')).symm.toEmbedding.trans E⟩

/-- The equation B * {1, x} = {1, x}^3 has too few solutions for the image to contain three elements. -/
private lemma cf (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) : ∃ y, f (ab x) = ab y := by
  apply b3
  rintro ⟨a, b, ha, hb, ha1, hb1, hab⟩
  obtain ⟨E⟩ := cm ha hb ha1 hb1 hab
  let e := E.trans (b2 f (ab x)).symm.toEmbedding
  have hi (n : ℕ) : (f (ab x)) ^ (n + 1) = (f (ab x)) ^ n ↔
      (ab x) ^ (n + 1) = (ab x) ^ n := by
    simp only [← map_pow, f.injective.eq_iff]
  have hnon (hn : orderOf x = 3 ∨ orderOf x = 4)
      (A : a2 (ab x)) : A.val ≠ 1 := by
    intro h
    have hh := A.property
    rw [h, one_mul] at hh
    have hp : (ab x) ^ 2 = (ab x) ^ 1 := by
      apply Subtype.ext
      apply Finset.Subset.antisymm ?_ (bb _ (by decide))
      rw [pow_one]
      intro z hz
      rw [hh]
      exact bb _ (by decide) hz
    have := (ag x 1).mp hp
    omega
  by_cases h1 : x = 1
  · have hh : f (ab x) = 1 := by simp [h1, cd]
    exact ha1 (by simpa [hh] using ha)
  by_cases h2 : orderOf x = 2
  · have hp : (ab x) ^ 3 = (ab x) ^ 1 :=
      ((ag x 2).mpr (by omega)).trans ((ag x 1).mpr (by omega))
    have hb := aw e hp False (by simp)
    norm_num at hb
  by_cases h3 : orderOf x = 3
  · have hp : (ab x) ^ 3 = (ab x) ^ 2 := (ag x 2).mpr (by omega)
    have hb := aw e hp True (fun _ => hnon (Or.inl h3))
    norm_num at hb
  by_cases h4 : orderOf x = 4
  · have he : (f (ab x)) ^ 3 = (f (ab x)) ^ 4 := ((hi 3).mpr ((ag x 3).mpr (by omega))).symm
    have hn : (f (ab x)) ^ 2 ≠ (f (ab x)) ^ 3 := by
      intro hh
      have := (ag x 2).mp ((hi 2).mp hh.symm)
      omega
    obtain ⟨E'⟩ := cl ha hb ha1 hb1 hab he hn
    have hb := aw (E'.trans (b2 f (ab x)).symm.toEmbedding)
      (m := 3) rfl True (fun _ => hnon (Or.inr h4))
    norm_num at hb
  have hne : orderOf x ≠ 1 := by simpa [orderOf_eq_one_iff] using h1
  have hb := b5 e (by omega)
  omega

private noncomputable def aa (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) : H :=
  (cf f x).choose

private lemma ac (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    f (ab x) = ab (aa f x) := (cf f x).choose_spec

private lemma ax (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    aa f.symm (aa f x) = x := by
  apply ce
  rw [← ac, ← ac, MulEquiv.symm_apply_apply]

private noncomputable def b6 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : G ≃ H where
  toFun := aa f
  invFun := aa f.symm
  left_inv := ax f
  right_inv x := by simpa only [MulEquiv.symm_symm] using ax f.symm x

private lemma ao (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) :
    Function.Injective (aa f) := (b6 f).injective

private lemma al (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : aa f 1 = 1 := by
  apply ce
  simp only [← ac, cd, map_one]

private lemma aq (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    orderOf (aa f x) = orderOf x := by
  have h (n : ℕ) : (0 < orderOf (aa f x) ∧ orderOf (aa f x) ≤ n + 1) ↔
      (0 < orderOf x ∧ orderOf x ≤ n + 1) := by
    rw [← ag, ← ag, ← ac, ← map_pow, ← map_pow,
      f.injective.eq_iff]
  have hx := h (orderOf x - 1)
  have hy := h (orderOf (aa f x) - 1)
  omega

private lemma cg (a b z : G) (m n : ℕ) :
    z ∈ ((ab a) ^ m * (ab b) ^ n).val ↔ ∃ i ≤ m, ∃ j ≤ n, z = a ^ i * b ^ j := by
  simp only [ah, ad]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩

private lemma cb (x : G) (k : ℕ) :
    ab (x ^ (k + 1)) * (ab x) ^ k = (ab x) ^ (k + 1 + k) := by
  apply Subtype.ext
  ext z
  simp only [an, ad]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨k + 1 + i, by omega, by rw [pow_add, ← he]; simp⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i ≤ k
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i - (k + 1), by omega, by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (show k + 1 ≤ i by omega)]⟩

omit [DecidableEq G] in
private lemma a4 (x : G) {i j : ℕ}
    (hi : orderOf x = 0 ∨ i < orderOf x) (hj : orderOf x = 0 ∨ j < orderOf x)
    (h : x ^ i = x ^ j) : i = j := by
  by_cases hn : orderOf x = 0
  · exact (pow_inj_iff_of_orderOf_eq_zero hn).mp h
  · have he : i % orderOf x = j % orderOf x := pow_eq_pow_iff_modEq.mp h
    exact (Nat.mod_eq_of_lt (hi.resolve_left hn)).symm.trans <|
      he.trans (Nat.mod_eq_of_lt (hj.resolve_left hn))

/-- The least exponent representing the image of x ^ k is at most k. -/
private lemma b0 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G)
    (k : ℕ) (hk : orderOf x = 0 ∨ k < orderOf x) :
    ∃ j ≤ k, aa f (x ^ k) = (aa f x) ^ j := by
  cases k with
  | zero => exact ⟨0, le_rfl, by simp [al]⟩
  | succ k =>
    let y := aa f x
    let w := aa f (x ^ (k + 1))
    have hs : ab w * (ab y) ^ k = (ab y) ^ (k + 1 + k) := by
      simpa only [map_mul, map_pow, ac] using congrArg f (cb x k)
    have hw : w ∈ ((ab y) ^ (k + 1 + k)).val := by
      rw [← hs]
      exact as _ _ ((aj _ _).mpr (Or.inr rfl))
    obtain ⟨l, hl, hwl⟩ := (ad y w _).mp hw
    let j := l % orderOf y
    have hjl : j ≤ l := Nat.mod_le _ _
    have hwj : w = y ^ j := hwl.trans (pow_mod_orderOf _ _).symm
    refine ⟨j, ?_, hwj⟩
    by_contra! h
    have ht : y ^ (j - 1) ∈ ((ab y) ^ (k + 1 + k)).val :=
      (ad _ _ _).mpr ⟨j - 1, by omega, rfl⟩
    rw [← hs, hwj, an, ad, ad] at ht
    have hky : orderOf y = 0 ∨ k + 1 < orderOf y := by simpa [y, aq] using hk
    have hj : orderOf y = 0 ∨ j < orderOf y := by
      by_cases h0 : orderOf y = 0
      · exact Or.inl h0
      · exact Or.inr (Nat.mod_lt _ (by omega))
    rcases ht with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · have := a4 y (by omega : orderOf y = 0 ∨ j - 1 < orderOf y)
        (by omega : orderOf y = 0 ∨ i < orderOf y) he
      omega
    · have hpow : y ^ (i + 1) = 1 := by
        have he' : y ^ (j - 1) = y ^ j * y ^ i := (inv_mul_eq_iff_eq_mul).mp he
        apply mul_left_cancel (a := y ^ (j - 1))
        rw [mul_one, ← pow_add]
        have hsum : j - 1 + (i + 1) = j + i := by omega
        rw [hsum, pow_add]
        exact he'.symm
      have := a4 y (by omega : orderOf y = 0 ∨ i + 1 < orderOf y)
        (by omega : orderOf y = 0 ∨ 0 < orderOf y) (by simpa using hpow)
      omega

private lemma ar (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) (k : ℕ) :
    aa f (x ^ k) = (aa f x) ^ k := by
  let r := k % orderOf x
  have hr : orderOf x = 0 ∨ r < orderOf x := by
    by_cases h0 : orderOf x = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.mod_lt _ (by omega))
  have hxr : x ^ r = x ^ k := pow_mod_orderOf _ _
  have hyr : (aa f x) ^ r = (aa f x) ^ k := by
    simpa [r, aq] using pow_mod_orderOf (aa f x) k
  rw [← hxr, ← hyr]
  obtain ⟨j, hj, hgj⟩ := b0 f x r hr
  obtain ⟨i, hi, hgi⟩ := b0 f.symm (aa f x) j
    (by rw [aq]; omega)
  rw [← hgj, ax, ax] at hgi
  have hh := a4 x hr (by omega : orderOf x = 0 ∨ i < orderOf x) hgi
  have : j = r := by omega
  simpa [this] using hgj

private lemma bw (x : G) :
    (ab x) ^ 2 * ab x⁻¹ = ab (x ^ 2) * ab x⁻¹ := by
  apply Subtype.ext
  ext z
  rw [ak, ak]
  simp only [inv_inv, ad, aj]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩) <;> interval_cases i <;>
      simp_all [pow_two, mul_assoc, mul_eq_one_iff_eq_inv]
  · rintro ((h | h) | (h | h))
    · exact Or.inl ⟨0, by decide, by simpa using h⟩
    · exact Or.inl ⟨2, le_rfl, h⟩
    · exact Or.inr ⟨0, by decide, by simpa using h⟩
    · exact Or.inr ⟨2, le_rfl, h⟩

private lemma am (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    aa f x⁻¹ = (aa f x)⁻¹ := by
  by_cases h1 : x = 1
  · simp [h1, al]
  by_cases h2 : x⁻¹ = x
  · have hx : x ^ 2 = 1 := by simpa only [pow_two, h2] using inv_mul_cancel x
    have hy : (aa f x) ^ 2 = 1 := by rw [← ar, hx, al]
    rw [h2]
    exact (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hy))
  let y := aa f x
  let z := aa f x⁻¹
  have hi : (ab y) ^ 2 * ab z = ab (y ^ 2) * ab z := by
    simpa only [map_mul, map_pow, ac, ar] using congrArg f (bw x)
  have hm : y ∈ (ab (y ^ 2) * ab z).val := by
    rw [← hi]
    exact as _ _ ((ad _ _ _).mpr ⟨1, by decide, by simp⟩)
  rcases (ai ..).mp hm with h | h | h | h
  · exact False.elim (h1 (ao f (h.trans (al f).symm)))
  · have he : y = 1 := by
      apply mul_left_cancel (a := y)
      simpa [pow_two] using h.symm
    exact False.elim (h1 (ao f (he.trans (al f).symm)))
  · exact False.elim (h2 (ao f h.symm))
  · calc
      z = (y ^ 2)⁻¹ * y := (eq_inv_mul_iff_mul_eq).mpr h.symm
      _ = y⁻¹ := by group

private lemma a6 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) (n : ℤ) :
    aa f (x ^ n) = (aa f x) ^ n := by
  cases n with
  | ofNat n => simpa using ar f x n
  | negSucc n => simp [zpow_negSucc, am, ar]

private def lift (f : G ≃* H) : reducedPowerMonoid G ≃* reducedPowerMonoid H where
  toFun A := ⟨A.val.map f.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨1, one_mem A, map_one f⟩⟩
  invFun B := ⟨B.val.map f.symm.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨1, one_mem B, map_one f.symm⟩⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    simp
  right_inv B := by
    apply Subtype.ext
    ext x
    simp
  map_mul' A B := by
    apply Subtype.ext
    ext y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, ah]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_mul f a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul f a b⟩

private def af (t : G) (i : ℤ) (A : Finset G) : Finset G :=
  A.map (Equiv.mulRight (t ^ i)).toEmbedding

omit [DecidableEq G] in
private lemma au (t : G) (i : ℤ) (A : Finset G) (z : G) :
    z ∈ af t i A ↔ z * (t ^ i)⁻¹ ∈ A := by
  simp [af]

omit [DecidableEq G] in
private lemma a8 (t : G) (A : Finset G) : af t 0 A = A := by
  ext z; simp [au]

omit [DecidableEq G] in
private lemma a7 (t : G) (i : ℤ) (A B : Finset G) (h : A ⊆ B) :
    af t i A ⊆ af t i B := fun _ hz => (au ..).mpr (h ((au ..).mp hz))

omit [DecidableEq G] in
private lemma ba (t : G) (i : ℤ) (A : Finset G) (z : G) :
    z * t ∈ af t (i + 1) A ↔ z ∈ af t i A := by
  simp [au, zpow_add, mul_assoc]

private def a0 (t : G) (A : Finset G) : Prop :=
  ∀ i j : ℤ, -2 ≤ i → i ≤ 4 → -2 ≤ j → j ≤ 4 → i ≠ j →
    Disjoint (af t i A) (af t j A)

private lemma av (t : G) (ht : orderOf t = 0) (A : Finset G) :
    ∃ N : ℕ, ∀ n ≥ N, a0 (t ^ n) A := by
  classical
  have hinj : Function.Injective (fun k : ℤ => t ^ k) := by
    intro i j h
    have h' : i % (orderOf t : ℤ) = j % (orderOf t : ℤ) := zpow_eq_zpow_iff_modEq.mp h
    simpa [ht] using h'
  let D := A⁻¹ * A
  let S : Set ℤ := (fun k : ℤ => t ^ k) ⁻¹' (D : Set G)
  have hS : S.Finite := D.finite_toSet.preimage hinj.injOn
  let M := (hS.toFinset.image Int.natAbs).sup id
  refine ⟨M + 1, ?_⟩
  intro n hn i j _ _ _ _ hij
  rw [Finset.disjoint_left]
  intro z hi hj
  rw [af, Finset.mem_map] at hi hj
  obtain ⟨a, ha, hea⟩ := hi
  obtain ⟨b, hb, heb⟩ := hj
  have h : a * (t ^ n) ^ i = b * (t ^ n) ^ j := hea.trans heb.symm
  have hx : t ^ ((n : ℤ) * (i - j)) = a⁻¹ * b := by
    calc
      _ = (t ^ n) ^ i * ((t ^ n) ^ j)⁻¹ := by
        rw [Int.mul_sub, zpow_sub, zpow_mul, zpow_mul]
        simp
      _ = a⁻¹ * b := by
        have h' := congrArg (fun w => a⁻¹ * w * ((t ^ n) ^ j)⁻¹) h
        simpa [mul_assoc] using h'
  have hxS : (n : ℤ) * (i - j) ∈ S := by
    change t ^ ((n : ℤ) * (i - j)) ∈ D
    rw [hx]
    exact Finset.mem_mul.mpr ⟨a⁻¹, by simpa, b, hb, rfl⟩
  have hle : ((n : ℤ) * (i - j)).natAbs ≤ M :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨_, hS.mem_toFinset.mpr hxS, rfl⟩)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
  have hpos : 0 < (i - j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hij)
  have hn' := Nat.le_mul_of_pos_right n hpos
  omega

private def bu (t : G) (k : ℤ) (A U : Finset G) : Finset G :=
  af t k A ∪ af t (k + 1) U ∪ af t (k + 2) A

private def bk (t : G) (k : ℤ) (A : Finset G) : Finset G :=
  af t k A ∪ af t (k + 1) A ∪ af t (k + 2) A ∪ af t (k + 3) A

/-- Of the four consecutive translates on the right, layers k and k + 2 force full
occupancy in X. The layer k + 1 can contain any subset of the corresponding translate. -/
private lemma be (t : G) (k : ℤ) (hk : k = 0 ∨ k = -1)
    (A : Finset G) (ha : a0 t A) (X : reducedPowerMonoid G) :
    (X * ab t).val = bk t k A ↔
      ∃ U ⊆ A, X.val = bu t k A U := by
  have apart {i j : ℤ} {z : G} (hi : k - 1 ≤ i ∧ i ≤ k + 4)
      (hj : k - 1 ≤ j ∧ j ≤ k + 4) (hne : i ≠ j)
      (h : z ∈ af t i A) : z ∉ af t j A :=
    (Finset.disjoint_left.mp (ha i j (by omega) (by omega) (by omega) (by omega) hne)) h
  have step (i : ℤ) (z : G) : z * t⁻¹ ∈ af t i A ↔ z ∈ af t (i + 1) A := by
    rw [← ba t i A (z * t⁻¹)]
    simp
  have step' (i : ℤ) (z : G) (U : Finset G) :
      z * t⁻¹ ∈ af t i U ↔ z ∈ af t (i + 1) U := by
    rw [← ba t i U (z * t⁻¹)]
    simp
  have idx₁ : k + 1 + 1 = k + 2 := by omega
  have idx₂ : k + 2 + 1 = k + 3 := by omega
  have idx₃ : k + 3 + 1 = k + 4 := by omega
  constructor
  · intro he
    have sub (z : G) (hz : z ∈ X.val) :
        z ∈ af t k A ∨ z ∈ af t (k + 1) A ∨ z ∈ af t (k + 2) A ∨ z ∈ af t (k + 3) A := by
      have hm := as X (ab t) hz
      rw [he] at hm
      simp only [bk, Finset.mem_union] at hm
      tauto
    have sub' (z : G) (hz : z ∈ X.val) :
        z ∈ af t k A ∨ z ∈ af t (k + 1) A ∨ z ∈ af t (k + 2) A := by
      rcases sub z hz with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        have hh : z * t ∈ (X * ab t).val := (ak _ _ _).mpr (Or.inr (by simpa using hz))
        rw [he] at hh
        have hh' : z * t ∈ af t (k + 4) A := by simpa [idx₃] using (ba t (k + 3) A z).mpr h
        simp only [bk, Finset.mem_union] at hh
        rcases hh with ((h' | h') | h') | h' <;>
          exact apart (by omega) (by omega) (by omega) hh' h'
    have force0 (z : G) (hz : z ∈ af t k A) : z ∈ X.val := by
      have hm : z ∈ (X * ab t).val := by rw [he]; simp [bk, hz]
      rcases (ak _ _ _).mp hm with h | h
      · exact h
      · exfalso
        have hh := sub' _ h
        rw [step, step, step, idx₁, idx₂] at hh
        rcases hh with h' | h' | h' <;> exact apart (by omega) (by omega) (by omega) hz h'
    have force2 (z : G) (hz : z ∈ af t (k + 2) A) : z ∈ X.val := by
      have hz' : z * t ∈ af t (k + 3) A := by simpa [idx₂] using (ba t (k + 2) A z).mpr hz
      have hm : z * t ∈ (X * ab t).val := by rw [he]; simp [bk, hz']
      rcases (ak _ _ _).mp hm with h | h
      · exfalso
        rcases sub' _ h with h' | h' | h' <;> exact apart (by omega) (by omega) (by omega) hz' h'
      · simpa using h
    let U := A.filter (fun a => a * t ^ (k + 1) ∈ X.val)
    refine ⟨U, Finset.filter_subset _ _, ?_⟩
    have hu (z : G) : z ∈ af t (k + 1) U ↔ z ∈ af t (k + 1) A ∧ z ∈ X.val := by
      simp [U, au, mul_assoc]
    ext z
    simp only [bu, Finset.mem_union, hu]
    constructor
    · intro hz
      rcases sub' z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h, hz⟩)
      · exact Or.inr h
    · rintro ((h | ⟨_, h⟩) | h)
      · exact force0 z h
      · exact h
      · exact force2 z h
  · rintro ⟨U, hU, hX⟩
    ext z
    simp only [ak, hX, bu, bk, Finset.mem_union, step, step', idx₁, idx₂]
    have h1 : z ∈ af t (k + 1) U → z ∈ af t (k + 1) A := fun hz => a7 _ _ _ _ hU hz
    have h2 : z ∈ af t (k + 2) U → z ∈ af t (k + 2) A := fun hz => a7 _ _ _ _ hU hz
    tauto

private lemma cn (t : G) {k : ℤ} (hk : k = 0 ∨ k = -1) {A U V : Finset G}
    (ha : a0 t A) (hU : U ⊆ A) (hV : V ⊆ A) (h : bu t k A U = bu t k A V) :
    U = V := by
  ext z
  by_cases hz : z ∈ A
  · let w := z * t ^ (k + 1)
    have hm : w ∈ af t (k + 1) A := by simpa [w, au] using hz
    have d0 : w ∉ af t k A := Finset.disjoint_left.mp
      (ha (k + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)) hm
    have d2 : w ∉ af t (k + 2) A := Finset.disjoint_left.mp
      (ha (k + 1) (k + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) hm
    have he : w ∈ bu t k A U ↔ w ∈ bu t k A V := by rw [h]
    simpa [bu, d0, d2, w, au] using he
  · exact ⟨fun h => (hz (hU h)).elim, fun h => (hz (hV h)).elim⟩

private lemma b7 (t : G) (A : reducedPowerMonoid G) :
    (A * ab t ^ 3).val = bk t 0 A.val := by
  ext z
  simp only [bk, a8, zero_add]
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, ← mul_assoc, ak]
  simp only [show (2 : ℕ) = 1 + 1 by decide, pow_succ, ← mul_assoc, ak]
  simp only [mul_assoc, ← pow_two]
  have he : (t ^ 2)⁻¹ * t⁻¹ = t⁻¹ * (t ^ 2)⁻¹ := by group
  simp [au, zpow_ofNat, pow_succ t 2, he]
  tauto

private lemma b1 (t : G) (A : reducedPowerMonoid G) :
    (A * ab t⁻¹ * ab t ^ 2).val = bk t (-1) A.val := by
  ext z
  simp only [bk, show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide,
    show (-1 : ℤ) + 3 = 2 by decide, a8, pow_two, ← mul_assoc, ak,
    inv_inv]
  simp [au, pow_two, mul_assoc]
  tauto

private def bl (p q : reducedPowerMonoid G) :=
  {X : reducedPowerMonoid G // X * p=q}

private def cj (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (p q : reducedPowerMonoid G) : bl p q ≃ bl (f p) (f q) where
  toFun X := ⟨f X.val, by rw [← map_mul, X.property]⟩
  invFun X := ⟨f.symm X.val, f.injective (by simpa [map_mul] using X.property)⟩
  left_inv X := Subtype.ext (f.symm_apply_apply X.val)
  right_inv X := Subtype.ext (f.apply_symm_apply X.val)

private noncomputable def ch (t : G) (A : reducedPowerMonoid G) (ha : a0 t A.val) :
    ↥A.val.powerset ≃ bl (ab t) (A * ab t ^ 3) := by
  let F : ↥A.val.powerset → bl (ab t) (A * ab t ^ 3) := fun U =>
    let X : reducedPowerMonoid G := ⟨bu t 0 A.val U.val, by
      change 1 ∈ bu t 0 A.val U.val
      simp [bu, a8, one_mem A]⟩
    ⟨X, Subtype.ext ((be t 0 (Or.inl rfl) A.val ha X).mpr
       ⟨U.val, Finset.mem_powerset.mp U.property, rfl⟩ |>.trans (b7 t A).symm)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro U V h
    apply Subtype.ext
    exact cn t (Or.inl rfl) ha (Finset.mem_powerset.mp U.property)
      (Finset.mem_powerset.mp V.property) (congrArg (fun X => X.val.val) h)
  · intro X
    have hx : (X.val * ab t).val = bk t 0 A.val := by rw [X.property, b7]
    obtain ⟨U, hU, he⟩ := (be t 0 (Or.inl rfl) A.val ha X.val).mp hx
    exact ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Subtype.ext (Subtype.ext he.symm)⟩

/-- The fiber over four consecutive translates is in bijection with the powerset of A. -/
private lemma bf (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (a : G) (ha : orderOf a = 0) (A : reducedPowerMonoid G) :
    (f A).val.card = A.val.card := by
  let b := aa f a
  obtain ⟨M, hM⟩ := av a ha A.val
  obtain ⟨N, hN⟩ := av b (by simpa only [b, aq] using ha) (f A).val
  let n := max M N
  have h1 := ch (a ^ n) A (hM n (le_max_left ..))
  have h2 := ch (b ^ n) (f A) (hN n (le_max_right ..))
  have hm := cj f (ab (a ^ n)) (A * ab (a ^ n) ^ 3)
  rw [map_mul, map_pow, ac, ar] at hm
  have hc := Fintype.card_congr ((h1.trans hm).trans h2.symm)
  simp only [Fintype.card_coe, Finset.card_powerset] at hc
  exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm

private lemma bm (t : G) {k : ℤ} (hk : k = 0 ∨ k = -1) {A U : Finset G}
    (ha : a0 t A) (hu : U ⊆ A) :
    (bu t k A U).card = 2 * A.card + U.card := by
  have hh (i j : ℤ) (hi : k ≤ i ∧ i ≤ k + 2) (hj : k ≤ j ∧ j ≤ k + 2) (hne : i ≠ j) :
      Disjoint (af t i A) (af t j A) :=
    ha i j (by omega) (by omega) (by omega) (by omega) hne
  have h01 := (hh k (k + 1) (by omega) (by omega) (by omega)).mono_right (a7 _ _ _ _ hu)
  have h12 := (hh (k + 1) (k + 2) (by omega) (by omega) (by omega)).mono_left (a7 _ _ _ _ hu)
  have h02 := hh k (k + 2) (by omega) (by omega) (by omega)
  rw [bu, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    Finset.card_union_of_disjoint h01]
  simp only [af, Finset.card_map]
  omega

private lemma bn (t : G) {A U : Finset G} (hA : 1 ∈ A) (ha : a0 t A) :
    1 ∈ bu t (-1) A U ↔ 1 ∈ U := by
  have hh : 1 ∈ af t 0 A := by simpa [a8] using hA
  have h0 : (1 : G) ∉ af t (-1) A :=
    Finset.disjoint_left.mp (ha 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)) hh
  have h2 : (1 : G) ∉ af t 1 A :=
    Finset.disjoint_left.mp (ha 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)) hh
  simp [bu, show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide, a8, h0, h2]

private lemma bv (t z : G) (k : ℤ) (A U X : reducedPowerMonoid G)
    (hX : X.val = bu t k A.val U.val) :
    (ab z * X).val = bu t k (ab z * A).val (ab z * U).val := by
  ext w
  simp only [an, hX, bu, Finset.mem_union, au, mul_assoc]
  tauto

private lemma bc (z r : G) (hz : z ≠ 1) (hr : r ≠ 1) :
    (ab z * ab r).val.card < 4 ↔ r = z ∨ r = z⁻¹ := by
  have hval : (ab z * ab r).val = {1, z, r, z * r} := by
    ext u
    simp only [ai, Finset.mem_insert, Finset.mem_singleton]
  rw [hval]
  by_cases h : r = z
  · simp only [h, Finset.insert_idem, true_or, iff_true]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le z ({z * z} : Finset G)
      simp only [Finset.card_singleton] at this
      omega)
  by_cases hh : r = z⁻¹
  · simp only [hh, mul_inv_cancel, or_true, iff_true]
    rw [show ({1, z, z⁻¹, 1} : Finset G) = {z, z⁻¹, 1} by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    have h' := Finset.card_insert_le z ({z⁻¹, 1} : Finset G)
    have h'' := Finset.card_insert_le z⁻¹ ({1} : Finset G)
    simp only [Finset.card_singleton] at h''
    omega
  have hzr : z * r ≠ 1 := fun he => hh (eq_inv_of_mul_eq_one_right he)
  have hzne : z ≠ z * r := by simpa using hr
  have hrne : r ≠ z * r := by simpa using hz
  have h1 : (1 : G) ∉ ({z, r, z * r} : Finset G) := by
    simp [Ne.symm hz, Ne.symm hr, Ne.symm hzr]
  have h2 : z ∉ ({r, z * r} : Finset G) := by simp [Ne.symm h, hzne]
  have h3 : r ∉ ({z * r} : Finset G) := by simp [hrne]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]
  simp [h, hh]

private lemma b8 (A : reducedPowerMonoid G) (hA : A.val.card = 2) :
    ∃ r : G, r ≠ 1 ∧ A = ab r := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hA
  have h := one_mem A
  rw [he] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨y, hxy.symm, Subtype.ext he⟩
  · exact ⟨x, hxy, Subtype.ext (he.trans (Finset.pair_comm ..))⟩

omit [DecidableEq G] in
private lemma bq (t : G) {B C : Finset G}
    (h : B ⊆ C) (sep : a0 t C) : a0 t B :=
  fun i j hi hi' hj hj' hn => (sep i j hi hi' hj hj' hn).mono
    (a7 _ _ _ _ h) (a7 _ _ _ _ h)

/-- A two-element middle slice has a collision under left multiplication by {1, z}
exactly when its other element is z or its inverse. -/
private lemma ci (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (a : G) (ha : orderOf a = 0) (A : reducedPowerMonoid G) (z : G)
    (hz : z ∈ A.val ∨ z⁻¹ ∈ A.val) :
    aa f z ∈ (f A).val ∨ (aa f z)⁻¹ ∈ (f A).val := by
  by_cases hz1 : z = 1
  · exact Or.inl (by simpa [hz1, al] using one_mem (f A))
  let b := aa f a
  let w := aa f z
  have hw1 : w ≠ 1 := fun h => hz1 (ao f (h.trans (al f).symm))
  obtain ⟨M, hM⟩ := av a ha (ab z * A).val
  obtain ⟨N, hN⟩ := av b (by simpa only [b, aq] using ha) (ab w * f A).val
  let n := max M N
  let t := a ^ n
  let s := b ^ n
  have sepG := hM n (le_max_left ..)
  have sepH := hN n (le_max_right ..)
  have sepA := bq t (fun _ => a5 (ab z) A) sepG
  have sepB := bq s (fun _ => a5 (ab w) (f A)) sepH
  obtain ⟨r, hr, hr1, hr'⟩ : ∃ r ∈ A.val, r ≠ 1 ∧ (r = z ∨ r = z⁻¹) := by
    rcases hz with h | h
    · exact ⟨z, h, hz1, Or.inl rfl⟩
    · exact ⟨z⁻¹, h, by simpa using hz1, Or.inr rfl⟩
  let U := ab r
  have hU : U.val ⊆ A.val := by
    intro x hx
    rcases (aj _ _).mp hx with rfl | rfl
    · exact one_mem A
    · exact hr
  let X : reducedPowerMonoid G := ⟨bu t (-1) A.val U.val,
    (bn t (one_mem A) sepA).mpr (one_mem U)⟩
  have hX : X * ab t = A * ab t⁻¹ * ab t ^ 2 :=
    Subtype.ext (((be t (-1) (Or.inr rfl) A.val sepA X).mpr ⟨U.val, hU, rfl⟩).trans
      (b1 t A).symm)
  have hY : f X * ab s = f A * ab s⁻¹ * ab s ^ 2 := by
    simpa only [map_mul, map_pow, ac, am, t, s, b, ar] using congrArg f hX
  have hY' : (f X * ab s).val = bk s (-1) (f A).val := by
    rw [hY, b1]
  obtain ⟨V, hV, hV'⟩ := (be s (-1) (Or.inr rfl) (f A).val sepB (f X)).mp hY'
  let W : reducedPowerMonoid H := ⟨V, (bn s (one_mem (f A)) sepB).mp
    (hV' ▸ one_mem (f X))⟩
  have cA := bf f a ha A
  have cX := bf f a ha X
  have cU : U.val.card = 2 := Finset.card_pair hr1.symm
  have cY : V.card = 2 := by
    rw [hV', bm s (Or.inr rfl) sepB hV] at cX
    change _ = (bu t (-1) A.val U.val).card at cX
    rw [bm t (Or.inr rfl) sepA hU] at cX
    omega
  have cPA : (ab w * f A).val.card = (ab z * A).val.card := by
    simpa only [map_mul, ac] using bf f a ha (ab z * A)
  have cPX : (ab w * f X).val.card = (ab z * X).val.card := by
    simpa only [map_mul, ac] using bf f a ha (ab z * X)
  have hmU : (ab z * U).val ⊆ (ab z * A).val := by
    intro u hu
    simp only [an] at *
    exact hu.imp (fun h => hU h) (fun h => hU h)
  have hmV : (ab w * W).val ⊆ (ab w * f A).val := by
    intro u hu
    simp only [an] at *
    exact hu.imp (fun h => hV h) (fun h => hV h)
  rw [bv t z (-1) A U X rfl, bm t (Or.inr rfl) sepG hmU,
    bv s w (-1) (f A) W (f X) hV', bm s (Or.inr rfl) sepH hmV] at cPX
  have he : (ab w * W).val.card < 4 := by
    have hc := (bc z r hz1 hr1).mpr hr'
    change (ab z * U).val.card < 4 at hc
    omega
  obtain ⟨q, hq1, hq⟩ := b8 W cY
  rw [hq, bc w q hw1 hq1] at he
  have hqV : q ∈ V := by
    change q ∈ W.val
    rw [hq, aj]
    exact Or.inr rfl
  rcases he with rfl | rfl
  · exact Or.inl (hV hqV)
  · exact Or.inr (hV hqV)

private lemma bg (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) (n : ℤ) : aa f (x ^ n * x) = aa f (x ^ n) * aa f x := by
  rw [← zpow_add_one, a6, a6, zpow_add_one]

private lemma bd (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) (n : ℤ) : aa f (x * x ^ n) = aa f x * aa f (x ^ n) := by
  rw [← zpow_one_add, a6, a6, zpow_one_add]

private lemma ap (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x y : G) (hm : aa f (x * y) ∈ (ab (aa f x) * ab (aa f y)).val) :
    aa f (x * y) = aa f x * aa f y := by
  rcases (ai ..).mp hm with h | h | h | h
  · have he : x * y = 1 := ao f (h.trans (al f).symm)
    have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right he
    simp [hy, am, al]
  · have he : x * y = x := ao f h
    have hy : y = 1 := by simpa using he
    simp [hy, al]
  · have he : x * y = y := ao f h
    have hx : x = 1 := by simpa using he
    simp [hx, al]
  · exact h

private lemma br (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (u : G) (hu : orderOf u = 0) (x y : G) :
    aa f (x * y) = aa f x * aa f y ∨
      aa f (x * y) = (aa f x * aa f y)⁻¹ := by
  have bad (hn : (x * y)⁻¹ = 1 ∨ (x * y)⁻¹ = x ∨ (x * y)⁻¹ = y) :
      aa f (x * y) = aa f x * aa f y := by
    rcases hn with h | h | h
    · have hh : x * y = 1 := by simpa only [inv_eq_one] using h
      have hh' := eq_inv_of_mul_eq_one_right hh
      simp [hh',am, al]
    · have hh : y = x ^ (-2 : ℤ) := calc
        y = x⁻¹ * (x * y) := by simp
        _ = x⁻¹ * x⁻¹ := congrArg (fun q => x⁻¹ * q) (by simpa only [inv_inv] using congrArg Inv.inv h)
        _ = _ := by group
      rw [hh, bd]
    · have hh : x = y ^ (-2 : ℤ) := calc
        x = (x * y) * y⁻¹ := by simp
        _ = y⁻¹ * y⁻¹ := congrArg (fun q => q * y⁻¹) (by simpa only [inv_inv] using congrArg Inv.inv h)
        _ = _ := by group
      rw [hh, bg]
  have hm := ci f u hu (ab x * ab y) (x * y)
    (Or.inl ((ai ..).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [map_mul, ac, ac] at hm
  rcases hm with hm | hm
  · exact Or.inl (ap f x y hm)
  · simp only [ai, ← am, ← al f, (ao f).eq_iff] at hm
    rcases hm with h | h | h | h
    · exact Or.inl (bad (Or.inl h))
    · exact Or.inl (bad (Or.inr (Or.inl h)))
    · exact Or.inl (bad (Or.inr (Or.inr h)))
    · exact Or.inr (by rw [← h, am, inv_inv])

private lemma b4 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (u : G) (hu : orderOf u = 0) (x y : G) :
    aa f (x * y) = aa f x * aa f y := by
  let a := aa f x
  let b := aa f y
  let c := aa f (x * y)
  change c = a * b
  by_contra h
  have hc : c = (a * b)⁻¹ := (br f u hu x y).resolve_left h
  have hca : c * a = b⁻¹ := by rw [hc]; group
  have hxyx : (x * y) * x = y ∨ (x * y) * x = y⁻¹ := by
    have hh := br f u hu (x * y) x
    change aa f ((x * y) * x) = c * a ∨ aa f ((x * y) * x) = (c * a)⁻¹ at hh
    rw [hca, inv_inv, ← am f y] at hh
    exact hh.elim (fun e => Or.inr (ao f e)) (fun e => Or.inl (ao f e))
  have hxyx' : (x * y) * x = y := hxyx.resolve_right (fun hh => by
    have he : (x * y) ^ 2 = 1 := by rw [pow_two, ← mul_assoc, hh]; simp
    have hcc : c ^ 2 = 1 := by change (aa f (x * y)) ^ 2 = 1; rw [← ar, he, al]
    exact h (by rw [← inv_inv (a * b), ← hc]; exact eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hcc)))
  have hf : ab (x * y) * ab x = ab x * ab y := by
    apply Subtype.ext
    ext z
    simp only [ai, hxyx']
    tauto
  have he : ab c * ab a = ab a * ab b := by
    simpa only [map_mul, ac, a, b, c] using congrArg f hf
  have hm : c ∈ (ab a * ab b).val := by
    rw [← he]
    exact (ai ..).mpr (Or.inr (Or.inl rfl))
  exact h (ap f x y hm)

/-- The equal powers identify the two boundary points missing from the two shifted grids. -/
private lemma bs (x y : G) (r s : ℕ) (hr : 0 < r)
    (hrs : x ^ r = y ^ s) :
    (ab x) ^ (r - 1) * ab (x * y) * (ab y) ^ s = (ab x) ^ r * (ab y) ^ (s + 1) := by
  have hindex (i j : ℕ) :
      x ^ i * (x * y) * y ^ j = x ^ (i + 1) * y ^ (j + 1) := by simp only [pow_succ x, pow_succ' y, mul_assoc]
  apply Subtype.ext
  ext z
  simp only [ah, ad, aj]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, h, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    rcases h with rfl | rfl
    · exact ⟨_, ⟨i, by omega, rfl⟩, _, ⟨j, by omega, rfl⟩, by simp⟩
    · exact ⟨_, ⟨i + 1, by omega, rfl⟩, _, ⟨j + 1, by omega, rfl⟩, (hindex i j).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have aux (i j : ℕ) (hi : i ≤ r - 1) (hj : j ≤ s) :
        ∃ a, (∃ b, (∃ l ≤ r - 1, b = x ^ l) ∧ ∃ c, (c = 1 ∨ c = x * y) ∧ b * c=a) ∧
          ∃ b, (∃ l ≤ s, b = y ^ l) ∧ a * b=x ^ i * y ^ j :=
      ⟨_, ⟨x ^ i, ⟨i, hi, rfl⟩, 1, Or.inl rfl, rfl⟩, _, ⟨j, hj, rfl⟩, by simp⟩
    by_cases h : i < r ∧ j ≤ s
    · exact aux i j (by omega) h.2
    by_cases h' : 0 < i ∧ 0 < j
    · refine ⟨_, ⟨x ^ (i - 1), ⟨i - 1, by omega, rfl⟩, x * y, Or.inr rfl, rfl⟩, _, ⟨j - 1, by omega, rfl⟩,?_⟩
      rw [hindex, Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ j)]
    by_cases hj0 : j = 0
    · have hir : i = r := by omega
      simpa [hir, hj0, hrs] using aux 0 s (by omega) le_rfl
    · have hi0 : i = 0 := by omega
      have hjs : j = s + 1 := by omega
      refine ⟨_, ⟨x ^ (r - 1), ⟨r - 1, le_rfl, rfl⟩, x * y, Or.inr rfl, rfl⟩, _, ⟨0, by omega, rfl⟩,?_⟩
      rw [hindex, Nat.sub_add_cancel (by omega : 1 ≤ r), zero_add, hi0, hjs, hrs]
      simp [pow_succ]

private lemma bh (y z : G) (hn : 0 < orderOf y) :
    z ∈ ((ab y) ^ (orderOf y)).val ↔ z ∈ Subgroup.zpowers y := by
  rw [ad, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    have hmod : 0 ≤ i % (orderOf y : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hn))
    have hlt : i % (orderOf y : ℤ) < orderOf y :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hn)
    refine ⟨(i % (orderOf y : ℤ)).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod]
    apply zpow_eq_zpow_iff_modEq.mpr
    show i % _ = (i % _) % _
    simp

private lemma ck (y : G) (hn : 0 < orderOf y) (u v : G)
    (h : u⁻¹ * v ∈ Subgroup.zpowers y) :
    ab u * (ab y) ^ (orderOf y) = ab v * (ab y) ^ (orderOf y) := by
  apply Subtype.ext
  ext z
  simp only [an, bh _ _ hn]
  have hh : u⁻¹ * z ∈ Subgroup.zpowers y ↔ v⁻¹ * z ∈ Subgroup.zpowers y := by
    constructor
    · intro h'
      have hm := (Subgroup.zpowers y).mul_mem ((Subgroup.zpowers y).inv_mem h) h'
      simpa [mul_assoc] using hm
    · intro h'
      have hm := (Subgroup.zpowers y).mul_mem h h'
      simpa [mul_assoc] using hm
  rw [hh]

private lemma ay (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G) :
    aa f x ∈ Subgroup.zpowers (aa f y) ↔ x ∈ Subgroup.zpowers y := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, ao f (by rw [a6]; exact h)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, (a6 f y n).symm⟩

private lemma bi (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (h : aa f (x * y) ≠ aa f x * aa f y) :
    x ∉ Subgroup.zpowers y ∧ y ∉ Subgroup.zpowers x := by
  constructor
  · rintro ⟨n, hn⟩
    exact h (by rw [← hn, bg])
  · rintro ⟨n, hn⟩
    exact h (by rw [← hn, bd])

omit [DecidableEq G] in
private lemma ae (x : G) (n : ℕ) : x ^ n ∈ Subgroup.zpowers x :=
  (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) n

/-- Saturating on the right by the finite cyclic subgroup of y fixes the first exponent. -/
private lemma bo (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hy : 0 < orderOf y) (r s : ℕ) (hr : 0 < r) (hrs : x ^ r = y ^ s)
    (hmin : ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i)
    (hne : aa f (x * y) ≠ aa f x * aa f y) :
    ∃ j : ℕ, 2 ≤ j ∧ j < orderOf y ∧ aa f (x * y) = aa f x * (aa f y) ^ j := by
  let a := aa f x
  let b := aa f y
  let c := aa f (x * y)
  have hb : 0 < orderOf b := by rwa [show orderOf b = orderOf y from aq f y]
  have nc := bi f x y hne
  have hra : 2 ≤ r := by
    by_contra! h
    have : r = 1 := by omega
    rw [this, pow_one] at hrs
    exact nc.1 (hrs ▸ ae y s)
  have he : (ab a) ^ (r - 1) * ab c * (ab b) ^ s = (ab a) ^ r * (ab b) ^ (s + 1) := by
    simpa only [map_mul, map_pow, ac, a, b, c] using congrArg f (bs x y r s hr hrs)
  have hm : c ∈ ((ab a) ^ r * (ab b) ^ (s + 1)).val := by
    rw [← he]
    exact as _ _ (a5 _ _ ((aj _ _).mpr (Or.inr rfl)))
  obtain ⟨i, hi, j, hj, hc⟩ := (cg a b c r (s + 1)).mp hm
  have hcyc : c ∉ Subgroup.zpowers b := by
    intro hh
    have hh' := (ay f (x * y) y).mp hh
    apply nc.1
    have := (Subgroup.zpowers y).mul_mem hh' ((Subgroup.zpowers y).inv_mem (Subgroup.mem_zpowers y))
    simpa [mul_assoc] using this
  have hip : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    apply hcyc
    rw [hc, this, pow_zero, one_mul]
    exact ae b j
  have hsat : ab (a ^ i) * (ab b) ^ (orderOf b) = ab c * (ab b) ^ (orderOf b) :=
    ck b hb (a ^ i) c (by simp only [hc, inv_mul_cancel_left]; exact ae b j)
  have hsat' : ab (x ^ i) * (ab y) ^ (orderOf y) = ab (x * y) * (ab y) ^ (orderOf y) := by
    apply f.injective
    simpa only [map_mul, map_pow, ac, ar, aq, a, b, c] using hsat
  have hxi : x ^ i ∈ (ab (x * y) * (ab y) ^ (orderOf y)).val := by
    rw [← hsat']
    exact as _ _ ((aj _ _).mpr (Or.inr rfl))
  rw [an, bh _ _ hy, bh _ _ hy] at hxi
  have hi' : i = 1 := by
    rcases hxi with h | h
    · have hai := (ay f (x ^ i) y).mpr h
      rw [ar] at hai
      exact False.elim (hcyc (hc ▸ (Subgroup.zpowers b).mul_mem hai (ae b j)))
    · have h' := (Subgroup.zpowers y).mul_mem (Subgroup.mem_zpowers y) h
      have heq : y * ((x * y)⁻¹ * x ^ i) = x ^ (i - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hip, Nat.succ_eq_add_one, pow_succ']
        group
        rfl
      rw [heq] at h'
      by_contra hn
      have := hmin (i - 1) (by omega) h'
      omega
  let k := j % orderOf b
  have hk : k < orderOf b := Nat.mod_lt _ hb
  have hck : c = a * b ^ k := by rw [hc, hi', pow_one, pow_mod_orderOf]
  have hk0 : k ≠ 0 := fun h => by
    have hc' : c = a := by simp [hck, h]
    have hh := ao f hc'
    have hy1 : y = 1 := by simpa using hh
    exact nc.2 (hy1 ▸ (Subgroup.zpowers x).one_mem)
  have hk1 : k ≠ 1 := fun h => hne (by simpa only [h, pow_one] using hck)
  exact ⟨k, by omega, by simpa only [b, aq] using hk, hck⟩

omit [DecidableEq G] in
private lemma b9 (x y : G) (hx : 0 < orderOf x) :
    ∃ r : ℕ, 0 < r ∧ x ^ r ∈ Subgroup.zpowers y ∧
      ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i := by
  classical
  have he : ∃ r : ℕ, 0 < r ∧ x ^ r ∈ Subgroup.zpowers y :=
    ⟨orderOf x, hx, by rw [pow_orderOf_eq_one]; exact (Subgroup.zpowers y).one_mem⟩
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun i hi hm => Nat.find_min' he ⟨hi, hm⟩⟩

private lemma bp (y : G) (hy : 0 < orderOf y) {z : G}
    (hz : z ∈ Subgroup.zpowers y) :
    ∃ s : ℕ, 0 < s ∧ s ≤ orderOf y ∧ z = y ^ s := by
  obtain ⟨s, hs, he⟩ := (ad y z _).mp ((bh y z hy).mpr hz)
  by_cases h : s = 0
  · exact ⟨orderOf y, hy, le_rfl, by simp [he, h]⟩
  · exact ⟨s, by omega, hs, he⟩

private lemma cc (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : aa f (x * y) ≠ aa f x * aa f y) :
    ∃ j : ℕ, 2 ≤ j ∧ j < orderOf y ∧ aa f (x * y) = aa f x * (aa f y) ^ j := by
  obtain ⟨r, hr, hm, hmin⟩ := b9 x y hx
  obtain ⟨s, hs₀, hs, he⟩ := bp y hy hm
  exact bo f x y hy r s hr he hmin hne

private lemma az
    (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : aa f (x * y) ≠ aa f x * aa f y) :
    ∃ r : ℕ, 2 ≤ r ∧ x ^ r = (y ^ 2)⁻¹ ∧
      ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i := by
  let a := aa f x
  let b := aa f y
  let c := aa f (x * y)
  have hb : orderOf b = orderOf y := aq f y
  have nc := bi f x y hne
  have hnei : aa f (y⁻¹ * x⁻¹) ≠ aa f y⁻¹ * aa f x⁻¹ := by
    rw [← mul_inv_rev, am, am, am, ← mul_inv_rev]
    exact fun hh => hne (inv_injective hh)
  obtain ⟨l, hl, hl',he⟩ := cc f y⁻¹ x⁻¹
    (by simpa only [orderOf_inv]) (by simpa only [orderOf_inv]) hnei
  have hcab : c = a ^ l * b := by
    have hh : c⁻¹ = (a ^ l * b)⁻¹ := by
      simpa only [← mul_inv_rev, am, inv_pow, a, b, c] using he
    exact inv_injective hh
  have hlx : l < orderOf x := by simpa only [orderOf_inv] using hl'
  obtain ⟨r, hr, hm, hmin⟩ := b9 x y hx
  obtain ⟨s, hs₀, hs, hrs⟩ := bp y hy hm
  obtain ⟨j, hj, hj',hc⟩ := bo f x y hy r s hr hrs hmin hne
  have hx_y : x ^ (l - 1) = y ^ (j - 1) := by
    apply ao f
    simp only [ar]
    have heq : a * b ^ j = a ^ l * b := hc.symm.trans hcab
    change a ^ (l - 1) = b ^ (j - 1)
    have hl1 : a ^ l = a * a ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
    have hj1 : b ^ j = b ^ (j - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    have hh := congrArg (fun w => (a⁻¹ * w) * b⁻¹) heq.symm
    simpa [hl1, hj1,← mul_assoc, inv_mul_cancel_left] using hh
  have hrl : r ≤ l - 1 := hmin _ (by omega) (hx_y ▸ ae y _)
  have hsn : s ≤ orderOf y - 2 := by
    by_contra! hh
    have hcases : s = orderOf y ∨ s + 1 = orderOf y := by omega
    rcases hcases with h | h
    · have hf : x ^ r = 1 := by rw [hrs, h, pow_orderOf_eq_one]
      have := Nat.le_of_dvd hr (orderOf_dvd_of_pow_eq_one hf)
      omega
    · have hyi : y ^ s = y⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, h, pow_orderOf_eq_one]
      apply nc.2
      rw [hyi] at hrs
      simpa using (Subgroup.zpowers x).inv_mem (hrs ▸ ae x r :
        y⁻¹ ∈ Subgroup.zpowers x)
  have hr2 : 2 ≤ r := by
    by_contra! h
    have : r = 1 := by omega
    rw [this, pow_one] at hrs
    exact nc.1 (hrs ▸ ae y s)
  have grid : (ab a) ^ (r - 1) * ab c * (ab b) ^ s = (ab a) ^ r * (ab b) ^ (s + 1) := by
    simpa only [map_mul, map_pow, ac, a, b, c] using congrArg f (bs x y r s hr hrs)
  have constrain (k : ℕ) (hk : k ≤ s) : ∃ q ≤ s + 1, b ^ (j + k) = b ^ q := by
    have hp : a * b ^ (j + k) ∈ ((ab a) ^ r * (ab b) ^ (s + 1)).val := by
      rw [← grid, pow_add, ← mul_assoc, ← hc]
      exact (ah _ _ _).mpr
        ⟨c, a5 _ _ ((aj _ _).mpr (Or.inr rfl)), b ^ k,
          (ad _ _ _).mpr ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨i, hi, q, hq, heq⟩ := (cg a b _ r (s + 1)).mp hp
    have hi1 : i = 1 := by
      have hmem : a⁻¹ * a ^ i ∈ Subgroup.zpowers b := by
        have h' : a⁻¹ * a ^ i = b ^ (j + k) * (b ^ q)⁻¹ := by
          have hh := congrArg (fun w => (a⁻¹ * w) * (b ^ q)⁻¹) heq.symm
          simpa [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] using hh
        rw [h']
        exact (Subgroup.zpowers b).mul_mem (ae b _)
          ((Subgroup.zpowers b).inv_mem (ae b _))
      by_cases h0 : i = 0
      · rw [h0, pow_zero, mul_one] at hmem
        exact False.elim (nc.1 ((ay f x y).mp (by
          simpa using (Subgroup.zpowers b).inv_mem hmem)))
      · have hp' : a⁻¹ * a ^ i = a ^ (i - 1) := by
          conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < i), Nat.succ_eq_add_one, pow_succ']
          simp
        rw [hp'] at hmem
        have hp'' : x ^ (i - 1) ∈ Subgroup.zpowers y :=
          (ay f (x ^ (i - 1)) y).mp (by simpa only [ar] using hmem)
        by_contra hh
        have := hmin (i - 1) (by omega) hp''
        omega
    exact ⟨q, hq, mul_left_cancel (by simpa only [hi1, pow_one] using heq)⟩
  have hjwrap : orderOf y ≤ j + s := by
    by_contra! hh
    obtain ⟨q, hq, hqq⟩ := constrain s le_rfl
    have := a4 b (by omega : orderOf b = 0 ∨ j + s < orderOf b)
      (by omega : orderOf b = 0 ∨ q < orderOf b) hqq
    omega
  obtain ⟨q, hq, hqq⟩ := constrain (orderOf y - 1 - j) (by omega)
  have heq : j + (orderOf y - 1 - j) = orderOf y - 1 := by omega
  rw [heq] at hqq
  have := a4 b (by omega : orderOf b = 0 ∨ orderOf y - 1 < orderOf b)
    (by omega : orderOf b = 0 ∨ q < orderOf b) hqq
  have hs' : s + 2 = orderOf y := by omega
  have hy1 : y ^ s * y ^ 2 = 1 := by rw [← pow_add, hs',pow_orderOf_eq_one]
  exact ⟨r, hr2, hrs.trans (eq_inv_of_mul_eq_one_left hy1), hmin⟩

private lemma a1 (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x y : G) (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : aa f (x * y) ≠ aa f x * aa f y) :
    x ^ 2 * y ^ 2 = 1 := by
  obtain ⟨r, hr, he, hmin⟩ := az f x y hx hy hne
  have hnei : aa f (y⁻¹ * x⁻¹) ≠ aa f y⁻¹ * aa f x⁻¹ := by
    rw [← mul_inv_rev, am, am, am, ← mul_inv_rev]
    exact fun hh => hne (inv_injective hh)
  obtain ⟨s, hs, he',_⟩ := az f y⁻¹ x⁻¹
    (by simpa only [orderOf_inv]) (by simpa only [orderOf_inv]) hnei
  have hm : x ^ 2 ∈ Subgroup.zpowers y := by
    have h : x ^ 2 = (y ^ s)⁻¹ := by simpa only [inv_pow, inv_inv] using he'.symm
    rw [h]
    exact (Subgroup.zpowers y).inv_mem (ae y s)
  have hr' := hmin 2 (by decide) hm
  have heq : r = 2 := by omega
  rw [heq] at he
  rw [he, inv_mul_cancel]

private lemma ca (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (ht : ∀ z : G, 0 < orderOf z) (x y : G) :
    aa f (x * y) = aa f x * aa f y := by
  by_contra hne
  have hs := a1 f x y (ht x) (ht y) hne
  by_cases h2 : x ^ 2 = 1
  · have hy2 : y ^ 2 = 1 := by simpa [h2] using hs
    have he : ab x * ab (x * y) * ab y = ab x * ab y := by
      apply Subtype.ext
      ext z
      have h₁ : x * (x * y) = y := by rw [← mul_assoc, ← pow_two, h2, one_mul]
      have h₂ : (x * y) * y = x := by rw [mul_assoc, ← pow_two, hy2, mul_one]
      rw [ak, ai, ai, ai]
      have hyy : y * y = 1 := by simpa only [pow_two] using hy2
      simp only [mul_inv_eq_iff_eq_mul, one_mul, h₁, h₂, hyy]
      tauto
    have he' : ab (aa f x) * ab (aa f (x * y)) * ab (aa f y) =
        ab (aa f x) * ab (aa f y) := by
      simpa only [map_mul, ac] using congrArg f he
    exact hne (ap f x y (by
      rw [← he']
      exact as _ _ (a5 _ _ ((aj _ _).mpr (Or.inr rfl)))))
  have h4 : x ^ 2 * y = x * (x * y) := by rw [pow_two, mul_assoc]
  have h5 : aa f (x ^ 2 * y) = aa f (x ^ 2) * aa f y := by
    by_contra h
    have hh := a1 f (x ^ 2) y (ht _) (ht _) h
    rw [pow_two (x ^ 2), mul_assoc, hs, mul_one] at hh
    exact h2 hh
  have h6 : aa f (x * (x * y)) ≠ aa f x * aa f (x * y) := by
    rw [← h4, h5, ar, pow_two, mul_assoc]
    exact fun h => hne (mul_left_cancel h.symm)
  have h7 := a1 f x (x * y) (ht _) (ht _) h6
  have h8 : (x * y) * x = y := by
    have h' : (x ^ 2 * x) * ((y * x) * y) = x ^ 2 * y ^ 2 := by
      rw [hs, ← h7]
      simp [pow_two, mul_assoc]
    have h'' : x * ((y * x) * y) = y ^ 2 := mul_left_cancel (a := x ^ 2) (by simpa only [mul_assoc] using h')
    apply mul_right_cancel (b := y)
    simpa [pow_two, mul_assoc] using h''
  have he : ab (x * y) * ab x = ab x * ab y := by
    apply Subtype.ext
    ext z
    simp only [ai, h8]
    tauto
  have he' : ab (aa f (x * y)) * ab (aa f x) =
      ab (aa f x) * ab (aa f y) := by
    simpa only [map_mul, ac] using congrArg f he
  exact hne (ap f x y (by
    rw [← he']
    exact as _ _ ((aj _ _).mpr (Or.inr rfl))))

private noncomputable def recover (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : G ≃* H :=
  { b6 f with
    map_mul' := fun x y => by
      change aa f (x * y) = aa f x * aa f y
      by_cases h : ∃ u : G, orderOf u = 0
      · obtain ⟨u, hu⟩ := h
        exact b4 f u hu x y
      · exact ca f (fun z => Nat.pos_of_ne_zero (fun hz => h ⟨z, hz⟩)) x y }

end Proof_S_arxiv_2601_19592

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_19592.main := by
  intro G _ _ H _ _
  constructor
  · rintro ⟨f⟩
    exact ⟨Proof_S_arxiv_2601_19592.recover f⟩
  · rintro ⟨f⟩
    exact ⟨Proof_S_arxiv_2601_19592.lift f⟩
