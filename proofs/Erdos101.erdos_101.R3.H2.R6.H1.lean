import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto


/-!
# Local coordinate independence in the anchor reduction of Erdős #101

The five-anchor case is excluded by a finite integer certificate for
triples of matching witnesses with six distinct secants.
-/

namespace Erdos101GenericAnchors

open Finset
abbrev q7 (K : Type*) := K × K × K

def q13 {K : Type*} [One K] (x y : K) : q7 K := (x, y, 1)

def q21 {K : Type*} [CommRing K] (x y : q7 K) : q7 K :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1,
    x.2.2 * y.1 - x.1 * y.2.2,
    x.1 * y.2.1 - x.2.1 * y.1)

def q2 {K : Type*} [CommRing K] (x y z : q7 K) : K :=
  let ℓ := q21 x y
  ℓ.1 * z.1 + ℓ.2.1 * z.2.1 + ℓ.2.2 * z.2.2

def meet {K : Type*} [CommRing K] (a b c d : q7 K) : q7 K :=
  q21 (q21 a b) (q21 c d)


inductive q0 (V : Type*)
  | anchor (a : V)
  | intersection (a b c d : V)

def q0.support {V : Type*} [DecidableEq V] : q0 V → Finset V
  | .anchor a => {a}
  | .intersection a b c d => {a, b, c, d}

def q4 {V K : Type*} [CommRing K] (v : V × Fin 2 → K) (a : V) : q7 K :=
  q13 (v (a, 0)) (v (a, 1))

def q0.eval {V K : Type*} [CommRing K] (v : V × Fin 2 → K) : q0 V → q7 K
  | .anchor a => q4 v a
  | .intersection a b c d => meet (q4 v a) (q4 v b) (q4 v c) (q4 v d)


def q0.secants {V : Type*} [DecidableEq V] : q0 V → Finset (Finset V)
  | .anchor _ => ∅
  | .intersection a b c d => {{a,b}, {c,d}}


/- There are fifteen matchings with two unordered disjoint pairs on five labels.
   The smaller endpoint comes first in a pair, and first endpoints are ordered. -/
def matchingLabels : Fin 15 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,1,3), (0,2,1,4),
    (0,2,3,4), (0,3,1,2), (0,3,1,4), (0,3,2,4), (0,4,1,2),
    (0,4,1,3), (0,4,2,3), (1,2,3,4), (1,3,2,4), (1,4,2,3)]

def q1 (r : Fin 15) : q0 (Fin 5) :=
  let (a,b,c,d) := matchingLabels r
  .intersection a b c d

theorem matching_valid :
    ∀ r : Fin 15, let (a,b,c,d) := matchingLabels r
      a ≠ b ∧ c ≠ d ∧ Disjoint ({a,b} : Finset (Fin 5)) {c,d} ∧
        (q1 r).secants.card = 2 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem matching_cover :
    ∀ a b c d : Fin 5, a ≠ b → c ≠ d → Disjoint ({a,b} : Finset (Fin 5)) {c,d} →
      ∃ r : Fin 15, (q1 r).secants = {{a,b}, {c,d}} := by
  decide

def q19 (z : Fin 5 × Fin 2) : ℤ :=
  ![![0,0], ![1,0], ![0,1], ![2,-2], ![-2,-1]] z.1 z.2

private def sampleMeet (i : Fin 15) : q7 ℤ :=
  (q1 i).eval q19

private def threeSecants (i j k : Fin 15) : Finset (Finset (Fin 5)) :=
  (q1 i).secants ∪ ((q1 j).secants ∪ (q1 k).secants)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- This sample separates every three matchings with six distinct secants. -/
private theorem three_matchings_certificate (i : Fin 15) :
    ∀ j k : Fin 15, (threeSecants i j k).card = 6 →
      q2 (sampleMeet i) (sampleMeet j) (sampleMeet k) ≠ 0 := by
  fin_cases i <;> decide +kernel

/-- The cardinality of the secant union drops by at most two on removing
one of the four matchings. The three remaining points give the certificate. -/
theorem four_matchings_certificate :
    ∀ codes ∈ (univ : Finset (Fin 15)).powersetCard 4,
      (codes.biUnion fun r => (q1 r).secants).card = 8 →
      ∃ i ∈ codes, ∃ j ∈ codes, ∃ k ∈ codes,
        q2 ((q1 i).eval q19)
          ((q1 j).eval q19)
          ((q1 k).eval q19) ≠ 0 := by
  intro codes hc hFull
  obtain ⟨i,j,k,l,_,_,_,_,_,_,rfl⟩ := card_eq_four.mp (mem_powersetCard.mp hc).2
  have hCard (x : Fin 15) : (q1 x).secants.card = 2 := by
    simpa only using (matching_valid x).2.2.2
  have hJK := card_union_le (q1 j).secants (q1 k).secants
  have hIJK := card_union_le (q1 i).secants
    ((q1 j).secants ∪ (q1 k).secants)
  change (threeSecants i j k).card ≤ _ at hIJK
  have hAdd := card_union_le (threeSecants i j k) (q1 l).secants
  have hAll : (threeSecants i j k ∪ (q1 l).secants).card = 8 := by
    simpa only [biUnion_insert, singleton_biUnion, threeSecants, union_assoc] using hFull
  rw [hAll,hCard] at hAdd
  rw [hCard,hCard] at hJK
  rw [hCard] at hIJK
  have hSix : (threeSecants i j k).card = 6 := by omega
  exact ⟨i,by simp,j,by simp,k,by simp,three_matchings_certificate i j k hSix⟩

end Erdos101GenericAnchors

/-
# Erdős 101 with locally algebraically independent anchors

Stationary pairs on a nonsecant four-point line force each witness
anchor to appear at least three times. The remaining five-anchor case
is ruled out by an explicit integer specialization of all four-match patterns.
-/

namespace Erdos101GenericAnchors

def q18 {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (p : q7 K) : q7 L :=
  (f p.1, f p.2.1, f p.2.2)

@[simp] theorem map_liftPoint {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : K) : q18 f (q13 x y) = q13 (f x) (f y) := by
  simp [q18, q13]

@[simp] theorem map_cross {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x y : q7 K) :
    q18 f (q21 x y) = q21 (q18 f x) (q18 f y) := by
  simp [q18, q21]

@[simp] theorem map_meet {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c d : q7 K) :
    q18 f (meet a b c d) = meet (q18 f a) (q18 f b) (q18 f c) (q18 f d) := by
  simp [meet]

@[simp] theorem map_determinant {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b c : q7 K) :
    f (q2 a b c) = q2 (q18 f a) (q18 f b) (q18 f c) := by
  simp [q2, q21, q18]

private theorem witness_eval_congr {V K : Type*} [DecidableEq V] [CommRing K]
    (w : q0 V) {v v' : V × Fin 2 → K}
    (h : ∀ a ∈ w.support, ∀ i : Fin 2, v (a, i) = v' (a, i)) :
    w.eval v = w.eval v' := by
  cases w with
  | anchor a =>
    simp only [q0.eval, q4, h a (by simp [q0.support]) 0,
      h a (by simp [q0.support]) 1]
  | intersection a b c d =>
    have hA (i : Fin 2) := h a (by simp [q0.support]) i
    have hB (i : Fin 2) := h b (by simp [q0.support]) i
    have hC (i : Fin 2) := h c (by simp [q0.support]) i
    have hD (i : Fin 2) := h d (by simp [q0.support]) i
    simp only [q0.eval, q4, hA, hB, hC, hD]

private noncomputable def symbolic (V : Type*) : V × Fin 2 → MvPolynomial (V × Fin 2) ℚ :=
  MvPolynomial.X

private theorem symbolic_eval {V : Type*} (v : V × Fin 2 → ℝ) (w : q0 V) :
    q18 (MvPolynomial.aeval v).toRingHom (w.eval (symbolic V)) = w.eval v := by
  cases w <;> simp [q0.eval, q4, symbolic]

/-- A zero collinearity q2 at independent q5 is a polynomial
identity and stays zero under every specialization. -/
theorem determinant_zero_under_specialization {V : Type*} {v : V × Fin 2 → ℝ}
    (hInd : AlgebraicIndependent ℚ v) {a b c : q0 V}
    (h : q2 (a.eval v) (b.eval v) (c.eval v) = 0) (v' : V × Fin 2 → ℝ) :
    q2 (a.eval v') (b.eval v') (c.eval v') = 0 := by
  let D := q2 (a.eval (symbolic V)) (b.eval (symbolic V)) (c.eval (symbolic V))
  have hMap (w : V × Fin 2 → ℝ) :
      (MvPolynomial.aeval w) D = q2 (a.eval w) (b.eval w) (c.eval w) := by
    change (MvPolynomial.aeval w).toRingHom D = _
    rw [show D = q2 (a.eval (symbolic V)) (b.eval (symbolic V)) (c.eval (symbolic V)) by rfl,
      map_determinant, symbolic_eval, symbolic_eval, symbolic_eval]
  have hZero : D = 0 := hInd (by rw [hMap, h, map_zero])
  rw [← hMap, hZero, map_zero]

private def vary {V : Type*} [DecidableEq V] {K : Type*}
    (v : V × Fin 2 → K) (a : V) (value : Fin 2 → K) (i : V × Fin 2) : K :=
  if i.1 = a then value i.2 else v i

private theorem q11 {V K : Type*} [DecidableEq V] [CommRing K]
    (v : V × Fin 2 → K) {w : q0 V} {a : V}
    (ha : a ∉ w.support) (xy : Fin 2 → K) : w.eval (vary v a xy) = w.eval v := by
  apply witness_eval_congr w
  intro b hb i
  have hba : b ≠ a := by intro he; subst b; exact ha hb
  simp [vary, hba]

private theorem replace_first_by_third {K : Type*} [CommRing K] (q r b c d : q7 K) :
    q2 q r (meet c b c d) = q2 c b d * q2 q r c := by
  simp [q2, meet, q21]
  ring

private theorem replace_first_by_fourth {K : Type*} [CommRing K] (q r b c d : q7 K) :
    q2 q r (meet d b c d) = q2 c b d * q2 q r d := by
  simp [q2, meet, q21]
  ring

/-- If an anchor appears only in the moving intersection of a collinear
triple, the two stationary points are collinear with both endpoints of
the complementary secant. The moving anchor is written first. -/
theorem unique_anchor_forces_complementary_endpoints {V : Type*} [DecidableEq V]
    {v : V × Fin 2 → ℝ}
    {a b c d : V} (hba : b ≠ a) (hca : c ≠ a) (hda : d ≠ a)
    {q r : q0 V} (hq : a ∉ q.support) (hr : a ∉ r.support)
    (hIndependentSecant : q2 (q4 v c) (q4 v b) (q4 v d) ≠ 0)
    (hSpecialize : ∀ target : V × Fin 2 → ℝ,
      q2 (q.eval target) (r.eval target) ((q0.intersection a b c d).eval target) = 0) :
    q2 (q.eval v) (r.eval v) (q4 v c) = 0 ∧
    q2 (q.eval v) (r.eval v) (q4 v d) = 0 := by
  constructor
  · have hSpec := hSpecialize (vary v a (fun i => v (c, i)))
    rw [q11 v hq, q11 v hr] at hSpec
    have h : q2 (q.eval v) (r.eval v)
        (meet (q4 v c) (q4 v b) (q4 v c) (q4 v d)) = 0 := by
      simpa [q0.eval, q4, vary, hba, hca, hda] using hSpec
    rw [replace_first_by_third] at h
    exact (mul_eq_zero.mp h).resolve_left hIndependentSecant
  · have hSpec := hSpecialize (vary v a (fun i => v (d, i)))
    rw [q11 v hq, q11 v hr] at hSpec
    have h : q2 (q.eval v) (r.eval v)
        (meet (q4 v d) (q4 v b) (q4 v c) (q4 v d)) = 0 := by
      simpa [q0.eval, q4, vary, hba, hca, hda] using hSpec
    rw [replace_first_by_fourth] at h
    exact (mul_eq_zero.mp h).resolve_left hIndependentSecant

/-- An anchor cannot move freely on the line through two stationary points
unless the homogeneous q21 product of those points vanishes. -/
theorem unique_free_anchor_forces_cross_zero {V : Type*} [DecidableEq V]
    {v : V × Fin 2 → ℝ} {a : V}
    {q r : q0 V} (hq : a ∉ q.support) (hr : a ∉ r.support)
    (hSpecialize : ∀ target : V × Fin 2 → ℝ,
      q2 (q.eval target) (r.eval target) ((q0.anchor a).eval target) = 0) :
    q21 (q.eval v) (r.eval v) = (0, 0, 0) := by
  have hAny (x y : ℝ) : q2 (q.eval v) (r.eval v) (q13 x y) = 0 := by
    have h := hSpecialize (vary v a ![x,y])
    rw [q11 v hq, q11 v hr] at h
    simpa [q0.eval, q4, vary] using h
  let l := q21 (q.eval v) (r.eval v)
  have h₀ : l.2.2 = 0 := by simpa [q2, l, q13] using hAny 0 0
  have h₁ : l.1 + l.2.2 = 0 := by simpa [q2, l, q13] using hAny 1 0
  have h₂ : l.2.1 + l.2.2 = 0 := by simpa [q2, l, q13] using hAny 0 1
  exact Prod.ext (by linear_combination h₁ - h₀) (Prod.ext (by linear_combination h₂ - h₀) h₀)

def q9 {K : Type*} [Field K] (p : q7 K) : K × K :=
  (p.1 / p.2.2, p.2.1 / p.2.2)

def q3 {K : Type*} [Field K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem normalized_cross_zero {K : Type*} [Field K] {p q : q7 K}
    (hp : p.2.2 ≠ 0) (hq : q.2.2 ≠ 0) (h : q21 p q = (0, 0, 0)) :
    q9 p = q9 q := by
  have hy := congrArg Prod.fst h
  have hx := congrArg (fun p : q7 K => p.2.1) h
  change p.2.1 * q.2.2 - p.2.2 * q.2.1 = 0 at hy
  change p.2.2 * q.1 - p.1 * q.2.2 = 0 at hx
  apply Prod.ext
  · change p.1 / p.2.2 = q.1 / q.2.2
    exact (div_eq_div_iff hp hq).mpr (by linear_combination -hx)
  · change p.2.1 / p.2.2 = q.2.1 / q.2.2
    exact (div_eq_div_iff hp hq).mpr (by linear_combination hy)

theorem normalized_determinant {K : Type*} [Field K] {p q r : q7 K}
    (hp : p.2.2 ≠ 0) (hq : q.2.2 ≠ 0) (hr : r.2.2 ≠ 0) :
    (p.2.2 * q.2.2 * r.2.2) *
      q3 (q9 p) (q9 q) (q9 r) =
        q2 p q r := by
  simp only [q3, q9, q2, q21]
  field_simp [hp, hq, hr]
  ring

/-- A line through two distinct affine points is unchanged when a second
pair of distinct points is used to specify it. -/
theorem affine_determinant_propagate {K : Type*} [Field K] {p q a b x : K × K}
    (hpq : p ≠ q) (ha : q3 p q a = 0)
    (hb : q3 p q b = 0) (hx : q3 p q x = 0) :
    q3 a b x = 0 := by
  have hDiff : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra! h
    exact hpq (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  rcases hDiff with h | h
  · have hProd : (q.1 - p.1) * q3 a b x = 0 := by
      simp only [q3] at ha hb hx ⊢
      linear_combination (b.1 - a.1) * hx - (x.1 - a.1) * hb + (x.1 - b.1) * ha
    exact (mul_eq_zero.mp hProd).resolve_left h
  · have hProd : (q.2 - p.2) * q3 a b x = 0 := by
      simp only [q3] at ha hb hx ⊢
      linear_combination (b.2 - a.2) * hx - (x.2 - a.2) * hb + (x.2 - b.2) * ha
    exact (mul_eq_zero.mp hProd).resolve_left h

private noncomputable def extendSpecialization {V : Type*} {n : ℕ} (f : Fin n ↪ V)
    (small : Fin n × Fin 2 → ℝ) (j : V × Fin 2) : ℝ := by
  classical
  exact if hj : j.1 ∈ Set.range f then small (Classical.choose hj, j.2) else 0

@[simp] private theorem extend_apply {V : Type*} {n : ℕ} (f : Fin n ↪ V)
    (small : Fin n × Fin 2 → ℝ) (i : Fin n) (j : Fin 2) :
    extendSpecialization f small (f i, j) = small (i, j) := by
  classical
  have h : f i ∈ Set.range f := ⟨i, rfl⟩
  have hi : Classical.choose h = i := f.injective (Classical.choose_spec h)
  unfold extendSpecialization
  rw [dif_pos h, hi]

section FiniteWitnesses

open Finset

variable {V : Type*} [DecidableEq V]

/-- If an anchor appears at least three times among four small witnesses,
there are at most five anchors in total. -/
theorem at_most_five_anchors (U : Finset V) (W : Fin 4 → Finset V)
    (hW : ∀ i, (W i).card ≤ 4)
    (hMultiplicity : ∀ a ∈ U, 3 ≤ ((univ : Finset (Fin 4)).filter (fun i => a ∈ W i)).card) :
    U.card ≤ 5 := by
  let R (a : V) (i : Fin 4) := a ∈ W i
  have hLower (a : V) (ha : a ∈ U) : 3 ≤ (univ.bipartiteAbove R a).card :=
    hMultiplicity a ha
  have hUpper (i : Fin 4) (_hi : i ∈ (univ : Finset (Fin 4))) :
      (U.bipartiteBelow R i).card ≤ 4 := by
    apply (card_le_card (t := W i) ?_).trans (hW i)
    intro a ha
    exact (mem_filter.mp ha).2
  have h := Finset.card_nsmul_le_card_nsmul (R := ℕ) (s := U) (t := univ) R hLower hUpper
  simp only [nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  change U.card * 3 ≤ 16 at h
  omega

/-- Four witnesses using two secants each, with no shared secant, need
at least five anchors. Four anchors offer only six unordered pairs. -/
theorem four_disjoint_secant_pairs_need_five (U : Finset V) (L : Fin 4 → Finset (Finset V))
    (hTwo : ∀ i, (L i).card = 2)
    (hIn : ∀ i, L i ⊆ U.powersetCard 2)
    (hDisj : ∀ i j, i ≠ j → Disjoint (L i) (L j)) : 5 ≤ U.card := by
  have hPartition : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint L :=
    fun i _ j _ h => hDisj i j h
  have hCard : ((univ : Finset (Fin 4)).biUnion L).card = 8 := by
    rw [card_biUnion hPartition]
    simp [hTwo]
  have hSub : (univ : Finset (Fin 4)).biUnion L ⊆ U.powersetCard 2 := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp he
    exact hIn i hi
  have hBig := card_le_card hSub
  rw [hCard, card_powersetCard] at hBig
  by_contra! hSmall
  have h : U.card.choose 2 ≤ (4 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hSix : (4 : ℕ).choose 2 = 6 := by decide
  omega

end FiniteWitnesses

open EuclideanGeometry in
/-- If every four-point line is an anchor secant, count it by an unordered
pair of anchors. -/
theorem count_of_anchor_secants (T B : Finset ℝ²)
    (hSecant : ∀ ℓ ∈ linesWithPointsFor 4 (T : Set ℝ²),
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ℓ = line[ℝ,a,b]) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ B.card.choose 2 := by
  classical
  let src := B.powersetCard 2
  let spanPair (p : Finset ℝ²) := affineSpan ℝ (p : Set ℝ²)
  let dst := src.image spanPair
  have hIn : linesWithPointsFor 4 (T : Set ℝ²) ⊆ (dst : Set (AffineSubspace ℝ ℝ²)) := by
    intro ℓ hℓ
    obtain ⟨a, ha, b, hb, hab, hLine⟩ := hSecant ℓ hℓ
    change ℓ ∈ dst
    refine Finset.mem_image.mpr ⟨{a, b}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
        Finset.card_pair hab⟩
    · rw [hLine]
      simp [spanPair, Finset.coe_insert, Finset.coe_singleton]
  calc
    _ ≤ (dst : Set (AffineSubspace ℝ ℝ²)).ncard :=
      Set.ncard_le_ncard hIn (Finset.finite_toSet dst)
    _ = dst.card := Set.ncard_coe_finset dst
    _ ≤ src.card := Finset.card_image_le
    _ = _ := Finset.card_powersetCard 2 B


open EuclideanGeometry

private def q5 (p : ℝ²) : ℝ × ℝ := (p.ofLp 0, p.ofLp 1)

private theorem q14 : Function.Injective q5 := by
  intro p q h
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem q20 (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t).ofLp i = t * (b.ofLp i - a.ofLp i) + a.ofLp i := by
  rw [AffineMap.lineMap_apply]
  rfl

private theorem q10 {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ q3 (q5 a) (q5 b) (q5 x) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [q3, q5, q20]
    ring
  · intro h
    simp only [q3, q5] at h
    by_cases hx : b.ofLp 0 - a.ofLp 0 = 0
    · have hy : b.ofLp 1 - a.ofLp 1 ≠ 0 := by
        intro hy
        apply hab
        apply q14
        exact Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm
      have hX : x.ofLp 0 - a.ofLp 0 = 0 := by
        simpa [hx, hy] using h
      refine ⟨(x.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1), ?_⟩
      apply q14
      apply Prod.ext
      · simp [q5, q20, hx, sub_eq_zero.mp hX]
      · simp only [q5, q20, div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0), ?_⟩
      apply q14
      apply Prod.ext
      · simp only [q5, q20, div_mul_cancel₀ _ hx]
        ring
      · simp only [q5, q20]
        field_simp [hx]
        linear_combination -h

private theorem q15 {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ,a,b]) (hq : q ∈ line[ℝ,a,b]) :
    line[ℝ,p,q] = line[ℝ,a,b] := by
  apply le_antisymm (affineSpan_pair_le_of_mem_of_mem hp hq)
  intro x hx
  exact (q10 hpq).mpr (affine_determinant_propagate
    (q14.ne hab) ((q10 hab).mp hp)
    ((q10 hab).mp hq) ((q10 hab).mp hx))

private def q6 (p : ℝ²) : q7 ℝ := q13 (p.ofLp 0) (p.ofLp 1)

@[simp] private theorem project_lift (p : ℝ²) :
    q9 (q6 p) = q5 p := by
  simp [q9, q6, q13, q5]

private def q17 (ℓ : q7 ℝ) (p : ℝ²) : ℝ :=
  ℓ.1 * p.ofLp 0 + ℓ.2.1 * p.ofLp 1 + ℓ.2.2

private theorem line_iff_value {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ,a,b] ↔ q17 (q21 (q6 a) (q6 b)) p = 0 := by
  rw [q10 hab]
  have h := normalized_determinant (p := q6 a) (q := q6 b) (r := q6 p)
    (by simp [q6, q13]) (by simp [q6, q13]) (by simp [q6, q13])
  have hOne (x : ℝ²) : (q6 x).2.2 = 1 := rfl
  simp only [project_lift, hOne, one_mul] at h
  have hValue : q2 (q6 a) (q6 b) (q6 p) =
      q17 (q21 (q6 a) (q6 b)) p := by
    simp only [q2, q17, q6, q13, mul_one]
  rw [h, hValue]

private theorem vanishes_on_parallel_line {ℓ m : q7 ℝ} {p x : ℝ²}
    (hn : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0) (hℓ : q17 ℓ p = 0) (hm : q17 m p = 0)
    (hParallel : (q21 ℓ m).2.2 = 0) (hx : q17 ℓ x = 0) :
    q17 m x = 0 := by
  rcases hn with hA | hB
  · suffices hmX : ℓ.1 * q17 m x = 0 from (mul_eq_zero.mp hmX).resolve_left hA
    simp only [q17, q21] at hℓ hm hParallel hx ⊢
    linear_combination m.1 * hx + ℓ.1 * hm - m.1 * hℓ + (x.ofLp 1 - p.ofLp 1) * hParallel
  · suffices hmX : ℓ.2.1 * q17 m x = 0 from (mul_eq_zero.mp hmX).resolve_left hB
    simp only [q17, q21] at hℓ hm hParallel hx ⊢
    linear_combination m.2.1 * hx + ℓ.2.1 * hm - m.2.1 * hℓ - (x.ofLp 0 - p.ofLp 0) * hParallel

private theorem meet_represents_intersection {a b c d p : ℝ²}
    (hab : a ≠ b) (hcd : c ≠ d) (hDifferent : line[ℝ,a,b] ≠ line[ℝ,c,d])
    (hP : p ∈ line[ℝ,a,b]) (hQ : p ∈ line[ℝ,c,d]) :
    let m := meet (q6 a) (q6 b) (q6 c) (q6 d)
    m.2.2 ≠ 0 ∧ q9 m = q5 p := by
  let ℓ := q21 (q6 a) (q6 b)
  let r := q21 (q6 c) (q6 d)
  change (q21 ℓ r).2.2 ≠ 0 ∧ q9 (q21 ℓ r) = q5 p
  have hℓ : q17 ℓ p = 0 := (line_iff_value hab).mp hP
  have hr : q17 r p = 0 := (line_iff_value hcd).mp hQ
  have hz : (q21 ℓ r).2.2 ≠ 0 := by
    intro hZ
    have hn : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0 := by
      by_contra! h
      apply hab
      apply q14
      simp [ℓ, q21, q13, q6] at h
      exact Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1)
    have hTo {x} (hx : x ∈ line[ℝ,a,b]) : x ∈ line[ℝ,c,d] :=
      (line_iff_value hcd).mpr (vanishes_on_parallel_line hn hℓ hr hZ ((line_iff_value hab).mp hx))
    exact hDifferent (q15 hcd hab
      (hTo (left_mem_affineSpan_pair ℝ a b)) (hTo (right_mem_affineSpan_pair ℝ a b)))
  refine ⟨hz, Prod.ext ?_ ?_⟩
  · apply (div_eq_iff hz).mpr
    simp only [q17, q21, q5] at hℓ hr ⊢
    linear_combination ℓ.2.1 * hr - r.2.1 * hℓ
  · apply (div_eq_iff hz).mpr
    simp only [q17, q21, q5] at hℓ hr ⊢
    linear_combination r.1 * hℓ - ℓ.1 * hr





open Finset
open scoped Classical

private theorem q0.support_card_le (w : q0 ℝ²) : w.support.card ≤ 4 := by
  cases w with
  | anchor a => simp [q0.support]
  | intersection a b c d =>
    change ({a, b, c, d} : Finset ℝ²).card ≤ 4
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))

private def q0.restrict (A : Finset ℝ²) (w : q0 ℝ²) (h : w.support ⊆ A) :
    q0 {a : ℝ² // a ∈ A} := by
  cases w with
  | anchor a => exact .anchor ⟨a, h (by simp [q0.support])⟩
  | intersection a b c d =>
    exact .intersection
      ⟨a, h (by simp [q0.support])⟩ ⟨b, h (by simp [q0.support])⟩
      ⟨c, h (by simp [q0.support])⟩ ⟨d, h (by simp [q0.support])⟩

@[simp] private theorem q0.eval_restrict (A : Finset ℝ²) (w : q0 ℝ²)
    (h : w.support ⊆ A) (v : ℝ² × Fin 2 → ℝ) :
    (w.restrict A h).eval (fun z => v (z.1.val, z.2)) = w.eval v := by
  cases w <;> rfl

private def q8 (z : ℝ² × Fin 2) : ℝ := z.1.ofLp z.2

private def q12 (B : Finset ℝ²) : Prop :=
  ∀ A : Finset ℝ², A ⊆ B → A.card ≤ 12 →
    AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2)

private theorem local_specialization {B : Finset ℝ²} (hInd : q12 B)
    {u v w : q0 ℝ²} (hu : u.support ⊆ B) (hv : v.support ⊆ B) (hw : w.support ⊆ B)
    (h : q2 (u.eval q8) (v.eval q8) (w.eval q8) = 0)
    (target : ℝ² × Fin 2 → ℝ) :
    q2 (u.eval target) (v.eval target) (w.eval target) = 0 := by
  let A := (u.support ∪ v.support) ∪ w.support
  have huA : u.support ⊆ A := subset_union_left.trans subset_union_left
  have hvA : v.support ⊆ A := subset_union_right.trans subset_union_left
  have hwA : w.support ⊆ A := subset_union_right
  have hAB : A ⊆ B := union_subset (union_subset hu hv) hw
  have hSize : A.card ≤ 12 := by
    have h₁ := card_union_le u.support v.support
    have h₂ := card_union_le (u.support ∪ v.support) w.support
    have h₃ := u.support_card_le
    have h₄ := v.support_card_le
    have h₅ := w.support_card_le
    dsimp [A]
    omega
  have hBase : AlgebraicIndependent ℚ
      (fun z : {a : ℝ² // a ∈ A} × Fin 2 => q8 (z.1.val, z.2)) :=
    hInd A hAB hSize
  have hLift : q2 ((u.restrict A huA).eval (fun z => q8 (z.1.val, z.2)))
      ((v.restrict A hvA).eval (fun z => q8 (z.1.val, z.2)))
      ((w.restrict A hwA).eval (fun z => q8 (z.1.val, z.2))) = 0 := by
    simpa only [q0.eval_restrict] using h
  have hResult := determinant_zero_under_specialization hBase hLift
    (fun z => target (z.1.val, z.2))
  simpa only [q0.eval_restrict] using hResult

private theorem locally_noncollinear {B : Finset ℝ²} (hInd : q12 B)
    {a b c : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    q2 (q6 a) (q6 b) (q6 c) ≠ 0 := by
  intro h
  let A := q0.anchor a
  let C := q0.anchor b
  let D := q0.anchor c
  have hs : q2 (A.eval q8) (C.eval q8)
      (D.eval q8) = 0 := h
  let target : ℝ² × Fin 2 → ℝ :=
    fun (p,i) => if p = a then 0 else if p = b then ![1,0] i else ![0,1] i
  have hBad := local_specialization hInd (u := A) (v := C) (w := D)
    (by simpa [A, q0.support] using ha)
    (by simpa [C, q0.support] using hb)
    (by simpa [D, q0.support] using hc) hs target
  norm_num [A, C, D, q0.eval, q4, target, hab.symm, hac.symm, hbc.symm,
    q13, q2, q21] at hBad




private theorem span_pair_coe (a b : ℝ²) :
    affineSpan ℝ (({a,b} : Finset ℝ²) : Set ℝ²) = line[ℝ,a,b] := by
  simp

private theorem span_pair_comm (a b : ℝ²) : line[ℝ,a,b] = line[ℝ,b,a] := by
  rw [Set.pair_comm a b]

private def q0.Rep : q0 ℝ² → ℝ² → Prop
  | .anchor a, p => p = a
  | .intersection a b c d, p =>
      a ≠ b ∧ c ≠ d ∧ Disjoint ({a,b} : Finset ℝ²) {c,d} ∧
        line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

private theorem pair_span_contains_member {a b x : ℝ²} (hx : x ∈ ({a,b} : Finset ℝ²)) :
    x ∈ line[ℝ,a,b] := by
  rw [← span_pair_coe a b]
  exact subset_affineSpan ℝ _ hx

private theorem witness_of_generation {B : Finset ℝ²} {p : ℝ²}
    (h : p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    ∃ w : q0 ℝ², w.support ⊆ B ∧ w.Rep p := by
  by_cases hp : p ∈ B
  · exact ⟨.anchor p, by simpa [q0.support] using hp, rfl⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hDifferent, h₁, h₂⟩ := h.resolve_left hp
  refine ⟨.intersection a b c d, by simp [q0.support, insert_subset_iff, ha, hb, hc, hd],
    hab, hcd, ?_, hDifferent, h₁, h₂⟩
  apply disjoint_left.mpr
  intro x hx hy
  have hxB : x ∈ B := by simpa using (insert_subset ha (singleton_subset_iff.mpr hb) : {a,b} ⊆ B) hx
  have hpx : p ≠ x := fun eq => hp (eq.symm ▸ hxB)
  exact hDifferent ((q15 hab hpx h₁ (pair_span_contains_member hx)).symm.trans
    (q15 hcd hpx h₂ (pair_span_contains_member hy)))

private theorem q0.secant_of_member {w : q0 ℝ²} {p a : ℝ²}
    (h : w.Rep p) (ha : a ∈ w.support) : p = a ∨ ∃ E ∈ w.secants, a ∈ E := by
  cases w with
  | anchor b =>
    have h₁ : a = b := by simpa [q0.support] using ha
    exact Or.inl ((show p = b from h).trans h₁.symm)
  | intersection b c d e =>
    right
    simp only [q0.support, mem_insert, mem_singleton] at ha
    rcases ha with h₁ | h₂ | h₃ | h₄
    · exact ⟨{b,c}, by simp [q0.secants], by simp [h₁]⟩
    · exact ⟨{b,c}, by simp [q0.secants], by simp [h₂]⟩
    · exact ⟨{d,e}, by simp [q0.secants], by simp [h₃]⟩
    · exact ⟨{d,e}, by simp [q0.secants], by simp [h₄]⟩

private theorem q0.secant_spec {w : q0 ℝ²} {p : ℝ²} {E : Finset ℝ²}
    (h : w.Rep p) (hE : E ∈ w.secants) :
    E.card = 2 ∧ E ⊆ w.support ∧ p ∈ affineSpan ℝ (E : Set ℝ²) := by
  cases w with
  | anchor a => simp [q0.secants] at hE
  | intersection a b c d =>
    obtain ⟨hab, hcd, -, -, h₁, h₂⟩ := h
    simp only [q0.secants, mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl
    · refine ⟨card_pair hab, by simp [q0.support], ?_⟩
      rwa [span_pair_coe]
    · refine ⟨card_pair hcd, by simp [q0.support, insert_subset_iff], ?_⟩
      rwa [span_pair_coe]

private theorem q0.rep_projection {w : q0 ℝ²} {p : ℝ²} (h : w.Rep p) :
    (w.eval q8).2.2 ≠ 0 ∧ q9 (w.eval q8) = q5 p := by
  cases w with
  | anchor a =>
    change p = a at h
    subst p
    change (q6 a).2.2 ≠ 0 ∧ q9 (q6 a) = q5 a
    simp [q6, q13, q9, q5]
  | intersection a b c d =>
    obtain ⟨hab, hcd, -, h₁, h₂, h₃⟩ := h
    exact meet_represents_intersection hab hcd h₁ h₂ h₃

private theorem q16 {u v w : q0 ℝ²} {p q r : ℝ²}
    (hu : u.Rep p) (hv : v.Rep q) (hw : w.Rep r) :
    q2 (u.eval q8) (v.eval q8) (w.eval q8) = 0 ↔
      q3 (q5 p) (q5 q) (q5 r) = 0 := by
  obtain ⟨huZ, huXY⟩ := q0.rep_projection hu
  obtain ⟨hvZ, hvXY⟩ := q0.rep_projection hv
  obtain ⟨hwZ, hwXY⟩ := q0.rep_projection hw
  have h := normalized_determinant huZ hvZ hwZ
  rw [huXY, hvXY, hwXY] at h
  rw [← h, mul_eq_zero]
  exact or_iff_right (mul_ne_zero (mul_ne_zero huZ hvZ) hwZ)

private theorem q0.orient_at {w : q0 ℝ²} {a p : ℝ²}
    (hw : w.Rep p) (ha : a ∈ w.support) (hp : p ≠ a) :
    ∃ b c d, (q0.intersection a b c d).support = w.support ∧
      (q0.intersection a b c d).Rep p := by
  cases w with
  | anchor x =>
    have ha' : a = x := by simpa [q0.support] using ha
    exact (hp ((show p = x from hw).trans ha'.symm)).elim
  | intersection u v x y =>
    obtain ⟨huv, hxy, hDisj, hLine, hu, hx⟩ := hw
    simp only [q0.support, mem_insert, mem_singleton] at ha
    rcases ha with h | h | h | h
    · subst a
      exact ⟨v, x, y, rfl, huv, hxy, hDisj, hLine, hu, hx⟩
    · subst a
      refine ⟨u, x, y, ?_, huv.symm, hxy, ?_, ?_, ?_, hx⟩
      · ext z
        simp only [q0.support, mem_insert, mem_singleton]
        tauto
      · rwa [Finset.pair_comm v u]
      · rwa [span_pair_comm v u]
      · rwa [span_pair_comm v u]
    · subst a
      refine ⟨y, u, v, ?_, hxy, huv, hDisj.symm, hLine.symm, hx, hu⟩
      ext z
      simp only [q0.support, mem_insert, mem_singleton]
      tauto
    · subst a
      refine ⟨x, u, v, ?_, hxy.symm, huv, ?_, ?_, ?_, hu⟩
      · ext z
        simp only [q0.support, mem_insert, mem_singleton]
        tauto
      · rw [Finset.pair_comm y x]
        exact hDisj.symm
      · rw [span_pair_comm y x]
        exact hLine.symm
      · rwa [span_pair_comm y x]




private theorem exclusive_anchor_impossible {B : Finset ℝ²} (hInd : q12 B)
    {p q r a : ℝ²} {w u v : q0 ℝ²} (hp : w.Rep p) (hq : u.Rep q) (hr : v.Rep r)
    (hwB : w.support ⊆ B) (huB : u.support ⊆ B) (hvB : v.support ⊆ B)
    (ha : a ∈ w.support) (hu : a ∉ u.support) (hv : a ∉ v.support)
    (hqr : q ≠ r) (hCol : p ∈ line[ℝ,q,r])
    (hNoSecant : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → line[ℝ,q,r] ≠ line[ℝ,b,c]) : False := by
  have hDet := (q10 hqr).mp hCol
  have haB := hwB ha
  have huP := q0.rep_projection hq
  have hvP := q0.rep_projection hr
  by_cases hpa : p = a
  · have hRep : (q0.anchor a).Rep p := hpa
    have hz := (q16 hq hr hRep).mpr hDet
    have hSpec := local_specialization hInd huB hvB
      (by simpa [q0.support] using haB : (q0.anchor a).support ⊆ B) hz
    have hCross := unique_free_anchor_forces_cross_zero
      (v := q8) hu hv hSpec
    have hSame := normalized_cross_zero huP.1 hvP.1 hCross
    rw [huP.2, hvP.2] at hSame
    exact hqr (q14 hSame)
  · obtain ⟨b, c, d, hs, hRep⟩ := q0.orient_at hp ha hpa
    have hSupport : (q0.intersection a b c d).support ⊆ B := hs ▸ hwB
    have hb : b ∈ B := hSupport (by simp [q0.support])
    have hc : c ∈ B := hSupport (by simp [q0.support])
    have hd : d ∈ B := hSupport (by simp [q0.support])
    have hInputs := hRep
    obtain ⟨hab, hcd, hDisj, -, -, -⟩ := hInputs
    have hAc : a ≠ c := fun h =>
      disjoint_left.mp hDisj (show a ∈ ({a,b} : Finset ℝ²) by simp) (by simp [h])
    have hAd : a ≠ d := fun h =>
      disjoint_left.mp hDisj (show a ∈ ({a,b} : Finset ℝ²) by simp) (by simp [h])
    have hBc : b ≠ c := fun h =>
      disjoint_left.mp hDisj (show b ∈ ({a,b} : Finset ℝ²) by simp) (by simp [h])
    have hBd : b ≠ d := fun h =>
      disjoint_left.mp hDisj (show b ∈ ({a,b} : Finset ℝ²) by simp) (by simp [h])
    have hTriangle := locally_noncollinear hInd hc hb hd hBc.symm hcd hBd
    have hOriginal := (q16 hq hr hRep).mpr hDet
    have hSpec := local_specialization hInd huB hvB hSupport hOriginal
    obtain ⟨h1, h2⟩ := unique_anchor_forces_complementary_endpoints
      (v := q8) hab.symm hAc.symm hAd.symm hu hv hTriangle hSpec
    have hcRep : (q0.anchor c).Rep c := rfl
    have hdRep : (q0.anchor d).Rep d := rfl
    have hC := (q10 hqr).mpr ((q16 hq hr hcRep).mp h1)
    have hD := (q10 hqr).mpr ((q16 hq hr hdRep).mp h2)
    exact hNoSecant c hc d hd hcd (q15 hqr hcd hC hD).symm

private theorem anchor_multiplicity {B : Finset ℝ²} (hInd : q12 B)
    {ℓ : AffineSubspace ℝ ℝ²} (P : Fin 4 ↪ ℝ²) (W : Fin 4 → q0 ℝ²)
    (hRep : ∀ i, (W i).Rep (P i)) (hWB : ∀ i, (W i).support ⊆ B)
    (hOn : ∀ i, P i ∈ ℓ) (hLine : ∀ i j, i ≠ j → line[ℝ,P i,P j] = ℓ)
    (hNoSecant : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ℓ ≠ line[ℝ,b,c])
    {a : ℝ²} {i : Fin 4} (ha : a ∈ (W i).support) :
    3 ≤ ((univ : Finset (Fin 4)).filter (fun j => a ∈ (W j).support)).card := by
  let present := (univ : Finset (Fin 4)).filter fun j => a ∈ (W j).support
  let absent := (univ : Finset (Fin 4)).filter fun j => a ∉ (W j).support
  change 3 ≤ present.card
  by_contra! hFew
  have hTotal := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
    (fun j => a ∈ (W j).support)
  change present.card + absent.card = univ.card at hTotal
  rw [card_univ, Fintype.card_fin] at hTotal
  obtain ⟨j, k, hj, hk, hjk⟩ := one_lt_card_iff.mp (show 1 < absent.card by omega)
  refine exclusive_anchor_impossible hInd (hRep i) (hRep j) (hRep k)
    (hWB i) (hWB j) (hWB k) ha (mem_filter.mp hj).2 (mem_filter.mp hk).2
    (P.injective.ne hjk) ?_ ?_
  · rw [hLine j k hjk]
    exact hOn i
  · rw [hLine j k hjk]
    exact hNoSecant




private def q0.map {V X : Type*} (f : V ↪ X) : q0 V → q0 X
  | .anchor a => .anchor (f a)
  | .intersection a b c d => .intersection (f a) (f b) (f c) (f d)

private def pairEmbedding (F : Fin 5 ↪ ℝ²) : Finset (Fin 5) ↪ Finset ℝ² :=
  (Finset.mapEmbedding F).toEmbedding

@[simp] private theorem pairEmbedding_apply (F : Fin 5 ↪ ℝ²) (e : Finset (Fin 5)) :
    pairEmbedding F e = e.map F := rfl

private theorem q0.secants_map (w : q0 (Fin 5)) (F : Fin 5 ↪ ℝ²) :
    (w.map F).secants = w.secants.map (pairEmbedding F) := by
  cases w <;> simp [q0.map, q0.secants, map_insert]

private theorem q0.mapped_support_subset (w : q0 (Fin 5)) (F : Fin 5 ↪ ℝ²)
    {B : Finset ℝ²} (hF : ∀ i, F i ∈ B) :
    (w.map F).support ⊆ B := by
  cases w <;> simp [q0.map, q0.support, insert_subset_iff, hF]

private theorem matching_code_exists {U : Finset ℝ²} (F : Fin 5 ↪ ℝ²)
    (hOnto : ∀ a ∈ U, ∃ i, F i = a) {a b c d p : ℝ²}
    (hW : (q0.intersection a b c d).support ⊆ U)
    (hRep : (q0.intersection a b c d).Rep p) :
    ∃ r : Fin 15, ((q1 r).map F).secants =
      (q0.intersection a b c d).secants := by
  have ha : a ∈ U := hW (by simp [q0.support])
  have hb : b ∈ U := hW (by simp [q0.support])
  have hc : c ∈ U := hW (by simp [q0.support])
  have hd : d ∈ U := hW (by simp [q0.support])
  obtain ⟨i, rfl⟩ := hOnto a ha
  obtain ⟨j, rfl⟩ := hOnto b hb
  obtain ⟨k, rfl⟩ := hOnto c hc
  obtain ⟨l, rfl⟩ := hOnto d hd
  obtain ⟨hij, hkl, hDisj, -, -, -⟩ := hRep
  have hDisj' := (Finset.disjoint_map (s := {i,j}) (t := {k,l}) F).mp
    (by simpa [map_insert] using hDisj)
  obtain ⟨r, hs⟩ := matching_cover i j k l (fun h => hij (congrArg F h))
    (fun h => hkl (congrArg F h)) hDisj'
  refine ⟨r, ?_⟩
  rw [q0.secants_map, hs]
  simp [q0.secants, map_insert]

private theorem matching_mapped_rep {B : Finset ℝ²} (hInd : q12 B)
    (F : Fin 5 ↪ ℝ²) (hF : ∀ i, F i ∈ B) (r : Fin 15)
    {w : q0 ℝ²} {p : ℝ²} (hRep : w.Rep p)
    (hSame : ((q1 r).map F).secants = w.secants) :
    ((q1 r).map F).Rep p := by
  rcases hLabels : matchingLabels r with ⟨a,b,c,d⟩
  have hValid := matching_valid r
  rw [hLabels] at hValid
  obtain ⟨hab, hcd, hDisj, -⟩ := hValid
  simp only [q1, hLabels, q0.map] at hSame ⊢
  have hAb : F a ≠ F b := F.injective.ne hab
  have hCd : F c ≠ F d := F.injective.ne hcd
  have hDisjF : Disjoint ({F a, F b} : Finset ℝ²) {F c, F d} := by
    simpa [map_insert] using (Finset.disjoint_map F).mpr hDisj
  have hCross (i : Fin 5) (hi : i = a ∨ i = b) :
      F i ≠ F c := by
    intro he
    have hLeft : F i ∈ ({F a,F b} : Finset ℝ²) := by
      rcases hi with hi | hi
      · exact mem_insert.mpr (Or.inl (congrArg F hi))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg F hi)))
    have hRight : F i ∈ ({F c,F d} : Finset ℝ²) := mem_insert.mpr (Or.inl he)
    exact disjoint_left.mp hDisjF hLeft hRight
  have hLines : line[ℝ,F a,F b] ≠ line[ℝ,F c,F d] := by
    intro hEq
    have hOn : F c ∈ line[ℝ,F a,F b] := hEq.symm ▸ left_mem_affineSpan_pair ℝ (F c) (F d)
    have hDet := (line_iff_value hAb).mp hOn
    apply locally_noncollinear hInd (hF a) (hF b) (hF c) hAb
      (hCross a (Or.inl rfl)) (hCross b (Or.inr rfl))
    simpa only [q2, q17, q6, q13, mul_one] using hDet
  have hFirst : ({F a, F b} : Finset ℝ²) ∈ w.secants := by
    rw [← hSame]
    simp [q0.secants]
  have hSecond : ({F c, F d} : Finset ℝ²) ∈ w.secants := by
    rw [← hSame]
    simp [q0.secants]
  have hPa := (q0.secant_spec hRep hFirst).2.2
  have hPc := (q0.secant_spec hRep hSecond).2.2
  rw [span_pair_coe] at hPa hPc
  exact ⟨hAb, hCd, hDisjF, hLines, hPa, hPc⟩

private noncomputable def realSample (F : Fin 5 ↪ ℝ²) : ℝ² × Fin 2 → ℝ :=
  extendSpecialization F (fun z => (q19 z : ℝ))

private theorem q0.eval_at_real_sample (w : q0 (Fin 5)) (F : Fin 5 ↪ ℝ²) :
    (w.map F).eval (realSample F) =
      q18 (Int.castRingHom ℝ) (w.eval q19) := by
  cases w <;> simp [q0.map, q0.eval, q4, realSample, meet]

private theorem five_anchor_matches_impossible {B U : Finset ℝ²} (hInd : q12 B)
    (hU : U.card = 5) (hUB : U ⊆ B)
    (P : Fin 4 ↪ ℝ²) (W : Fin 4 → q0 ℝ²) (hRep : ∀ i, (W i).Rep (P i))
    (hWU : ∀ i, (W i).support ⊆ U)
    (hCross : ∀ i, ∃ a b c d, W i = .intersection a b c d)
    (hD : ∀ i j, i ≠ j → Disjoint (W i).secants (W j).secants)
    (hCol : ∀ i j k, q3 (q5 (P i)) (q5 (P j)) (q5 (P k)) = 0) :
    False := by
  let eq := (U.equivFinOfCardEq hU).symm
  let F : Fin 5 ↪ ℝ² := ⟨fun i => (eq i).val, Subtype.val_injective.comp eq.injective⟩
  have hFU (i : Fin 5) : F i ∈ U := (eq i).prop
  have hOnto (a : ℝ²) (ha : a ∈ U) : ∃ i, F i = a :=
    ⟨eq.symm ⟨a,ha⟩, congrArg Subtype.val (eq.apply_symm_apply ⟨a,ha⟩)⟩
  have hCode (i : Fin 4) : ∃ r : Fin 15,
      ((q1 r).map F).secants = (W i).secants := by
    obtain ⟨a,b,c,d, he⟩ := hCross i
    have hi := hRep i
    have hu := hWU i
    rw [he] at hi hu ⊢
    exact matching_code_exists F hOnto hu hi
  choose code hCode using hCode
  have hCard (r : Fin 15) : (q1 r).secants.card = 2 := by
    rcases hLabels : matchingLabels r with ⟨a,b,c,d⟩
    have hc := matching_valid r
    rw [hLabels] at hc
    exact hc.2.2.2
  have hDisj (i j : Fin 4) (hij : i ≠ j) :
      Disjoint (q1 (code i)).secants (q1 (code j)).secants := by
    apply (Finset.disjoint_map (pairEmbedding F)).mp
    rw [← q0.secants_map, ← q0.secants_map, hCode i, hCode j]
    exact hD i j hij
  have hInj : Function.Injective code := by
    intro i j hEq
    by_contra hij
    have h := hDisj i j hij
    rw [hEq, disjoint_self_iff_empty] at h
    have hc := hCard (code j)
    rw [h, card_empty] at hc
    omega
  let codes := (univ : Finset (Fin 4)).image code
  have hFour : codes.card = 4 := by simp [codes, card_image_of_injective _ hInj]
  have hPair : (codes : Set (Fin 15)).PairwiseDisjoint (fun r => (q1 r).secants) := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.mp (show a ∈ codes from ha)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (show b ∈ codes from hb)
    exact hDisj i j (fun he => hab (congrArg code he))
  have hEight : (codes.biUnion fun r => (q1 r).secants).card = 8 := by
    rw [card_biUnion hPair]
    simp [hCard, hFour]
  obtain ⟨i, hi, j, hj, k, hk, hDet⟩ := four_matchings_certificate codes
    (mem_powersetCard.mpr ⟨subset_univ _, hFour⟩) hEight
  obtain ⟨i', -, rfl⟩ := mem_image.mp (show i ∈ codes from hi)
  obtain ⟨j', -, rfl⟩ := mem_image.mp (show j ∈ codes from hj)
  obtain ⟨k', -, rfl⟩ := mem_image.mp (show k ∈ codes from hk)
  let M (l : Fin 4) := (q1 (code l)).map F
  have hMB (l : Fin 4) : (M l).support ⊆ B :=
    (q1 (code l)).mapped_support_subset F (fun m => hUB (hFU m))
  have hMP (l : Fin 4) : (M l).Rep (P l) :=
    matching_mapped_rep hInd F (fun m => hUB (hFU m)) (code l) (hRep l) (hCode l)
  have hBase := (q16 (hMP i') (hMP j') (hMP k')).mpr (hCol i' j' k')
  have hSpecial := local_specialization hInd (hMB i') (hMB j') (hMB k') hBase (realSample F)
  dsimp [M] at hSpecial
  rw [q0.eval_at_real_sample, q0.eval_at_real_sample, q0.eval_at_real_sample,
    ← map_determinant] at hSpecial
  exact hDet (Int.cast_injective (α := ℝ) (by simpa only [Int.coe_castRingHom, Int.cast_zero] using hSpecial))




private theorem nonsecant_four_line_impossible {B : Finset ℝ²} (hInd : q12 B)
    {ℓ : AffineSubspace ℝ ℝ²} (P : Fin 4 ↪ ℝ²) (W : Fin 4 → q0 ℝ²)
    (hRep : ∀ i, (W i).Rep (P i)) (hWB : ∀ i, (W i).support ⊆ B)
    (hOn : ∀ i, P i ∈ ℓ) (hLine : ∀ i j, i ≠ j → line[ℝ,P i,P j] = ℓ)
    (hNoSecant : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ℓ ≠ line[ℝ,b,c]) : False := by
  have hForbidden (i j : Fin 4) (hij : i ≠ j) {E : Finset ℝ²}
      (hEB : E ⊆ B) (hE : E.card = 2)
      (hp : P i ∈ affineSpan ℝ (E : Set ℝ²)) (hq : P j ∈ affineSpan ℝ (E : Set ℝ²)) :
      False := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hE
    rw [span_pair_coe] at hp hq
    exact hNoSecant a (hEB (by simp)) b (hEB (by simp)) hab
      ((hLine i j hij).symm.trans (q15 hab (P.injective.ne hij) hp hq))
  have hDisj (i j : Fin 4) (hij : i ≠ j) : Disjoint (W i).secants (W j).secants := by
    apply disjoint_left.mpr
    intro E hi hj
    obtain ⟨hE, hSub, hp⟩ := q0.secant_spec (hRep i) hi
    exact hForbidden i j hij (hSub.trans (hWB i)) hE hp (q0.secant_spec (hRep j) hj).2.2
  have hMany {a : ℝ²} {i : Fin 4} (ha : a ∈ (W i).support) :
      3 ≤ ((univ : Finset (Fin 4)).filter (fun j => a ∈ (W j).support)).card :=
    anchor_multiplicity hInd P W hRep hWB hOn hLine hNoSecant ha
  have hNotAnchor (i : Fin 4) (a : ℝ²) (haW : W i = .anchor a) : False := by
    have ha : a ∈ (W i).support := by simp [haW, q0.support]
    let members := (univ : Finset (Fin 4)).filter (fun j => a ∈ (W j).support)
    have hm : 3 ≤ members.card := hMany ha
    have hi : i ∈ members := mem_filter.mpr ⟨mem_univ _, ha⟩
    have hPos : 0 < (members.erase i).card := by
      rw [card_erase_of_mem hi]
      omega
    obtain ⟨j,hj⟩ := card_pos.mp hPos
    obtain ⟨hji, hjIn⟩ := mem_erase.mp hj
    have haJ := (mem_filter.mp hjIn).2
    have hAeq : P i = a := by simpa [haW, q0.Rep] using hRep i
    rcases q0.secant_of_member (hRep j) haJ with heq | ⟨E, hE, haE⟩
    · exact P.injective.ne hji (heq.trans hAeq.symm)
    · obtain ⟨hSize, hSub, hjOn⟩ := q0.secant_spec (hRep j) hE
      have hiOn : P i ∈ affineSpan ℝ (E : Set ℝ²) := by
        rw [hAeq]
        exact subset_affineSpan ℝ _ haE
      exact hForbidden i j hji.symm (hSub.trans (hWB j)) hSize hiOn hjOn
  have hCross (i : Fin 4) : ∃ a b c d, W i = .intersection a b c d := by
    cases e : W i with
    | anchor a => exact (hNotAnchor i a e).elim
    | intersection a b c d => exact ⟨a,b,c,d,rfl⟩
  let U := (univ : Finset (Fin 4)).biUnion (fun i => (W i).support)
  have hWU (i : Fin 4) : (W i).support ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hUB : U ⊆ B := by
    intro a ha
    obtain ⟨i, -, hAi⟩ := mem_biUnion.mp ha
    exact hWB i hAi
  have hUpper : U.card ≤ 5 := at_most_five_anchors U (fun i => (W i).support)
    (fun i => (W i).support_card_le) (fun a ha => by
      obtain ⟨i, -, hAi⟩ := mem_biUnion.mp ha
      exact hMany hAi)
  have hTwo (i : Fin 4) : (W i).secants.card = 2 := by
    obtain ⟨a,b,c,d,hwi⟩ := hCross i
    have h := hRep i
    rw [hwi] at h ⊢
    obtain ⟨-, -, hD, -, -, -⟩ := h
    apply card_pair
    intro eq
    exact disjoint_left.mp hD (show a ∈ ({a,b} : Finset ℝ²) by simp) (by rw [← eq]; simp)
  have hLower : 5 ≤ U.card := four_disjoint_secant_pairs_need_five U (fun i => (W i).secants)
    hTwo (fun i E hE => by
      obtain ⟨hCard, hSub, -⟩ := q0.secant_spec (hRep i) hE
      exact mem_powersetCard.mpr ⟨hSub.trans (hWU i), hCard⟩) hDisj
  apply five_anchor_matches_impossible hInd (le_antisymm hUpper hLower)
    hUB P W hRep hWU hCross hDisj
  intro i j k
  by_cases hij : i = j
  · subst j
    simp [q3]
  · apply (q10 (P.injective.ne hij)).mp
    rw [hLine i j hij]
    exact hOn k

private theorem rich_line_is_anchor_secant (T B : Finset ℝ²) (hInd : q12 B)
    (hGenerated : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    (ℓ : AffineSubspace ℝ ℝ²) (hℓ : ℓ ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ℓ = line[ℝ,a,b] := by
  by_contra! hNoSecant
  simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hℓ
  obtain ⟨⟨a, _, b, _, hab, hSub⟩, hCount⟩ := hℓ
  have hEq : ℓ = line[ℝ,a,b] := by first | exact hSub | exact hSub.symm
  let points := T.filter (fun p => p ∈ ℓ)
  have hSet : (points : Set ℝ²) = (ℓ : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    change p ∈ T.filter (fun p => p ∈ ℓ) ↔ p ∈ ℓ ∧ p ∈ T
    simp [and_comm]
  have hFour : points.card = 4 := by
    rw [← Set.ncard_coe_finset, hSet]
    exact hCount
  let eq := (points.equivFinOfCardEq hFour).symm
  let P : Fin 4 ↪ ℝ² := ⟨fun i => (eq i).val, Subtype.val_injective.comp eq.injective⟩
  have hMem (i : Fin 4) : P i ∈ points := (eq i).prop
  have hOn (i : Fin 4) : P i ∈ ℓ := (mem_filter.mp (hMem i)).2
  have hLine (i j : Fin 4) (hij : i ≠ j) : line[ℝ,P i,P j] = ℓ := by
    rw [hEq]
    exact q15 hab (P.injective.ne hij) (hEq ▸ hOn i) (hEq ▸ hOn j)
  have hW (i : Fin 4) : ∃ w : q0 ℝ², w.support ⊆ B ∧ w.Rep (P i) :=
    witness_of_generation (hGenerated (P i) (mem_filter.mp (hMem i)).1)
  choose W hWB hRep using hW
  exact nonsecant_four_line_impossible hInd P W hRep hWB hOn hLine hNoSecant

/-- Four-point lines from locally independent anchors are all anchor secants. -/
theorem local_generic_anchor_bound :
    ∀ T B : Finset ℝ², B ⊆ T → q12 B →
      (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ B.card.choose 2 := by
  intro T B _ hInd hGenerated
  exact count_of_anchor_secants T B (rich_line_is_anchor_secant T B hInd hGenerated)



end Erdos101GenericAnchors

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6.H1 := by
  exact Erdos101GenericAnchors.local_generic_anchor_bound
