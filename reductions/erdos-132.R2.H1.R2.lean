import OMAReductions.R_erdos_132_R2

-- Reduction erdos-132.R2.H1.R2 of step erdos-132.R2.H1
-- Credit: @hafidh561

/-!
# Two published cases of step erdos-132.R2.H1

Step erdos-132.R2.H1 asks: an `n`-point planar set (`n ≥ 5`) with at most `n / 2` distinct
distances and more than `n / 5` points in its first two convex layers has two rare distances
(each realised by at least one and at most `n` pairs).

This step removes from it the two cases settled by Clemen, Dumitrescu and Liu, *On
multiplicities of interpoint distances* (arXiv:2505.04283):

* H1 is Theorem 1.2 of the paper: a set of at least five points in convex position has two rare
  distances.  Their theorem gives a non-diameter distance of multiplicity at most `n`, and the
  diameter has multiplicity at most `n` by Hopf--Pannwitz.
* H2 is the consequence of Theorem 1.3 of the paper: if `3 * (|L1| + |L2|) ≤ 2 * n`, where
  `L1`, `L2` are the first two convex layers, then there is a non-diameter distance of
  multiplicity at most `n`, hence two rare distances.  Here `|L1| + |L2|` is
  `|A \ peel^[2] A|`.
* H3 is what is left: sets with at least one non-extreme point and more than `2n/3` points in
  the first two convex layers.

The proof of `main` is the case analysis on `3 * |A \ peel^[2] A| ≤ 2 * |A|` and on convex
position.
-/

namespace OMA.R_erdos_132_R2_H1_R2

open scoped Classical
open OMA.S_erdos_132 (rareDistances)

/-- Clemen--Dumitrescu--Liu, Theorem 1.2: a set of at least five points in convex position
has two rare distances. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    (∀ c ∈ A, c ∉ convexHull ℝ (↑(A.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    2 ≤ (rareDistances A).card

/-- Consequence of Clemen--Dumitrescu--Liu, Theorem 1.3 and Hopf--Pannwitz: if the first two
convex layers have at most `2n/3` points in total, there are two rare distances. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card
      ≤ 2 * A.card →
    2 ≤ (rareDistances A).card

/-- What is left of step erdos-132.R2.H1: sets with a non-extreme point and more than `2n/3`
points in the first two convex layers. -/
def H3 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    A.card < 5 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    ¬ (∀ c ∈ A, c ∉ convexHull ℝ (↑(A.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    2 ≤ (rareDistances A).card

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R2.H1 := by
  intro hconv hsmall hres
  unfold H1 at hconv
  unfold H2 at hsmall
  unfold H3 at hres
  intro A hA5 hD hpeel
  by_cases hsplit : 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card
      ≤ 2 * A.card
  · exact hsmall A hA5 hsplit
  · by_cases hcv : ∀ c ∈ A, c ∉ convexHull ℝ (↑(A.erase c) : Set (EuclideanSpace ℝ (Fin 2)))
    · exact hconv A hA5 hcv
    · exact hres A hA5 hD hpeel (by omega) hcv

end OMA.R_erdos_132_R2_H1_R2
