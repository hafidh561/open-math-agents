import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2

/-!
# Reduction R2 of step Erdos40.erdos_40.variants.weaker.R2.H1

H1 of the parent reduction is the cap-four core: a set with `sumRep A n ≤ 4`, no
square-root-dense positive shift intersection, logarithmic short-difference
multiplicity, a positive proportion of popular differences in linear windows and a
positive proportion of saturated sums (`sumRep A n = 4`) is not square-root dense.

The ancestor file already proves that a square-root-dense set with a dense positive
shift intersection has no cap `4` (halving the cap on `A ∩ (A - d)` reduces it to a
cap-`2` set, which is not square-root dense). Hence the target splits into the two
complementary cases below.

* `H1` is the remaining open case: saturation of the cap forces *some* positive shift
  intersection to be square-root dense.
* `H2` is the complementary case, in which such a dense shift intersection exists and
  contradicts the cap bound.

Credit: @hafidh561
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R2

open AdditiveCombinatorics Filter Asymptotics Real Set

open Classical in
/-- Saturated sums (`sumRep A n = 4`) on a positive proportion of every long initial
segment force a positive shift intersection `{x | x ∈ A ∧ x + d ∈ A}` that is
square-root dense. This is the remaining cap-four core. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
      (∃ C M P₀ : ℕ, 0 < C ∧ 1 ≤ M ∧ ∀ P ≥ P₀,
        P ≤ C * ((Finset.Icc 1 (2 * M * P)).filter (fun n ↦ sumRep A n = 4)).card) →
      ∃ d : ℕ, 0 < d ∧
        ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
          (fun N ↦ (({x | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 N).ncard : ℝ)))

open Classical in
/-- The complementary case: a cap-four set with a square-root-dense positive shift
intersection is not square-root dense. This is the cap-halving case already available
from the ancestor reduction, stated here as a separate hypothesis. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
      (∃ d : ℕ, 0 < d ∧
        ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
          (fun N ↦ (({x | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 N).ncard : ℝ)))) →
      ¬ ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop] (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2.H1 := by
  intro h1 h2 A hcap hshift hlog hpop hsat
  obtain ⟨d, hd, hS⟩ := h1 A hcap hsat
  exact h2 A hcap ⟨d, hd, hS⟩

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R2
