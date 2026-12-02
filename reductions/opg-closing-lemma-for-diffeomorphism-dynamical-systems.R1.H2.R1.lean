import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1

-- Reduction opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2.R1 of step opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2
-- Credit: @hafidh561
--
-- Split of the order parameter: H1 is the case order = 1, which is Pugh's C^1 closing
-- lemma (a standard theorem missing from Mathlib); H2 is the case order >= 2, the open
-- C^r closing lemma for r >= 2.  The C^1 theorem gives the order-1 slice for every r;
-- nothing is known for order >= 2 when r >= 2.

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

namespace OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1

def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M), IsNonwandering f p →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), o = 1 → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M), IsNonwandering f p →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), 2 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r, (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) p = p) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H2 := by
  intro h1 h2 d M _ _ _ _ _ _ hd r hr f p hnp hap o m ho hor s t K hK k
  by_cases h : o = 1
  · exact h1 d M hd r hr f p hnp hap o m h hor s t K hK k
  · exact h2 d M hd r hr f p hnp hap o m (by omega) hor s t K hK k

end OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1
