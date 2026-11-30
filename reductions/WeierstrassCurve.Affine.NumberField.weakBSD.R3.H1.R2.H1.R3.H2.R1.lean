import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3

/-!
# Split H2 by the region of absolute convergence

The target `H2` asks for local uniform convergence of the exponentially
smoothed partial sums on the half-plane `Re s > 1/2`.  The Dirichlet series
converges absolutely only on `Re s > 3/2`: a merged step of this repository
(`WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H1`) proves absolute
summability of the coefficients there, for every number field `K`.  The
Weierstrass M-test then gives locally uniform convergence on `Re s > 3/2`
(that passage is not yet in Mathlib, so it is the first hypothesis).

The genuinely new content is the strip `1/2 < Re s < 2`, where the limit
cannot be obtained by absolute convergence.  The second hypothesis restricts
the target to that strip; the two open sets overlap in `3/2 < Re s < 2`,
where the two limits agree because both are pointwise limits of the same
sequence, so they glue to one limit function on the whole half-plane.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1

open Filter Set
open scoped Topology

/-- Local uniform convergence of the smoothed partial sums on the
absolute-convergence half-plane `Re s > 3/2`.  This follows from the merged
absolute-summability theorem for the coefficients by the Weierstrass
M-test; the M-test passage is not in Mathlib. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
          Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        G Filter.«atTop» {s : ℂ | 3 / 2 < s.«re»}

/-- Local uniform convergence on the strip `1/2 < Re s < 2`, where the
Dirichlet series is not absolutely convergent.  This is the strictly smaller
form of the target: only the open strip, not the whole half-plane. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
          Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        G Filter.«atTop» {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H2 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨G1, hG1⟩ := h1 K E
  obtain ⟨G2, hG2⟩ := h2 K E
  let F : ℕ → ℂ → ℂ := fun n s ↦ ∑ m ∈ Finset.range n,
    Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
      LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m
  let G : ℂ → ℂ := fun s ↦ if 3 / 2 < s.«re» then G1 s else G2 s
  have hU1 : IsOpen {s : ℂ | 3 / 2 < s.«re»} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU2 : IsOpen {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hagree : ∀ z : ℂ, 3 / 2 < z.«re» → z.«re» < 2 → G1 z = G2 z := by
    intro z hz1 hz2
    exact tendsto_nhds_unique (hG1.tendsto_at hz1) (hG2.tendsto_at ⟨by linarith, hz2⟩)
  have h1' : TendstoLocallyUniformlyOn F G Filter.«atTop» {s : ℂ | 3 / 2 < s.«re»} :=
    hG1.congr_right fun z hz ↦ by
      have hz' : 3 / 2 < z.«re» := hz
      simp only [G]
      rw [if_pos hz']
  have h2' : TendstoLocallyUniformlyOn F G Filter.«atTop»
      {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2} :=
    hG2.congr_right fun z hz ↦ by
      have hz2 : z.«re» < 2 := hz.2
      by_cases hr : 3 / 2 < z.«re»
      · simp only [G]
        rw [if_pos hr]
        exact (hagree z hr hz2).symm
      · simp only [G]
        rw [if_neg hr]
  refine ⟨G, ?_⟩
  have hU : ({s : ℂ | 3 / 2 < s.«re»} ∪ {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2})
      = {s : ℂ | 1 / 2 < s.«re»} := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases hx with h | ⟨h, -⟩
      · linarith
      · linarith
    · intro h
      by_cases hr : 3 / 2 < s.«re»
      · exact Or.inl hr
      · exact Or.inr ⟨h, by linarith⟩
  rw [← hU]
  exact h1'.union hU1 hU2 h2'

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1
