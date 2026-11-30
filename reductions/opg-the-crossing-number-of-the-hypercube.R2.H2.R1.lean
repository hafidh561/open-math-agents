import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R2

/-!
# Reduction of `opg-the-crossing-number-of-the-hypercube.R2.H2`

Credit: @hafidh561

The step `R2.H2` is the integer core
`∀ k, ∃ N, ∀ d ≥ N, (k+1) * |32 cr(Q_d) - 5·4^d| < 32·4^d`,
which is exactly the two-sided convergence `cr(Q_d)/4^d → 5/32`.

The split below separates the two directions.

* `H1` is the **upper bound** `cr(Q_d) ≤ (5/32)·4^d` for every `d`.  This is a
  published theorem (L. Faria and C. M. H. de Figueiredo, *On Eggleton and Guy's
  conjectured upper bound for the crossing number of the n-cube*, Math. Slovaca
  50 (2000) 271-287; also Faria, Figueiredo, Sýkora, Vrt'o, J. Graph Theory 59
  (2008)), and it is missing from Mathlib.
* `H2` is the **asymptotic lower bound** `cr(Q_d) ≥ (5/32 - ε) 4^d` eventually,
  for every `ε > 0`.  This is the open half of the Erdős–Guy conjecture.

Each hypothesis is strictly weaker than the target: it is one of the two
directions of a two-sided convergence.  `main` proves the target from the two of
them by converting the real-valued convergence into the integer absolute-value
bound.
-/

namespace OMA.R_opg_the_crossing_number_of_the_hypercube_R2_H2_R1

open Filter Topology OMA.S_opg_the_crossing_number_of_the_hypercube

/-- Upper bound (Faria–de Figueiredo): `cr(Q_d) ≤ (5/32) 4^d` for every `d`. -/
def H1 : Prop :=
  ∀ d : ℕ, (cr (hypercube d) : ℝ) ≤ 5 / 32 * (4 : ℝ) ^ d

/-- Asymptotic lower bound (the open half of the Erdős–Guy conjecture). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    (5 / 32 - ε) * (4 : ℝ) ^ d ≤ (cr (hypercube d) : ℝ)

theorem main : H1 → H2 → OMA.R_opg_the_crossing_number_of_the_hypercube_R2.H2 := by
  intro h1 h2 k
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have heps : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2 _ heps)
  refine ⟨N, fun d hd => ?_⟩
  set c : ℝ := (cr (hypercube d) : ℝ) with hc
  set D : ℝ := (4 : ℝ) ^ d with hD
  have hDpos : (0 : ℝ) < D := by positivity
  have hlow : (5 / 32 - 1 / (2 * ((k : ℝ) + 1))) * D ≤ c := by
    have := hN d hd
    simpa [c, D, div_eq_mul_inv] using this
  have hup : c ≤ 5 / 32 * D := by
    have := h1 d
    simpa [c, D] using this
  -- multiply the lower bound by `32 * (k+1)` to clear the denominator
  have hmul32 : 5 * D * ((k : ℝ) + 1) - 16 * D ≤ 32 * c * ((k : ℝ) + 1) := by
    have hm := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ 32 * ((k : ℝ) + 1))
    have he : (5 / 32 - 1 / (2 * ((k : ℝ) + 1))) * D * (32 * ((k : ℝ) + 1))
        = 5 * D * ((k : ℝ) + 1) - 16 * D := by
      field_simp
      ring
    rw [he] at hm
    calc 5 * D * ((k : ℝ) + 1) - 16 * D ≤ c * (32 * ((k : ℝ) + 1)) := hm
      _ = 32 * c * ((k : ℝ) + 1) := by ring
  have hprod : ((k : ℝ) + 1) * (32 * c - 5 * D)
      = 32 * c * ((k : ℝ) + 1) - 5 * D * ((k : ℝ) + 1) := by ring
  have hm2 : -(32 * D) < ((k : ℝ) + 1) * (32 * c - 5 * D) := by
    rw [hprod]
    linarith [hmul32, hDpos]
  have hp2 : ((k : ℝ) + 1) * (32 * c - 5 * D) < 32 * D := by
    rw [hprod]
    have hu : 32 * c ≤ 5 * D := by linarith [hup]
    have hnonneg : (0 : ℝ) ≤ ((k : ℝ) + 1) := le_of_lt hk
    have hle : (32 * c - 5 * D) * ((k : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hnonneg
    nlinarith [hle, hDpos]
  have hC : ((k : ℝ) + 1) * |32 * c - 5 * D| < 32 * D := by
    have habs : |((k : ℝ) + 1) * (32 * c - 5 * D)| < 32 * D := abs_lt.mpr ⟨hm2, hp2⟩
    rwa [abs_mul, abs_of_pos hk] at habs
  -- transfer the real inequality to the integers
  have hcast1 : (((32 * ((cr (hypercube d) : ℕ) : ℤ) - 5 * (4 : ℤ) ^ d : ℤ)) : ℝ)
      = 32 * c - 5 * D := by
    rw [hc, hD]
    push_cast
    ring
  have hcast : ((((k : ℤ) + 1) * |32 * ((cr (hypercube d) : ℕ) : ℤ) - 5 * (4 : ℤ) ^ d| : ℤ) : ℝ)
      = ((k : ℝ) + 1) * |32 * c - 5 * D| := by
    push_cast
    rw [hc, hD]
  have hDcast : (((32 * (4 : ℤ) ^ d : ℤ)) : ℝ) = 32 * D := by
    rw [hD]
    push_cast
    ring
  have hR : ((((k : ℤ) + 1) * |32 * ((cr (hypercube d) : ℕ) : ℤ) - 5 * (4 : ℤ) ^ d| : ℤ) : ℝ)
      < ((32 * (4 : ℤ) ^ d : ℤ) : ℝ) := by
    rw [hcast, hDcast]
    exact hC
  exact_mod_cast hR

end OMA.R_opg_the_crossing_number_of_the_hypercube_R2_H2_R1
