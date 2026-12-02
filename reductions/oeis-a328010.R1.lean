import OMAStatements.S_oeis_a328010
import Mathlib

-- Reduction oeis-a328010.R1 of A328010: The 5x + 1 sequence beginning at 17.
-- Credit: @hafidh561
--
-- `OMA.S_oeis_a328010.main` asks that the 5x+1 map `step z = if z % 2 = 0 then z/2 else 5*z+1`
-- has only finitely many periodic points on `Z`.  The unrestricted conjecture is open.
--
-- We split the target into the two genuinely different ingredients it needs.
--
-- * `H1` is the open combinatorial core, in the classical `x -> 4x+1`-free formulation:
--   the return times of periodic points are uniformly bounded.  The target implies `H1`
--   (a finite set of periodic points has finitely many minimal periods, so a maximum `K`
--   exists).  `H1` does not mention finiteness at all: it is a uniform bound on one
--   natural-number invariant of each orbit.
--
-- * `H2` is a concrete statement about a single iterate of `step`: for every `t >= 2`
--   the set of fixed points of `step^[t]` is finite (the `t = 1` case is proved below as
--   `fix_one_finite`).  This is strictly smaller than the target: every fixed point of
--   `step^[t]` with `t >= 1` is periodic.  The standard proof is a parity-pattern count:
--   a fixed point of `step^[t]` determines the parity of its `t` inputs, and for a fixed
--   parity pattern `step^[t]` is the affine map `z |-> (5^k*z+b)/2^e` with `5^k != 2^e`
--   (for `t >= 1`), which has at most one fixed point; hence `#(Fix (step^[t])) <= 2^t`.
--
-- `main` proves that `H1` and `H2` together give the target: a periodic point returns in
-- time `t <= K`, hence lies in `Fix (step^[t])` for some `t`, and a finite union of finite
-- sets is finite.  The only ingredient not formalized here is `H2`, an elementary finite
-- statement about each fixed power of the map, and the open uniform-bound `H1`.

namespace OMA.R_oeis_a328010_R1

open Function

/-- The open combinatorial core: the return times of all periodic points of the 5x+1 map
are uniformly bounded. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ z : ℤ, z ∈ Function.periodicPts OMA.S_oeis_a328010.step →
    ∃ t : ℕ, 0 < t ∧ t ≤ K ∧ OMA.S_oeis_a328010.step^[t] z = z

/-- Fixed points of every iterate `step^[t]`, `t >= 2`, are finite.  (The `t = 1` case is
proved unconditionally below.) -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ({z : ℤ | OMA.S_oeis_a328010.step^[t] z = z} : Set ℤ).Finite

/-! ### The `step z = z` case and the preimage structure of `step` -/

lemma eq_two_mul_step {x : ℤ} (hx : x % 2 = 0) :
    x = 2 * OMA.S_oeis_a328010.step x := by
  unfold OMA.S_oeis_a328010.step
  rw [if_pos hx]
  have h2 : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
  exact (Int.mul_ediv_cancel' h2).symm

lemma eq_div_five_step {x : ℤ} (hx : x % 2 ≠ 0) :
    x = (OMA.S_oeis_a328010.step x - 1) / 5 := by
  unfold OMA.S_oeis_a328010.step
  rw [if_neg hx]
  have h : 5 * x + 1 - 1 = 5 * x := by ring
  rw [h]
  exact (Int.mul_ediv_cancel_left x (by norm_num)).symm

/-- Every preimage under `step` of a point `w` is either `2 * w` or `(w - 1) / 5`. -/
lemma preimage_subset (S : Set ℤ) :
    OMA.S_oeis_a328010.step ⁻¹' S ⊆
      (fun w : ℤ => 2 * w) '' S ∪ (fun w : ℤ => (w - 1) / 5) '' S := by
  intro x hx
  by_cases hpar : x % 2 = 0
  · left
    exact ⟨OMA.S_oeis_a328010.step x, hx, (eq_two_mul_step hpar).symm⟩
  · right
    exact ⟨OMA.S_oeis_a328010.step x, hx, (eq_div_five_step hpar).symm⟩

lemma finite_preimage {S : Set ℤ} (hS : S.Finite) :
    (OMA.S_oeis_a328010.step ⁻¹' S).Finite :=
  Set.Finite.subset ((hS.image _).union (hS.image _)) (preimage_subset S)

/-- The only fixed point of `step z = z` is `0`. -/
lemma fix_one_finite : ({z : ℤ | OMA.S_oeis_a328010.step^[1] z = z} : Set ℤ).Finite := by
  apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
  intro z hz
  simp only [Set.mem_setOf_eq, Function.iterate_one] at hz
  by_cases hpar : z % 2 = 0
  · have h := eq_two_mul_step hpar
    rw [hz] at h
    have hz0 : z = 0 := by omega
    simpa using hz0
  · have hz' : 5 * z + 1 = z := by
      simpa only [OMA.S_oeis_a328010.step, if_neg hpar] using hz
    omega

/-! ### Finiteness of the target from the two hypotheses -/

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328010.main := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h1
  have hfix : ∀ t : ℕ, 1 ≤ t →
      ({z : ℤ | OMA.S_oeis_a328010.step^[t] z = z} : Set ℤ).Finite := by
    intro t ht
    rcases Nat.lt_or_ge t 2 with hlt | hge
    · interval_cases t
      exact fix_one_finite
    · exact h2 t hge
  have hS : (⋃ t ∈ Finset.Icc 1 K,
      ({z : ℤ | OMA.S_oeis_a328010.step^[t] z = z} : Set ℤ)).Finite := by
    apply Set.Finite.biUnion
    · exact Finset.finite_toSet _
    · intro t ht
      exact hfix t (Finset.mem_Icc.mp ht).1
  apply Set.Finite.subset hS
  intro z hz
  obtain ⟨t, ht0, htK, htz⟩ := hK z hz
  exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht0, htK⟩, htz⟩

end OMA.R_oeis_a328010_R1
