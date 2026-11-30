import OMAStatements.S_oeis_a234937
import Mathlib.Tactic

/-!
# Reduction oeis-a234937.R1 of step A234937 (Lehmer's conjecture on the Ramanujan tau function)

Credit: @hafidh561

The target is Lehmer's conjecture: `tau m ≠ 0` for every `m ≥ 1`, where `tau m` is the
coefficient of `X^(m-1)` in `∏_{k=1..m} (1 - X^k)^24`, i.e. the Ramanujan tau function
`A000594`. This is open (checked numerically far beyond the range below but not proved).

This file proves the finite range `1 ≤ m ≤ 40` inside Lean, by an explicit coefficient
recurrence, and leaves the tail as the hypothesis.

* `H1`: the claim for odd `m > 40`.
* `H2`: the claim for even `m > 40`.

Proved here (kernel evaluation only, no `native_decide`):
* `hexp`: `(1 - X^k)^24 = ∑_{j ≤ 24} (-X^k)^j * C(24,j)` in `ℤ[X]`;
* `coeff_term`: the coefficient of `p * (-X^k)^j * C(24,j)` at `d`;
* `coeff_step`, `coeff_cs`: the coefficients of `∏_{k=1..m} (1 - X^k)^24` up to degree `40`
  equal the entries of the recursively defined integer list `cs m`, by induction on `m`
  (each step only touches lower coefficients, so a fixed list length `41` suffices);
* `tau_eq`: `tau m = (cs m).getD (m-1) 0` for `m ≤ 40`;
* `finite`: `tau m ≠ 0` for `1 ≤ m ≤ 40`, by `interval_cases` and `decide`;
* `main`: split the tail by the parity of `m`.
-/

namespace OMA.R_oeis_a234937_R1

open Polynomial Finset
open OMA.S_oeis_a234937

/-- Bound of the finite part proved here. -/
private def NN : ℕ := 40

private noncomputable def poly (m : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc 1 m, (1 - X ^ k) ^ 24

private def bc (j : ℕ) : ℤ := (-1) ^ j * (Nat.choose 24 j : ℤ)

private def c0 : List ℤ := 1 :: List.replicate NN 0

private def step (k : ℕ) (c : List ℤ) : List ℤ :=
  (List.range c.length).map fun d =>
    ∑ j ∈ Finset.range 25, bc j * (if k * j ≤ d then c.getD (d - k * j) 0 else 0)

private def cs : ℕ → List ℤ
| 0 => c0
| (m+1) => step (m+1) (cs m)

private lemma c0_length : c0.length = NN + 1 := by
  simp [c0]

private lemma step_length (k : ℕ) (c : List ℤ) : (step k c).length = c.length := by
  simp [step]

private lemma cs_length (m : ℕ) : (cs m).length = NN + 1 := by
  induction m with
  | zero => simp [cs, c0_length]
  | succ m ih => simp [cs, step_length, ih]

private lemma c0_getD (d : ℕ) (hd : d < NN + 1) :
    c0.getD d 0 = if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp [c0]
  | succ d =>
      have hd' : d < NN := by omega
      simp only [c0, List.getD_cons_succ]
      rw [List.getD_replicate (0 : ℤ) (i := d) (n := NN) (by omega)]
      simp

private lemma poly_succ (m : ℕ) : poly (m+1) = poly m * (1 - X^(m+1))^24 := by
  simp [poly, Finset.prod_Icc_succ_top]

private lemma hexp (k : ℕ) :
    (1 - X^k : ℤ[X])^24 = ∑ j ∈ Finset.range 25, (-(X^k))^j * (Nat.choose 24 j : ℤ[X]) := by
  have h : (1 - X^k : ℤ[X]) = (-(X^k)) + 1 := by ring
  rw [h, add_pow]
  simp [one_pow]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma coeff_term (p : ℤ[X]) (k j d : ℕ) :
    (p * (-(X^k))^j * (Nat.choose 24 j : ℤ[X])).coeff d =
      bc j * (if k*j ≤ d then p.coeff (d - k*j) else 0) := by
  rw [neg_pow, ← pow_mul]
  rw [show (p * ((-1 : ℤ[X])^j * X ^ (k*j)) * (Nat.choose 24 j : ℤ[X]))
      = C (((-1 : ℤ)^j) * (Nat.choose 24 j : ℤ)) * (p * X^(k*j)) by
    rw [show ((-1 : ℤ[X])^j) = C ((-1 : ℤ)^j) by
      rw [show (-1 : ℤ[X]) = C (-1 : ℤ) by norm_num]
      rw [← C_pow]]
    rw [show ((Nat.choose 24 j : ℤ[X])) = C ((Nat.choose 24 j : ℤ)) from C_eq_natCast _]
    rw [C_mul]
    ring]
  rw [coeff_C_mul, coeff_mul_X_pow']
  rw [bc]

private lemma coeff_step (p : ℤ[X]) (c : List ℤ)
    (hc : ∀ d, d < c.length → p.coeff d = c.getD d 0) (k d : ℕ) (hd : d < c.length) :
    (p * (1 - X^k)^24).coeff d = (step k c).getD d 0 := by
  rw [hexp, Finset.mul_sum, coeff_finset_sum]
  simp only [← mul_assoc, coeff_term]
  have hsum : (∑ j ∈ Finset.range 25,
        bc j * (if k * j ≤ d then p.coeff (d - k * j) else 0)) =
      (∑ j ∈ Finset.range 25,
        bc j * (if k * j ≤ d then c.getD (d - k * j) 0 else 0)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    by_cases hkj : k * j ≤ d
    · rw [if_pos hkj, if_pos hkj, hc _ (by omega)]
    · rw [if_neg hkj, if_neg hkj]
  rw [hsum]
  rw [step, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_range (by simpa using hd), Option.map_some, Option.getD_some]

private lemma coeff_cs (m d : ℕ) (hd : d < NN + 1) :
    (poly m).coeff d = (cs m).getD d 0 := by
  induction m generalizing d with
  | zero =>
      rw [show cs 0 = c0 from rfl, c0_getD d hd]
      simp [poly, Polynomial.coeff_one]
  | succ m ih =>
      have hlen : d < (cs m).length := by rw [cs_length]; exact hd
      rw [poly_succ, cs]
      exact coeff_step _ _ (fun d' hd' => ih d' (by rwa [cs_length] at hd')) _ _ hlen

private lemma tau_eq (m : ℕ) (hm : m ≤ NN) : tau m = (cs m).getD (m-1) 0 := by
  unfold tau
  simpa [poly] using coeff_cs m (m-1) (by omega)

set_option maxRecDepth 1000000 in
private theorem finite (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ NN) : tau m ≠ 0 := by
  rw [tau_eq m hmN]
  have hm40 : m ≤ 40 := by simpa [NN] using hmN
  interval_cases m <;> decide

/-- The claim for odd `m > 40`. -/
def H1 : Prop := ∀ m : ℕ, NN < m → m % 2 = 1 → tau m ≠ 0

/-- The claim for even `m > 40`. -/
def H2 : Prop := ∀ m : ℕ, NN < m → m % 2 = 0 → tau m ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234937.main := by
  intro h1 h2 m hm
  by_cases hN : m ≤ NN
  · exact finite m hm hN
  · have hlt : NN < m := by omega
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact h2 m hlt (by omega)
    · exact h1 m hlt (by omega)

end OMA.R_oeis_a234937_R1
