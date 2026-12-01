import OMAStatements.S_oeis_a306431

/-!
# Reduction R2 for oeis-a306431

`x ∣ 1 + ∑_{k=1}^{x-1} k ^ (x - 1)` is the strong Giuga condition (OEIS A306431).

`H1` is the classical power-sum vanishing lemma over `ZMod p` (a standard fact absent from
Mathlib): for a prime `p` and an exponent `k` not divisible by `p - 1`, the `k`-th powers of all
residues mod `p` sum to `0`. `H2` is the residual open core: squarefree `x` satisfying also
Korselt's condition `p - 1 ∣ x - 1` for every prime `p ∣ x` (i.e. the Carmichael numbers).
The non-squarefree case and the case of a prime divisor violating Korselt's condition are
proved in this file (the latter from `H1`), so only the Carmichael core of Giuga's conjecture
is left.
-/

namespace OMA.R_oeis_a306431_R2

open OMA.S_oeis_a306431

/-- Power-sum vanishing over `ZMod p` (the standard lemma behind Korselt's criterion). -/
def H1 : Prop :=
  ∀ (p k : ℕ), p.Prime → ¬ (p - 1 ∣ k) → ∑ r ∈ Finset.range p, ((r : ZMod p) ^ k) = 0

/-- Squarefree `x` that is Carmichael (`p - 1 ∣ x - 1` for every prime `p ∣ x`) and satisfies the
Giuga condition is prime: the open core of Giuga's conjecture. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → Squarefree x → (∀ p : ℕ, p.Prime → p ∣ x → (p - 1) ∣ (x - 1)) →
    x ∣ G x → x.Prime

/-- If a prime `p ∣ x` has vanishing `(x-1)`-power residue sum mod `p`, then `x ∤ G x`. -/
theorem not_dvd_of_residue_sum_zero (x p : ℕ) (hp : p.Prime) (hx : 1 < x) (hpx : p ∣ x)
    (hres : ∑ j ∈ Finset.range p, ((j : ZMod p) ^ (x - 1)) = 0) : ¬ x ∣ G x := by
  intro hdvd
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ := hpx
  have hpdx : p ∣ x := ⟨m, hm⟩
  have hxmp : x = m * p := by rw [hm]; ring
  set f : ℕ → ZMod p := fun k => (k : ZMod p) ^ (x - 1) with hf
  have hper : ∀ n : ℕ, ∑ k ∈ Finset.range (n * p), f k = (n : ZMod p) * ∑ j ∈ Finset.range p, f j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * p = n * p + p by ring, Finset.sum_range_add, ih]
      have hshift : ∀ j ∈ Finset.range p, f (n * p + j) = f j := by
        intro j _
        simp only [hf]
        push_cast
        simp
      rw [Finset.sum_congr rfl hshift]
      push_cast
      ring
  have hsum0 : ∑ k ∈ Finset.range x, f k = 0 := by
    rw [hxmp, hper, hres, mul_zero]
  have hG : ((G x : ℕ) : ZMod p) = 1 := by
    unfold G
    push_cast
    have hsplit : ∑ k ∈ Finset.range x, f k = f 0 + ∑ k ∈ Finset.Ico 1 x, f k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hf0 : f 0 = 0 := by
      simp only [hf]; push_cast; exact zero_pow (by omega)
    rw [hf0, zero_add] at hsplit
    have : ∑ k ∈ Finset.Ico 1 x, ((k : ZMod p)) ^ (x - 1) = 0 := by
      rw [← hsum0, hsplit]
    rw [this, add_zero]
  have hpG : p ∣ G x := hpdx.trans hdvd
  have hzero : ((G x : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpG
  rw [hG] at hzero
  exact one_ne_zero hzero

/-- A prime divisor violating Korselt's condition blocks divisibility, by `H1`. -/
theorem badPrime (h1 : H1) (x p : ℕ) (hx : 1 < x) (hp : p.Prime) (hpx : p ∣ x)
    (hpk : ¬ (p - 1 ∣ x - 1)) : ¬ x ∣ G x :=
  not_dvd_of_residue_sum_zero x p hp hx hpx (h1 p (x - 1) hp hpk)

/-- Non-squarefree `x` never divide `G x` (classical easy half). -/
theorem nonsquarefree (x : ℕ) (hx : 1 < x) (hsq : ¬ Squarefree x) : ¬ x ∣ G x := by
  intro hdvd
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hp2⟩ := hsq
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ := hp2
  -- x = p * (p * m)
  have hxpm : x = (p * m) * p := by rw [hm]; ring
  set f : ℕ → ZMod p := fun k => (k : ZMod p) ^ (x - 1) with hf
  have hper : ∀ n : ℕ, ∑ k ∈ Finset.range (n * p), f k = (n : ZMod p) * ∑ j ∈ Finset.range p, f j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * p = n * p + p by ring, Finset.sum_range_add, ih]
      have : ∀ j ∈ Finset.range p, f (n * p + j) = f j := by
        intro j _
        simp only [hf]
        push_cast
        simp
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hsum0 : ∑ k ∈ Finset.range x, f k = 0 := by
    rw [hxpm, hper]
    push_cast
    simp
  have hG : ((OMA.S_oeis_a306431.G x : ℕ) : ZMod p) = 1 := by
    unfold OMA.S_oeis_a306431.G
    push_cast
    have hsplit : ∑ k ∈ Finset.range x, f k = f 0 + ∑ k ∈ Finset.Ico 1 x, f k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hf0 : f 0 = 0 := by
      simp only [hf]; push_cast; exact zero_pow (by omega)
    rw [hf0, zero_add] at hsplit
    have : ∑ k ∈ Finset.Ico 1 x, ((k : ZMod p)) ^ (x - 1) = 0 := by
      rw [← hsum0, hsplit]
    rw [this, add_zero]
  have hpx : p ∣ x := ⟨p * m, by rw [hm]; ring⟩
  have hpG : p ∣ OMA.S_oeis_a306431.G x := hpx.trans hdvd
  have : ((OMA.S_oeis_a306431.G x : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpG
  rw [hG] at this
  exact one_ne_zero this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306431.main := by
  intro h1 h2 x hx hd
  by_cases hsq : Squarefree x
  · by_cases hk : ∀ p : ℕ, p.Prime → p ∣ x → (p - 1) ∣ (x - 1)
    · exact h2 x hx hsq hk hd
    · push Not at hk
      obtain ⟨p, hp, hpx, hpk⟩ := hk
      exact absurd hd (badPrime h1 x p hx hp hpx hpk)
  · exact absurd hd (nonsquarefree x hx hsq)

end OMA.R_oeis_a306431_R2
