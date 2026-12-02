import OMAStatements.S_oeis_a191100

-- Reduction oeis-a191100.R1 of A191100: [Squarefree part of (ABC)]/C for A=3, C=A+B, as a function of B, rounded to nearest integer.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the classical fixed-prime-support finiteness statement (the S-unit theorem): only finitely many
-- coprime pairs have all prime factors of `a*b*(a+b)` in a fixed finite set `S`.
-- H2 is the remaining uniform inequality at large radical, stated for the split-cubic family
-- `Y^2 + 27*z^2 = 4*X^3` with `X = a^2 + a*b + b^2` and `z = a*b*(a+b)`; every coprime pair `(a,b)`
-- gives such a triple, so the two together give the bound in the target.

namespace OMA.R_oeis_a191100_R1

open OMA.S_oeis_a191100

def H1 : Prop :=
  ∀ S : Finset ℕ, {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
    (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < sqp z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    2 * (X : ℝ) ≤ ((sqp z : ℝ)^(1 + ε))^2

private lemma sqp_eq_prod (n : ℕ) : sqp n = ∏ p ∈ n.primeFactors, p := by
  simpa [sqp] using Nat.radical_eq_prod_primeFactors (n := n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191100.main := by
  intro fixed height ε he
  obtain ⟨B, bound⟩ := height ε he
  let T : Finset (ℕ × ℕ × ℕ) :=
    (fixed (Finset.range (B+1))).toFinset.image (fun p : ℕ × ℕ => (p.1, p.2, p.1 + p.2))
  refine ⟨max B (T.sup fun t => t.2.2), ?_⟩
  intro a b c habc hBc
  obtain ⟨ha, hb, hadd, hpair⟩ := habc
  subst hadd
  push_cast
  by_contra hcon
  have hbad : ((sqp (a * b * (a + b)) : ℝ)) ^ (1 + ε) < (a : ℝ) + b := not_le.mp hcon
  have hac : a.Coprime (a + b) := by
    rw [add_comm, Nat.coprime_add_self_right]
    exact hpair
  let X := a^2 + a*b + b^2
  let z := a*b*(a+b)
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hx : X.Coprime z := by
    have hxa : X.Coprime a := by
      rw [show X = (a+b)*a + b^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hpair.symm.pow_left _
    have hxb : X.Coprime b := by
      rw [show X = (a+b)*b + a^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hpair.pow_left _
    have hxc : X.Coprime (a+b) := by
      rw [show X = b*(a+b) + a^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hac.pow_left _
    exact (hxa.mul_right hxb).mul_right hxc
  let r : ℤ := (a:ℤ)-b
  let s : ℤ := a+2*(b:ℤ)
  let t : ℤ := -2*(a:ℤ)-b
  have hdisc' : (r*s*t)^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 := by
    dsimp [X,z,r,s,t]; push_cast; ring
  have hwit : ∃ r' s' t' : ℤ, r' + s' + t' = 0 ∧ r'*s' + s'*t' + t'*r' = -3*(X : ℤ) ∧ r'*s'*t' = r*s*t :=
    ⟨r, s, t, by dsimp [r,s,t]; ring, by dsimp [r,s,t,X]; push_cast; ring, rfl⟩
  by_cases hrad : B < sqp z
  · have hzsq : sqp z = sqp (a*b*(a+b)) := rfl
    have hbound := bound X z (r*s*t) hzpos hx hrad hdisc' hwit
    rw [hzsq] at hbound
    have hc2 : ((a : ℝ) + b)^2 ≤ 2*(X:ℝ) := by
      dsimp [X]; push_cast; nlinarith [sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]
    have hr : 0 ≤ (sqp (a*b*(a+b)) : ℝ)^(1+ε) := by positivity
    have hcnonneg : (0:ℝ) ≤ (a:ℝ)+b := by positivity
    nlinarith [sq_lt_sq' (by linarith : -((a:ℝ)+b) < (sqp (a*b*(a+b)):ℝ)^(1+ε)) hbad]
  · have hradle : sqp z ≤ B := le_of_not_gt hrad
    have hmem : (a, b, a+b) ∈ T := by
      refine Finset.mem_image.mpr ⟨(a,b), ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨ha, hb, hpair, ?_⟩
      intro p hp
      have hd : p ∣ sqp z := by
        rw [sqp_eq_prod]
        dsimp only [z] at hp ⊢
        exact Finset.dvd_prod_of_mem (fun q => q) hp
      have hpos : 0 < sqp z := by
        rw [sqp_eq_prod]
        exact Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq)
      exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hpos hd; omega)
    have hle : a+b ≤ T.sup (fun t : ℕ × ℕ × ℕ => t.2.2) :=
      Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) hmem
    have hsup : T.sup (fun t : ℕ × ℕ × ℕ => t.2.2) ≤ max B (T.sup fun t => t.2.2) :=
      Nat.le_max_right _ _
    omega

end OMA.R_oeis_a191100_R1
