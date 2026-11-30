import OMAStatements.S_oeis_a078587

-- Reduction oeis-a078587.R2: the verified range 4 ≤ n ≤ 600 (so every even number from 8 to 1200
-- is a sum of two distinct primes), Goldbach's conjecture for the even tail, and the diagonal case
-- at prime indices.
-- Credit: @hafidh561

/-!
# A078587: a kernel-checked range plus two residual hypotheses

The target asks, for every `n ≥ 4`, for the greatest prime `p < n` with `2n - p` prime.
Since `p < n`, the number `2n - p` exceeds `n`, so the conclusion is equivalent to: `2n` is a sum of
two *distinct* primes (the greatest admissible `p` is then the largest prime among those
decompositions). `exists_greatest` below derives the maximum from the mere existence of one
admissible `p`, so the finite computation only has to exhibit one witness per `n`.

* `check`: for every `n` in `[4, 600]` there is a prime `p ≤ 200`, `p < n`, with `2n - p` prime.
  The search is decided inside the Lean kernel (`decide +kernel`), so the range `4 ≤ n ≤ 600`,
  i.e. every even number from 8 to 1200, is proved here and does not appear as a hypothesis.
* `H1` is Goldbach's conjecture for the remaining even numbers `m > 1200`: the standard named
  theorem missing from Mathlib.
* `H2` is the diagonal case. `H1` may return the trivial decomposition `n + n`, which is not
  admissible because it forces `p = n`; `H2` says that for a prime `n > 600` there is also a
  decomposition of `2n` into two distinct primes. It is strictly weaker than the target: only
  prime indices, no maximality, and only above the verified range.
-/

namespace OMA.R_oeis_a078587_R2

set_option maxHeartbeats 0 in
lemma check : ∀ n ∈ Finset.Icc 4 600, ∃ p ∈ Finset.Icc 2 200,
    p < n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) := by
  decide +kernel

/-- One admissible prime in the verified range. -/
lemma finite (n : ℕ) (h4 : 4 ≤ n) (hN : n ≤ 600) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) := by
  obtain ⟨p, -, hp, hpp, hpq⟩ := check n (Finset.mem_Icc.mpr ⟨h4, hN⟩)
  exact ⟨p, hp, hpp, hpq⟩

/-- Goldbach's conjecture for the even numbers above `1200`. -/
def H1 : Prop := ∀ m : ℕ, 2 * 600 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- The diagonal case: twice a prime `n > 600` is a sum of two distinct primes. -/
def H2 : Prop := ∀ n : ℕ, 600 < n → n.Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + q ∧ p ≠ q

/-- From one admissible prime, the greatest one exists. -/
lemma exists_greatest (n : ℕ) (h : ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p)) :
    ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧
      ∀ q : ℕ, q < n → Nat.Prime q → Nat.Prime (2 * n - q) → q ≤ p := by
  classical
  obtain ⟨p0, hp0⟩ := h
  set S : Finset ℕ := (Finset.range n).filter fun p => Nat.Prime p ∧ Nat.Prime (2 * n - p) with hS
  have hne : S.Nonempty := by
    refine ⟨p0, ?_⟩
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp0.1, hp0.2.1, hp0.2.2⟩
  have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
  simp only [hS, Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨S.max' hne, hmem.1, hmem.2.1, hmem.2.2, fun q hq hq1 hq2 => ?_⟩
  exact Finset.le_max' S q (by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨hq, hq1, hq2⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078587.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 600
  · exact exists_greatest n (finite n hn hN)
  · have hgt : 600 < n := by omega
    have heven : Even (2 * n) := ⟨n, by ring⟩
    obtain ⟨a, b, ha, hb, hab⟩ := h1 (2 * n) (by omega) heven
    rcases le_total a b with hle | hle
    · have han : a ≤ n := by omega
      rcases lt_or_eq_of_le han with hlt | heq
      · have h : 2 * n - a = b := by omega
        exact exists_greatest n ⟨a, hlt, ha, h ▸ hb⟩
      · have hnp : n.Prime := heq ▸ ha
        obtain ⟨c, d, hc, hd, hcd, hcdne⟩ := h2 n hgt hnp
        rcases lt_or_gt_of_ne hcdne with hcd' | hcd'
        · have hcn : c < n := by omega
          have h : 2 * n - c = d := by omega
          exact exists_greatest n ⟨c, hcn, hc, h ▸ hd⟩
        · have hdn : d < n := by omega
          have h : 2 * n - d = c := by omega
          exact exists_greatest n ⟨d, hdn, hd, h ▸ hc⟩
    · have hbn : b ≤ n := by omega
      rcases lt_or_eq_of_le hbn with hlt | heq
      · have h : 2 * n - b = a := by omega
        exact exists_greatest n ⟨b, hlt, hb, h ▸ ha⟩
      · have hnp : n.Prime := heq ▸ hb
        obtain ⟨c, d, hc, hd, hcd, hcdne⟩ := h2 n hgt hnp
        rcases lt_or_gt_of_ne hcdne with hcd' | hcd'
        · have hcn : c < n := by omega
          have h : 2 * n - c = d := by omega
          exact exists_greatest n ⟨c, hcn, hc, h ▸ hd⟩
        · have hdn : d < n := by omega
          have h : 2 * n - d = c := by omega
          exact exists_greatest n ⟨d, hdn, hd, h ▸ hc⟩

end OMA.R_oeis_a078587_R2
