import OMAStatements.S_oeis_a268755

-- Reduction oeis-a268755.R1 of A268755: Variant of A181391: For n >= 1, if there exists an m < n such that a(m) = a(n), take the largest such m and set a(n+1) = #{a(m), a
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Every value occurs in A268755; what stays open is that every pair with y != 0 occurs

The target is Kozma's pair conjecture for A268755: every pair `(x, y)` other than `(1, 1)` is a pair
of consecutive terms.  This file splits it into two steps.

* `H1` (a known theorem, not in Mathlib): every nonnegative integer occurs as a term, i.e. `a` is
  surjective.  The OEIS entry proves this (every value appears; infinitely many zeros follow).  It is
  quoted as a hypothesis because no Lean proof exists here.
* `H2` (the open core): every pair `(x, y)` with `y != 0`, other than `(1, 1)`, occurs consecutively.

`main` proves the whole target from these two: if `y = 0`, take the FIRST occurrence of `x`; the
next term is `0` because `x` had no earlier occurrence (this is the lemma `first_succ_zero`, whose
proof is the list argument in this file).  If `y != 0`, `H2` applies directly.  Thus the `y = 0`
family, an infinite family of pairs, is proved outright from `H1`, and only `y != 0` remains.

Why `(1, 1)` is excluded: `a (n+1) = 1` forces the window from the previous occurrence of `a n`
through `a n` to contain exactly one distinct value, so `a (n-1) = a n`; a pair `(1, 1)` would then
need `a n = a (n-1) = 1`, an infinite regress back to `a 1 = 0`.  This is not used below.
-/

namespace OMA.R_oeis_a268755_R1

open OMA.S_oeis_a268755

/-- Every nonnegative integer occurs as a term of the sequence: `a` is surjective.
Known theorem (proved in the OEIS entry / Kozma): the sequence contains every value. -/
def H1 : Prop := ∀ x : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = x

/-- The open core: every pair `(x, y)` with `y ≠ 0`, other than `(1, 1)`, occurs consecutively. -/
def H2 : Prop := ∀ x y : ℕ, y ≠ 0 → (x, y) ≠ (1, 1) →
  ∃ i : ℕ, 1 ≤ i ∧ a i = x ∧ a (i + 1) = y

lemma build_ne_nil : ∀ n : ℕ, build n ≠ [] := by
  intro n
  cases n with
  | zero => simp [build]
  | succ n => simp [build]

lemma build_succ_eq : ∀ n : ℕ, build (n + 1) = next (build n) :: build n := by
  intro n
  rfl

lemma a_succ_headD : ∀ n : ℕ, a (n + 1) = (build n).headD 0 := by
  intro n
  simp [a]

/-- The head of `build n` is the next term `a (n+2)`. -/
lemma head_build : ∀ n : ℕ, (build n).headD 0 = a (n + 1) := by
  intro n
  rw [a_succ_headD]

/-- Every term `a j` with `1 ≤ j ≤ n+1` occurs in `build n`. -/
lemma a_mem_build : ∀ (n j : ℕ), 1 ≤ j → j ≤ n + 1 → a j ∈ build n := by
  intro n
  induction n with
  | zero =>
      intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      simp [build, a]
  | succ n ih =>
      intro j hj1 hj2
      by_cases hj : j = n + 2
      · subst hj
        rw [show a (n + 2) = next (build n) from by simp [a, build, List.headD]]
        rw [build_succ_eq]
        simp
      · have hjle : j ≤ n + 1 := by omega
        rw [build_succ_eq]
        exact List.mem_cons_of_mem _ (ih j hj1 hjle)

/-- Every element of `build n` is some `a j` with `1 ≤ j ≤ n+1`. -/
lemma mem_build_a : ∀ (n v : ℕ), v ∈ build n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n + 1 ∧ a j = v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [build] using hv
      refine ⟨1, by omega, by omega, ?_⟩
      rw [hv0]
      simp [a, build]
  | succ n ih =>
      intro v hv
      rw [build_succ_eq] at hv
      rcases List.mem_cons.mp hv with h | h
      · refine ⟨n + 2, by omega, by omega, ?_⟩
        rw [h]
        simp [a, build, List.headD]
      · obtain ⟨j, hj1, hj2, hjv⟩ := ih v h
        exact ⟨j, hj1, by omega, hjv⟩

/-- Every element of the tail of `build n` is some `a j` with `1 ≤ j ≤ n`. -/
lemma mem_build_tail_a : ∀ (n v : ℕ), v ∈ (build n).tail → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a j = v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      simp [build] at hv
  | succ n ih =>
      intro v hv
      have hv' : v ∈ build n := by simpa [build_succ_eq] using hv
      obtain ⟨j, hj1, hj2, hjv⟩ := mem_build_a n v hv'
      exact ⟨j, hj1, by omega, hjv⟩

/-- If `n ≥ 1` and `a n` has no earlier occurrence, then `a (n+1) = 0`. -/
lemma first_succ_zero : ∀ n : ℕ, 1 ≤ n → (∀ j : ℕ, 1 ≤ j → j < n → a j ≠ a n) →
    a (n + 1) = 0 := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsucc : a (m + 1 + 1) = next (build m) := by simp [a, build, List.headD]
  rw [hsucc]
  cases hm : build m with
  | nil => simp [next]
  | cons b rest =>
      have hb : b = a (m + 1) := by
        have h1 : a (m + 1) = (build m).headD 0 := a_succ_headD m
        rw [h1, hm]
        simp
      have hnotmem : b ∉ rest := by
        intro hmem
        have hmem' : b ∈ (build m).tail := by rw [hm]; simpa using hmem
        obtain ⟨j, hj1, hj2, hjv⟩ := mem_build_tail_a m b hmem'
        exact h j hj1 (by omega) (by rw [hjv, hb])
      simp [next, hnotmem]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268755.main := by
  intro h1 h2 x y hxy
  by_cases hy : y = 0
  · subst hy
    obtain ⟨i, hi1, hix⟩ := h1 x
    let P : ℕ → Prop := fun n => 1 ≤ n ∧ a n = x
    have hex : ∃ n, P n := ⟨i, hi1, hix⟩
    have hspec := Nat.find_spec hex
    refine ⟨Nat.find hex, hspec.1, hspec.2, ?_⟩
    refine first_succ_zero (Nat.find hex) hspec.1 ?_
    intro j hj1 hjlt hja
    exact Nat.find_min hex hjlt ⟨hj1, hja.trans hspec.2⟩
  · exact h2 x y hy hxy

end OMA.R_oeis_a268755_R1
