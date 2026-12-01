import OMAStatements.S_oeis_a360379

/-!
# Reduction R1 for `oeis-a360379`

A360379(n) is the number of the antidiagonal of the Wythoff array (A035513) that contains the
n-th prime. The OEIS conjecture is that only finitely many positive integers are missing from
that sequence, i.e. every sufficiently large antidiagonal contains a prime.

Split into the content of the conjecture and the classical Wythoff-array structure:

* `H1` (open): every antidiagonal `d ≥ 95` contains a prime entry `W (d-k+1) k`, `1 ≤ k ≤ d`.
* `H2` (Wythoff's theorem, not in Mathlib): the array `W` is injective on positive indices.

`main` proves the platform statement from `H1` and `H2`: if `m ≥ 95` then `H1` gives a prime in
antidiagonal `m`, and `H2` shows that no smaller antidiagonal contains the same prime, so `m` is
the value of `a` at the index of that prime. The finitely many `m < 95` are then the only
candidates left, giving the finite set `{1, ..., 94}`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a360379_R1

open OMA.S_oeis_a360379

/-- Every antidiagonal `d ≥ 95` of the Wythoff array contains a prime entry. -/
def H1 : Prop :=
  ∀ d : ℕ, 95 ≤ d → ∃ k ∈ Finset.Icc 1 d, (W (d - k + 1) k).Prime

/-- Wythoff's theorem in the form needed here: `W` is injective on the positive quadrant. -/
def H2 : Prop :=
  ∀ n₁ k₁ n₂ k₂ : ℕ, 1 ≤ n₁ → 1 ≤ k₁ → 1 ≤ n₂ → 1 ≤ k₂ →
    W n₁ k₁ = W n₂ k₂ → n₁ = n₂ ∧ k₁ = k₂

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360379.main := by
  intro h1 h2
  apply Set.Finite.subset (Set.finite_Icc 1 94)
  intro m hm
  obtain ⟨hm0, hmiss⟩ := hm
  refine ⟨hm0, ?_⟩
  by_contra hlt
  push_neg at hlt
  have hm95 : 95 ≤ m := hlt
  obtain ⟨k, hk, hp⟩ := h1 m hm95
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  set p := W (m - k + 1) k with hpdef
  have hpp : p.Prime := hp
  set j := Nat.count Nat.Prime p with hjdef
  have hnj : Nat.nth Nat.Prime j = p := Nat.nth_count (p := Nat.Prime) hpp
  have hn1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  have hkey : W (m - k + 1) k = Nat.nth Nat.Prime (j + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    exact hpdef.symm.trans hnj.symm
  have han : a (j + 1) = m := by
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ⟨k, hk, hkey⟩
    · by_contra hcon
      push_neg at hcon
      set S : Set ℕ :=
        {d : ℕ | ∃ k ∈ Finset.Icc 1 d, W (d - k + 1) k = Nat.nth Nat.Prime (j + 1 - 1)}
        with hS
      have hSmem : m ∈ S := ⟨k, hk, hkey⟩
      have hsinf : a (j + 1) ∈ S := Nat.sInf_mem ⟨m, hSmem⟩
      obtain ⟨k', hk', hWk'⟩ := hsinf
      have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk').1
      have hk'd : k' ≤ a (j + 1) := (Finset.mem_Icc.mp hk').2
      have hW1 : W (a (j + 1) - k' + 1) k' = p := by
        rw [hWk', Nat.add_sub_cancel, hnj]
      have hW2 : W (m - k + 1) k = p := hpdef
      have hr := h2 (a (j + 1) - k' + 1) k' (m - k + 1) k
        (by omega) hk'1 (by omega) hk1 (by rw [hW1, hW2])
      obtain ⟨hA, hB⟩ := hr
      omega
  exact hmiss (j + 1) hn1 han

end OMA.R_oeis_a360379_R1
