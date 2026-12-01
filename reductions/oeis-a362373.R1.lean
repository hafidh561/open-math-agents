import OMAStatements.S_oeis_a362373

/-!
# Reduction of A362373: the first 21 values are hit, split the rest by parity

The rule of A362373 determines `f` value by value.  We record the rule truncated at a
bound `N` (`Rule f N`), prove that any two functions obeying the truncated rule agree up
to `N`, and exhibit a computable table `tab` of the first 47 terms which is checked to
obey the truncated rule by `decide` (no hypothesis carries a finite range).

Hence every `k ≤ 20` occurs in any `f` satisfying `IsA362373`.  The remaining two
hypotheses are the even and the odd values above 20.
-/

namespace OMA.R_oeis_a362373_R1

open OMA.S_oeis_a362373

/-- The defining rule of A362373, truncated at `N` (all bounded quantifiers over `Finset.range`). -/
private def Rule (f : ℕ → ℕ) (N : ℕ) : Prop :=
  f 0 = 0 ∧
    ∀ n, 1 ≤ n → n ≤ N →
      ((∃ j ∈ Finset.range n, f j = n) →
          f n = ∑ j ∈ (Finset.range n).filter (fun j => f j = n), j) ∧
      ((¬ ∃ j ∈ Finset.range n, f j = n) →
          f n = if n ≤ f (n - 1) ∧ ∀ j ∈ Finset.range n, f j ≠ f (n - 1) - n
            then f (n - 1) - n else f (n - 1) + n)

/-- The full rule of A362373 implies its truncation. -/
lemma rule_of_isA362373 {f : ℕ → ℕ} (h : IsA362373 f) (N : ℕ) : Rule f N := by
  refine ⟨h.1, fun n hn hnN => ?_⟩
  have hh := h.2 n hn
  constructor
  · rintro ⟨j, hj, hv⟩
    exact hh.1 ⟨j, Finset.mem_range.mp hj, hv⟩
  · rintro hnot
    have hnot' : ¬ ∃ j, j < n ∧ f j = n := by
      rintro ⟨j, hj, hv⟩
      exact hnot ⟨j, Finset.mem_range.mpr hj, hv⟩
    rw [hh.2 hnot']
    by_cases hc : n ≤ f (n - 1) ∧ ∀ j, j < n → f j ≠ f (n - 1) - n
    · have hc2 : n ≤ f (n - 1) ∧ ∀ j ∈ Finset.range n, f j ≠ f (n - 1) - n := by
        obtain ⟨a, b⟩ := hc
        exact ⟨a, fun j hj => b j (Finset.mem_range.mp hj)⟩
      rw [if_pos hc, if_pos hc2]
    · have hc2 : ¬ (n ≤ f (n - 1) ∧ ∀ j ∈ Finset.range n, f j ≠ f (n - 1) - n) := by
        intro hcon
        exact hc ⟨hcon.1, fun j hj => hcon.2 j (Finset.mem_range.mpr hj)⟩
      rw [if_neg hc, if_neg hc2]

/-- Two functions obeying the truncated rule agree up to the truncation bound. -/
lemma rule_unique {f g : ℕ → ℕ} {N : ℕ} (hf : Rule f N) (hg : Rule g N) :
    ∀ n, n ≤ N → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [hf.1, hg.1]
    · have hn1 : 1 ≤ n := hnpos
      have hfstep := hf.2 n hn1 hnN
      have hgstep := hg.2 n hn1 hnN
      have ih' : ∀ j, j < n → f j = g j := fun j hj => ih j hj (by omega)
      by_cases hmem : ∃ j ∈ Finset.range n, f j = n
      · obtain ⟨j, hj, hv⟩ := hmem
        have hj' : j < n := Finset.mem_range.mp hj
        have hmem' : ∃ j ∈ Finset.range n, g j = n :=
          ⟨j, hj, by rw [← ih' j hj']; exact hv⟩
        rw [hfstep.1 ⟨j, hj, hv⟩, hgstep.1 hmem']
        exact Finset.sum_congr
          (Finset.filter_congr fun x hx => by
            have hx' : x < n := Finset.mem_range.mp hx
            rw [ih' x hx'])
          (fun x _ => rfl)
      · have hnotmem' : ¬ ∃ j ∈ Finset.range n, g j = n := by
          rintro ⟨j, hj, hv⟩
          have hj' : j < n := Finset.mem_range.mp hj
          exact hmem ⟨j, hj, by rw [ih' j hj']; exact hv⟩
        rw [hfstep.2 hmem, hgstep.2 hnotmem']
        have hprev : f (n - 1) = g (n - 1) := ih' (n - 1) (by omega)
        by_cases hc : n ≤ f (n - 1) ∧ ∀ j ∈ Finset.range n, f j ≠ f (n - 1) - n
        · have hle := hc.1
          have hne := hc.2
          have hc' : n ≤ g (n - 1) ∧ ∀ j ∈ Finset.range n, g j ≠ g (n - 1) - n := by
            refine ⟨by rw [← hprev]; exact hle, ?_⟩
            intro j hj
            rw [← ih' j (Finset.mem_range.mp hj), ← hprev]
            exact hne j hj
          rw [if_pos hc, if_pos hc', hprev]
        · have hc' : ¬ (n ≤ g (n - 1) ∧ ∀ j ∈ Finset.range n, g j ≠ g (n - 1) - n) := by
            intro hcon
            have hle := hcon.1
            have hne := hcon.2
            refine hc ⟨?_, ?_⟩
            · rw [hprev]; exact hle
            · intro j hj
              rw [ih' j (Finset.mem_range.mp hj), hprev]
              exact hne j hj
          rw [if_neg hc, if_neg hc', hprev]

/-- The first 47 terms of A362373. -/
private def tab : List ℕ :=
  [0, 1, 3, 2, 6, 11, 4, 11, 19, 10, 9, 12, 11, 24, 38, 23, 7, 24, 42, 8, 28, 49, 27, 15, 30, 5, 31, 22, 20, 49, 24, 26, 58, 25, 59, 94, 130, 93, 14, 53, 13, 54, 18, 61, 17, 62, 16]

/-- The table read as a function. -/
private def g (n : ℕ) : ℕ := tab.getD n 0

/-- The table obeys the truncated rule at 46, checked by computation. -/
lemma rule_g : Rule g 46 := by
  refine ⟨by decide, fun n hn1 hn46 => ?_⟩
  interval_cases n <;> decide

/-- The table value `k` is reached at some index below 47, for `k ≤ 20`. -/
lemma tab_lookup : ∀ k ∈ Finset.range 21, ∃ n ∈ Finset.range 47, g n = k := by
  decide

/-- Every `k ≤ 20` occurs in any function satisfying `IsA362373`. -/
lemma finite_part (f : ℕ → ℕ) (hf : IsA362373 f) (k : ℕ) (hk : k ≤ 20) : ∃ n, f n = k := by
  have hf' : Rule f 46 := rule_of_isA362373 hf 46
  have hu := rule_unique hf' rule_g
  obtain ⟨n, hn, hgn⟩ := tab_lookup k (Finset.mem_range.mpr (by omega))
  refine ⟨n, ?_⟩
  rw [hu n (by have := Finset.mem_range.mp hn; omega)]
  exact hgn

/-- Every even `k > 20` occurs in any function satisfying `IsA362373`. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 20 < k → Even k → ∃ n, f n = k

/-- Every odd `k > 20` occurs in any function satisfying `IsA362373`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 20 < k → Odd k → ∃ n, f n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362373.main := by
  intro h1 h2 f hf k
  by_cases hk : k ≤ 20
  · exact finite_part f hf k hk
  · have hk' : 20 < k := by omega
    rcases Nat.even_or_odd k with he | ho
    · exact h1 f hf k hk' he
    · exact h2 f hf k hk' ho

end OMA.R_oeis_a362373_R1
