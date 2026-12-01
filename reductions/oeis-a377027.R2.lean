import OMAStatements.S_oeis_a377027

/-!
# A377027: the reset conjecture, plus recurrence

The target asks for two things: the reset clause `a(n) = 1`, forced by
`k * a(n-1) >= n`, fires infinitely often, and every positive integer occurs
infinitely often.

H1 (the open core) is the first: resets are infinite.  The entry states this
as a conjecture.

H2 is the recurrence half of the second: a value that occurs at all occurs
infinitely often.  Its proof needs the copy chains of the recursion (a first
occurrence is copied to a strictly later index, and chains do not stop); it is
independent of the reset question.

The occurrence half of the second conjunct is proved here, not assumed.  If
the value `1` occurs infinitely often, take the `m`-th occurrence of `1`, at
index `n`.  Then `count a n 1 = m` and `a n = 1`, so the multiplication clause
gives `a(n+1) = m` because `m <= n`.  Hence every `m >= 1` occurs, and H2 makes
it recur.  `main` also shows that reset indices are occurrences of `1`, so H1
supplies the infinitely many ones.
-/

namespace OMA.R_oeis_a377027_R2

open OMA.S_oeis_a377027

/-- The recursive `count` of A377027 agrees with `Nat.count` on the predicate
`1 <= k ∧ a k = 1`. -/
lemma count_eq_count (a : ℕ → ℕ) (N : ℕ) :
    count a N 1 = Nat.count (fun k => 1 ≤ k ∧ a k = 1) (N + 1) := by
  rw [Nat.count_eq_card_filter_range]
  unfold count
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, by omega⟩, h3⟩

/-- Infinitely many ones force every positive integer to occur at least once. -/
lemma occurs_of_infinite_ones (a : ℕ → ℕ) (ha : IsA377027 a)
    (hT : {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite) :
    ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, le_rfl, ha.1⟩
  have hm2 : 2 ≤ m := by omega
  set n : ℕ := Nat.nth (fun k => 1 ≤ k ∧ a k = 1) (m - 1) with hn
  have hmem : 1 ≤ n ∧ a n = 1 := Nat.nth_mem_of_infinite hT (m - 1)
  have hcount : Nat.count (fun k => 1 ≤ k ∧ a k = 1) (n + 1) = m := by
    have h := Nat.count_nth_succ_of_infinite hT (m - 1)
    rw [← hn] at h
    omega
  have hca : count a n 1 = m := by
    rw [count_eq_count, hcount]
  have hlt : m < n + 1 := by
    have hle : Nat.count (fun k => 1 ≤ k ∧ a k = 1) (n + 1) ≤ n + 1 :=
      Nat.count_le (p := fun k => 1 ≤ k ∧ a k = 1)
    have hne : Nat.count (fun k => 1 ≤ k ∧ a k = 1) (n + 1) ≠ n + 1 := by
      intro h
      have h0 : (fun k => 1 ≤ k ∧ a k = 1) 0 := (Nat.count_iff_forall.mp h) 0 (by omega)
      omega
    omega
  have hc2 : 2 ≤ count a n (a n) := by
    rw [hmem.2]; omega
  have hmul : count a n (a n) * a n = m := by
    rw [hmem.2, hca]; omega
  have hlt2 : count a n (a n) * a n < n + 1 := by
    rw [hmul]; exact hlt
  have hstep : a (n + 1) = count a n (a n) * a n :=
    (ha.2 (n + 1) (by omega)).2.1 hc2 hlt2
  exact ⟨n + 1, by omega, by rw [hstep, hmul]⟩

/-- The reset clause of the recursion fires infinitely often. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    {n : ℕ | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
      n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}.Infinite

/-- A value that occurs at all occurs infinitely often. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∀ m : ℕ, 1 ≤ m →
    (∃ n : ℕ, 1 ≤ n ∧ a n = m) → {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027.main := by
  intro h1 h2 a ha
  refine ⟨h1 a ha, ?_⟩
  have hT : {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite :=
    Set.Infinite.mono ?_ (h1 a ha)
  · intro m hm
    exact h2 a ha m hm (occurs_of_infinite_ones a ha hT m hm)
  · intro n hn
    obtain ⟨hn2, hc, hk⟩ := hn
    exact ⟨by omega, (ha.2 n hn2).2.2 hc hk⟩

end OMA.R_oeis_a377027_R2
