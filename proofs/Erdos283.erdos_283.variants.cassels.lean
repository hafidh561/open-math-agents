import FormalConjectures.ErdosProblems.«283»

-- Problem: Erdos Problem 283, cassels variant (Erdos283.erdos_283.variants.cassels)
-- Credit: @Blackmore-Math
-- The constant-polynomial argument is from the original bridge by Grok Build.
-- Attribution: the library below (Polynomial Egyptian Sums, Erdos 283 and 351) is reproduced from
-- plby/lean-proofs src/latest/Util/PolynomialEgyptianSums.lean, itself a flat bundle of
-- Shashi456/erdos-formalizations Erdos/P283 (Apache License 2.0).
-- Informal authors: GPT-5.5 Pro, Liam Price. Formal authors: Opus 4.7, GPT-5.5 Pro, Pawan Sasanka Ammanamanchi.
-- Modifications for this repository lint: double-quote characters removed, unused-variable linter options
-- and print commands removed. No mathematical content changed.


/-! =============================================================
    Section from: Erdos/P283/RSG/CompleteSequences.lean
    ============================================================= -/

/-
Copyright (c) 2026

Basic complete-sequence infrastructure for Graham's theorem on complete
sequences of polynomial values.
-/


namespace Erdos.P283.RSG

open Filter

/-! ## Finite subset sums -/

/-- Finite `0/1` subset sums of an integer sequence. This is Graham's `P(S)`. -/
def q1 (s : ℕ → ℤ) : Set ℤ :=
  {x | ∃ I : Finset ℕ, x = ∑ i ∈ I, s i}

/-- Finite `0/1` subset sums of `s` using only indices from `A`. -/
def q2 (s : ℕ → ℤ) (A : Finset ℕ) : Set ℤ :=
  {x | ∃ I : Finset ℕ, I ⊆ A ∧ x = ∑ i ∈ I, s i}

/-- Signed finite subset sums of an integer sequence. This is Graham's `A(S)`. -/
def q3 (s : ℕ → ℤ) : Set ℤ :=
  {x | ∃ I J : Finset ℕ, Disjoint I J ∧
      x = (∑ i ∈ I, s i) - (∑ j ∈ J, s j)}

/-- Signed finite subset sums using only indices from `A`. -/
def q4 (s : ℕ → ℤ) (A : Finset ℕ) : Set ℤ :=
  {x | ∃ I J : Finset ℕ, I ⊆ A ∧ J ⊆ A ∧ Disjoint I J ∧
      x = (∑ i ∈ I, s i) - (∑ j ∈ J, s j)}

/-- A sequence is complete if its finite subset sums contain all sufficiently
large integers. -/
def Complete (s : ℕ → ℤ) : Prop :=
  ∃ C : ℤ, ∀ x : ℤ, C ≤ x → x ∈ q1 s

/-- A sequence is nearly complete if finite subset sums contain arbitrarily long
intervals of consecutive positive integers after a translate. -/
def NearlyComplete (s : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ c : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ k → c + (j : ℤ) ∈ q1 s

/-- Graham's Sigma-sequence condition. The q21 is eventually small relative to
the finite prefix sums that precede it. -/
def SigmaSeq (s : ℕ → ℤ) : Prop :=
  ∃ k h : ℕ, 1 ≤ k ∧
    (∀ m : ℕ, 0 < s (h + m)) ∧
    ∀ m : ℕ, s (h + m) < (k : ℤ) + ∑ n ∈ Finset.range m, s (h + n)

/-- Finite subset sums of `s` contain every residue class modulo `m`. -/
def CoversResidues (s : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ r : ZMod m, ∃ x ∈ q1 s, ((x : ℤ) : ZMod m) = r

/-! ## Elementary API for `q1` and `q3` -/

lemma q5 (s : ℕ → ℤ) (A : Finset ℕ) :
    q2 s A ⊆ q1 s := by
  intro x hx
  rcases hx with ⟨I, _hIA, hI⟩
  exact ⟨I, hI⟩

lemma q6 (s : ℕ → ℤ) : (0 : ℤ) ∈ q2 s ∅ := by
  refine ⟨∅, ?_, ?_⟩
  · simp
  · simp

lemma q7 (s : ℕ → ℤ) (A : Finset ℕ) :
    (∑ i ∈ A, s i) ∈ q2 s A := by
  exact ⟨A, subset_rfl, rfl⟩

lemma q8 {s : ℕ → ℤ} {A B : Finset ℕ}
    (hAB : A ⊆ B) : q2 s A ⊆ q2 s B := by
  intro x hx
  rcases hx with ⟨I, hIA, hI⟩
  exact ⟨I, hIA.trans hAB, hI⟩

lemma q9 {s : ℕ → ℤ} {A : Finset ℕ} {x : ℤ} {a : ℕ}
    (haA : a ∉ A) (hx : x ∈ q2 s A) :
    x + s a ∈ q2 s (insert a A) := by
  classical
  rcases hx with ⟨I, hIA, hI⟩
  have haI : a ∉ I := fun hai => haA (hIA hai)
  refine ⟨insert a I, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hIA hi)
  · rw [Finset.sum_insert haI, ← hI]
    abel

lemma q10 {s : ℕ → ℤ} {A B : Finset ℕ} {x y : ℤ}
    (hAB : Disjoint A B) (hx : x ∈ q2 s A) (hy : y ∈ q2 s B) :
    x + y ∈ q2 s (A ∪ B) := by
  classical
  rcases hx with ⟨I, hIA, hI⟩
  rcases hy with ⟨J, hJB, hJ⟩
  have hIJ : Disjoint I J := hAB.mono hIA hJB
  refine ⟨I ∪ J, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_union] at hi ⊢
    rcases hi with hi | hi
    · exact Or.inl (hIA hi)
    · exact Or.inr (hJB hi)
  · rw [Finset.sum_union hIJ, ← hI, ← hJ]

lemma q11 {A : Finset ℕ} {N : ℕ}
    (hA : ∀ a ∈ A, N ≤ a) :
    Disjoint (Finset.range N) A := by
  rw [Finset.disjoint_left]
  intro a ha hA_mem
  have hlt : a < N := Finset.mem_range.mp ha
  have hle : N ≤ a := hA a hA_mem
  omega

lemma q12 (s : ℕ → ℤ) (A : Finset ℕ) :
    q4 s A ⊆ q3 s := by
  intro x hx
  rcases hx with ⟨I, J, _hIA, _hJA, hIJ, hsum⟩
  exact ⟨I, J, hIJ, hsum⟩

lemma q13 (s : ℕ → ℤ) : (0 : ℤ) ∈ q4 s ∅ := by
  refine ⟨∅, ∅, ?_, ?_, ?_, ?_⟩ <;> simp

/-- A list of signed `±1` terms with no repeated indices gives a bounded
signed finite subset sum. -/
lemma q14 {s : ℕ → ℤ} :
    ∀ {l : List (ℤ × ℕ)},
      (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) →
      ((l.map fun p : ℤ × ℕ => p.2).Nodup) →
      (l.map fun p : ℤ × ℕ => p.1 * s p.2).sum ∈
        q4 s ((l.map fun p : ℤ × ℕ => p.2).toFinset)
  | [], _hsgn, _hnodup => by
      simpa using q13 s
  | p :: l, hsgn, hnodup => by
      have htail_sign : ∀ q ∈ l, q.1 = 1 ∨ q.1 = -1 := by
        intro q hq
        exact hsgn q (by simp [hq])
      have hnodup' :
          (p.2 :: (l.map fun q : ℤ × ℕ => q.2)).Nodup := by
        simpa using hnodup
      have hp_not_tail : p.2 ∉ (l.map fun q : ℤ × ℕ => q.2) := by
        exact (List.nodup_cons.mp hnodup').1
      have htail_nodup :
          ((l.map fun q : ℤ × ℕ => q.2).Nodup) :=
        (List.nodup_cons.mp hnodup').2
      rcases q14 htail_sign htail_nodup with
        ⟨I, J, hIA, hJA, hIJ, hsum⟩
      have hp_not_I : p.2 ∉ I := by
        intro hpI
        have : p.2 ∈ (l.map fun q : ℤ × ℕ => q.2) := by
          simpa using hIA hpI
        exact hp_not_tail this
      have hp_not_J : p.2 ∉ J := by
        intro hpJ
        have : p.2 ∈ (l.map fun q : ℤ × ℕ => q.2) := by
          simpa using hJA hpJ
        exact hp_not_tail this
      have hI_sub_cons :
          I ⊆ ((p :: l).map fun q : ℤ × ℕ => q.2).toFinset := by
        intro x hx
        simp [hIA hx]
      have hJ_sub_cons :
          J ⊆ ((p :: l).map fun q : ℤ × ℕ => q.2).toFinset := by
        intro x hx
        simp [hJA hx]
      rcases hsgn p (by simp) with hp_one | hp_neg
      · refine ⟨insert p.2 I, J, ?_, hJ_sub_cons, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · exact hI_sub_cons hx
        · rw [Finset.disjoint_left]
          intro x hxI hxJ
          rw [Finset.mem_insert] at hxI
          rcases hxI with rfl | hxI
          · exact hp_not_J hxJ
          · exact (Finset.disjoint_left.mp hIJ) hxI hxJ
        · rw [List.map_cons, List.sum_cons, hp_one, one_mul, hsum]
          rw [Finset.sum_insert hp_not_I]
          ring
      · refine ⟨I, insert p.2 J, hI_sub_cons, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · exact hJ_sub_cons hx
        · rw [Finset.disjoint_left]
          intro x hxI hxJ
          rw [Finset.mem_insert] at hxJ
          rcases hxJ with rfl | hxJ
          · exact hp_not_I hxI
          · exact (Finset.disjoint_left.mp hIJ) hxI hxJ
        · rw [List.map_cons, List.sum_cons, hp_neg, hsum]
          rw [Finset.sum_insert hp_not_J]
          ring

lemma q15 {s t : ℕ → ℤ} (h : ∀ n, s n = t n) : q1 s = q1 t := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨I, hI⟩
    refine ⟨I, ?_⟩
    rw [hI]
    exact Finset.sum_congr rfl (fun n _ => h n)
  · intro hx
    rcases hx with ⟨I, hI⟩
    refine ⟨I, ?_⟩
    rw [hI]
    exact Finset.sum_congr rfl (fun n _ => (h n).symm)

lemma q16 {s t : ℕ → ℤ} (h : ∀ n, s n = t n) :
    q3 s = q3 t := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨I, J, hIJ, hsum⟩
    refine ⟨I, J, hIJ, ?_⟩
    rw [hsum]
    congr 1 <;> exact Finset.sum_congr rfl (fun n _ => h n)
  · intro hx
    rcases hx with ⟨I, J, hIJ, hsum⟩
    refine ⟨I, J, hIJ, ?_⟩
    rw [hsum]
    congr 1 <;> exact Finset.sum_congr rfl (fun n _ => (h n).symm)

/-- Map signed subset-sum witnesses through an injective index map. -/
lemma q17 {s t : ℕ → ℤ} {φ : ℕ → ℕ}
    (hφ : Function.Injective φ)
    (hval : ∀ i, t i = s (φ i)) :
    q3 t ⊆ q3 s := by
  classical
  intro x hx
  rcases hx with ⟨I, J, hIJ, hsum⟩
  refine ⟨I.image φ, J.image φ, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, hij⟩
    have hji : j = i := hφ hij
    subst hji
    exact (Finset.disjoint_left.mp hIJ) hi hj
  · rw [hsum]
    rw [Finset.sum_image, Finset.sum_image]
    · apply congrArg₂ Sub.sub
      · exact Finset.sum_congr rfl (fun i _ => hval i)
      · exact Finset.sum_congr rfl (fun j _ => hval j)
    · intro a _ b _ hab
      exact hφ hab
    · intro a _ b _ hab
      exact hφ hab

/-- Completeness is invariant under pointwise equality of sequences. -/
lemma Complete.congr {s t : ℕ → ℤ} (h : ∀ n, s n = t n)
    (hs : Complete s) : Complete t := by
  rcases hs with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx
  rw [← q15 h]
  exact hC x hx

lemma q18 {s t : ℕ → ℤ} {φ : ℕ → ℕ} {I : Finset ℕ}
    (hφ : Set.InjOn φ (↑I : Set ℕ))
    (hval : ∀ i ∈ I, t i = s (φ i)) :
    (∑ i ∈ I, t i) ∈ q1 s := by
  classical
  refine ⟨I.image φ, ?_⟩
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl hval
  · intro a ha b hb hab
    exact hφ ha hb hab

/-- A sequence whose nonzero terms inject into another sequence has finite
subset sums contained in the latter sequence's finite subset sums. -/
lemma q19 {s t : ℕ → ℤ} (φ : ℕ → ℕ)
    (hφ :
      ∀ ⦃i j : ℕ⦄, t i ≠ 0 → t j ≠ 0 → φ i = φ j → i = j)
    (hval : ∀ i : ℕ, t i ≠ 0 → t i = s (φ i)) :
    q1 t ⊆ q1 s := by
  classical
  intro x hx
  rcases hx with ⟨I, hI⟩
  let K : Finset ℕ := I.filter fun i => t i ≠ 0
  refine ⟨K.image φ, ?_⟩
  rw [hI, Finset.sum_image]
  · calc
      ∑ i ∈ I, t i = ∑ i ∈ I with t i ≠ 0, t i := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl
          (fun i _hi => by
            by_cases hi0 : t i ≠ 0
            · simp [hi0]
            · simp [not_not.mp hi0])
      _ = ∑ i ∈ K, t i := by
        rfl
      _ = ∑ i ∈ K, s (φ i) := by
        exact Finset.sum_congr rfl
          (fun i hi => hval i (Finset.mem_filter.mp hi).2)
  · intro a ha b hb hab
    exact hφ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab

/-- Completeness transfers along inclusion of finite subset-sum sets. -/
lemma Complete.of_fs_subset {S T : ℕ → ℤ}
    (hsub : q1 S ⊆ q1 T)
    (hcomp : Complete S) :
    Complete T := by
  rcases hcomp with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx
  exact hsub (hC x hx)

/-! ## Simple sequence combinators -/

/-- Interleave two sequences, taking `S 0, T 0, S 1, T 1, ...`. -/
def q20 (S T : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then S (n / 2) else T (n / 2)

@[simp] lemma interleave_even (S T : ℕ → ℤ) (n : ℕ) :
    q20 S T (2 * n) = S n := by
  have hmod : (2 * n) % 2 = 0 := by
    exact Nat.mul_mod_right 2 n
  have hdiv : (2 * n) / 2 = n := by
    exact Nat.mul_div_right n (by decide : 0 < 2)
  simp [q20, hmod, hdiv]

@[simp] lemma interleave_odd (S T : ℕ → ℤ) (n : ℕ) :
    q20 S T (2 * n + 1) = T n := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by
    have h : (2 * n + 1) % 2 = 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    rw [h]
    norm_num
  have hdiv : (2 * n + 1) / 2 = n := by
    have h := Nat.mul_add_div (m := 2) (by decide : 2 > 0) n 1
    simpa using h
  simp [q20, hdiv]

/-- The q21 of a sequence starting at offset `N`. -/
def q21 (S : ℕ → ℤ) (N : ℕ) : ℕ → ℤ :=
  fun n => S (N + n)

@[simp] lemma tail_tail (S : ℕ → ℤ) (N M : ℕ) :
    q21 (q21 S N) M = q21 S (N + M) := by
  funext n
  simp [q21, Nat.add_assoc]

/-- The finite prefix of a sequence, padded by zeros after `N`. -/
def q22 (S : ℕ → ℤ) (N : ℕ) : ℕ → ℤ :=
  fun n => if n < N then S n else 0

/-- The sequence obtained by taking the odd/even tails after `2*r` and a
zero-padded prefix before `2*r`. This is Graham's final disjoint split of the
original sequence. -/
def q23 (S : ℕ → ℤ) (r : ℕ) : ℕ → ℤ :=
  q20
    (fun n : ℕ => S (2 * r + 2 * n))
    (q20
      (fun n : ℕ => S (2 * r + 2 * n + 1))
      (q22 S (2 * r)))

/-- The intended ambient-sequence index for a term of
`q23`. Terms in the zero-padded part with index beyond the
prefix are harmless; they will be filtered out by nonzero-term transfer. -/
def q24 (r n : ℕ) : ℕ :=
  if n % 2 = 0 then
    2 * r + 2 * (n / 2)
  else
    let q := n / 2
    if q % 2 = 0 then
      2 * r + 2 * (q / 2) + 1
    else
      q / 2

lemma q25 {n : ℕ} (h : n % 2 = 0) :
    n = 2 * (n / 2) := by
  have hdiv := Nat.mod_add_div n 2
  omega

lemma q26 {n : ℕ} (h : n % 2 ≠ 0) :
    n = 2 * (n / 2) + 1 := by
  have hdiv := Nat.mod_add_div n 2
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
  omega

lemma q27
    (S : ℕ → ℤ) (r n : ℕ)
    (hnz : q23 S r n ≠ 0) :
    q23 S r n = S (q24 r n) := by
  by_cases hn : n % 2 = 0
  · simp [q23, q24, q20, hn]
  · let q : ℕ := n / 2
    by_cases hq : q % 2 = 0
    · simp [q23, q24, q20, hn, q, hq]
    · by_cases hprefix : q / 2 < 2 * r
      · simp [q23, q24, q20, hn, q, hq,
          q22, hprefix]
      · exfalso
        exact hnz
          (by
            simp [q23, q20, hn, q, hq, q22, hprefix])

lemma q28
    (S : ℕ → ℤ) (r : ℕ) {i j : ℕ}
    (hi0 : q23 S r i ≠ 0)
    (hj0 : q23 S r j ≠ 0)
    (hidx : q24 r i = q24 r j) :
    i = j := by
  by_cases hi : i % 2 = 0
  · by_cases hj : j % 2 = 0
    · have hii := q25 hi
      have hjj := q25 hj
      simp [q24, hi, hj] at hidx
      omega
    · let qj : ℕ := j / 2
      by_cases hqj : qj % 2 = 0
      · simp [q24, hi, hj, qj, hqj] at hidx
        omega
      · have hpj : qj / 2 < 2 * r := by
          by_contra hpj
          exact hj0
            (by simp [q23, q20, hj, qj, hqj, q22, hpj])
        simp [q24, hi, hj, qj, hqj] at hidx
        omega
  · let qi : ℕ := i / 2
    by_cases hqi : qi % 2 = 0
    · by_cases hj : j % 2 = 0
      · simp [q24, hi, qi, hqi, hj] at hidx
        omega
      · let qj : ℕ := j / 2
        by_cases hqj : qj % 2 = 0
        · have hii := q26 hi
          have hjj := q26 hj
          simp [q24, hi, qi, hqi, hj, qj, hqj] at hidx
          omega
        · have hpj : qj / 2 < 2 * r := by
            by_contra hpj
            exact hj0
              (by simp [q23, q20, hj, qj, hqj, q22, hpj])
          simp [q24, hi, qi, hqi, hj, qj, hqj] at hidx
          omega
    · have hpi : qi / 2 < 2 * r := by
        by_contra hpi
        exact hi0
          (by simp [q23, q20, hi, qi, hqi, q22, hpi])
      by_cases hj : j % 2 = 0
      · simp [q24, hi, qi, hqi, hj] at hidx
        omega
      · let qj : ℕ := j / 2
        by_cases hqj : qj % 2 = 0
        · simp [q24, hi, qi, hqi, hj, qj, hqj] at hidx
          omega
        · have hpj : qj / 2 < 2 * r := by
            by_contra hpj
            exact hj0
              (by simp [q23, q20, hj, qj, hqj, q22, hpj])
          have hii := q26 hi
          have hjj := q26 hj
          simp [q24, hi, qi, hqi, hj, qj, hqj] at hidx
          omega

lemma q29 (S : ℕ → ℤ) (r : ℕ) :
    q1 (q23 S r) ⊆ q1 S :=
  q19 (s := S) (t := q23 S r)
    (q24 r)
    (fun {i j} hi0 hj0 hidx =>
      q28 S r (i := i) (j := j) hi0 hj0 hidx)
    (q27 S r)

lemma Complete.q30 {S : ℕ → ℤ} (r : ℕ)
    (hcomp : Complete (q23 S r)) :
    Complete S :=
  Complete.of_fs_subset (q29 S r) hcomp

lemma q31 (S : ℕ → ℤ) (N : ℕ) :
    q1 (q21 S N) ⊆ q1 S := by
  intro x hx
  rcases hx with ⟨I, hI⟩
  rw [hI]
  exact q18 (φ := fun n => N + n)
    (fun _ _ _ _ h => Nat.add_left_cancel h) (fun _ _ => rfl)

/-- A later q21 has fewer available terms, so its signed finite sums are also
signed finite sums of any earlier q21. -/
lemma q32 {S : ℕ → ℤ} {N M : ℕ} (hNM : N ≤ M) :
    q3 (q21 S M) ⊆ q3 (q21 S N) := by
  exact q17 (s := q21 S N) (t := q21 S M)
    (φ := fun i => M - N + i)
    (fun _ _ h => Nat.add_left_cancel h)
    (fun i => by
      dsimp [q21]
      congr 1
      omega)

/-- A signed subset-sum witness in a q21 can be reindexed as a witness for the
original sequence whose support lies at or beyond the q21 offset. -/
lemma q33 {S : ℕ → ℤ} {N : ℕ} {x : ℤ}
    (hx : x ∈ q3 (q21 S N)) :
    ∃ I J : Finset ℕ, Disjoint I J ∧
      (∀ i ∈ I, N ≤ i) ∧ (∀ j ∈ J, N ≤ j) ∧
      x = (∑ i ∈ I, S i) - (∑ j ∈ J, S j) := by
  classical
  rcases hx with ⟨I, J, hIJ, hsum⟩
  refine ⟨I.image (fun n => N + n), J.image (fun n => N + n), ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, hij⟩
    have hji : j = i := Nat.add_left_cancel hij
    subst hji
    exact (Finset.disjoint_left.mp hIJ) hi hj
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨a, _ha, rfl⟩
    omega
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨a, _ha, rfl⟩
    omega
  · rw [hsum]
    rw [Finset.sum_image, Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab

/-- Bounded inductive form of Graham's arithmetic-progression construction from
signed q21 differences. It produces progressions `c, c + m, ..., c + k*m`
using only a finite prefix of `S`, while allowing the caller to request that the
construction starts after an arbitrary lower bound `N0`. -/
lemma q34 {S : ℕ → ℤ} {m : ℤ}
    (htail : ∀ N : ℕ, m ∈ q3 (q21 S N)) :
    ∀ k N0 : ℕ, ∃ B : ℕ, ∃ c : ℤ, N0 ≤ B ∧
      ∀ j : ℕ, j ≤ k → c + (j : ℤ) * m ∈ q2 S (Finset.range B)
  | 0, N0 => by
      refine ⟨N0, 0, le_rfl, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using
        (q8 (s := S) (A := ∅) (B := Finset.range N0)
          (by intro x hx; cases hx) (q6 S))
  | k + 1, N0 => by
      rcases q34 htail k N0 with
        ⟨B, c, hN0B, hAP⟩
      rcases q33 (htail B) with
        ⟨P, Q, hPQ, hP_ge, hQ_ge, hm_eq⟩
      let B' : ℕ := max B (max (P.sup id + 1) (Q.sup id + 1))
      have hBB' : B ≤ B' := by dsimp [B']; omega
      have hrange_sub : Finset.range B ⊆ Finset.range B' := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hP_sub : P ⊆ Finset.range B' := by
        intro x hx
        rw [Finset.mem_range]
        have hxle : x ≤ P.sup id := Finset.le_sup (s := P) (f := id) hx
        dsimp [B']
        omega
      have hQ_sub : Q ⊆ Finset.range B' := by
        intro x hx
        rw [Finset.mem_range]
        have hxle : x ≤ Q.sup id := Finset.le_sup (s := Q) (f := id) hx
        dsimp [B']
        omega
      have hdisjP : Disjoint (Finset.range B) P :=
        q11 hP_ge
      have hdisjQ : Disjoint (Finset.range B) Q :=
        q11 hQ_ge
      refine ⟨B', c + ∑ q ∈ Q, S q, ?_, ?_⟩
      · omega
      intro j hj
      by_cases hjk : j ≤ k
      · have hold : c + (j : ℤ) * m ∈ q2 S (Finset.range B) := hAP j hjk
        have hneg : (∑ q ∈ Q, S q) ∈ q2 S Q := q7 S Q
        have hsum :
            (c + (j : ℤ) * m) + (∑ q ∈ Q, S q) ∈
              q2 S (Finset.range B ∪ Q) :=
          q10 hdisjQ hold hneg
        have hmono : Finset.range B ∪ Q ⊆ Finset.range B' := by
          intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact hrange_sub hx
          · exact hQ_sub hx
        have htarget :
            c + (∑ q ∈ Q, S q) + (j : ℤ) * m =
              (c + (j : ℤ) * m) + (∑ q ∈ Q, S q) := by ring
        rw [htarget]
        exact q8 hmono hsum
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        have hold : c + (k : ℤ) * m ∈ q2 S (Finset.range B) := hAP k le_rfl
        have hpos : (∑ p ∈ P, S p) ∈ q2 S P := q7 S P
        have hsum :
            (c + (k : ℤ) * m) + (∑ p ∈ P, S p) ∈
              q2 S (Finset.range B ∪ P) :=
          q10 hdisjP hold hpos
        have hmono : Finset.range B ∪ P ⊆ Finset.range B' := by
          intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact hrange_sub hx
          · exact hP_sub hx
        have htarget :
            c + (∑ q ∈ Q, S q) + ((k + 1 : ℕ) : ℤ) * m =
              (c + (k : ℕ) * m) + (∑ p ∈ P, S p) := by
          have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_num
          rw [hm_eq, hcast]
          ring
        rw [htarget]
        exact q8 hmono hsum

lemma q35 {S : ℕ → ℤ} {m : ℤ}
    (htail : ∀ N : ℕ, m ∈ q3 (q21 S N)) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        c + (j : ℤ) * m ∈ q1 S := by
  intro k hk
  rcases q34 htail k 0 with
    ⟨B, c, _hB, hAP⟩
  refine ⟨c, ?_⟩
  intro j _hj1 hjk
  exact q5 S (Finset.range B) (hAP j hjk)

/-! ## Residue-cover API -/

lemma q36 {m : ℕ} {x y : ℤ}
    (h : (x : ZMod m) = (y : ZMod m)) :
    ∃ q : ℤ, x = y + (m : ℤ) * q := by
  have hdvd : (m : ℤ) ∣ y - x :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp h
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have hmul : (m : ℤ) * -q = -((m : ℤ) * q) := by ring
  rw [hmul, ← hq]
  ring

lemma CoversResidues.of_fs_subset {S T : ℕ → ℤ} {m : ℕ}
    (hsub : q1 S ⊆ q1 T)
    (hcov : CoversResidues S m) :
    CoversResidues T m := by
  intro r
  rcases hcov r with ⟨x, hx, hxmod⟩
  exact ⟨x, hsub hx, hxmod⟩

lemma q37 {m : ℕ} [NeZero m]
    {H : AddSubgroup (ZMod m)}
    (h1 : (1 : ZMod m) ∈ H) :
    H = ⊤ := by
  apply eq_top_iff.mpr
  intro x _hx
  have hxval : x.val • (1 : ZMod m) ∈ H := H.nsmul_mem h1 x.val
  simpa [ZMod.natCast_zmod_val] using hxval

lemma q38 {w m : ℕ}
    (ρ : Fin w → ZMod m) (a : Fin w → ℤ) :
    (∑ i, a i • ρ i) ∈ AddSubgroup.closure (Set.range ρ) := by
  apply AddSubgroup.sum_mem
  intro i _hi
  apply AddSubgroup.zsmul_mem
  exact AddSubgroup.subset_closure ⟨i, rfl⟩

lemma q39 {w m : ℕ} [NeZero m]
    (ρ : Fin w → ZMod m) (a : Fin w → ℤ)
    (ha : ∑ i, a i • ρ i = (1 : ZMod m)) :
    AddSubgroup.closure (Set.range ρ) = ⊤ :=
  q37 (by
    rw [← ha]
    exact q38 ρ a)

/-! ### Finite Bezout helpers for residue generation -/

/-- The gcd of a finite family of integers indexed by `Fin n`. This recursive
form is convenient because `Int.gcd_dvd_iff` directly gives Bezout
coefficients at each step. -/
def q40 : (n : ℕ) → (Fin n → ℤ) → ℕ
  | 0, _ => 0
  | n + 1, v =>
      Int.gcd (v (Fin.last n)) (q40 n (fun i : Fin n => v i.castSucc))

lemma q41 :
    ∀ n : ℕ, ∀ v : Fin n → ℤ,
      ∃ a : Fin n → ℤ, (q40 n v : ℤ) = ∑ i, a i * v i := by
  intro n
  induction n with
  | zero =>
      intro v
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simp [q40]
  | succ n ih =>
      intro v
      let q21 : Fin n → ℤ := fun i => v i.castSucc
      obtain ⟨b, hb⟩ := ih q21
      let gTail : ℕ := q40 n q21
      have hgcd_dvd :
          Int.gcd (v (Fin.last n)) (gTail : ℤ) ∣
            Int.gcd (v (Fin.last n)) (gTail : ℤ) :=
        dvd_refl _
      obtain ⟨x, y, hxy⟩ :=
        (Int.gcd_dvd_iff
          (a := v (Fin.last n)) (b := (gTail : ℤ))
          (n := Int.gcd (v (Fin.last n)) (gTail : ℤ))).mp hgcd_dvd
      let a : Fin (n + 1) → ℤ := Fin.lastCases x (fun i : Fin n => y * b i)
      refine ⟨a, ?_⟩
      have hsum :
          (∑ i : Fin (n + 1), a i * v i) =
            (∑ i : Fin n, (y * b i) * v i.castSucc) + x * v (Fin.last n) := by
        rw [Fin.sum_univ_castSucc]
        simp [a]
      have htail_sum :
          (∑ i : Fin n, (y * b i) * v i.castSucc) =
            (q40 n q21 : ℤ) * y := by
        rw [hb]
        rw [mul_comm (∑ i : Fin n, b i * q21 i) y]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _hi
        simp [q21]
        ring
      calc
        (q40 (n + 1) v : ℤ)
            = v (Fin.last n) * x + (gTail : ℤ) * y := by
                simpa [q40, gTail, q21] using hxy
        _ = ∑ i : Fin (n + 1), a i * v i := by
              rw [hsum, htail_sum]
              simp [gTail, q21]
              ring

lemma q42 :
    ∀ n : ℕ, ∀ v : Fin n → ℤ, ∀ i : Fin n,
      (q40 n v : ℤ) ∣ v i := by
  intro n
  induction n with
  | zero =>
      intro v i
      exact Fin.elim0 i
  | succ n ih =>
      intro v i
      let q21 : Fin n → ℤ := fun j => v j.castSucc
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hwhole_tail :
            (q40 (n + 1) v : ℤ) ∣ (q40 n q21 : ℤ) := by
          simpa [q40, q21] using
            Int.gcd_dvd_right (v (Fin.last n)) (q40 n q21 : ℤ)
        exact dvd_trans hwhole_tail (ih q21 j)
      · simpa [q40, q21] using
          Int.gcd_dvd_left (v (Fin.last n)) (q40 n q21 : ℤ)

lemma q43 {m w : ℕ}
    (v : Fin w → ℤ)
    (hcover : ∀ k : ℕ, k.Prime → k ∣ m →
      ∃ i : Fin w, ¬ ((k : ℤ) ∣ v i)) :
    Nat.Coprime m (q40 w v) := by
  refine Nat.coprime_of_dvd ?_
  intro k hkprime hkm hkg
  obtain ⟨i, hi⟩ := hcover k hkprime hkm
  have hkgZ : ((k : ℤ) ∣ (q40 w v : ℤ)) := by
    exact_mod_cast hkg
  exact hi (dvd_trans hkgZ (q42 w v i))

lemma q44 {w m : ℕ}
    (v : Fin w → ℤ)
    (hcop : Nat.Coprime m (q40 w v)) :
    ∃ a : Fin w → ℤ,
      ∑ i, a i • (((v i : ℤ) : ZMod m)) = (1 : ZMod m) := by
  obtain ⟨b, hb⟩ := q41 w v
  let c : ℤ := Nat.gcdB m (q40 w v)
  refine ⟨fun i => c * b i, ?_⟩
  have hbez :
      (((q40 w v : ℤ) * c : ℤ) : ZMod m) = 1 := by
    have hbezZ :
        (1 : ℤ) =
          (m : ℤ) * Nat.gcdA m (q40 w v) +
            (q40 w v : ℤ) * Nat.gcdB m (q40 w v) := by
      have h := Nat.gcd_eq_gcd_ab m (q40 w v)
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h
      simpa using h
    have hcast := congrArg (fun z : ℤ => (z : ZMod m)) hbezZ
    simpa [c] using hcast.symm
  calc
    ∑ i, (c * b i) • (((v i : ℤ) : ZMod m))
        = (((∑ i, (c * b i) * v i : ℤ) : ℤ) : ZMod m) := by
            simp [zsmul_eq_mul]
    _ = (((q40 w v : ℤ) * c : ℤ) : ZMod m) := by
          congr 1
          rw [hb]
          rw [mul_comm (∑ i : Fin w, b i * v i) c]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
    _ = 1 := hbez

/-- If finitely many residues `ρ : Fin w → ZMod g` generate `ZMod g` as an
additive group, then duplicating each residue `g - 1` times lets every residue
be represented as a subset sum. -/
theorem q45
    {w g : ℕ} (hg : 1 ≤ g) (ρ : Fin w → ZMod g)
    (hgen : AddSubgroup.closure (Set.range ρ) = ⊤) :
    ∀ r : ZMod g,
      ∃ T : Finset (Fin w × Fin (g - 1)),
        r = ∑ t ∈ T, ρ t.1 := by
  intro r
  have : NeZero g := ⟨by omega⟩
  have hr : r ∈ AddSubgroup.closure (Set.range ρ) := by
    rw [hgen]
    trivial
  obtain ⟨a, ha⟩ := AddSubgroup.exists_of_mem_closure_range ρ r hr
  have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  set k : Fin w → ℕ := fun i => ((a i) % (g : ℤ)).toNat with hk_def
  have hk_lt : ∀ i, k i < g := fun i => by
    have hnn : (0 : ℤ) ≤ (a i) % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
    have hub : (a i) % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ hgZ
    rw [hk_def]
    exact (Int.toNat_lt hnn).mpr hub
  have hk_le : ∀ i, k i ≤ g - 1 := fun i => by
    have := hk_lt i
    omega
  have key : ∀ i, (k i : ℕ) • ρ i = a i • ρ i := fun i => by
    have hnn : (0 : ℤ) ≤ (a i) % (g : ℤ) := Int.emod_nonneg _ hgZ.ne'
    rw [hk_def]
    rw [show ((((a i) % (g : ℤ)).toNat : ℕ) • ρ i) =
        ((((a i) % (g : ℤ)).toNat : ℤ) • ρ i) from
      (natCast_zsmul (ρ i) _).symm]
    rw [Int.toNat_of_nonneg hnn]
    rw [show ((g : ℤ) : ℤ) = (Fintype.card (ZMod g) : ℤ) by simp [ZMod.card]]
    exact mod_card_zsmul (ρ i) (a i)
  let T : Finset (Fin w × Fin (g - 1)) :=
    ((Finset.univ : Finset (Fin w)) ×ˢ (Finset.univ : Finset (Fin (g - 1)))).filter
      (fun p => p.2.1 < k p.1)
  refine ⟨T, ?_⟩
  have hsum : (∑ t ∈ T, ρ t.1) = ∑ i, k i • ρ i := by
    change (∑ t ∈ ((Finset.univ : Finset (Fin w)) ×ˢ
            (Finset.univ : Finset (Fin (g - 1)))).filter
            (fun p => p.2.1 < k p.1), ρ t.1) = ∑ i, k i • ρ i
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (∑ y : Fin (g - 1), if y.val < k i then ρ i else 0) = k i • ρ i
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 1
    have heq : ((Finset.univ : Finset (Fin (g - 1))).filter
                  (fun j : Fin (g - 1) => j.val < k i)) =
               (Finset.range (k i)).attachFin (fun j hj =>
                 lt_of_lt_of_le (Finset.mem_range.mp hj) (hk_le i)) := by
      ext ⟨b, hb⟩
      simp [Finset.mem_attachFin, Finset.mem_range]
    rw [heq, Finset.card_attachFin]
    simp
  rw [hsum, ha]
  exact Finset.sum_congr rfl (fun i _ => (key i).symm)

/-- Choose distinct natural indices for a finite family of predicates that each
occur arbitrarily far out. -/
lemma q46 :
    ∀ n : ℕ, ∀ P : Fin n → ℕ → Prop,
      (∀ a N, ∃ j, N ≤ j ∧ P a j) →
        ∃ idx : Fin n → ℕ, Function.Injective idx ∧ ∀ a, P a (idx a)
  | 0, _P, _hP => by
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro a
        exact Fin.elim0 a
      · intro a
        exact Fin.elim0 a
  | n + 1, P, hP => by
      obtain ⟨idx, hidx, hidxP⟩ :
          ∃ idx : Fin n → ℕ, Function.Injective idx ∧ ∀ a, P a.castSucc (idx a) :=
        q46 n (fun a N => P a.castSucc N)
          (fun a N => hP a.castSucc N)
      let B : ℕ := Finset.univ.sup idx + 1
      obtain ⟨j, hjB, hjP⟩ := hP (Fin.last n) B
      let idx' : Fin (n + 1) → ℕ := Fin.lastCases j idx
      refine ⟨idx', ?_, ?_⟩
      · intro a b hab
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a0, rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨b0, rfl⟩ | rfl
          · simp only [idx', Fin.lastCases_castSucc] at hab
            exact congrArg Fin.castSucc (hidx hab)
          · simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last] at hab
            have ha_le : idx a0 ≤ Finset.univ.sup idx :=
              Finset.le_sup (s := Finset.univ) (f := idx) (Finset.mem_univ a0)
            have : idx a0 < j := by omega
            omega
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨b0, rfl⟩ | rfl
          · simp only [idx', Fin.lastCases_castSucc, Fin.lastCases_last] at hab
            have hb_le : idx b0 ≤ Finset.univ.sup idx :=
              Finset.le_sup (s := Finset.univ) (f := idx) (Finset.mem_univ b0)
            have : idx b0 < j := by omega
            omega
          · rfl
      · intro a
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a0, rfl⟩ | rfl
        · simpa [idx'] using hidxP a0
        · simpa [idx'] using hjP

/-- Realizing the duplicated generators by distinct sequence indices upgrades
the abstract duplicated-generator subset-sum lemma to `CoversResidues`. -/
lemma q47 {S : ℕ → ℤ} {w m : ℕ}
    (hm : 1 ≤ m) (ρ : Fin w → ZMod m)
    (hgen : AddSubgroup.closure (Set.range ρ) = ⊤)
    (idx : Fin w × Fin (m - 1) → ℕ)
    (hidx : Function.Injective idx)
    (hres : ∀ t : Fin w × Fin (m - 1),
      ((S (idx t) : ℤ) : ZMod m) = ρ t.1) :
    CoversResidues S m := by
  classical
  intro r
  obtain ⟨T, hT⟩ :=
    q45 hm ρ hgen r
  refine ⟨∑ t ∈ T, S (idx t), ?_, ?_⟩
  · refine ⟨T.image idx, ?_⟩
    rw [Finset.sum_image]
    intro a _ha b _hb hab
    exact hidx hab
  · calc
      (((∑ t ∈ T, S (idx t) : ℤ) : ℤ) : ZMod m)
          = ∑ t ∈ T, ((S (idx t) : ℤ) : ZMod m) := by norm_cast
      _ = ∑ t ∈ T, ρ t.1 := by
        exact Finset.sum_congr rfl (fun t _ht => hres t)
      _ = r := hT.symm

/-- If a finite family of residues generates `ZMod m` and each generator occurs
arbitrarily far out in the sequence, then finite subset sums cover all residues
modulo `m`. -/
lemma q48 {S : ℕ → ℤ} {w m : ℕ}
    (hm : 1 ≤ m) (ρ : Fin w → ZMod m)
    (hgen : AddSubgroup.closure (Set.range ρ) = ⊤)
    (hfreq : ∀ i : Fin w, ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ ((S n : ℤ) : ZMod m) = ρ i) :
    CoversResidues S m := by
  classical
  let e : Fin w × Fin (m - 1) ≃ Fin (w * (m - 1)) := finProdFinEquiv
  obtain ⟨idxFlat, hidxFlat, hidxFlat_res⟩ :=
    q46 (w * (m - 1))
      (fun a n => ((S n : ℤ) : ZMod m) = ρ (e.symm a).1)
      (fun a N => hfreq (e.symm a).1 N)
  let idx : Fin w × Fin (m - 1) → ℕ := fun t => idxFlat (e t)
  refine q47 hm ρ hgen idx ?_ ?_
  · intro a b hab
    exact e.injective (hidxFlat hab)
  · intro t
    simpa [idx, e] using hidxFlat_res (e t)

/-- A convenient Bezout-style version of
`q48`: if a finite family of frequently
occurring residues has an integer linear combination equal to `1`, then it
covers every residue modulo `m`. -/
lemma q49 {S : ℕ → ℤ} {w m : ℕ}
    (hm : 1 ≤ m) (ρ : Fin w → ZMod m) (a : Fin w → ℤ)
    (ha : ∑ i, a i • ρ i = (1 : ZMod m))
    (hfreq : ∀ i : Fin w, ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ ((S n : ℤ) : ZMod m) = ρ i) :
    CoversResidues S m := by
  have : NeZero m := ⟨by omega⟩
  exact q48 hm ρ
    (q39 ρ a ha)
    hfreq

/-- If all residue classes are covered by arbitrary finite subset sums, then a
single finite prefix already contains witnesses for every residue class. -/
lemma CoversResidues.q50 {S : ℕ → ℤ} {m : ℕ}
    [Finite (ZMod m)] (hcov : CoversResidues S m) :
    ∃ N : ℕ, ∀ r : ZMod m,
      ∃ x ∈ q2 S (Finset.range N), ((x : ℤ) : ZMod m) = r := by
  let := Fintype.ofFinite (ZMod m)
  classical
  let x : ZMod m → ℤ := fun r => Classical.choose (hcov r)
  have hx : ∀ r : ZMod m, x r ∈ q1 S ∧ ((x r : ℤ) : ZMod m) = r := by
    intro r
    exact Classical.choose_spec (hcov r)
  let I : ZMod m → Finset ℕ := fun r => Classical.choose (hx r).1
  have hI_sum : ∀ r : ZMod m, x r = ∑ i ∈ I r, S i := by
    intro r
    exact Classical.choose_spec (hx r).1
  let A : Finset ℕ := Finset.univ.biUnion I
  refine ⟨A.sup id + 1, ?_⟩
  intro r
  refine ⟨x r, ?_, (hx r).2⟩
  refine ⟨I r, ?_, hI_sum r⟩
  intro i hi
  rw [Finset.mem_range]
  have hiA : i ∈ A := by
    change i ∈ Finset.univ.biUnion I
    rw [Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, hi⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (s := A) (f := id) hiA)

lemma q51 (S : ℕ → ℤ) (N : ℕ) :
    q2 S (Finset.range N) ⊆ q1 (q22 S N) := by
  intro x hx
  rcases hx with ⟨I, hI_sub, hsum⟩
  refine ⟨I, ?_⟩
  rw [hsum]
  exact Finset.sum_congr rfl
    (fun i hi => by
      have hiN : i < N := Finset.mem_range.mp (hI_sub hi)
      simp [q22, hiN])

lemma q52 (S : ℕ → ℤ) {N M : ℕ} (hNM : N ≤ M) :
    q1 (q22 S N) ⊆ q1 (q22 S M) := by
  classical
  exact q19
    (s := q22 S M) (t := q22 S N)
    (fun n => n)
    (fun _ _ _ _ h => h)
    (fun i hi0 => by
      by_cases hiN : i < N
      · have hiM : i < M := hiN.trans_le hNM
        simp [q22, hiN, hiM]
      · exfalso
        exact hi0 (by simp [q22, hiN]))

/-- Residue coverage can be witnessed by a finite prefix, padded by zeros. -/
lemma CoversResidues.q53 {S : ℕ → ℤ} {m : ℕ}
    [Finite (ZMod m)] (hcov : CoversResidues S m) :
    ∃ N : ℕ, CoversResidues (q22 S N) m := by
  let := Fintype.ofFinite (ZMod m)
  rcases hcov.q50 with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro r
  rcases hN r with ⟨x, hx, hxmod⟩
  exact ⟨x, q51 S N hx, hxmod⟩

lemma CoversResidues.q54 {S : ℕ → ℤ} {m N M : ℕ}
    (hNM : N ≤ M)
    (hcov : CoversResidues (q22 S N) m) :
    CoversResidues (q22 S M) m :=
  CoversResidues.of_fs_subset (q52 S hNM) hcov

lemma q55 (I J : Finset ℕ) :
    Disjoint (I.image fun n => 2 * n) (J.image fun n => 2 * n + 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _hj, hji⟩
  omega

/-- A subset sum from each side of an interleaving can be added as a subset sum
of the interleaved sequence. -/
lemma q56 {S T : ℕ → ℤ} {x y : ℤ}
    (hx : x ∈ q1 S) (hy : y ∈ q1 T) :
    x + y ∈ q1 (q20 S T) := by
  classical
  rcases hx with ⟨I, hI⟩
  rcases hy with ⟨J, hJ⟩
  refine ⟨(I.image fun n => 2 * n) ∪ (J.image fun n => 2 * n + 1), ?_⟩
  rw [Finset.sum_union (q55 I J)]
  have hIimg :
      (∑ a ∈ I.image (fun n => 2 * n), q20 S T a) =
        ∑ i ∈ I, S i := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      simp
    · intro a _ b _ hab
      exact Nat.mul_left_cancel (by decide : 0 < 2) hab
  have hJimg :
      (∑ a ∈ J.image (fun n => 2 * n + 1), q20 S T a) =
        ∑ j ∈ J, T j := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp
    · intro a _ b _ hab
      have h2add : 2 * a + 1 = 2 * b + 1 := hab
      have hsucc : Nat.succ (2 * a) = Nat.succ (2 * b) := by
        simpa [Nat.succ_eq_add_one] using h2add
      have h2 : 2 * a = 2 * b := Nat.succ.inj hsucc
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  rw [hIimg, hJimg]
  rw [← hI, ← hJ]

lemma q57 (z : ℤ) : z ≤ (z.toNat : ℤ) := by
  by_cases hz : 0 ≤ z
  · rw [Int.toNat_of_nonneg hz]
  · have hzle : z ≤ 0 := le_of_not_ge hz
    exact le_trans hzle (Int.natCast_nonneg _)

lemma q58 (z : ℤ) : -z ≤ ((-z).toNat : ℤ) :=
  q57 (-z)

/-- Graham's AP-plus-residue glue: if one sequence has arbitrarily long
arithmetic progressions with step `m` and the other covers all residues modulo
`m`, then their interleaving is nearly complete. -/
lemma q59 {S T : ℕ → ℤ} {m : ℕ}
    (_hm : 1 ≤ m)
    (hAP :
      ∀ k : ℕ, 1 ≤ k →
        ∃ c : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ k →
          c + (j : ℤ) * (m : ℤ) ∈ q1 S)
    (hres : CoversResidues T m) :
    NearlyComplete (q20 S T) := by
  classical
  intro k hk
  have hkpos : 0 < k := by omega
  let r : Fin k → ZMod m := fun a => ((a.1 + 1 : ℕ) : ZMod m)
  let x : Fin k → ℤ := fun a => Classical.choose (hres (r a))
  have hx : ∀ a : Fin k, x a ∈ q1 T ∧ ((x a : ℤ) : ZMod m) = r a := by
    intro a
    exact Classical.choose_spec (hres (r a))
  have hxmod_int :
      ∀ a : Fin k, ((x a : ℤ) : ZMod m) = (((a.1 + 1 : ℕ) : ℤ) : ZMod m) := by
    intro a
    simpa [r] using (hx a).2
  let q : Fin k → ℤ := fun a =>
    Classical.choose (q36 (hxmod_int a))
  have hq :
      ∀ a : Fin k, x a = ((a.1 + 1 : ℕ) : ℤ) + (m : ℤ) * q a := by
    intro a
    exact Classical.choose_spec (q36 (hxmod_int a))
  let P : ℕ := Finset.univ.sup fun a : Fin k => (q a).toNat
  let N : ℕ := Finset.univ.sup fun a : Fin k => (-(q a)).toNat
  let M : ℕ := P + 1
  let K : ℕ := P + N + 1
  have hKpos : 1 ≤ K := by
    dsimp [K]
    omega
  rcases hAP K hKpos with ⟨c, hc⟩
  refine ⟨c + (M : ℤ) * (m : ℤ), ?_⟩
  intro j hj1 hjk
  let a : Fin k := ⟨j - 1, by omega⟩
  have ha_val : a.1 + 1 = j := by
    dsimp [a]
    omega
  have hq_le_P : q a ≤ (P : ℤ) := by
    calc
      q a ≤ ((q a).toNat : ℤ) := q57 (q a)
      _ ≤ (P : ℤ) := by
        exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun a : Fin k => (q a).toNat)
          (Finset.mem_univ a)
  have hnegq_le_N : -q a ≤ (N : ℤ) := by
    calc
      -q a ≤ (((-q a).toNat) : ℤ) := q58 (q a)
      _ ≤ (N : ℤ) := by
        exact_mod_cast Finset.le_sup (s := Finset.univ) (f := fun a : Fin k => (-(q a)).toNat)
          (Finset.mem_univ a)
  let tZ : ℤ := (M : ℤ) - q a
  have htZ_pos : 1 ≤ tZ := by
    dsimp [tZ, M]
    omega
  let t : ℕ := tZ.toNat
  have ht_cast : (t : ℤ) = tZ := Int.toNat_of_nonneg (by omega : 0 ≤ tZ)
  have ht1 : 1 ≤ t := by
    have : (1 : ℤ) ≤ (t : ℤ) := by simpa [ht_cast] using htZ_pos
    exact_mod_cast this
  have htK : t ≤ K := by
    have htZ_le : tZ ≤ (K : ℤ) := by
      dsimp [tZ, M, K]
      omega
    have : (t : ℤ) ≤ (K : ℤ) := by simpa [ht_cast] using htZ_le
    exact_mod_cast this
  have hS : c + (t : ℤ) * (m : ℤ) ∈ q1 S := hc t ht1 htK
  have hT : x a ∈ q1 T := (hx a).1
  have hsum : (c + (t : ℤ) * (m : ℤ)) + x a ∈ q1 (q20 S T) :=
    q56 hS hT
  have htarget :
      c + (M : ℤ) * (m : ℤ) + (j : ℤ) =
        (c + (t : ℤ) * (m : ℤ)) + x a := by
    rw [ht_cast]
    dsimp [tZ]
    rw [hq a, ha_val]
    ring
  rw [htarget]
  exact hsum

/-- Direct Graham glue: signed q21 differences of size `m`, together with
residue coverage modulo `m`, imply near-completeness after interleaving. -/
lemma q60 {S T : ℕ → ℤ} {m : ℕ}
    (hm : 1 ≤ m)
    (htail : ∀ N : ℕ, (m : ℤ) ∈ q3 (q21 S N))
    (hres : CoversResidues T m) :
    NearlyComplete (q20 S T) :=
  q59 hm
    (fun k hk => q35 htail k hk) hres

/-! ## First Sigma-sequence lemma -/

/-- A concrete q21-doubling criterion for Graham's Sigma-sequence condition.

This is the reusable core of Graham's eventual doubling gives a Sigma-sequence
lemma. A later wrapper can choose `h` and `k` from filter/eventual hypotheses. -/
lemma q61 (S : ℕ → ℤ) (h k : ℕ)
    (hk : 1 ≤ k)
    (hpos : ∀ m : ℕ, 0 < S (h + m))
    (hbase : S h < (k : ℤ))
    (hdbl : ∀ m : ℕ, S (h + (m + 1)) ≤ 2 * S (h + m)) :
    SigmaSeq S := by
  refine ⟨k, h, hk, hpos, ?_⟩
  intro m
  induction m with
  | zero =>
      simpa using hbase
  | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        S (h + (m + 1)) ≤ 2 * S (h + m) := hdbl m
        _ = S (h + m) + S (h + m) := by ring
        _ < ((k : ℤ) + ∑ n ∈ Finset.range m, S (h + n)) + S (h + m) := by
          linarith
        _ = (k : ℤ) + (∑ n ∈ Finset.range m, S (h + n) + S (h + m)) := by
          ring

/-- Graham's eventual-doubling criterion for Sigma-sequences. -/
lemma q62 {S : ℕ → ℤ}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < S n)
    (hdbl : ∀ᶠ n in Filter.atTop, S (n + 1) ≤ 2 * S n) :
    SigmaSeq S := by
  rw [Filter.eventually_atTop] at hpos hdbl
  rcases hpos with ⟨Npos, hNpos⟩
  rcases hdbl with ⟨Ndbl, hNdbl⟩
  let h : ℕ := max Npos Ndbl
  let k : ℕ := Int.toNat (S h) + 1
  have hk : 1 ≤ k := by
    dsimp [k]
    omega
  have hpos_tail : ∀ m : ℕ, 0 < S (h + m) := by
    intro m
    exact hNpos (h + m) (by dsimp [h]; omega)
  have hdbl_tail : ∀ m : ℕ, S (h + (m + 1)) ≤ 2 * S (h + m) := by
    intro m
    have hstep := hNdbl (h + m) (by dsimp [h]; omega)
    simpa [Nat.add_assoc] using hstep
  have hbase_pos : 0 < S h := by
    simpa using hpos_tail 0
  have hbase : S h < (k : ℤ) := by
    have hnonneg : 0 ≤ S h := le_of_lt hbase_pos
    dsimp [k]
    rw [Int.toNat_of_nonneg hnonneg]
    linarith
  exact q61 S h k hk hpos_tail hbase hdbl_tail

/-- Bounded core of Graham's Lemma 1. Starting from `k` consecutive subset sums
of `T`, the first `m` terms of a positive Sigma-q21 of `S` extend this to a
longer interval. The conclusion is decomposed as a bounded `S`-sum plus a
`T`-sum; this avoids any hidden reuse of Sigma-q21 terms. -/
lemma q63
    (S T : ℕ → ℤ) (h k : ℕ) (c : ℤ)
    (hpos : ∀ m : ℕ, 0 < S (h + m))
    (hsigma :
      ∀ m : ℕ, S (h + m) < (k : ℤ) + ∑ n ∈ Finset.range m, S (h + n))
    (hnear : ∀ j : ℕ, 1 ≤ j → j ≤ k → c + (j : ℤ) ∈ q1 T) :
    ∀ m : ℕ, ∀ y : ℤ,
      1 ≤ y →
      y ≤ (k : ℤ) + ∑ n ∈ Finset.range m, S (h + n) →
      ∃ a ∈ q2 (q21 S h) (Finset.range m), ∃ b ∈ q1 T, c + y = a + b
  | 0, y, hy1, hyk => by
      have hy_nonneg : 0 ≤ y := by linarith
      let j : ℕ := y.toNat
      have hj_cast : (j : ℤ) = y := Int.toNat_of_nonneg hy_nonneg
      have hj1 : 1 ≤ j := by
        have : (1 : ℤ) ≤ (j : ℤ) := by simpa [hj_cast] using hy1
        exact_mod_cast this
      have hjk : j ≤ k := by
        have : (j : ℤ) ≤ (k : ℤ) := by simpa [hj_cast] using hyk
        exact_mod_cast this
      refine ⟨0, q6 (q21 S h), c + (j : ℤ), hnear j hj1 hjk, ?_⟩
      rw [hj_cast]
      ring
  | m + 1, y, hy1, hy_upper => by
      let L : ℤ := (k : ℤ) + ∑ n ∈ Finset.range m, S (h + n)
      let s : ℤ := S (h + m)
      have hs_pos : 0 < s := by
        simpa [s] using hpos m
      have hs_lt_L : s < L := by
        simpa [L, s] using hsigma m
      have hy_upper' : y ≤ L + s := by
        simpa [L, s, Finset.range_add_one, add_assoc, add_comm, add_left_comm] using hy_upper
      by_cases hyL : y ≤ L
      · rcases q63 S T h k c hpos hsigma hnear
            m y hy1 hyL with ⟨a, ha, b, hb, hsum⟩
        refine ⟨a, q8 ?_ ha, b, hb, hsum⟩
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
      · have hy_gt_L : L < y := lt_of_not_ge hyL
        have hy_sub_low : 1 ≤ y - s := by omega
        have hy_sub_high : y - s ≤ L := by omega
        rcases q63 S T h k c hpos hsigma hnear
            m (y - s) hy_sub_low hy_sub_high with ⟨a, ha, b, hb, hsum⟩
        refine ⟨a + s, ?_, b, hb, ?_⟩
        · have hmem :
              a + q21 S h m ∈ q2 (q21 S h) (insert m (Finset.range m)) :=
            q9 (by simp) ha
          simpa [Finset.range_add_one, q21, s, add_assoc] using hmem
        · calc
            c + y = (c + (y - s)) + s := by ring
            _ = (a + b) + s := by rw [hsum]
            _ = a + s + b := by ring

/-- Graham's first sequence-combination lemma in the form needed later: a
Sigma-sequence interleaved with a nearly complete sequence is complete. -/
lemma q64 {S T : ℕ → ℤ}
    (hS : SigmaSeq S) (hT : NearlyComplete T) :
    Complete (q20 S T) := by
  rcases hS with ⟨k, h, hk, hpos, hsigma⟩
  rcases hT k hk with ⟨c, hnear⟩
  refine ⟨c + 1, ?_⟩
  intro x hx
  let y : ℤ := x - c
  have hy1 : 1 ≤ y := by
    dsimp [y]
    omega
  have hy_nonneg : 0 ≤ y := by linarith
  let m : ℕ := y.toNat
  have hm_cast : (m : ℤ) = y := Int.toNat_of_nonneg hy_nonneg
  have hsum_ge :
      (m : ℤ) ≤ ∑ n ∈ Finset.range m, S (h + n) := by
    calc
      (m : ℤ) = ∑ n ∈ Finset.range m, (1 : ℤ) := by simp
      _ ≤ ∑ n ∈ Finset.range m, S (h + n) := by
        exact Finset.sum_le_sum (fun n _ => by
          have hn := hpos n
          omega)
  have hy_upper : y ≤ (k : ℤ) + ∑ n ∈ Finset.range m, S (h + n) := by
    rw [← hm_cast]
    have hk_nonneg : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    linarith
  rcases q63 S T h k c hpos hsigma hnear
      m y hy1 hy_upper with ⟨a, ha, b, hb, hsum⟩
  have ha_tail : a ∈ q1 (q21 S h) := q5 (q21 S h) (Finset.range m) ha
  have haS : a ∈ q1 S := q31 S h ha_tail
  have hab : a + b ∈ q1 (q20 S T) := q56 haS hb
  have hx_eq : x = a + b := by
    dsimp [y] at hsum
    omega
  exact hx_eq.symm ▸ hab

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialDifferences.lean
    ============================================================= -/

/-
Copyright (c) 2026

Finite-difference operators used in Graham's proof of complete polynomial
sequences.
-/


namespace Erdos.P283.RSG

open Polynomial
open Filter
open fwdDiff

/-! ## Graham's fourth-step difference operator -/

/-- The affine polynomial `a * X + b`. -/
noncomputable def q65 (a b : ℚ) : ℚ[X] :=
  Polynomial.C a * Polynomial.X + Polynomial.C b

/-- Graham's difference operator `Δ f(x) = f(4x + 2) - f(4x)`. -/
noncomputable def q66 (f : ℚ[X]) : ℚ[X] :=
  f.comp (q65 4 2) - f.comp (q65 4 0)

/-- The `k`-fold iterate of Graham's difference operator. -/
noncomputable def q67 (k : ℕ) (f : ℚ[X]) : ℚ[X] :=
  (q66^[k]) f

/-- Signed offsets appearing in the expansion of `q67 k`.

An entry `(sgn, off)` represents the term
`sgn * f(4^k * x + off)`. Graham's base-4 construction keeps all coefficients
equal to `±1`, which is what later allows conversion to signed subset sums. -/
def q68 : ℕ → List (ℤ × ℕ)
  | 0 => [(1, 0)]
  | k + 1 =>
      (q68 k).map (fun p => (p.1, 2 * 4 ^ k + p.2)) ++
      (q68 k).map (fun p => (-p.1, p.2))

noncomputable def q69 (k : ℕ) (f : ℚ[X]) (x : ℚ) (p : ℤ × ℕ) : ℚ :=
  (p.1 : ℚ) * f.eval ((4 ^ k : ℚ) * x + (p.2 : ℚ))

/-! ## Elementary structure of the `q67` expansion -/

@[simp] lemma deltaTerms_length (k : ℕ) :
    (q68 k).length = 2 ^ k := by
  induction k with
  | zero =>
      simp [q68]
  | succ k ih =>
      simp [q68, ih, pow_succ]
      ring

lemma q70 {k : ℕ} {p : ℤ × ℕ}
    (hp : p ∈ q68 k) :
    p.1 = 1 ∨ p.1 = -1 := by
  induction k generalizing p with
  | zero =>
      have hp' : p = (1, 0) := by
        simpa [q68] using hp
      exact Or.inl (by simp [hp'])
  | succ k ih =>
      simp only [q68, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ih (p := q) hq
      · rcases ih (p := q) hq with hsgn | hsgn
        · right
          simp [hsgn]
        · left
          simp [hsgn]

lemma q71 {k : ℕ} {p : ℤ × ℕ}
    (hp : p ∈ q68 k) :
    p.2 < 4 ^ k := by
  induction k generalizing p with
  | zero =>
      have hp' : p = (1, 0) := by
        simpa [q68] using hp
      simp [hp']
  | succ k ih =>
      simp only [q68, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have hq_lt : q.2 < 4 ^ k := ih hq
        have hpow : 0 < 4 ^ k := pow_pos (by norm_num) k
        rw [pow_succ]
        nlinarith
      · have hq_lt : q.2 < 4 ^ k := ih hq
        have hpow : 0 < 4 ^ k := pow_pos (by norm_num) k
        rw [pow_succ]
        nlinarith

lemma q72 {k : ℕ} {p : ℤ × ℕ}
    (hp : p ∈ q68 k) :
    ∃ a : ℕ, p.2 = 2 * a := by
  induction k generalizing p with
  | zero =>
      simp [q68] at hp
      refine ⟨0, ?_⟩
      simp [hp]
  | succ k ih =>
      simp only [q68, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rcases ih (p := q) hq with ⟨a, ha⟩
        refine ⟨4 ^ k + a, ?_⟩
        rw [ha]
        ring
      · exact ih (p := q) hq

lemma q73 {k : ℕ} {p : ℤ × ℕ}
    (hp : p ∈ q68 k) :
    p.2 < 2 * 4 ^ k := by
  have h := q71 hp
  have hpow : 0 < 4 ^ k := pow_pos (by norm_num) k
  nlinarith

lemma q74 (k : ℕ) :
    List.Disjoint
      ((q68 k).map (fun p : ℤ × ℕ => (p.1, 2 * 4 ^ k + p.2)))
      ((q68 k).map (fun p : ℤ × ℕ => (-p.1, p.2))) := by
  rw [List.disjoint_left]
  intro a ha hb
  simp only [List.mem_map] at ha hb
  rcases ha with ⟨p, hp, rfl⟩
  rcases hb with ⟨q, hq, hqeq⟩
  have hcoord : q.2 = 2 * 4 ^ k + p.2 := by
    exact congrArg Prod.snd hqeq
  have hq_lt : q.2 < 2 * 4 ^ k := q73 hq
  omega

lemma q75 (k : ℕ) : (q68 k).Nodup := by
  induction k with
  | zero =>
      simp [q68]
  | succ k ih =>
      simp only [q68]
      apply List.Nodup.append
      · refine ih.map ?_
        intro p q hpq
        rcases p with ⟨ps, po⟩
        rcases q with ⟨qs, qo⟩
        simp only at hpq
        simp only [Prod.mk.injEq] at hpq ⊢
        omega
      · refine ih.map ?_
        intro p q hpq
        rcases p with ⟨ps, po⟩
        rcases q with ⟨qs, qo⟩
        simp only [Prod.mk.injEq, neg_inj] at hpq ⊢
        exact hpq
      · exact q74 k

lemma q76 {k : ℕ} :
    ∀ {p q : ℤ × ℕ}, p ∈ q68 k → q ∈ q68 k → p.2 = q.2 → p = q := by
  induction k with
  | zero =>
      intro p q hp hq hpq
      simp [q68] at hp hq
      simp [hp, hq]
  | succ k ih =>
      intro p q hp hq hpq
      simp only [q68, List.mem_append, List.mem_map] at hp hq
      rcases hp with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
      · rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · have hoff : p₀.2 = q₀.2 := by omega
          have hpq₀ : p₀ = q₀ := ih hp₀ hq₀ hoff
          simp [hpq₀]
        · have hq_lt : q₀.2 < 2 * 4 ^ k :=
            q73 hq₀
          omega
      · rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · have hp_lt : p₀.2 < 2 * 4 ^ k :=
            q73 hp₀
          omega
        · have hpq₀ : p₀ = q₀ := ih hp₀ hq₀ hpq
          simp [hpq₀]

@[simp] lemma Delta_zero (f : ℚ[X]) : q67 0 f = f := by
  rfl

@[simp] lemma Delta_succ (k : ℕ) (f : ℚ[X]) :
    q67 (k + 1) f = q66 (q67 k f) := by
  simp [q67, Function.iterate_succ_apply']

@[simp] lemma affinePoly_eval (a b x : ℚ) :
    (q65 a b).eval x = a * x + b := by
  simp [q65]

lemma q77 {a b : ℚ} (ha : a ≠ 0) :
    (q65 a b).natDegree = 1 := by
  unfold q65
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X a ha
  · rw [Polynomial.natDegree_C_mul_X a ha, Polynomial.natDegree_C]
    norm_num

lemma q78 {a b : ℚ} (ha : a ≠ 0) :
    (q65 a b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, q77 ha]
  simp [q65]

lemma q79 (f : ℚ[X]) {a b : ℚ} (ha : a ≠ 0) :
    (f.comp (q65 a b)).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_comp, q77 ha, mul_one]

lemma q80 (f : ℚ[X]) {a b : ℚ} (ha : a ≠ 0) :
    (f.comp (q65 a b)).leadingCoeff =
      f.leadingCoeff * a ^ f.natDegree := by
  rw [Polynomial.leadingCoeff_comp]
  · rw [q78 ha]
  · rw [q77 ha]
    norm_num

lemma q81 {a b : ℚ} (ha : a ≠ 0) :
    q65 a b ≠ Polynomial.C ((q65 a b).coeff 0) := by
  intro h
  have hc := congr_arg (fun p : ℚ[X] => p.coeff 1) h
  simp [q65, ha] at hc

lemma q82 (f : ℚ[X]) (hf : f ≠ 0) {a b : ℚ} (ha : a ≠ 0) :
    f.comp (q65 a b) ≠ 0 := by
  intro h
  rcases Polynomial.comp_eq_zero_iff.mp h with hf0 | ⟨_, hconst⟩
  · exact hf hf0
  · exact q81 ha hconst

lemma q83 (f : ℚ[X]) (hf : f ≠ 0) {a b : ℚ} (ha : a ≠ 0) :
    (f.comp (q65 a b)).degree = f.degree := by
  rw [Polynomial.degree_eq_natDegree (q82 f hf ha),
    Polynomial.degree_eq_natDegree hf, q79 f ha]

lemma q84 (f : ℚ[X]) (hf : f ≠ 0) :
    (q66 f).degree < f.degree := by
  unfold q66
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have hdeg :
      (f.comp (q65 4 2)).degree = (f.comp (q65 4 0)).degree := by
    rw [q83 f hf h4, q83 f hf h4]
  have hp0 : f.comp (q65 4 2) ≠ 0 :=
    q82 f hf h4
  have hlead :
      (f.comp (q65 4 2)).leadingCoeff =
        (f.comp (q65 4 0)).leadingCoeff := by
    rw [q80 f h4, q80 f h4]
  simpa [q83 f hf h4] using Polynomial.degree_sub_lt_left hdeg hp0 hlead

lemma q85 (f : ℚ[X]) (hfdeg : 0 < f.natDegree) :
    (q66 f).natDegree < f.natDegree := by
  have hf : f ≠ 0 := by
    intro hf0
    rw [hf0, Polynomial.natDegree_zero] at hfdeg
    omega
  by_cases hD : q66 f = 0
  · rw [hD, Polynomial.natDegree_zero]
    exact hfdeg
  · have hdeg := q84 f hf
    rw [Polynomial.degree_eq_natDegree hD, Polynomial.degree_eq_natDegree hf] at hdeg
    exact_mod_cast hdeg

lemma q86 (f : ℚ[X]) (hfdeg : f.natDegree = 0) :
    q66 f = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg]
  simp [q66]

lemma q87 (f : ℚ[X]) :
    (q66 f).natDegree ≤ f.natDegree - 1 := by
  by_cases hfdeg : f.natDegree = 0
  · rw [hfdeg, q86 f hfdeg, Polynomial.natDegree_zero]
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hfdeg
    exact Nat.le_pred_of_lt (q85 f hpos)

lemma q88 (f : ℚ[X]) :
    ∀ k : ℕ, (q67 k f).natDegree ≤ f.natDegree - k
  | 0 => by simp
  | k + 1 => by
      rw [Delta_succ]
      have hstep := q87 (q67 k f)
      have ih := q88 f k
      omega

lemma q89 (f : ℚ[X]) :
    (q67 f.natDegree f).natDegree = 0 := by
  have h := q88 f f.natDegree
  exact Nat.eq_zero_of_le_zero (by simpa using h)

lemma q90 (f : ℚ[X]) :
    q67 f.natDegree f = Polynomial.C ((q67 f.natDegree f).coeff 0) :=
  Polynomial.eq_C_of_natDegree_eq_zero (q89 f)

/-! ## Standard forward-difference helpers from Mathlib -/

@[simp] lemma Delta1_eval (f : ℚ[X]) (x : ℚ) :
    (q66 f).eval x = f.eval (4 * x + 2) - f.eval (4 * x) := by
  simp [q66, q65]

lemma q91 (b : ℚ) :
    q65 4 b = Polynomial.C (4 : ℚ) * (Polynomial.X + Polynomial.C (b / 4)) := by
  rw [q65, mul_add, ← Polynomial.C_mul]
  congr 1
  congr 1
  ring

lemma q92 (n : ℕ) (_hn : 0 < n) (b : ℚ) :
    ((q65 4 b) ^ n).coeff (n - 1) =
      4 ^ n * ((b / 4) ^ (n - (n - 1)) * (n.choose (n - 1) : ℚ)) := by
  rw [q91 b, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]

lemma q93 (n : ℕ) (hn : 0 < n) (b : ℚ) :
    ((q65 4 b) ^ n).coeff (n - 1) =
      4 ^ (n - 1) * b * (n : ℚ) := by
  rw [q92 n hn b]
  have hsub : n - (n - 1) = 1 := by omega
  have hchoose : n.choose (n - 1) = n := by
    calc
      n.choose (n - 1) = ((n - 1) + 1).choose (n - 1) := by
        rw [Nat.sub_add_cancel hn]
      _ = (n - 1) + 1 := Nat.choose_succ_self_right (n - 1)
      _ = n := Nat.sub_add_cancel hn
  rw [hsub, hchoose]
  have hpow : 4 ^ n = 4 ^ (n - 1) * (4 : ℚ) := by
    have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    nth_rewrite 1 [hsucc]
    rw [pow_succ]
  rw [hpow]
  field_simp

@[simp] lemma Delta1_add (f g : ℚ[X]) :
    q66 (f + g) = q66 f + q66 g := by
  ext n
  simp [q66, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

lemma q94 (n : ℕ) (hn : 0 < n) (c : ℚ) :
    (q66 (Polynomial.C c * Polynomial.X ^ n)).coeff (n - 1) =
      2 * 4 ^ (n - 1) * (n : ℚ) * c := by
  simp [q66, q93 n hn]
  ring

lemma q95 (f : ℚ[X]) (hfdeg : 0 < f.natDegree) :
    (q66 f).coeff (f.natDegree - 1) =
      2 * 4 ^ (f.natDegree - 1) * (f.natDegree : ℚ) * f.leadingCoeff := by
  have herase_coeff :
      (q66 f.eraseLead).coeff (f.natDegree - 1) = 0 := by
    by_cases hEdeg : f.eraseLead.natDegree = 0
    · rw [q86 _ hEdeg]
      simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le
          (q85 f.eraseLead (Nat.pos_of_ne_zero hEdeg))
          (Polynomial.eraseLead_natDegree_le f))
  calc
    (q66 f).coeff (f.natDegree - 1)
        = (q66
            (f.eraseLead + Polynomial.C f.leadingCoeff * Polynomial.X ^ f.natDegree)).coeff
              (f.natDegree - 1) := by
          rw [Polynomial.eraseLead_add_C_mul_X_pow]
    _ = (q66 f.eraseLead).coeff (f.natDegree - 1) +
          (q66 (Polynomial.C f.leadingCoeff * Polynomial.X ^ f.natDegree)).coeff
            (f.natDegree - 1) := by
          rw [Delta1_add, Polynomial.coeff_add]
    _ = 2 * 4 ^ (f.natDegree - 1) * (f.natDegree : ℚ) * f.leadingCoeff := by
          rw [herase_coeff, q94 f.natDegree hfdeg f.leadingCoeff]
          ring

lemma q96 (f : ℚ[X])
    (hfdeg : 0 < f.natDegree) (hlead : 0 < f.leadingCoeff) :
    (q66 f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (q87 f) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [q95 f hfdeg]
  positivity

lemma q97 (f : ℚ[X])
    (hfdeg : 0 < f.natDegree) (hlead : 0 < f.leadingCoeff) :
    0 < (q66 f).leadingCoeff := by
  rw [Polynomial.leadingCoeff, q96 f hfdeg hlead,
    q95 f hfdeg]
  positivity

lemma q98 (f : ℚ[X])
    (hlead : 0 < f.leadingCoeff) :
    ∀ k : ℕ, k ≤ f.natDegree →
      (q67 k f).natDegree = f.natDegree - k ∧
        0 < (q67 k f).leadingCoeff
  | 0, _ => by
      simp [hlead]
  | k + 1, hk_succ => by
      have hk : k ≤ f.natDegree := Nat.le_trans (Nat.le_succ k) hk_succ
      rcases q98 f hlead k hk with
        ⟨hdeg, hlead_k⟩
      have hpos_deg : 0 < (q67 k f).natDegree := by
        rw [hdeg]
        omega
      constructor
      · rw [Delta_succ, q96 (q67 k f) hpos_deg hlead_k, hdeg]
        omega
      · rw [Delta_succ]
        exact q97 (q67 k f) hpos_deg hlead_k

lemma q99 (f : ℚ[X]) (hlead : 0 < f.leadingCoeff)
    {k : ℕ} (hk : k ≤ f.natDegree) :
    (q67 k f).natDegree = f.natDegree - k :=
  (q98 f hlead k hk).1

lemma q100 (f : ℚ[X]) (hlead : 0 < f.leadingCoeff)
    {k : ℕ} (hk : k ≤ f.natDegree) :
    0 < (q67 k f).leadingCoeff :=
  (q98 f hlead k hk).2

lemma q101 (f : ℚ[X]) (hlead : 0 < f.leadingCoeff) :
    0 < (q67 f.natDegree f).coeff 0 := by
  have hlead_top := q100 f hlead (k := f.natDegree) le_rfl
  have hdeg_top := q99 f hlead (k := f.natDegree) le_rfl
  simpa [Polynomial.leadingCoeff, hdeg_top] using hlead_top

lemma q102 (k : ℕ) (f : ℚ[X]) (x : ℚ) :
    (q67 (k + 1) f).eval x =
      (q67 k f).eval (4 * x + 2) - (q67 k f).eval (4 * x) := by
  simp

lemma q103 (k : ℕ) (f : ℚ[X]) (x : ℚ) :
    (q67 k f).eval x =
      ((q68 k).map (q69 k f x)).sum := by
  induction k generalizing x with
  | zero =>
      simp [q68, q69]
  | succ k ih =>
      rw [q102, ih (4 * x + 2), ih (4 * x)]
      simp only [q68, List.map_append, List.sum_append, List.map_map]
      have hpos_map :
          List.map (q69 (k + 1) f x ∘
              fun p : ℤ × ℕ => (p.1, 2 * 4 ^ k + p.2)) (q68 k) =
            List.map (q69 k f (4 * x + 2)) (q68 k) := by
        apply List.map_congr_left
        intro p hp
        dsimp [Function.comp, q69]
        have harg :
            (4 ^ (k + 1) : ℚ) * x + ((2 * 4 ^ k + p.2 : ℕ) : ℚ) =
              (4 ^ k : ℚ) * (4 * x + 2) + (p.2 : ℚ) := by
          norm_num [pow_succ]
          ring
        rw [harg]
      have hneg_map :
          List.map (q69 (k + 1) f x ∘
              fun p : ℤ × ℕ => (-p.1, p.2)) (q68 k) =
            List.map (fun q => -q) (List.map (q69 k f (4 * x)) (q68 k)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        dsimp [Function.comp, q69]
        have harg :
            (4 ^ (k + 1) : ℚ) * x + (p.2 : ℚ) =
              (4 ^ k : ℚ) * (4 * x) + (p.2 : ℚ) := by
          norm_num [pow_succ]
          ring
        rw [harg]
        ring
      rw [hpos_map, hneg_map, ← List.sum_neg]
      ring

/-! ## Polynomial ratio limits -/

/-- Equal-degree rational polynomials with the same nonzero leading coefficient
have evaluation ratio tending to `1` at `+∞`.

This is a small wrapper around Mathlib's
`Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq`, recorded here because it
is the analytic input needed to turn Graham's odd q21 into a Sigma-sequence. -/
lemma q104
    (P Q : ℚ[X])
    (hdeg : P.degree = Q.degree)
    (hlead : P.leadingCoeff = Q.leadingCoeff)
    (hQ : Q.leadingCoeff ≠ 0) :
    Tendsto (fun x : ℚ => P.eval x / Q.eval x) atTop (nhds (1 : ℚ)) := by
  have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q hdeg
  simpa [hlead, div_self hQ] using h

/-- Ratio limit for one polynomial evaluated along two affine-linear arguments
with the same nonzero slope. -/
lemma q105
    (f : ℚ[X]) {a b c : ℚ}
    (ha : a ≠ 0)
    (hflead : f.leadingCoeff ≠ 0) :
    Tendsto
      (fun x : ℚ => f.eval (a * x + b) / f.eval (a * x + c))
      atTop (nhds (1 : ℚ)) := by
  let P : ℚ[X] := f.comp (q65 a b)
  let Q : ℚ[X] := f.comp (q65 a c)
  have hf : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hflead
  have hdeg : P.degree = Q.degree := by
    simp [P, Q, q83 f hf ha]
  have hlead : P.leadingCoeff = Q.leadingCoeff := by
    simp [P, Q, q80 f ha]
  have hQ : Q.leadingCoeff ≠ 0 := by
    simp [Q, q80 f ha, hflead, ha]
  have h :=
    q104 P Q hdeg hlead hQ
  simpa [P, Q, affinePoly_eval] using h

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialResidues.lean
    ============================================================= -/

/-
Copyright (c) 2026

Denominator-clearing and residue lemmas for Graham's complete polynomial
sequence theorem.
-/


namespace Erdos.P283.RSG

open Polynomial

/-! ## Denominator clearing -/

/-- `B p(x) ∈ ℤ[x]`: there is an integer-coefficient polynomial whose rational
coefficient map is `B * p`. -/
def q106 (B : ℕ) (p : ℚ[X]) : Prop :=
  ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = Polynomial.C (B : ℚ) * p

/-- Every rational polynomial has a positive integral multiple. -/
theorem q107 (p : ℚ[X]) :
    ∃ B : ℕ, 1 ≤ B ∧ q106 B p := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨B₁, hB₁, P₁, hP₁⟩ := hp
      obtain ⟨B₂, hB₂, P₂, hP₂⟩ := hq
      refine ⟨B₁ * B₂, ?_, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr
          (mul_ne_zero (Nat.one_le_iff_ne_zero.mp hB₁) (Nat.one_le_iff_ne_zero.mp hB₂))
      · refine ⟨Polynomial.C (B₂ : ℤ) * P₁ + Polynomial.C (B₁ : ℤ) * P₂, ?_⟩
        simp [Polynomial.map_add, Polynomial.map_mul, hP₁, hP₂]
        ring
  | monomial n c =>
      refine ⟨c.den, c.den_pos, Polynomial.monomial n c.num, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      change (c.num : ℚ) = (c.den : ℚ) * c
      have h : (c.num : ℚ) / (c.den : ℚ) = c := c.num_div_den
      field_simp at h
      linarith

/-! ## Polynomial congruences -/

/-- Integer-coefficient polynomial evaluation respects integer congruence. -/
lemma q108 (P : ℤ[X]) {M x y : ℤ}
    (hxy : x ≡ y [ZMOD M]) :
    (P.eval x : ℤ) ≡ P.eval y [ZMOD M] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.eval_add, Polynomial.eval_add]
      exact hp.add hq
  | monomial n c =>
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
      exact (Int.ModEq.refl c).mul (hxy.pow n)

/-- Denominator-cleared periodicity for rational polynomial values, stated only
for inputs where the rational values are represented by integers. -/
theorem q109
    (p : ℚ[X])
    (B : ℕ) (hBpos : 1 ≤ B) (hB : q106 B p)
    (m : ℕ) (_hm : 1 ≤ m) (x y : ℤ) (zx zy : ℤ)
    (hzx : (zx : ℚ) = p.eval (x : ℚ))
    (hzy : (zy : ℚ) = p.eval (y : ℚ))
    (hxy : x ≡ y [ZMOD ((m * B : ℕ) : ℤ)]) :
    zx ≡ zy [ZMOD ((m : ℕ) : ℤ)] := by
  obtain ⟨R, hR⟩ := hB
  have h_R_congr : R.eval x ≡ R.eval y [ZMOD ((m * B : ℕ) : ℤ)] :=
    q108 R hxy
  have h_R_eval : ∀ z : ℤ, ((R.eval z : ℤ) : ℚ) = (B : ℚ) * p.eval (z : ℚ) := by
    intro z
    have h1 : ((R.map (Int.castRingHom ℚ)).eval ((z : ℤ) : ℚ)) =
        (Polynomial.C (B : ℚ) * p).eval ((z : ℚ)) := by
      rw [hR]
    rw [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C] at h1
    have h2 : Polynomial.eval₂ (Int.castRingHom ℚ) ((z : ℤ) : ℚ) R =
        ((R.eval z : ℤ) : ℚ) :=
      Polynomial.eval₂_at_apply (Int.castRingHom ℚ) z
    rw [h2] at h1
    exact h1
  have h_R_x : R.eval x = (B : ℤ) * zx := by
    have h1 := h_R_eval x
    have : ((R.eval x : ℤ) : ℚ) = (((B : ℤ) * zx : ℤ) : ℚ) := by
      push_cast
      rw [h1, ← hzx]
    exact_mod_cast this
  have h_R_y : R.eval y = (B : ℤ) * zy := by
    have h1 := h_R_eval y
    have : ((R.eval y : ℤ) : ℚ) = (((B : ℤ) * zy : ℤ) : ℚ) := by
      push_cast
      rw [h1, ← hzy]
    exact_mod_cast this
  rw [h_R_x, h_R_y] at h_R_congr
  have hBpos_int : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hBpos
  have hBne : (B : ℤ) ≠ 0 := ne_of_gt hBpos_int
  have h_dvd : ((m * B : ℕ) : ℤ) ∣ (B : ℤ) * zy - (B : ℤ) * zx :=
    Int.modEq_iff_dvd.mp h_R_congr
  have h_dvd' : ((m * B : ℕ) : ℤ) ∣ (B : ℤ) * (zy - zx) := by
    have heq : (B : ℤ) * zy - (B : ℤ) * zx = (B : ℤ) * (zy - zx) := by ring
    rwa [heq] at h_dvd
  have hmB : ((m * B : ℕ) : ℤ) = (B : ℤ) * (m : ℤ) := by
    push_cast
    ring
  rw [hmB] at h_dvd'
  have h_m_dvd : (m : ℤ) ∣ zy - zx :=
    (mul_dvd_mul_iff_left hBne).mp h_dvd'
  exact Int.modEq_iff_dvd.mpr h_m_dvd

/-! ## Infinitely many nonzero prime residues -/

end Erdos.P283.RSG

/-! =============================================================
    Section from: Erdos/P283/RSG/PolynomialValues.lean
    ============================================================= -/

/-
Copyright (c) 2026

Integer-valued polynomial value sequences for Graham's complete polynomial
sequence theorem.
-/


namespace Erdos.P283.RSG

open Polynomial
open Filter

/-! ## Chosen integer values of a rational polynomial -/

/-- The integer sequence attached to a rational polynomial whose positive
integer inputs are positive integers. Index `i` represents the value at
`i + 1`, matching the RSG wrapper shape used by P283. -/
noncomputable def q110 (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ)) :
    ℕ → ℤ :=
  fun i =>
    Classical.choose
      (h_int_pos (i + 1) (Nat.succ_le_succ (Nat.zero_le i)))

lemma q111 (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (i : ℕ) :
    0 < q110 p h_int_pos i := by
  exact (Classical.choose_spec
    (h_int_pos (i + 1) (Nat.succ_le_succ (Nat.zero_le i)))).1

lemma q112 (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (i : ℕ) :
    (q110 p h_int_pos i : ℚ) =
      p.eval ((i + 1 : ℕ) : ℚ) := by
  exact (Classical.choose_spec
    (h_int_pos (i + 1) (Nat.succ_le_succ (Nat.zero_le i)))).2

lemma q113 {p : ℚ[X]}
    {h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ)}
    {i : ℕ} {z : ℤ}
    (hz : (z : ℚ) = p.eval ((i + 1 : ℕ) : ℚ)) :
    z = q110 p h_int_pos i := by
  have hz' : (z : ℚ) = (q110 p h_int_pos i : ℚ) :=
    hz.trans (q112 p h_int_pos i).symm
  exact_mod_cast hz'

/-- Completeness of the chosen integer value sequence unwraps to the rational
subset-sum conclusion used by the P283 axiom. -/
lemma q114 {p : ℚ[X]}
    {h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ)}
    (hcomp : Complete (q110 p h_int_pos)) :
    ∃ X_f : ℤ, ∀ X : ℤ, X_f ≤ X →
      ∃ I : Finset ℕ,
        (X : ℚ) = ∑ i ∈ I, p.eval ((i + 1 : ℕ) : ℚ) := by
  rcases hcomp with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro X hX
  rcases hC X hX with ⟨I, rfl⟩
  refine ⟨I, ?_⟩
  calc
    ((∑ i ∈ I, q110 p h_int_pos i : ℤ) : ℚ)
        = ∑ i ∈ I, (q110 p h_int_pos i : ℚ) := by norm_cast
    _ = ∑ i ∈ I, p.eval ((i + 1 : ℕ) : ℚ) := by
      exact Finset.sum_congr rfl
        (fun i _hi => q112 p h_int_pos i)

/-- Every residue attained by the chosen polynomial value sequence recurs
arbitrarily far out modulo any positive modulus. This is the denominator-cleared
periodicity input needed to turn finite Bezout witnesses into frequent
generators. -/
theorem q115
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (m : ℕ) (hm : 1 ≤ m) (i : ℕ) :
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      ((q110 p h_int_pos j : ℤ) : ZMod m) =
        ((q110 p h_int_pos i : ℤ) : ZMod m) := by
  obtain ⟨B, hBpos, hB⟩ := q107 p
  intro N
  let step : ℕ := m * B
  let j : ℕ := i + (N + 1) * step
  have hstep_pos : 0 < step := by
    exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hm)
      (lt_of_lt_of_le Nat.zero_lt_one hBpos)
  refine ⟨j, ?_, ?_⟩
  · dsimp [j]
    have hmul : N + 1 ≤ (N + 1) * step := Nat.le_mul_of_pos_right _ hstep_pos
    omega
  · have hzx :
        (q110 p h_int_pos j : ℚ) =
          p.eval ((((j + 1 : ℕ) : ℤ) : ℚ)) := by
      simpa using q112 p h_int_pos j
    have hzy :
        (q110 p h_int_pos i : ℚ) =
          p.eval ((((i + 1 : ℕ) : ℤ) : ℚ)) := by
      simpa using q112 p h_int_pos i
    have hxy :
        ((j + 1 : ℕ) : ℤ) ≡ ((i + 1 : ℕ) : ℤ)
          [ZMOD ((m * B : ℕ) : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ?_
      refine ⟨-((N + 1 : ℕ) : ℤ), ?_⟩
      dsimp [j, step]
      ring
    have hper :
        q110 p h_int_pos j ≡ q110 p h_int_pos i
          [ZMOD ((m : ℕ) : ℤ)] :=
      q109 p B hBpos hB m hm
        (((j + 1 : ℕ) : ℤ)) (((i + 1 : ℕ) : ℤ))
        (q110 p h_int_pos j) (q110 p h_int_pos i)
        hzx hzy hxy
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr
      (Int.modEq_iff_dvd.mp hper)

/-! ## Finite differences as signed sums of even tails -/

/-- Every Graham finite difference evaluated at a positive natural input has an
integer representative, because its explicit expansion is a signed sum of
positive integer values of `p`. -/
lemma q116
    (k : ℕ) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (x : ℕ) (hx : 1 ≤ x) :
    ∃ z : ℤ, (z : ℚ) = (q67 k p).eval (x : ℚ) := by
  let y : ℤ :=
    ((q68 k).map fun q : ℤ × ℕ =>
      q.1 * q110 p h_int_pos (4 ^ k * x + q.2 - 1)).sum
  refine ⟨y, ?_⟩
  have hval :
      ∀ q ∈ q68 k,
        (q110 p h_int_pos (4 ^ k * x + q.2 - 1) : ℚ) =
          p.eval ((4 ^ k : ℚ) * (x : ℚ) + (q.2 : ℚ)) := by
    intro q _hq
    have harg_pos : 1 ≤ 4 ^ k * x + q.2 := by
      have hxpos : 0 < x := Nat.lt_of_lt_of_le Nat.zero_lt_one hx
      have hbase : 0 < 4 ^ k * x :=
        Nat.mul_pos (pow_pos (by norm_num) k) hxpos
      omega
    have hidx_succ : 4 ^ k * x + q.2 - 1 + 1 = 4 ^ k * x + q.2 :=
      Nat.sub_add_cancel harg_pos
    rw [q112]
    congr 1
    rw [hidx_succ]
    norm_num
  have hmap :
      (q68 k).map
          (fun q : ℤ × ℕ =>
            ((q.1 * q110 p h_int_pos (4 ^ k * x + q.2 - 1) : ℤ) : ℚ)) =
        (q68 k).map (q69 k p (x : ℚ)) := by
    apply List.map_congr_left
    intro q hq
    simp [q69, hval q hq]
  rw [q103]
  dsimp [y]
  norm_cast
  rw [List.map_map]
  change
    ((q68 k).map
      (fun q : ℤ × ℕ =>
        ((q.1 * q110 p h_int_pos (4 ^ k * x + q.2 - 1) : ℤ) : ℚ))).sum =
      ((q68 k).map (q69 k p (x : ℚ))).sum
  rw [hmap]

/-- The top Graham finite difference is an integer constant on positive natural
inputs. The remaining hard analytic/algebraic fact is positivity of this
constant under positive leading coefficient. -/
lemma q117
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ)) :
    ∃ m : ℤ,
      ∀ x : ℕ, 1 ≤ x → (m : ℚ) = (q67 p.natDegree p).eval (x : ℚ) := by
  obtain ⟨m, hm⟩ :=
    q116 p.natDegree p h_int_pos 1 (by norm_num)
  refine ⟨m, ?_⟩
  intro x _hx
  calc
    (m : ℚ) = (q67 p.natDegree p).eval (1 : ℚ) := hm
    _ = (q67 p.natDegree p).eval (x : ℚ) := by
      rw [q90 p]
      simp

/-- The top Graham finite difference is represented by a positive natural
constant when `p` has positive leading coefficient. -/
lemma q118
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff) :
    ∃ m : ℕ, 0 < m ∧
      ∀ x : ℕ, 1 ≤ x → ((m : ℤ) : ℚ) = (q67 p.natDegree p).eval (x : ℚ) := by
  obtain ⟨mZ, hmZ⟩ := q117 p h_int_pos
  have hmZ_pos : 0 < mZ := by
    have hq_pos : 0 < (mZ : ℚ) := by
      calc
        0 < (q67 p.natDegree p).eval (1 : ℚ) := by
          rw [q90 p]
          simpa using q101 p hlead
        _ = (mZ : ℚ) := (hmZ 1 (by norm_num)).symm
    exact_mod_cast hq_pos
  rcases Int.eq_ofNat_of_zero_le (le_of_lt hmZ_pos) with ⟨m, rfl⟩
  refine ⟨m, ?_, ?_⟩
  · exact_mod_cast hmZ_pos
  · intro x hx
    exact hmZ x hx

/-- Graham's `q67` expansion uses only even offsets. Therefore, if an integer
`z` represents `q67 k p` at a positive natural input `x`, then `z` is a
signed finite subset sum of the even q21
`p(4^k*x), p(4^k*x + 2), p(4^k*x + 4), ...`. -/
lemma q119
    (k : ℕ) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (x : ℕ) (hx : 1 ≤ x) (z : ℤ)
    (hz : (z : ℚ) = (q67 k p).eval (x : ℚ)) :
    z ∈ q3
      (fun a : ℕ => q110 p h_int_pos (4 ^ k * x + 2 * a - 1)) := by
  classical
  let S : ℕ → ℤ :=
    fun a : ℕ => q110 p h_int_pos (4 ^ k * x + 2 * a - 1)
  have hhalf_nodup :
      ((q68 k).map fun q : ℤ × ℕ => q.2 / 2).Nodup := by
    refine (q75 k).map_on ?_
    intro a ha b hb hhalf
    have hoff : a.2 = b.2 := by
      rcases q72 ha with ⟨aa, haa⟩
      rcases q72 hb with ⟨bb, hbb⟩
      rw [haa, hbb] at hhalf ⊢
      norm_num at hhalf ⊢
      omega
    exact q76 ha hb hoff
  have hnodup :
      (((q68 k).map fun q : ℤ × ℕ => (q.1, q.2 / 2)).map
          fun q : ℤ × ℕ => q.2).Nodup := by
    simpa [List.map_map, Function.comp_def] using hhalf_nodup
  have hsign :
      ∀ q ∈ (q68 k).map (fun q : ℤ × ℕ => (q.1, q.2 / 2)),
        q.1 = 1 ∨ q.1 = -1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
    exact q70 (p := a) ha
  have hS_eval :
      ∀ q ∈ q68 k,
        (S (q.2 / 2) : ℚ) =
          p.eval ((4 ^ k : ℚ) * (x : ℚ) + (q.2 : ℚ)) := by
    intro q hq
    have harg_nat : 4 ^ k * x + 2 * (q.2 / 2) = 4 ^ k * x + q.2 := by
      rcases q72 hq with ⟨a, ha⟩
      rw [ha]
      norm_num
    have harg_pos : 1 ≤ 4 ^ k * x + q.2 := by
      have hxpos : 0 < x := Nat.lt_of_lt_of_le Nat.zero_lt_one hx
      have hbase : 0 < 4 ^ k * x :=
        Nat.mul_pos (pow_pos (by norm_num) k) hxpos
      omega
    have hidx_succ :
        4 ^ k * x + 2 * (q.2 / 2) - 1 + 1 = 4 ^ k * x + q.2 := by
      rw [harg_nat]
      exact Nat.sub_add_cancel harg_pos
    rw [q112]
    congr 1
    rw [hidx_succ]
    norm_num
  let y : ℤ :=
    ((q68 k).map fun q : ℤ × ℕ => q.1 * S (q.2 / 2)).sum
  have hy_mem : y ∈ q3 S := by
    have hy_mem_of :
        y ∈ q4 S
          (((q68 k).map fun q : ℤ × ℕ => (q.1, q.2 / 2)).map
            fun q : ℤ × ℕ => q.2).toFinset := by
      simpa [y, List.map_map, Function.comp_def] using
        (q14
          (s := S)
          (l := (q68 k).map fun q : ℤ × ℕ => (q.1, q.2 / 2))
          hsign
          hnodup)
    exact q12 S _
      hy_mem_of
  have hmap :
      (q68 k).map
          (fun q : ℤ × ℕ => ((q.1 * S (q.2 / 2) : ℤ) : ℚ)) =
        (q68 k).map (q69 k p (x : ℚ)) := by
    apply List.map_congr_left
    intro q hq
    simp [q69, hS_eval q hq]
  have hy_eval : (y : ℚ) = (q67 k p).eval (x : ℚ) := by
    rw [q103]
    dsimp [y]
    norm_cast
    rw [List.map_map]
    change
      ((q68 k).map
        (fun q : ℤ × ℕ => ((q.1 * S (q.2 / 2) : ℤ) : ℚ))).sum =
        ((q68 k).map (q69 k p (x : ℚ))).sum
    rw [hmap]
  have hcast : (z : ℚ) = (y : ℚ) := by
    rw [hz, hy_eval]
  have hzy : z = y := by
    exact_mod_cast hcast
  rw [hzy]
  exact hy_mem

/-- The sequence of even positive inputs `p(2), p(4), p(6), ...`. -/
noncomputable def q120 (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ)) :
    ℕ → ℤ :=
  fun a => q110 p h_int_pos (2 * a + 1)

/-- If `q67 k p` is represented by a fixed integer `m` at every positive
natural input, then `m` lies in the signed finite subset sums of every q21 of
the even-value sequence. -/
lemma q121
    (k : ℕ) (hk : 0 < k) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    {m : ℤ}
    (hm_eval : ∀ x : ℕ, 1 ≤ x → (m : ℚ) = (q67 k p).eval (x : ℚ)) :
    ∀ N : ℕ, m ∈ q3 (q21 (q120 p h_int_pos) N) := by
  intro N
  let x : ℕ := N + 1
  let A : ℕ := 2 * 4 ^ (k - 1) * x
  let M : ℕ := A - 1
  have hx : 1 ≤ x := by
    dsimp [x]
    omega
  have hpow_pos : 0 < 4 ^ (k - 1) := pow_pos (by norm_num) _
  have hA_ge_succ : N + 1 ≤ A := by
    calc
      N + 1 ≤ 4 ^ (k - 1) * (N + 1) :=
        Nat.le_mul_of_pos_left _ hpow_pos
      _ ≤ 2 * (4 ^ (k - 1) * (N + 1)) :=
        Nat.le_mul_of_pos_left _ (by norm_num)
      _ = A := by
        dsimp [A, x]
        ring
  have hA_pos : 1 ≤ A := (Nat.succ_le_succ (Nat.zero_le N)).trans hA_ge_succ
  have hM_ge : N ≤ M := by
    exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hA_ge_succ)
  have hbase : 4 ^ k * x = 2 * A := by
    dsimp [A]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    nth_rewrite 1 [hk_eq]
    rw [pow_succ]
    ring
  have hM_succ : M + 1 = A := by
    dsimp [M]
    exact Nat.sub_add_cancel hA_pos
  have hdelta :
      m ∈ q3
        (fun a : ℕ => q110 p h_int_pos (4 ^ k * x + 2 * a - 1)) :=
    q119
      k p h_int_pos x hx m (hm_eval x hx)
  have hseq :
      (fun a : ℕ => q110 p h_int_pos (4 ^ k * x + 2 * a - 1)) =
        q21 (q120 p h_int_pos) M := by
    funext a
    simp [q21, q120]
    congr 1
    omega
  have hM : m ∈ q3 (q21 (q120 p h_int_pos) M) := by
    rw [← q16 (by intro a; exact congrFun hseq a)]
    exact hdelta
  exact q32 hM_ge hM

/-- Tail version of the even-value near-completeness lemma. This is the form
used after a finite residue prefix has been separated from the later odd/even
tails. -/
lemma q122
    (r k : ℕ) (hk : 0 < k) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (m : ℕ) (hm : 0 < m)
    (hm_eval :
      ∀ x : ℕ, 1 ≤ x → ((m : ℤ) : ℚ) = (q67 k p).eval (x : ℚ))
    {T : ℕ → ℤ} (hres : CoversResidues T m) :
    NearlyComplete (q20 (q21 (q120 p h_int_pos) r) T) := by
  refine q60 hm ?_ hres
  intro N
  rw [tail_tail]
  exact q121
    k hk p h_int_pos (m := (m : ℤ)) hm_eval (r + N)

/-! ## The odd polynomial q21 is a Sigma-sequence -/

/-- Along any fixed odd-q21 shape `f(2r + 1), f(2r + 3), ...`, consecutive
values are eventually within a factor of two. -/
lemma q123
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff) (r : ℕ) :
    ∀ᶠ k in Filter.atTop,
      q110 p h_int_pos (2 * r + 2 * (k + 1)) ≤
        2 * q110 p h_int_pos (2 * r + 2 * k) := by
  have hratioQ :
      Tendsto
        (fun x : ℚ =>
          p.eval (2 * x + (2 * r + 3 : ℚ)) /
            p.eval (2 * x + (2 * r + 1 : ℚ)))
        Filter.atTop (nhds (1 : ℚ)) := by
    simpa using
      q105
        (f := p) (a := 2) (b := (2 * r + 3 : ℚ))
        (c := (2 * r + 1 : ℚ)) (by norm_num) (ne_of_gt hlead)
  have hratioNat :
      Tendsto
        (fun k : ℕ =>
          p.eval (2 * (k : ℚ) + (2 * r + 3 : ℚ)) /
            p.eval (2 * (k : ℚ) + (2 * r + 1 : ℚ)))
        Filter.atTop (nhds (1 : ℚ)) := by
    simpa [Function.comp_def] using hratioQ.comp (tendsto_natCast_atTop_atTop (R := ℚ))
  have hlt_event :
      ∀ᶠ k : ℕ in Filter.atTop,
        p.eval (2 * (k : ℚ) + (2 * r + 3 : ℚ)) /
            p.eval (2 * (k : ℚ) + (2 * r + 1 : ℚ)) < (2 : ℚ) :=
    hratioNat.eventually (eventually_lt_nhds (by norm_num : (1 : ℚ) < 2))
  filter_upwards [hlt_event] with k hk
  have hleft_eval :
      (q110 p h_int_pos (2 * r + 2 * (k + 1)) : ℚ) =
        p.eval (2 * (k : ℚ) + (2 * r + 3 : ℚ)) := by
    rw [q112]
    congr 1
    norm_num
    ring
  have hright_eval :
      (q110 p h_int_pos (2 * r + 2 * k) : ℚ) =
        p.eval (2 * (k : ℚ) + (2 * r + 1 : ℚ)) := by
    rw [q112]
    congr 1
    norm_num
    ring
  have hk_seq :
      (q110 p h_int_pos (2 * r + 2 * (k + 1)) : ℚ) /
          (q110 p h_int_pos (2 * r + 2 * k) : ℚ) < (2 : ℚ) := by
    simpa [hleft_eval, hright_eval] using hk
  have hden_pos :
      0 < (q110 p h_int_pos (2 * r + 2 * k) : ℚ) := by
    exact_mod_cast q111 p h_int_pos (2 * r + 2 * k)
  have hlt_q :
      (q110 p h_int_pos (2 * r + 2 * (k + 1)) : ℚ) <
        2 * (q110 p h_int_pos (2 * r + 2 * k) : ℚ) :=
    (div_lt_iff₀ hden_pos).mp hk_seq
  have hlt_z :
      q110 p h_int_pos (2 * r + 2 * (k + 1)) <
        2 * q110 p h_int_pos (2 * r + 2 * k) := by
    exact_mod_cast hlt_q
  exact le_of_lt hlt_z

/-- The odd q21 used in Graham's final split is a Sigma-sequence. -/
lemma q124
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff) (r : ℕ) :
    SigmaSeq (fun k : ℕ => q110 p h_int_pos (2 * r + 2 * k)) := by
  refine q62 ?_ ?_
  · exact Filter.Eventually.of_forall
      (fun k => q111 p h_int_pos (2 * r + 2 * k))
  · simpa using q123 p h_int_pos hlead r

/-! ## Conditional Graham assembly -/

/-- Shifted conditional assembly: a finite prefix can be reserved for residue
witnesses, while Graham's odd/even tails begin after that prefix. -/
lemma q125
    (r k : ℕ) (hk : 0 < k) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff)
    (m : ℕ) (hm : 0 < m)
    (hm_eval :
      ∀ x : ℕ, 1 ≤ x → ((m : ℤ) : ℚ) = (q67 k p).eval (x : ℚ))
    {T : ℕ → ℤ} (hres : CoversResidues T m) :
    Complete
      (q20
        (fun n : ℕ => q110 p h_int_pos (2 * r + 2 * n))
        (q20 (q21 (q120 p h_int_pos) r) T)) := by
  exact q64
    (q124 p h_int_pos hlead r)
    (q122
      r k hk p h_int_pos m hm hm_eval hres)

lemma q126
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (r : ℕ) :
    (q20
        (fun n : ℕ => q110 p h_int_pos (2 * r + 2 * n))
        (q20 (q21 (q120 p h_int_pos) r)
          (q22 (q110 p h_int_pos) (2 * r)))) =
      q23 (q110 p h_int_pos) r := by
  have htail :
      q21 (q120 p h_int_pos) r =
        fun n : ℕ => q110 p h_int_pos (2 * r + 2 * n + 1) := by
    funext n
    dsimp [q21, q120]
    congr 1
    ring
  simp [q23, htail]

/-- Shifted conditional assembly transferred back to the original polynomial
value sequence. The residue witnesses live in the finite prefix before `2*r`;
the Sigma/AP machinery uses the disjoint odd/even tails after `2*r`. -/
lemma q127
    (r k : ℕ) (hk : 0 < k) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff)
    (m : ℕ) (hm : 0 < m)
    (hm_eval :
      ∀ x : ℕ, 1 ≤ x → ((m : ℤ) : ℚ) = (q67 k p).eval (x : ℚ))
    (hres : CoversResidues (q22 (q110 p h_int_pos) (2 * r)) m) :
    Complete (q110 p h_int_pos) := by
  let shifted : ℕ → ℤ :=
    q20
      (fun n : ℕ => q110 p h_int_pos (2 * r + 2 * n))
      (q20 (q21 (q120 p h_int_pos) r)
        (q22 (q110 p h_int_pos) (2 * r)))
  have hshifted : Complete shifted :=
    q125
      r k hk p h_int_pos hlead m hm hm_eval hres
  have hassembly : Complete (q23 (q110 p h_int_pos) r) := by
    exact Complete.congr
      (fun n => congrFun
        (q126 p h_int_pos r) n)
      hshifted
  exact Complete.q30 r hassembly

/-- Conditional assembly transferred all the way back to the original value
sequence, assuming residue coverage by the full value sequence. The finite
prefix needed by Graham is extracted automatically. -/
lemma q128
    (k : ℕ) (hk : 0 < k) (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hlead : 0 < p.leadingCoeff)
    (m : ℕ) (hm : 0 < m)
    (hm_eval :
      ∀ x : ℕ, 1 ≤ x → ((m : ℤ) : ℚ) = (q67 k p).eval (x : ℚ))
    (hres : CoversResidues (q110 p h_int_pos) m) :
    Complete (q110 p h_int_pos) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨N, hprefix⟩ := hres.q53
  have hprefix_two :
      CoversResidues (q22 (q110 p h_int_pos) (2 * N)) m :=
    CoversResidues.q54 (S := q110 p h_int_pos)
      (by omega) hprefix
  exact q127
    N k hk p h_int_pos hlead m hm hm_eval hprefix_two

/-- Top-difference version of `q128`. At this
point the only remaining mathematical input is residue coverage modulo the
positive top-difference constant. -/
lemma q129
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hdeg : 0 < p.natDegree)
    (hlead : 0 < p.leadingCoeff) :
    ∃ m : ℕ, 0 < m ∧
      (CoversResidues (q110 p h_int_pos) m →
        Complete (q110 p h_int_pos)) := by
  obtain ⟨m, hm_pos, hm_eval⟩ :=
    q118 p h_int_pos hlead
  refine ⟨m, hm_pos, ?_⟩
  intro hres
  exact q128
    p.natDegree hdeg p h_int_pos hlead m hm_pos hm_eval hres

/-- Final assembly reduced to a finite Bezout combination of actual polynomial
value residues. Periodicity supplies the required frequent recurrence of each
chosen residue. -/
lemma q130
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hdeg : 0 < p.natDegree)
    (hlead : 0 < p.leadingCoeff) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {w : ℕ} (idx : Fin w → ℕ) (a : Fin w → ℤ),
        (∑ i, a i • (((q110 p h_int_pos (idx i) : ℤ) : ZMod m)) =
          (1 : ZMod m)) →
        Complete (q110 p h_int_pos) := by
  obtain ⟨m, hm_pos, hcomplete⟩ :=
    q129 p h_int_pos hdeg hlead
  refine ⟨m, hm_pos, ?_⟩
  intro w idx a ha
  let ρ : Fin w → ZMod m :=
    fun i => ((q110 p h_int_pos (idx i) : ℤ) : ZMod m)
  have hfreq : ∀ i : Fin w, ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧
        ((q110 p h_int_pos n : ℤ) : ZMod m) = ρ i := by
    intro i N
    exact q115 p h_int_pos m (by omega) (idx i) N
  exact hcomplete
    (q49 (by omega) ρ a (by simpa [ρ] using ha) hfreq)

/-- Graham's no-fixed-prime condition gives the finite Bezout input needed by
`q130`, hence completeness of the
chosen integer value sequence. -/
lemma q131
    (p : ℚ[X])
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = p.eval (n : ℚ))
    (hdeg : 0 < p.natDegree)
    (hlead : 0 < p.leadingCoeff)
    (h_gcd_one :
      ∀ ℓ : ℕ, ℓ.Prime →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ z : ℤ,
          (z : ℚ) = p.eval (n : ℚ) ∧ ¬ ((ℓ : ℤ) ∣ z)) :
    Complete (q110 p h_int_pos) := by
  classical
  obtain ⟨m, hm_pos, hcomplete⟩ :=
    q130 p h_int_pos hdeg hlead
  let P : Finset ℕ := m.primeFactors
  let e : Fin P.card ≃ P := (Finset.equivFin P).symm
  let q : Fin P.card → ℕ := fun i => (e i).1
  have hq_mem : ∀ i : Fin P.card, q i ∈ m.primeFactors := by
    intro i
    exact (e i).2
  have hq_prime : ∀ i : Fin P.card, (q i).Prime := by
    intro i
    exact (Nat.mem_primeFactors.mp (hq_mem i)).1
  let n : Fin P.card → ℕ :=
    fun i => Classical.choose (h_gcd_one (q i) (hq_prime i))
  have hn_spec : ∀ i : Fin P.card,
      1 ≤ n i ∧ ∃ z : ℤ,
        (z : ℚ) = p.eval (n i : ℚ) ∧ ¬ ((q i : ℤ) ∣ z) := by
    intro i
    exact Classical.choose_spec (h_gcd_one (q i) (hq_prime i))
  let idx : Fin P.card → ℕ := fun i => n i - 1
  let v : Fin P.card → ℤ := fun i => q110 p h_int_pos (idx i)
  have hq_not_dvd : ∀ i : Fin P.card, ¬ ((q i : ℤ) ∣ v i) := by
    intro i hdiv
    rcases hn_spec i with ⟨hn_pos, z, hz_eval, hz_not_dvd⟩
    have hn_sub : n i - 1 + 1 = n i := Nat.sub_add_cancel hn_pos
    have hz_eq : z = q110 p h_int_pos (idx i) := by
      apply q113
      simpa [idx, hn_sub] using hz_eval
    exact hz_not_dvd (by simpa [v, hz_eq] using hdiv)
  have hcover : ∀ k : ℕ, k.Prime → k ∣ m →
      ∃ i : Fin P.card, ¬ ((k : ℤ) ∣ v i) := by
    intro k hkprime hkm
    have hkmem : k ∈ P := by
      exact Nat.mem_primeFactors.mpr ⟨hkprime, hkm, Nat.ne_of_gt hm_pos⟩
    let i : Fin P.card := e.symm ⟨k, hkmem⟩
    refine ⟨i, ?_⟩
    have hqi : q i = k := by
      simp [q, i, e]
    simpa [hqi] using hq_not_dvd i
  have hcop : Nat.Coprime m (q40 P.card v) :=
    q43 v hcover
  obtain ⟨a, ha⟩ := q44 v hcop
  exact hcomplete idx a (by simpa [v] using ha)

/-- Graham's complete polynomial values theorem, in the positive-input rational
polynomial shape used by the P283/P351 `roth_szekeres_graham` wrapper. -/
theorem q132
    (f : ℚ[X])
    (h_nonconst : 0 < f.natDegree)
    (h_lead_pos : 0 < f.leadingCoeff)
    (h_int_pos :
      ∀ n : ℕ, 1 ≤ n →
        ∃ z : ℤ, 0 < z ∧ (z : ℚ) = f.eval (n : ℚ))
    (h_gcd_one :
      ∀ ℓ : ℕ, ℓ.Prime →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ z : ℤ,
          (z : ℚ) = f.eval (n : ℚ) ∧ ¬ ((ℓ : ℤ) ∣ z)) :
    ∃ X_f : ℤ, ∀ X : ℤ, X_f ≤ X →
      ∃ I : Finset ℕ,
        (X : ℚ) = ∑ i ∈ I, f.eval ((i + 1 : ℕ) : ℚ) :=
  q114
    (q131
      f h_int_pos h_nonconst h_lead_pos h_gcd_one)

end Erdos.P283.RSG

namespace PolynomialEgyptianSums
open Polynomial Filter

/-- `p : ℚ[X]` takes integer values on every `z ∈ ℤ`. -/
def q133 (p : ℚ[X]) : Prop :=
  ∀ z : ℤ, ∃ k : ℤ, (k : ℚ) = p.eval (z : ℚ)

/-- The integer value of an integer-valued polynomial at `z ∈ ℤ`. -/
noncomputable def q134 (p : ℚ[X]) (hp : q133 p) (z : ℤ) : ℤ :=
  (hp z).choose

/-- The defining specification of `q134`. -/
lemma q135 (p : ℚ[X]) (hp : q133 p) (z : ℤ) :
    ((q134 p hp z : ℤ) : ℚ) = p.eval (z : ℚ) :=
  (hp z).choose_spec

lemma q136 (p : ℚ[X]) (hp : q133 p)
    (h_nonconst : 1 ≤ p.natDegree) (h_lead_pos : 0 < p.leadingCoeff)
    (M : ℤ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → M ≤ q134 p hp ((n : ℕ) : ℤ) := by
  set pr : ℝ[X] := p.map (algebraMap ℚ ℝ) with hpr_def
  have h_inj : Function.Injective ((algebraMap ℚ ℝ) : ℚ →+* ℝ) :=
    (algebraMap ℚ ℝ).injective
  have hpr_natDegree : pr.natDegree = p.natDegree := by
    rw [hpr_def, Polynomial.natDegree_map_eq_of_injective h_inj]
  have hpr_deg_pos : 0 < pr.degree := by
    have hnat : 0 < pr.natDegree := by
      rw [hpr_natDegree]
      exact h_nonconst
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hnat
  have hpr_lead_pos : 0 < pr.leadingCoeff := by
    rw [hpr_def, Polynomial.leadingCoeff_map_of_injective h_inj]
    have : (0 : ℝ) < (p.leadingCoeff : ℝ) := by
      exact_mod_cast h_lead_pos
    simpa [algebraMap] using this
  have h_tendsto : Tendsto (fun x : ℝ => pr.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg pr hpr_deg_pos hpr_lead_pos.le
  obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp h_tendsto (M : ℝ)
  refine ⟨Nat.ceil (max R 0), ?_⟩
  intro n hn
  have hR_le_n : R ≤ (n : ℝ) := by
    have hR_le_ceil : R ≤ (Nat.ceil (max R 0) : ℝ) := by
      exact le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hceil_le_n : (Nat.ceil (max R 0) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    exact le_trans hR_le_ceil hceil_le_n
  have h_eval_real : (M : ℝ) ≤ pr.eval ((n : ℕ) : ℝ) := hR _ hR_le_n
  have h_eval_cast :
      pr.eval ((n : ℕ) : ℝ) = ((p.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [hpr_def]
    have hn_cast : ((n : ℕ) : ℝ) =
        (algebraMap ℚ ℝ) ((n : ℕ) : ℚ) := by
      simp [algebraMap]
    rw [hn_cast, Polynomial.eval_map_apply]
    simp [algebraMap]
  have h_eval_q : (M : ℚ) ≤ p.eval ((n : ℕ) : ℚ) := by
    have : ((M : ℚ) : ℝ) ≤ ((p.eval ((n : ℕ) : ℚ) : ℚ) : ℝ) := by
      rw [← h_eval_cast]
      exact_mod_cast h_eval_real
    exact_mod_cast this
  have h_intEval_eq :
      ((q134 p hp ((n : ℕ) : ℤ) : ℤ) : ℚ) =
        p.eval ((n : ℕ) : ℚ) := by
    rw [q135]
    push_cast
    rfl
  have : (M : ℚ) ≤ ((q134 p hp ((n : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [h_intEval_eq]
    exact h_eval_q
  exact_mod_cast this

end PolynomialEgyptianSums

open Filter Polynomial Finset

namespace CasselsBridge

/-- A constant integer-valued polynomial with positive leading coefficient and
no fixed divisor on the positive integers is the constant polynomial `1`. -/
lemma q137 (p : ℚ[X])
    (hp_int : ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ))
    (hlead : 0 < p.leadingCoeff)
    (hnf : ¬ ∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z)
    (hdeg : p.natDegree = 0) :
    ∀ x : ℚ, p.eval x = 1 := by
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hlead_eq : p.leadingCoeff = p.coeff 0 := by
    rw [Polynomial.leadingCoeff, hdeg]
  have hc_pos : 0 < p.coeff 0 := hlead_eq ▸ hlead
  obtain ⟨c, hc⟩ := hp_int 0
  have hc_eq : (c : ℚ) = p.coeff 0 := by
    have hc0 : p.eval ((0 : ℤ) : ℚ) = (c : ℚ) := hc
    rw [show ((0 : ℤ) : ℚ) = (0 : ℚ) by simp] at hc0
    rw [← hc0, Polynomial.coeff_zero_eq_eval_zero]
  have hc_pos_int : 0 < c := by
    have : (0 : ℚ) < (c : ℚ) := by rw [hc_eq]; exact hc_pos
    exact_mod_cast this
  have hc_one : c = 1 := by
    by_contra hne
    have hc_ge : 2 ≤ c := by omega
    apply hnf
    refine ⟨c, hc_ge, ?_⟩
    intro n _hn
    refine ⟨1, ?_⟩
    rw [hpC, Polynomial.eval_C, ← hc_eq]
    push_cast
    ring
  intro x
  rw [hpC, Polynomial.eval_C, ← hc_eq, hc_one]
  simp

end CasselsBridge

open Erdos.P283.RSG PolynomialEgyptianSums

theorem OMA.solution : type_of% @Erdos283.erdos_283.variants.cassels := by
  intro p hp_int hlead hnf
  by_cases hdeg : p.natDegree = 0
  · -- Constant case: the hypotheses force `p = 1`, so `m` ones sum to `m`.
    rw [Filter.eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    have heval := CasselsBridge.q137 p hp_int hlead hnf hdeg
    refine ⟨Finset.Icc 1 m, ?_, ?_⟩
    · intro n hn
      exact (Finset.mem_Icc.mp hn).1
    · have hcard : (Finset.Icc 1 m).card = m := by
        rw [Nat.card_Icc]
        omega
      simp only [heval, Finset.sum_const, hcard]
      simp
  · -- Translate the input past the last nonpositive value, then apply Graham's theorem.
    classical
    have hp : q133 p := fun z => by
      obtain ⟨v, hv⟩ := hp_int z
      exact ⟨v, hv.symm⟩
    obtain ⟨K, hK⟩ := q136 p hp (by omega) hlead 1
    let q := p.comp (q65 1 (K : ℚ))
    have heval (n : ℕ) : q.eval (n : ℚ) = (q134 p hp (↑(n + K) : ℤ) : ℚ) := by
      simp [q, Polynomial.eval_comp, q135]
    have hpositive (n : ℕ) (_ : 1 ≤ n) : ∃ z : ℤ, 0 < z ∧ (z : ℚ) = q.eval (n : ℚ) :=
      ⟨q134 p hp (↑(n + K) : ℤ), by have := hK (n + K) (by omega); omega, (heval n).symm⟩
    have hprime (l : ℕ) (hl : l.Prime) : ∃ n : ℕ, 1 ≤ n ∧ ∃ z : ℤ,
        (z : ℚ) = q.eval (n : ℚ) ∧ ¬ (l : ℤ) ∣ z := by
      by_contra hall
      apply hnf
      refine ⟨(l : ℤ), by exact_mod_cast hl.two_le, ?_⟩
      intro x hx
      lift x to ℕ using (by omega)
      obtain ⟨B, hB, hden⟩ := q107 p
      let y := x + (K + 1) * (l * B)
      have hmul := Nat.le_mul_of_pos_right (K + 1) (Nat.mul_pos hl.pos hB)
      have hy : K < y := by dsimp [y]; omega
      have hsum : y - K + K = y := Nat.sub_add_cancel hy.le
      have hdiv : (l : ℤ) ∣ q134 p hp (y : ℤ) := by
        by_contra hn
        exact hall ⟨y - K, by omega, q134 p hp (y : ℤ), by rw [heval, hsum], hn⟩
      have hxy : (x : ℤ) ≡ (y : ℤ) [ZMOD ((l * B : ℕ) : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨((K + 1 : ℕ) : ℤ), by dsimp [y]; push_cast; ring⟩
      have hmod := q109 p B hB hden l hl.pos
        x y (q134 p hp x) (q134 p hp y)
        (q135 p hp x) (q135 p hp y) hxy
      have hxdiv := dvd_sub hdiv (Int.modEq_iff_dvd.mp hmod)
      rw [sub_sub_cancel] at hxdiv
      obtain ⟨z, hz⟩ := hxdiv
      refine ⟨z, ?_⟩
      calc
        _ = (q134 p hp (x : ℤ) : ℚ) := (q135 p hp (x : ℤ)).symm
        _ = _ := by exact_mod_cast hz
    have hqdeg : 0 < q.natDegree := by
      rw [show q.natDegree = p.natDegree from q79 p one_ne_zero]
      omega
    have hqlead : 0 < q.leadingCoeff := by
      simpa [q, q80 p one_ne_zero] using hlead
    obtain ⟨C, hC⟩ := q132 q hqdeg hqlead hpositive hprime
    rw [Filter.eventually_atTop]
    refine ⟨C.toNat, fun m hm => ?_⟩
    obtain ⟨I, hI⟩ := hC (m : ℤ) (by omega)
    refine ⟨I.image (fun i => i + 1 + K), ?_, ?_⟩
    · intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      omega
    · have hinj : Function.Injective (fun i : ℕ => i + 1 + K) :=
        fun _ _ h => Nat.add_right_cancel (Nat.add_right_cancel h)
      rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
      simpa [q, Polynomial.eval_comp] using hI.symm
