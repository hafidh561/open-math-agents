import OMAStatements.S_oeis_a257881

/-!
# A257881 / Rule 1: the bijection claims split into injectivity and surjectivity

`OMA.S_oeis_a257881.main` says that, for every `0 ≤ a₁` and every `d₁`, the terms `x a₁ d₁`
(either onto `ℕ` or onto `ℕ⁺`) and `y a₁ d₁` (either onto `ℤ` or onto `ℤ \ {0}`) are bijections
out of `ℕ`.

This reduction proves the easy half of all four bijections and leaves the hard half.

Proved here, for all `a₁ d₁` (no hypothesis):
* `x a₁ d₁` is injective and `y a₁ d₁` is injective. This is structural: the rule always picks a
  step `h ∉ D` with `a + h ∉ A`, so no value can repeat.
* the ranges are contained in the claimed targets: if `0 ≤ a₁` then `x a₁ d₁ k ≥ 0` for all `k`
  and `x a₁ d₁ k ≥ 1` for `k ≥ 1`; if `0 < d₁` then `y a₁ d₁ k ≠ 0` for all `k`.

The hypotheses are the surjectivity halves, which are what remains of Kimberling's conjecture:
* `H1`: if `a₁ = 0`, every nonnegative integer occurs as an `x` value;
* `H2`: if `0 < a₁`, every positive integer occurs as an `x` value;
* `H3`: if `d₁ = 0`, every integer occurs as a `y` value;
* `H4`: if `0 < d₁`, every nonzero integer occurs as a `y` value.
-/

namespace OMA.R_oeis_a257881_R1

open OMA.S_oeis_a257881

def H1 : Prop := ∀ a₁ d₁ : ℤ, a₁ = 0 → ∀ m : ℤ, 0 ≤ m → ∃ k : ℕ, x a₁ d₁ k = m

def H2 : Prop := ∀ a₁ d₁ : ℤ, 0 < a₁ → ∀ m : ℤ, 0 < m → ∃ k : ℕ, x a₁ d₁ k = m

def H3 : Prop := ∀ a₁ d₁ : ℤ, d₁ = 0 → ∀ m : ℤ, ∃ k : ℕ, y a₁ d₁ k = m

def H4 : Prop := ∀ a₁ d₁ : ℤ, 0 < d₁ → ∀ m : ℤ, m ≠ 0 → ∃ k : ℕ, y a₁ d₁ k = m

/-! ### Some positive step is always admissible -/

lemma exists_pos_admissible (A D : List ℤ) :
    ∃ h : ℤ, 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A := by
  classical
  set a := A.headD 0 with ha
  set F : Finset ℤ := insert 0 (D.toFinset ∪ A.toFinset.image (fun x => x - a)) with hF
  have h0F : (0 : ℤ) ∈ F := by simp [hF]
  set M : ℤ := F.max' ⟨0, h0F⟩ with hM
  have hle : ∀ x ∈ F, x ≤ M := by
    intro x hx
    have h := Finset.le_max' F x hx
    have heq : (⟨x, hx⟩ : F.Nonempty) = ⟨0, h0F⟩ := Subsingleton.elim _ _
    rw [heq] at h
    simpa [hM] using h
  have h0M : 0 ≤ M := hle 0 h0F
  refine ⟨M + 1, by omega, ?_, ?_⟩
  · intro hh
    have hmem : M + 1 ∈ F := by
      simp only [hF, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
      exact Or.inr (Or.inl (by simpa using hh))
    have := hle (M + 1) hmem
    omega
  · intro hh
    have hmem : a + (M + 1) ∈ A := hh
    have himg : (a + (M + 1)) - a ∈ A.toFinset.image (fun x => x - a) :=
      Finset.mem_image.mpr ⟨a + (M + 1), by simpa using hmem, by ring⟩
    have hmemF : (a + (M + 1)) - a ∈ F := by
      simp only [hF, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr himg)
    have := hle (a + (M + 1) - a) hmemF
    omega

/-! ### The chosen step -/

lemma step_spec (A D : List ℤ) :
    (1 - A.headD 0 ≤ step A D ∧ step A D < 0 ∧ step A D ∉ D ∧ A.headD 0 + step A D ∉ A) ∨
    (0 < step A D ∧ step A D ∉ D ∧ A.headD 0 + step A D ∉ A) := by
  by_cases hex : ∃ h : ℤ, 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A
  · left
    have hbdd : BddAbove {h : ℤ | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A} :=
      ⟨0, fun x hx => le_of_lt hx.2.1⟩
    have hmem := Int.csSup_mem hex hbdd
    unfold step
    rw [if_pos hex]
    exact hmem
  · right
    have hne : ({h : ℤ | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}).Nonempty :=
      exists_pos_admissible A D
    have hbdd : BddBelow {h : ℤ | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A} :=
      ⟨0, fun x hx => le_of_lt hx.1⟩
    have hmem := Int.csInf_mem hne hbdd
    unfold step
    rw [if_neg hex]
    exact hmem

lemma step_not_mem_D (A D : List ℤ) : step A D ∉ D := by
  rcases step_spec A D with ⟨_, _, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h

lemma step_add_not_mem (A D : List ℤ) : A.headD 0 + step A D ∉ A := by
  rcases step_spec A D with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · exact h
  · exact h

lemma step_ne_zero (A D : List ℤ) : step A D ≠ 0 := by
  rcases step_spec A D with ⟨_, h, _, _⟩ | ⟨h, _, _⟩ <;> omega

/-! ### The recurrences -/

lemma x_succ (a₁ d₁ : ℤ) (k : ℕ) :
    x a₁ d₁ (k + 1) = x a₁ d₁ k + step (state a₁ d₁ k).1 (state a₁ d₁ k).2 := by
  simp [x, state]

lemma y_succ (a₁ d₁ : ℤ) (k : ℕ) :
    y a₁ d₁ (k + 1) = step (state a₁ d₁ k).1 (state a₁ d₁ k).2 := by
  simp [y, state]

/-! ### Membership of earlier values in the state -/

lemma x_mem_state (a₁ d₁ : ℤ) : ∀ (i k : ℕ), i ≤ k → x a₁ d₁ i ∈ (state a₁ d₁ k).1 := by
  intro i k
  induction k with
  | zero =>
    intro hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [x, state]
  | succ k ih =>
    intro hi
    by_cases hik : i = k + 1
    · subst hik
      simp [x, state]
    · have hik' : i ≤ k := by omega
      have hmem := ih hik'
      show x a₁ d₁ i ∈ (state a₁ d₁ (k + 1)).1
      simp only [state]
      exact List.mem_cons_of_mem _ hmem

lemma y_mem_state (a₁ d₁ : ℤ) : ∀ (i k : ℕ), i ≤ k → y a₁ d₁ i ∈ (state a₁ d₁ k).2 := by
  intro i k
  induction k with
  | zero =>
    intro hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [y, state]
  | succ k ih =>
    intro hi
    by_cases hik : i = k + 1
    · subst hik
      simp [y, state]
    · have hik' : i ≤ k := by omega
      have hmem := ih hik'
      show y a₁ d₁ i ∈ (state a₁ d₁ (k + 1)).2
      simp only [state]
      exact List.mem_cons_of_mem _ hmem

/-! ### Injectivity -/

lemma x_lt_ne (a₁ d₁ : ℤ) {i j : ℕ} (h : i < j) : x a₁ d₁ i ≠ x a₁ d₁ j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hmem : x a₁ d₁ i ∈ (state a₁ d₁ j').1 := x_mem_state a₁ d₁ i j' (by omega)
  have hnmem : x a₁ d₁ (j' + 1) ∉ (state a₁ d₁ j').1 := by
    rw [x_succ]
    exact step_add_not_mem _ _
  intro hij
  rw [hij] at hmem
  exact hnmem hmem

lemma y_lt_ne (a₁ d₁ : ℤ) {i j : ℕ} (h : i < j) : y a₁ d₁ i ≠ y a₁ d₁ j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hmem : y a₁ d₁ i ∈ (state a₁ d₁ j').2 := y_mem_state a₁ d₁ i j' (by omega)
  have hnmem : y a₁ d₁ (j' + 1) ∉ (state a₁ d₁ j').2 := by
    rw [y_succ]
    exact step_not_mem_D _ _
  intro hij
  rw [hij] at hmem
  exact hnmem hmem

lemma x_inj (a₁ d₁ : ℤ) : Function.Injective (x a₁ d₁) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (x_lt_ne a₁ d₁ hlt)
  · exact heq
  · exact absurd hij.symm (x_lt_ne a₁ d₁ hgt)

lemma y_inj (a₁ d₁ : ℤ) : Function.Injective (y a₁ d₁) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (y_lt_ne a₁ d₁ hlt)
  · exact heq
  · exact absurd hij.symm (y_lt_ne a₁ d₁ hgt)

/-! ### Range containment -/

lemma x_ge_one_succ (a₁ d₁ : ℤ) (k : ℕ) (hk : 0 ≤ x a₁ d₁ k) :
    1 ≤ x a₁ d₁ (k + 1) := by
  rw [x_succ]
  have hspec := step_spec (state a₁ d₁ k).1 (state a₁ d₁ k).2
  rcases hspec with ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
  · have h1 : 1 - x a₁ d₁ k ≤ step (state a₁ d₁ k).1 (state a₁ d₁ k).2 := h1
    omega
  · have h1 : 0 < step (state a₁ d₁ k).1 (state a₁ d₁ k).2 := h1
    omega

lemma x_nonneg (a₁ d₁ : ℤ) (ha : 0 ≤ a₁) (k : ℕ) : 0 ≤ x a₁ d₁ k := by
  induction k with
  | zero => simpa [x, state] using ha
  | succ k ih =>
    have h := x_ge_one_succ a₁ d₁ k ih
    omega

lemma x_ge_one (a₁ d₁ : ℤ) (ha : 0 ≤ a₁) (k : ℕ) : 1 ≤ x a₁ d₁ (k + 1) :=
  x_ge_one_succ a₁ d₁ k (x_nonneg a₁ d₁ ha k)

lemma y_ne_zero (a₁ d₁ : ℤ) (hd : 0 < d₁) (k : ℕ) : y a₁ d₁ k ≠ 0 := by
  cases k with
  | zero => simpa [y, state] using ne_of_gt hd
  | succ k => rw [y_succ]; exact step_ne_zero _ _

/-! ### The reduction -/

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a257881.main := by
  intro h1 h2 h3 h4 a₁ d₁ ha₁
  refine ⟨fun ha => ?_, fun hp => ?_, fun hd => ?_, fun hd => ?_⟩
  · refine ⟨fun k _ => x_nonneg a₁ d₁ ha₁ k, (x_inj a₁ d₁).injOn, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := h1 a₁ d₁ ha m hm
    exact ⟨k, trivial, hk⟩
  · refine ⟨fun k _ => ?_, (x_inj a₁ d₁).injOn, fun m hm => ?_⟩
    · cases k with
      | zero => simpa [x, state] using hp
      | succ k => exact x_ge_one a₁ d₁ ha₁ k
    · obtain ⟨k, hk⟩ := h2 a₁ d₁ hp m hm
      exact ⟨k, trivial, hk⟩
  · refine ⟨fun k _ => trivial, (y_inj a₁ d₁).injOn, fun m _ => ?_⟩
    obtain ⟨k, hk⟩ := h3 a₁ d₁ hd m
    exact ⟨k, trivial, hk⟩
  · refine ⟨fun k _ => y_ne_zero a₁ d₁ hd k, (y_inj a₁ d₁).injOn, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := h4 a₁ d₁ hd m hm
    exact ⟨k, trivial, hk⟩

end OMA.R_oeis_a257881_R1
