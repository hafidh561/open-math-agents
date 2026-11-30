import OMAStatements.S_oeis_a286848
import Mathlib

/-! Proof outline: a set of grid vertices is a minimal dominating set iff it dominates and every
member has a private neighbour; both conditions are local to a window of five consecutive columns.
The sets are counted column by column as chains of windows; the 5184 window states collapse to 59
classes with equal transfer behaviour (checked by kernel computation), and the 48-term recurrence is
verified per class and propagated by induction. -/

namespace OMA.Helpers_a286848
open OMA.S_oeis_a286848 Finset

/-! ### Local window predicate -/

abbrev Col := Fin 3 → Bool

def oget (o : Option Col) (i : Fin 3) : Bool :=
  match o with
  | none => false
  | some c => c i

def vadj (i i' : Fin 3) : Prop := i'.val ≤ i.val + 1 ∧ i.val ≤ i'.val + 1

instance (i i' : Fin 3) : Decidable (vadj i i') := by unfold vadj; infer_instance

def DomL (B : Option Col) (C : Col) (D : Option Col) : Prop :=
  ∀ i : Fin 3, oget B i = true ∨ oget D i = true ∨ ∃ i', vadj i i' ∧ C i' = true

def PrivL (A B : Option Col) (C : Col) (D E : Option Col) (i : Fin 3) : Prop :=
  (∃ i', vadj i i' ∧ oget B i' = false ∧ oget D i' = false ∧
      ∀ i'', vadj i' i'' → C i'' = true → i'' = i) ∨
    ((B.isSome = true ∧ oget A i = false ∧ ∀ i'', vadj i i'' → oget B i'' = false) ∨
    (D.isSome = true ∧ oget E i = false ∧ ∀ i'', vadj i i'' → oget D i'' = false))

def W (A B : Option Col) (C : Col) (D E : Option Col) : Prop :=
  DomL B C D ∧ ∀ i : Fin 3, C i = true → PrivL A B C D E i

instance (B : Option Col) (C : Col) (D : Option Col) : Decidable (DomL B C D) := by
  unfold DomL; infer_instance

instance (A B : Option Col) (C : Col) (D E : Option Col) (i : Fin 3) :
    Decidable (PrivL A B C D E i) := by
  unfold PrivL; infer_instance

instance (A B : Option Col) (C : Col) (D E : Option Col) : Decidable (W A B C D E) := by
  unfold W; infer_instance

/-! ### Minimal dominating sets via private neighbours -/

def nb {n : ℕ} (u w : Fin 3 × Fin n) : Prop := w = u ∨ Adj w u

lemma adj_symm {n : ℕ} {u v : Fin 3 × Fin n} (h : Adj u v) : Adj v u := by
  unfold Adj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

lemma dom_iff {n : ℕ} (S : Finset (Fin 3 × Fin n)) : Dominating S ↔ ∀ v, ∃ w ∈ S, nb v w := by
  unfold Dominating nb
  constructor
  · intro h v
    rcases h v with h | ⟨u, hu, ha⟩
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr ha⟩
  · intro h v
    obtain ⟨w, hw, h | h⟩ := h v
    · subst h; exact Or.inl hw
    · exact Or.inr ⟨w, hw, h⟩

lemma minimal_iff {n : ℕ} (S : Finset (Fin 3 × Fin n)) : MinimalDominating S ↔
    Dominating S ∧ ∀ v ∈ S, ∃ u, nb v u ∧ ∀ w, nb u w → w ∈ S → w = v := by
  unfold MinimalDominating
  constructor
  · rintro ⟨hD, hM⟩
    refine ⟨hD, fun v hv => ?_⟩
    have hT := hM (S.erase v) (Finset.mem_ssubsets.mpr (Finset.erase_ssubset hv))
    unfold Dominating at hT
    push Not at hT
    obtain ⟨u, hu1, hu2⟩ := hT
    have key : ∀ w, nb u w → w ∈ S → w = v := by
      intro w hn hw
      by_contra hne
      rcases hn with h | h
      · subst h; exact hu1 (Finset.mem_erase.mpr ⟨hne, hw⟩)
      · exact hu2 w (Finset.mem_erase.mpr ⟨hne, hw⟩) h
    refine ⟨u, ?_, key⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hnot : u ∉ S := fun h => hu1 (Finset.mem_erase.mpr ⟨huv, h⟩)
      rcases hD u with h | ⟨w, hw, ha⟩
      · exact absurd h hnot
      · have e := key w (Or.inr ha) hw
        subst e; exact adj_symm ha
  · rintro ⟨hD, hP⟩
    refine ⟨hD, fun T hT hTD => ?_⟩
    rw [Finset.mem_ssubsets] at hT
    obtain ⟨v, hvS, hvT⟩ := Finset.exists_of_ssubset hT
    obtain ⟨u, _, hu⟩ := hP v hvS
    rcases hTD u with h | ⟨w, hw, ha⟩
    · have e := hu u (Or.inl rfl) (hT.1 h); subst e; exact hvT h
    · have e := hu w (Or.inr ha) (hT.1 hw); subst e; exact hvT hw

/-! ### Sets as column functions -/

def toS {n : ℕ} (x : Fin n → Col) : Finset (Fin 3 × Fin n) := univ.filter (fun p => x p.2 p.1 = true)

lemma mem_toS {n : ℕ} (x : Fin n → Col) (p : Fin 3 × Fin n) : p ∈ toS x ↔ x p.2 p.1 = true := by
  simp [toS]

lemma card_toS (n : ℕ) (Q : Finset (Fin 3 × Fin n) → Prop) [DecidablePred Q] :
    ((univ : Finset (Finset (Fin 3 × Fin n))).filter Q).card =
      ((univ : Finset (Fin n → Col)).filter (fun x => Q (toS x))).card := by
  refine Finset.card_bij' (fun S _ => fun j i => decide ((i, j) ∈ S)) (fun x _ => toS x)
    ?_ ?_ ?_ ?_
  · intro S hS
    have e : toS (fun j i => decide ((i, j) ∈ S)) = S := by ext p; simp [toS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rw [e]; exact hS
  · intro x hx
    simpa using hx
  · intro S _
    ext p; simp [toS]
  · intro x _
    funext j i; simp [toS]

/-! ### Padded column sequence -/

def P {n : ℕ} (x : Fin n → Col) (k : ℕ) : Option Col :=
  if h : 2 ≤ k ∧ k - 2 < n then some (x ⟨k - 2, h.2⟩) else none

lemma P_self {n : ℕ} (x : Fin n → Col) (j : Fin n) : P x (j.val + 2) = some (x j) := by
  unfold P
  rw [dif_pos ⟨by omega, by have := j.isLt; omega⟩]
  congr

lemma P_some {n : ℕ} (x : Fin n → Col) (k : ℕ) (c : Col) :
    P x k = some c ↔ ∃ j : Fin n, j.val + 2 = k ∧ x j = c := by
  unfold P
  split_ifs with h
  · constructor
    · intro e
      exact ⟨⟨k - 2, h.2⟩, by simp only; omega, Option.some.inj e⟩
    · rintro ⟨j, hj, rfl⟩
      congr 2
      apply Fin.ext; simp only; omega
  · simp only [false_iff, not_exists, not_and]
    intro j hj
    exfalso; apply h; have := j.isLt; omega

lemma oget_P_true {n : ℕ} (x : Fin n → Col) (k : ℕ) (i : Fin 3) :
    oget (P x k) i = true ↔ ∃ j : Fin n, j.val + 2 = k ∧ x j i = true := by
  cases hP : P x k with
  | none =>
    simp only [oget, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj
    have := (P_some x k (x j)).mpr ⟨j, hj, rfl⟩
    rw [hP] at this; exact absurd this (by simp)
  | some c =>
    obtain ⟨j0, hj0, hc⟩ := (P_some x k c).mp hP
    simp only [oget]
    constructor
    · intro h; exact ⟨j0, hj0, by rw [hc]; exact h⟩
    · rintro ⟨j, hj, h⟩
      have : j = j0 := Fin.ext (by omega)
      subst this; rw [← hc]; exact h

lemma oget_P_false {n : ℕ} (x : Fin n → Col) (k : ℕ) (i : Fin 3) :
    oget (P x k) i = false ↔ ∀ j : Fin n, j.val + 2 = k → x j i = false := by
  rw [← Bool.not_eq_true, oget_P_true]
  simp only [not_exists, not_and, Bool.not_eq_true]

lemma isSome_P {n : ℕ} (x : Fin n → Col) (k : ℕ) :
    (P x k).isSome = true ↔ ∃ j : Fin n, j.val + 2 = k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨j, hj, _⟩ := (P_some x k c).mp hc
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨x j, (P_some x k (x j)).mpr ⟨j, hj, rfl⟩⟩

/-! ### Closed neighbourhoods in the grid -/

lemma nb_iff {n : ℕ} (i : Fin 3) (j : Fin n) (w : Fin 3 × Fin n) :
    nb (i, j) w ↔ (w.2 = j ∧ vadj i w.1) ∨ (w.1 = i ∧ w.2.val + 1 = j.val) ∨
      (w.1 = i ∧ j.val + 1 = w.2.val) := by
  obtain ⟨i', j'⟩ := w
  unfold nb Adj vadj
  simp only [Prod.mk.injEq, Fin.ext_iff]
  have := i.isLt; have := i'.isLt
  constructor
  · intro h; omega
  · intro h; omega

lemma ex_nb {n : ℕ} (i : Fin 3) (j : Fin n) (Q : Fin 3 × Fin n → Prop) :
    (∃ w, nb (i, j) w ∧ Q w) ↔ (∃ i', vadj i i' ∧ Q (i', j)) ∨
      ((∃ j' : Fin n, j'.val + 1 = j.val ∧ Q (i, j')) ∨
      (∃ j' : Fin n, j.val + 1 = j'.val ∧ Q (i, j'))) := by
  constructor
  · rintro ⟨⟨i', j'⟩, hn, hq⟩
    rw [nb_iff] at hn
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; exact Or.inl ⟨i', h2, hq⟩
    · simp only at h1 h2; subst h1; exact Or.inr (Or.inl ⟨j', h2, hq⟩)
    · simp only at h1 h2; subst h1; exact Or.inr (Or.inr ⟨j', h2, hq⟩)
  · rintro (⟨i', h, hq⟩ | ⟨j', h, hq⟩ | ⟨j', h, hq⟩)
    · exact ⟨(i', j), (nb_iff i j _).mpr (Or.inl ⟨rfl, h⟩), hq⟩
    · exact ⟨(i, j'), (nb_iff i j _).mpr (Or.inr (Or.inl ⟨rfl, h⟩)), hq⟩
    · exact ⟨(i, j'), (nb_iff i j _).mpr (Or.inr (Or.inr ⟨rfl, h⟩)), hq⟩

lemma all_nb {n : ℕ} (i : Fin 3) (j : Fin n) (Q : Fin 3 × Fin n → Prop) :
    (∀ w, nb (i, j) w → Q w) ↔ (∀ i', vadj i i' → Q (i', j)) ∧
      ((∀ j' : Fin n, j'.val + 1 = j.val → Q (i, j')) ∧
      (∀ j' : Fin n, j.val + 1 = j'.val → Q (i, j'))) := by
  constructor
  · intro h
    refine ⟨fun i' hi => h _ ((nb_iff i j _).mpr (Or.inl ⟨rfl, hi⟩)),
      fun j' hj => h _ ((nb_iff i j _).mpr (Or.inr (Or.inl ⟨rfl, hj⟩))),
      fun j' hj => h _ ((nb_iff i j _).mpr (Or.inr (Or.inr ⟨rfl, hj⟩)))⟩
  · rintro ⟨h1, h2, h3⟩ ⟨i', j'⟩ hn
    rw [nb_iff] at hn
    rcases hn with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only at e1 e2; subst e1; exact h1 i' e2
    · simp only at e1 e2; subst e1; exact h2 j' e2
    · simp only at e1 e2; subst e1; exact h3 j' e2

/-! ### Localisation -/

lemma dom_local {n : ℕ} (x : Fin n → Col) :
    (∀ v, ∃ w ∈ toS x, nb v w) ↔ ∀ j : Fin n, DomL (P x (j.val + 1)) (x j) (P x (j.val + 3)) := by
  have key : ∀ (i : Fin 3) (j : Fin n), (∃ w ∈ toS x, nb (i, j) w) ↔
      (oget (P x (j.val + 1)) i = true ∨ oget (P x (j.val + 3)) i = true ∨
        ∃ i', vadj i i' ∧ x j i' = true) := by
    intro i j
    have e : (∃ w ∈ toS x, nb (i, j) w) ↔ ∃ w, nb (i, j) w ∧ x w.2 w.1 = true := by
      simp only [mem_toS]
      exact ⟨fun ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩, fun ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩⟩
    rw [e, ex_nb, oget_P_true, oget_P_true]
    have e1 : (∃ j' : Fin n, j'.val + 1 = j.val ∧ x j' i = true) ↔
        (∃ j' : Fin n, j'.val + 2 = j.val + 1 ∧ x j' i = true) :=
      exists_congr fun j' => and_congr_left fun _ => by omega
    have e2 : (∃ j' : Fin n, j.val + 1 = j'.val ∧ x j' i = true) ↔
        (∃ j' : Fin n, j'.val + 2 = j.val + 3 ∧ x j' i = true) :=
      exists_congr fun j' => and_congr_left fun _ => by omega
    simp only at e1 e2 ⊢
    rw [e1, e2]
    exact or_rotate
  constructor
  · intro h j i
    exact (key i j).mp (h (i, j))
  · rintro h ⟨i, j⟩
    exact (key i j).mpr (h j i)

lemma pair_ne {n : ℕ} (a b : Fin 3) (j' j : Fin n) (h : j'.val ≠ j.val) : (a, j') ≠ (b, j) := by
  intro e
  apply h
  rw [Prod.mk.injEq] at e
  rw [e.2]

lemma bool_imp_false (b : Bool) : (b = true → False) ↔ b = false := by
  cases b <;> simp

lemma priv_local {n : ℕ} (x : Fin n → Col) (i : Fin 3) (j : Fin n) :
    (∃ u, nb (i, j) u ∧ ∀ w, nb u w → w ∈ toS x → w = (i, j)) ↔
      PrivL (P x j.val) (P x (j.val + 1)) (x j) (P x (j.val + 3)) (P x (j.val + 4)) i := by
  unfold PrivL
  rw [ex_nb]
  refine or_congr ?_ (or_congr ?_ ?_)
  · -- the private neighbour lies in the same column
    refine exists_congr fun i' => and_congr_right fun _ => ?_
    rw [all_nb, oget_P_false, oget_P_false]
    simp only [mem_toS]
    have a1 : (∀ i'', vadj i' i'' → x j i'' = true → (i'', j) = (i, j)) ↔
        (∀ i'', vadj i' i'' → x j i'' = true → i'' = i) := by
      refine forall_congr' fun i'' => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      simp
    have a2 : (∀ j' : Fin n, j'.val + 1 = j.val → x j' i' = true → (i', j') = (i, j)) ↔
        (∀ j' : Fin n, j'.val + 2 = j.val + 1 → x j' i' = false) := by
      constructor
      · intro h j' hj
        exact (bool_imp_false _).mp fun hx => pair_ne i' i j' j (by omega) (h j' (by omega) hx)
      · intro h j' hj hx
        rw [h j' (by omega)] at hx; exact absurd hx (by simp)
    have a3 : (∀ j' : Fin n, j.val + 1 = j'.val → x j' i' = true → (i', j') = (i, j)) ↔
        (∀ j' : Fin n, j'.val + 2 = j.val + 3 → x j' i' = false) := by
      constructor
      · intro h j' hj
        exact (bool_imp_false _).mp fun hx => pair_ne i' i j' j (by omega) (h j' (by omega) hx)
      · intro h j' hj hx
        rw [h j' (by omega)] at hx; exact absurd hx (by simp)
    rw [a1, a2, a3]
    tauto
  · -- the private neighbour is the left neighbour
    rw [isSome_P, oget_P_false]
    constructor
    · rintro ⟨j', hj', hall⟩
      rw [all_nb] at hall
      obtain ⟨h1, h2, _⟩ := hall
      refine ⟨⟨j', by omega⟩, fun j'' hj'' => ?_, fun i'' hi'' => ?_⟩
      · exact (bool_imp_false _).mp fun hx =>
          pair_ne i i j'' j (by omega) (h2 j'' (by omega) ((mem_toS x _).mpr hx))
      · rw [oget_P_false]
        intro j0 hj0
        have : j0 = j' := Fin.ext (by omega)
        subst this
        exact (bool_imp_false _).mp fun hx =>
          pair_ne i'' i j0 j (by omega) (h1 i'' hi'' ((mem_toS x _).mpr hx))
    · rintro ⟨⟨j', hj'⟩, hA, hB⟩
      refine ⟨j', by omega, ?_⟩
      rw [all_nb]
      refine ⟨fun i'' hi'' hw => ?_, fun j'' hj'' hw => ?_, fun j'' hj'' _ => ?_⟩
      · rw [mem_toS] at hw
        have := (oget_P_false x _ i'').mp (hB i'' hi'') j' (by omega)
        simp only at hw; rw [this] at hw; exact absurd hw (by simp)
      · rw [mem_toS] at hw
        have := hA j'' (by omega)
        simp only at hw; rw [this] at hw; exact absurd hw (by simp)
      · have : j'' = j := Fin.ext (by omega)
        rw [this]
  · -- the private neighbour is the right neighbour
    rw [isSome_P, oget_P_false]
    constructor
    · rintro ⟨j', hj', hall⟩
      rw [all_nb] at hall
      obtain ⟨h1, _, h3⟩ := hall
      refine ⟨⟨j', by omega⟩, fun j'' hj'' => ?_, fun i'' hi'' => ?_⟩
      · exact (bool_imp_false _).mp fun hx =>
          pair_ne i i j'' j (by omega) (h3 j'' (by omega) ((mem_toS x _).mpr hx))
      · rw [oget_P_false]
        intro j0 hj0
        have : j0 = j' := Fin.ext (by omega)
        subst this
        exact (bool_imp_false _).mp fun hx =>
          pair_ne i'' i j0 j (by omega) (h1 i'' hi'' ((mem_toS x _).mpr hx))
    · rintro ⟨⟨j', hj'⟩, hA, hB⟩
      refine ⟨j', by omega, ?_⟩
      rw [all_nb]
      refine ⟨fun i'' hi'' hw => ?_, fun j'' hj'' _ => ?_, fun j'' hj'' hw => ?_⟩
      · rw [mem_toS] at hw
        have := (oget_P_false x _ i'').mp (hB i'' hi'') j' (by omega)
        simp only at hw; rw [this] at hw; exact absurd hw (by simp)
      · have : j'' = j := Fin.ext (by omega)
        rw [this]
      · rw [mem_toS] at hw
        have := hA j'' (by omega)
        simp only at hw; rw [this] at hw; exact absurd hw (by simp)

theorem good_iff {n : ℕ} (x : Fin n → Col) :
    MinimalDominating (toS x) ↔
      ∀ j : Fin n, W (P x j.val) (P x (j.val + 1)) (x j) (P x (j.val + 3)) (P x (j.val + 4)) := by
  rw [minimal_iff, dom_iff, dom_local]
  unfold W
  constructor
  · rintro ⟨hD, hP⟩ j
    refine ⟨hD j, fun i hi => (priv_local x i j).mp (hP (i, j) ((mem_toS x _).mpr hi))⟩
  · intro h
    refine ⟨fun j => (h j).1, fun v hv => ?_⟩
    obtain ⟨i, j⟩ := v
    rw [mem_toS] at hv
    exact (priv_local x i j).mpr ((h j).2 i hv)

/-! ### Chains of columns -/

def Wo (A B C D E : Option Col) : Prop :=
  match C with
  | none => True
  | some c => W A B c D E

def OK : (t : ℕ) → Option Col → Option Col → Col → Col → (Fin t → Col) → Prop
  | 0, a, b, c, d, _ => W a b c (some d) none ∧ W b (some c) d none none
  | t + 1, a, b, c, d, y => W a b c (some d) (some (y 0)) ∧ OK t b (some c) d (y 0) (Fin.tail y)

instance decOK : ∀ (t : ℕ) (a b : Option Col) (c d : Col) (y : Fin t → Col),
    Decidable (OK t a b c d y)
  | 0, _, _, _, _, _ => instDecidableAnd
  | t + 1, _, _, _, _, _ => @instDecidableAnd _ _ _ (decOK t _ _ _ _ _)

def Q (t : ℕ) (a b : Option Col) (c d : Col) (y : Fin t → Col) : ℕ → Option Col
  | 0 => a
  | 1 => b
  | 2 => some c
  | 3 => some d
  | k + 4 => if h : k < t then some (y ⟨k, h⟩) else none

lemma Q_shift (t : ℕ) (a b : Option Col) (c d : Col) (y : Fin (t + 1) → Col) (k : ℕ) :
    Q (t + 1) a b c d y (k + 1) = Q t b (some c) d (y 0) (Fin.tail y) k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => simp [Q]
  | m + 4 =>
    simp only [Q]
    by_cases h : m < t
    · rw [dif_pos (by omega), dif_pos h]; rfl
    · rw [dif_neg (by omega), dif_neg h]

lemma forall_le_succ (m : ℕ) (f : ℕ → Prop) : (∀ k ≤ m + 1, f k) ↔ f 0 ∧ ∀ k ≤ m, f (k + 1) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => exact h k (by omega)

lemma OK_iff : ∀ (t : ℕ) (a b : Option Col) (c d : Col) (y : Fin t → Col),
    OK t a b c d y ↔ ∀ k ≤ t + 1, Wo (Q t a b c d y k) (Q t a b c d y (k + 1))
      (Q t a b c d y (k + 2)) (Q t a b c d y (k + 3)) (Q t a b c d y (k + 4)) := by
  intro t
  induction t with
  | zero =>
    intro a b c d y
    rw [forall_le_succ]
    simp [OK, Q, Wo]
  | succ t ih =>
    intro a b c d y
    rw [forall_le_succ, OK, ih]
    have e : ∀ k, Q (t + 1) a b c d y (k + 1) = Q t b (some c) d (y 0) (Fin.tail y) k :=
      Q_shift t a b c d y
    have e4 : Q (t + 1) a b c d y 4 = some (y 0) := by simp [Q]
    simp only [e]
    simp only [Q] at e4 ⊢
    rfl

lemma QP (t : ℕ) (x : Fin (t + 2) → Col) (k : ℕ) :
    Q t none none (x 0) (x 1) (Fin.tail (Fin.tail x)) k = P x k := by
  match k with
  | 0 => simp [Q, P]
  | 1 => simp [Q, P]
  | 2 => simp only [Q, P]; rw [dif_pos (by omega)]; rfl
  | 3 => simp only [Q, P]; rw [dif_pos (by omega)]; rfl
  | m + 4 =>
    simp only [Q, P]
    by_cases h : m < t
    · rw [dif_pos h, dif_pos (by omega)]; rfl
    · rw [dif_neg h, dif_neg (by omega)]

lemma good_OK (t : ℕ) (x : Fin (t + 2) → Col) :
    (∀ j : Fin (t + 2), W (P x j.val) (P x (j.val + 1)) (x j) (P x (j.val + 3)) (P x (j.val + 4))) ↔
      OK t none none (x 0) (x 1) (Fin.tail (Fin.tail x)) := by
  rw [OK_iff]
  simp only [QP]
  constructor
  · intro h k hk
    have := h ⟨k, by omega⟩
    have e := P_self x ⟨k, by omega⟩
    simp only at e
    rw [e]; exact this
  · intro h j
    have := h j.val (by have := j.isLt; omega)
    rw [P_self x j] at this
    exact this

/-! ### Counting chains -/

lemma fib {m : ℕ} (R : Col → (Fin m → Col) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Col)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Col, ((univ : Finset (Fin m → Col)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Col => x 0) (t := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

def C (t : ℕ) (a b : Option Col) (c d : Col) : ℕ :=
  ((univ : Finset (Fin t → Col)).filter (fun y => OK t a b c d y)).card

lemma C_zero (a b : Option Col) (c d : Col) :
    C 0 a b c d = if W a b c (some d) none ∧ W b (some c) d none none then 1 else 0 := by
  unfold C
  rw [Finset.card_filter, Fintype.sum_unique]
  rfl

lemma C_succ (t : ℕ) (a b : Option Col) (c d : Col) :
    C (t + 1) a b c d = ∑ e : Col, if W a b c (some d) (some e) then C t b (some c) d e else 0 := by
  unfold C
  refine (fib (fun e y => W a b c (some d) (some e) ∧ OK t b (some c) d e y)).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · congr 1
    ext y; simp [h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨h1, _⟩
    exact h h1

lemma a_chain (t : ℕ) : a (t + 2) = ∑ c : Col, ∑ d : Col, C t none none c d := by
  unfold a
  rw [card_toS]
  simp only [good_iff, good_OK]
  refine (fib (fun c y => OK t none none c (y 0) (Fin.tail y))).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact fib (fun d y => OK t none none c d y)

lemma a_one : a 1 = 2 := by
  unfold a
  rw [card_toS]
  simp only [good_iff]
  have hP : ∀ (x : Fin 1 → Col) (k : ℕ), k ≠ 2 → P x k = none := by
    intro x k hk
    unfold P
    rw [dif_neg (by omega)]
  have e : ∀ x : Fin 1 → Col,
      (∀ j : Fin 1, W (P x j.val) (P x (j.val + 1)) (x j) (P x (j.val + 3)) (P x (j.val + 4))) ↔
        W none none (x 0) none none := by
    intro x
    rw [Fin.forall_fin_one]
    simp only [Fin.val_zero]
    rw [hP x 0 (by omega), hP x 1 (by omega), hP x 3 (by omega), hP x 4 (by omega)]
  simp only [e]
  rw [fib (fun c _ => W none none c none none)]
  decide

/-! ### Codes -/

def dec (k : Fin 8) : Col := fun i => Nat.testBit k.val i.val

def odec (k : Fin 9) : Option Col := if h : k.val = 0 then none else some (dec ⟨k.val - 1, by omega⟩)

lemma odec_succ (k : Fin 8) : odec k.succ = some (dec k) := by
  unfold odec
  rw [dif_neg (by simp)]
  congr 2

lemma odec_zero : odec 0 = none := rfl

lemma dec_bij : Function.Bijective dec := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨by decide, by simp⟩

lemma sum_col (f : Col → ℤ) : ∑ e : Col, f e = ∑ k : Fin 8, f (dec k) :=
  (Fintype.sum_bijective dec dec_bij _ _ (fun _ => rfl)).symm

lemma sum_ocol_list {L : List (Fin 8)} (p : Fin 8 → Prop) [DecidablePred p] (g : Fin 8 → ℤ) :
    (L.map (fun k => if p k then g k else 0)).sum = ((L.filter (fun k => decide (p k))).map g).sum := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    by_cases hp : p h
    · simp [hp, ih]
    · simp [hp, ih]

lemma swap_sum (L : List ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℤ) :
    (L.map (fun k' => ∑ m ∈ s, g m k')).sum = ∑ m ∈ s, (L.map (g m)).sum := by
  induction L with
  | nil => simp
  | cons h t ih => simp [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-! ### Tables -/

set_option maxRecDepth 100000 in
def CL : List (List (List (List ℕ))) := [
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 14], [5, 6, 7, 8, 6, 9, 8, 15], [16, 17, 18, 8, 19, 20, 21, 15], [0, 2, 0, 4, 0, 3, 0, 14], [11, 22, 12, 21, 22, 23, 21, 15], [16, 19, 18, 21, 17, 20, 8, 15], [24, 25, 26, 21, 25, 23, 21, 15]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 8, 15], [33, 0, 0, 0, 34, 0, 0, 0], [35, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 8, 30, 20, 21, 15], [5, 6, 7, 0, 6, 9, 8, 0], [35, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 34, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 14], [5, 6, 7, 8, 6, 9, 8, 15], [16, 17, 18, 8, 19, 20, 21, 15], [0, 2, 0, 4, 0, 3, 0, 14], [11, 22, 12, 21, 22, 23, 21, 15], [16, 19, 18, 21, 17, 20, 8, 15], [24, 25, 26, 21, 25, 23, 21, 15]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 8, 15], [33, 0, 0, 0, 34, 0, 0, 0], [35, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 8, 30, 20, 21, 15], [5, 6, 7, 0, 6, 9, 8, 0], [35, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 34, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 15], [10, 0, 0, 0, 54, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 14], [11, 0, 12, 0, 22, 0, 21, 0], [16, 19, 18, 21, 17, 20, 8, 15], [55, 0, 0, 0, 56, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 8, 15], [33, 0, 0, 0, 34, 0, 0, 0], [35, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 0, 30, 20, 21, 0], [5, 6, 7, 0, 6, 9, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 14], [5, 6, 7, 8, 6, 9, 8, 0], [16, 17, 18, 8, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 14], [11, 22, 12, 21, 22, 23, 21, 15], [16, 0, 18, 0, 17, 0, 8, 0], [57, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 8, 15], [33, 0, 0, 0, 34, 0, 0, 0], [35, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 8, 30, 20, 21, 15], [5, 6, 7, 0, 6, 9, 8, 0], [35, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 34, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 14], [11, 0, 12, 0, 22, 0, 21, 0], [16, 0, 18, 0, 17, 0, 8, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 8, 15], [33, 0, 0, 0, 34, 0, 0, 0], [35, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 0, 30, 20, 21, 0], [5, 6, 7, 0, 6, 9, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 14], [5, 6, 7, 8, 6, 9, 8, 15], [16, 17, 18, 8, 19, 20, 21, 15], [0, 2, 0, 4, 0, 3, 0, 0], [11, 22, 12, 21, 0, 0, 0, 0], [10, 54, 0, 0, 0, 0, 0, 0], [55, 56, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 8, 30, 20, 21, 15], [5, 6, 7, 0, 6, 9, 8, 0], [35, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 34, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 15], [10, 0, 0, 0, 54, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 54, 0, 0, 0, 0, 0, 0], [58, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 0, 30, 20, 21, 0], [5, 6, 7, 0, 6, 9, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 14], [5, 6, 7, 8, 6, 9, 8, 0], [16, 17, 18, 8, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 22, 12, 21, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 8, 30, 20, 21, 15], [5, 6, 7, 0, 6, 9, 8, 0], [35, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 34, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [36, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]],
  [[[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 3, 4, 0], [5, 6, 7, 8, 6, 9, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 3, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 27, 28], [0, 0, 0, 0, 2, 3, 0, 0], [5, 6, 7, 8, 6, 9, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 32, 20, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 37, 0, 38], [0, 0, 0, 0, 2, 0, 4, 0], [5, 6, 7, 8, 6, 0, 8, 0], [10, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 4, 0, 0, 0, 0], [11, 0, 12, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 39, 40, 41, 14], [0, 0, 0, 0, 42, 0, 0, 0], [5, 6, 7, 8, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [29, 30, 31, 21, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 27, 0, 0, 0, 28], [29, 32, 31, 0, 30, 20, 21, 0], [5, 6, 7, 0, 6, 9, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 3, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 44, 45, 0, 0, 45, 46], [29, 32, 0, 0, 30, 20, 0, 0], [5, 6, 0, 0, 6, 9, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [29, 30, 0, 0, 32, 20, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[0, 39, 0, 41, 0, 40, 0, 14], [29, 0, 31, 0, 30, 0, 21, 0], [5, 0, 7, 0, 6, 0, 8, 0], [43, 0, 0, 0, 0, 0, 0, 0], [0, 42, 0, 0, 0, 0, 0, 0], [33, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]], [[48, 49, 50, 8, 49, 9, 8, 15], [51, 0, 0, 0, 52, 0, 0, 0], [53, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [51, 52, 0, 0, 0, 0, 0, 0], [47, 0, 0, 0, 0, 0, 0, 0], [43, 0, 0, 0, 0, 0, 0, 0], [13, 0, 0, 0, 0, 0, 0, 0]]]
]

set_option maxRecDepth 100000 in
def RR : List (List ℕ) := [
  [],
  [15, 21, 21, 23, 24, 25, 25, 26],
  [8, 15, 20, 21, 29, 30, 31, 32],
  [0, 0, 0, 0, 0, 0, 33, 34],
  [0, 0, 0, 0, 0, 0, 0, 35],
  [0, 0, 0, 0, 0, 0, 37, 38],
  [0, 0, 0, 0, 0, 0, 2, 4],
  [0, 0, 5, 6, 6, 7, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 10],
  [0, 0, 0, 0, 0, 0, 11, 12],
  [0, 0, 39, 41],
  [0, 0, 0, 0, 44, 45, 45, 46],
  [0, 0, 0, 0, 5, 6, 6, 9],
  [48],
  [0, 0, 0, 0, 0, 0, 0, 36],
  [0, 0, 0, 0, 0, 0, 0, 13],
  [0, 0, 0, 0, 14, 39, 40, 41],
  [0, 0, 0, 0, 0, 0, 0, 42],
  [0, 0, 0, 0, 5, 6, 7, 8],
  [0, 0, 0, 0, 21, 29, 30, 31],
  [0, 0, 0, 0, 0, 0, 0, 33],
  [0, 0, 0, 0, 0, 0, 0, 43],
  [0, 0, 0, 0, 20, 29, 30, 32],
  [0, 0, 0, 0, 0, 0, 0, 47],
  [8, 8, 9, 15, 48, 49, 49, 50],
  [0, 0, 0, 0, 0, 0, 51, 52],
  [0, 0, 0, 0, 0, 0, 0, 53],
  [8, 15, 16, 17, 18, 19, 20, 21],
  [0, 0, 0, 0, 0, 0, 55, 56],
  [0, 0, 0, 0, 0, 0, 27, 28],
  [0, 0, 20, 21, 29, 30, 31, 32],
  [0, 0, 5, 6, 6, 7, 8, 9],
  [0, 0, 0, 0, 0, 0, 2, 3],
  [0, 0, 44, 45],
  [0, 0, 29, 32],
  [0, 0, 39, 40],
  [48, 49],
  [11, 12, 15, 21, 21, 22, 22, 23],
  [0, 0, 0, 0, 0, 0, 0, 57],
  [0, 0, 0, 0, 2, 3, 4, 14],
  [0, 0, 0, 0, 11, 12, 21, 22],
  [0, 0, 0, 0, 8, 16, 17, 18],
  [8, 29, 31, 32],
  [0, 39],
  [5, 6, 6, 7, 8, 8, 9, 15],
  [0, 0, 0, 0, 0, 0, 10, 54],
  [0, 0, 0, 0, 0, 0, 0, 58],
  [0, 44],
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 2, 3, 4],
  [0, 5, 6, 6, 7, 8, 8, 9],
  [0, 0, 0, 27],
  [0, 29, 31, 32],
  [0, 0, 0, 37],
  [0, 0, 29, 31],
  [8, 48, 49, 50],
  [0, 0, 0, 51],
  [9, 48, 49, 49],
  [48, 50]
]

/-- Row `t + 1` of the class table, obtained from row `t` by the recurrence `RR`. -/
def row (p : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin 59 => ((RR.getD k.val []).map (fun k' => p.getD k' 0)).sum

lemma row_getD (p : List ℤ) (k : Fin 59) :
    (row p).getD k.val 0 = ((RR.getD k.val []).map (fun k' => p.getD k' 0)).sum := by
  have hlt : k.val < (row p).length := by simp [row]
  rw [List.getD_eq_get (l := row p) (d := 0) (i := ⟨k.val, hlt⟩)]
  exact List.getElem_ofFn (f := fun k : Fin 59 =>
    ((RR.getD k.val []).map (fun k' => p.getD k' 0)).sum) (i := k.val) hlt

/-- The class table: row `0` is tabulated and later rows are computed by the recurrence. -/
def TT : ℕ → List ℤ
  | 0 => [0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]
  | t + 1 => row (TT t)

set_option maxRecDepth 100000 in
def AL : List ℤ := [0, 2, 7, 16, 53, 154, 436, 1268, 3660, 10610, 30744, 89079, 258251, 748420, 2169219, 6287336, 18222901, 52817261, 153084840, 443698814, 1286012537, 3727362387, 10803344089, 31312289784, 90755170545, 263043739916, 762402920030, 2209739758798, 6404684091893, 18563261978785, 53803543012955, 155943564477794, 451985016668827, 1310028125051553, 3796970308484783, 11005094659891731, 31897038596447728, 92450006350049086, 267956025082697789, 776640632195725546, 2251006191740310258, 6524290212500485659, 18909927006459689238, 54808312895782100771, 158855777785736934710, 460425742056537820014, 1334492625343835347486, 3867877932156118889721, 11210612493422688225322, 32492709098404287550203]


def cls (a b : Fin 9) (c d : Fin 8) : ℕ := (((CL.getD a.val []).getD b.val []).getD c.val []).getD d.val 0

def Tc : ℕ → ℕ → ℤ
  | 0, k => (TT 0).getD k 0
  | t + 1, k => ((RR.getD k []).map (Tc t)).sum

def Lst (a b : Fin 9) (c d : Fin 8) : List ℕ :=
  ((List.finRange 8).filter (fun k => decide (W (odec a) (odec b) (dec c) (some (dec d)) (some (dec k))))).map
    (fun k => cls b c.succ d k)

def Chk (a b : Fin 9) (c d : Fin 8) : Prop :=
  (if W (odec a) (odec b) (dec c) (some (dec d)) none ∧ W (odec b) (some (dec c)) (dec d) none none
    then (1 : ℤ) else 0) = Tc 0 (cls a b c d) ∧
  (Lst a b c d).isPerm (RR.getD (cls a b c d) []) = true

instance (a b : Fin 9) (c d : Fin 8) : Decidable (Chk a b c d) := by unfold Chk; infer_instance

lemma chk0 : ∀ a : Fin 9, a.val = 0 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk1 : ∀ a : Fin 9, a.val = 1 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk2 : ∀ a : Fin 9, a.val = 2 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk3 : ∀ a : Fin 9, a.val = 3 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk4 : ∀ a : Fin 9, a.val = 4 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk5 : ∀ a : Fin 9, a.val = 5 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk6 : ∀ a : Fin 9, a.val = 6 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk7 : ∀ a : Fin 9, a.val = 7 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel

lemma chk8 : ∀ a : Fin 9, a.val = 8 → ∀ b : Fin 9, ∀ c d : Fin 8, Chk a b c d := by
  decide +kernel


lemma chk_all (a b : Fin 9) (c d : Fin 8) : Chk a b c d := by
  have h := a.isLt
  have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨
    a.val = 7 ∨ a.val = 8 := by omega
  rcases this with h | h | h | h | h | h | h | h | h
  exacts [chk0 a h b c d, chk1 a h b c d, chk2 a h b c d, chk3 a h b c d, chk4 a h b c d,
    chk5 a h b c d, chk6 a h b c d, chk7 a h b c d, chk8 a h b c d]

lemma cls_lt : ∀ a b : Fin 9, ∀ c d : Fin 8, cls a b c d < 59 := by decide +kernel

lemma rr_lt : ∀ k : Fin 59, ∀ k' ∈ RR.getD k.val [], k' < 59 := by decide +kernel

lemma lump (a b : Fin 9) (c d : Fin 8) (f : ℕ → ℤ) :
    ∑ k : Fin 8, (if W (odec a) (odec b) (dec c) (some (dec d)) (some (dec k))
      then f (cls b c.succ d k) else 0) = ((RR.getD (cls a b c d) []).map f).sum := by
  rw [Fin.sum_univ_def, sum_ocol_list, show ∀ L : List (Fin 8),
    L.map (fun k => f (cls b c.succ d k)) = (L.map (fun k => cls b c.succ d k)).map f from
      fun L => by rw [List.map_map]; rfl]
  exact (List.isPerm_iff.mp (chk_all a b c d).2).map f |>.sum_eq

theorem main_tab : ∀ (t : ℕ) (a b : Fin 9) (c d : Fin 8),
    (C t (odec a) (odec b) (dec c) (dec d) : ℤ) = Tc t (cls a b c d) := by
  intro t
  induction t with
  | zero =>
    intro a b c d
    rw [C_zero, ← (chk_all a b c d).1]
    push_cast
    rfl
  | succ t ih =>
    intro a b c d
    rw [C_succ]
    push_cast
    rw [sum_col]
    have e : ∀ k : Fin 8, ((if W (odec a) (odec b) (dec c) (some (dec d)) (some (dec k)) then
        (C t (odec b) (some (dec c)) (dec d) (dec k) : ℤ) else 0)) =
        (if W (odec a) (odec b) (dec c) (some (dec d)) (some (dec k)) then
        Tc t (cls b c.succ d k) else 0) := by
      intro k
      rw [← odec_succ c, ih]
    rw [Finset.sum_congr rfl (fun k _ => e k), lump]
    rfl

/-! ### Class tables -/

lemma tab_step : ∀ t : Fin 48, ∀ k : Fin 59,
    ((RR.getD k.val []).map (fun k' => (TT t.val).getD k' 0)).sum =
      (TT (t.val + 1)).getD k.val 0 := by
  intro t k
  rw [show TT (t.val + 1) = row (TT t.val) from rfl, row_getD]

lemma Tc_tab : ∀ t : ℕ, t ≤ 48 → ∀ k < 59, Tc t k = (TT t).getD k 0 := by
  intro t
  induction t with
  | zero => intro _ k _; rfl
  | succ t ih =>
    intro ht k hk
    show ((RR.getD k []).map (Tc t)).sum = _
    rw [List.map_congr_left (fun k' hk' => ih (by omega) k' (rr_lt ⟨k, hk⟩ k' hk'))]
    exact tab_step ⟨t, by omega⟩ ⟨k, hk⟩

lemma rec_base : ∀ k : Fin 59, (TT 48).getD k.val 0 =
    ∑ m ∈ Finset.range 48, coeffs.getD m 0 * (TT (48 - (m + 1))).getD k.val 0 := by
  decide +kernel

theorem crec : ∀ t : ℕ, ∀ k < 59,
    Tc (t + 48) k = ∑ m ∈ Finset.range 48, coeffs.getD m 0 * Tc (t + 48 - (m + 1)) k := by
  intro t
  induction t with
  | zero =>
    intro k hk
    simp only [zero_add]
    rw [Tc_tab 48 le_rfl k hk]
    rw [Finset.sum_congr rfl (fun m hm => by
      rw [Tc_tab (48 - (m + 1)) (by omega) k hk])]
    exact rec_base ⟨k, hk⟩
  | succ t ih =>
    intro k hk
    have e1 : Tc (t + 1 + 48) k = ((RR.getD k []).map (Tc (t + 48))).sum := by
      rw [show t + 1 + 48 = (t + 48) + 1 by omega]; rfl
    rw [e1, List.map_congr_left (fun k' hk' => ih k' (rr_lt ⟨k, hk⟩ k' hk')), swap_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [List.sum_map_mul_left]
    congr 1
    rw [Finset.mem_range] at hm
    rw [show t + 1 + 48 - (m + 1) = (t + 48 - (m + 1)) + 1 by omega]
    rfl

/-! ### The sequence -/

lemma aT (t : ℕ) : (a (t + 2) : ℤ) = ∑ c : Fin 8, ∑ d : Fin 8, Tc t (cls 0 0 c d) := by
  rw [a_chain]
  push_cast
  rw [sum_col]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_col]
  exact Finset.sum_congr rfl fun d _ => main_tab t 0 0 c d

lemma al_tab : ∀ t : Fin 48, ∑ c : Fin 8, ∑ d : Fin 8, (TT t.val).getD (cls 0 0 c d) 0 =
    AL.getD (t.val + 2) 0 := by decide +kernel

lemma a_AL (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 49) : (a n : ℤ) = AL.getD n 0 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [a_one]; rfl
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    rw [aT t]
    rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ =>
      Tc_tab t (by omega) _ (cls_lt 0 0 c d)))]
    exact al_tab ⟨t, by omega⟩

theorem arec (t : ℕ) : (a (t + 50) : ℤ) =
    ∑ m ∈ Finset.range 48, coeffs.getD m 0 * (a (t + 50 - (m + 1)) : ℤ) := by
  rw [show t + 50 = (t + 48) + 2 by omega, aT (t + 48)]
  calc ∑ c : Fin 8, ∑ d : Fin 8, Tc (t + 48) (cls 0 0 c d)
      = ∑ c : Fin 8, ∑ d : Fin 8, ∑ m ∈ Finset.range 48,
          coeffs.getD m 0 * Tc (t + 48 - (m + 1)) (cls 0 0 c d) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        exact crec t _ (cls_lt 0 0 c d)
    _ = ∑ m ∈ Finset.range 48, ∑ c : Fin 8, ∑ d : Fin 8,
          coeffs.getD m 0 * Tc (t + 48 - (m + 1)) (cls 0 0 c d) := by
        calc _ = ∑ c : Fin 8, ∑ m ∈ Finset.range 48, ∑ d : Fin 8,
              coeffs.getD m 0 * Tc (t + 48 - (m + 1)) (cls 0 0 c d) :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [show t + 48 + 2 - (m + 1) = (t + 48 - (m + 1)) + 2 by omega, aT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]

lemma rec49 : AL.getD 49 0 = ∑ m ∈ Finset.range 48, coeffs.getD m 0 * AL.getD (49 - (m + 1)) 0 := by
  decide +kernel

theorem recurrence (n : ℕ) (hn : 49 ≤ n) :
    (a n : ℤ) = ∑ k ∈ Finset.range 48, coeffs.getD k 0 * (a (n - (k + 1)) : ℤ) := by
  rcases Nat.lt_or_ge n 50 with h | h
  · obtain rfl : n = 49 := by omega
    rw [a_AL 49 (by omega) le_rfl, rec49]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [a_AL (49 - (m + 1)) (by omega) (by omega)]
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 50 := ⟨n - 50, by omega⟩
    exact arec t

lemma gf_low : ∀ n : Fin 49, ∑ j ∈ Finset.range (n.val + 1), AL.getD (n.val - j) 0 * denom.getD j 0 =
    numer.getD n.val 0 := by decide +kernel

lemma denom_c : ∀ m : Fin 48, denom.getD (m.val + 1) 0 = - coeffs.getD m.val 0 := by decide +kernel

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        PowerSeries.mk (fun k => denom.getD k 0) = PowerSeries.mk (fun k => numer.getD k 0) := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j i => (if i = 0 then (0 : ℤ) else (a i : ℤ)) * denom.getD j 0)]
  rcases Nat.lt_or_ge n 49 with h | h
  · rw [← gf_low ⟨n, h⟩]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    by_cases h0 : n - j = 0
    · rw [if_pos h0, h0]; rfl
    · rw [if_neg h0, a_AL (n - j) (by omega) (by omega)]
  · have hnum : numer.getD n 0 = 0 := List.getD_eq_default _ _ (by simp [numer]; omega)
    rw [hnum]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show 49 ≤ n + 1 by omega))]
    · rw [Finset.sum_range_succ']
      have e : ∀ m ∈ Finset.range 48,
          (if n - (m + 1) = 0 then (0 : ℤ) else (a (n - (m + 1)) : ℤ)) * denom.getD (m + 1) 0 =
            - (coeffs.getD m 0 * (a (n - (m + 1)) : ℤ)) := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [if_neg (by omega), denom_c ⟨m, hm⟩]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, ← recurrence n h,
        if_neg (by omega), Nat.sub_zero]
      have : denom.getD 0 0 = 1 := rfl
      rw [this]
      ring
    · intro j _ hj
      rw [Finset.mem_range] at hj
      have : denom.getD j 0 = 0 := List.getD_eq_default _ _ (by simp [denom]; omega)
      rw [this, mul_zero]

theorem result : type_of% @OMA.S_oeis_a286848.main := ⟨gf, recurrence⟩

end OMA.Helpers_a286848

theorem OMA.solution : type_of% @OMA.S_oeis_a286848.main := OMA.Helpers_a286848.result
