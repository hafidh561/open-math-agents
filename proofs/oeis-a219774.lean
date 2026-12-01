import OMAStatements.S_oeis_a219774
import Mathlib

/-!
Proof of Barker's conjectures for OEIS A219774.

Reading the source array row by row as a word of letters (rows of the long direction), the
derived array is a sliding-window map of radius one, and the sorted words form a regular
language: adjacent letters are lexicographically ordered, and each pair of adjacent tracks
carries a three-valued lexicographic comparison status. The library below proves, for any such
window map, that the set of configurations (guessed next letter, last letter, statuses) realised
by an output prefix evolves by an explicit successor relation, and that an output word is a
derived word exactly when a configuration with no next letter is realised. A subset automaton
over configuration codes (`stT`, `nxT`, checked by `decide +kernel`) then turns the number of
derived words into a sum of state counts, which obey a linear recursion. The 5-th difference of
the count vector of every live state vanishes from length 5 on (checked on the table `q82`
and propagated by linearity), which gives Barker's recurrence; the g.f. follows from the
recurrence and the first terms.
-/


namespace MinNbLib
open Finset

/-! ## Lexicographic order lemmas -/

theorem q24 {α : Type*} [LinearOrder α] (a b : α) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      (l₁ ++ [a] < l₂ ++ [b] ↔ l₁ < l₂ ∨ (l₁ = l₂ ∧ a < b))
  | [], [], _ => by simp [List.cons_lt_cons_iff]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.cons_lt_cons_iff, q24 a b l₁ l₂ h, List.cons.injEq]
    constructor
    · rintro (h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩) <;> tauto
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨⟨rfl, rfl⟩, h3⟩) <;> tauto

/-- Three-valued comparison: 0 for less, 1 for equal, 2 for greater. -/
def q85 {α : Type*} [LinearOrder α] (a b : α) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

theorem q15 {α : Type*} [LinearOrder α] (a b : α) (l₁ l₂ : List α)
    (h : l₁.length = l₂.length) :
    q85 (l₁ ++ [a]) (l₂ ++ [b]) = if q85 l₁ l₂ = 1 then q85 a b else q85 l₁ l₂ := by
  have he : l₁ ++ [a] = l₂ ++ [b] ↔ l₁ = l₂ ∧ a = b := by
    constructor
    · intro h'; exact ⟨(List.append_inj h' h).1, by simpa using (List.append_inj h' h).2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  unfold q85
  simp only [q24 a b l₁ l₂ h, he]
  by_cases h1 : l₁ < l₂
  · have : l₁ ≠ l₂ := ne_of_lt h1
    simp [h1, this]
  · by_cases h2 : l₁ = l₂
    · subst h2; simp
    · simp [h1, h2]

theorem q12 {α : Type*} [LinearOrder α] (a b : α) : q85 a b ≠ 2 ↔ a ≤ b := by
  unfold q85
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.le]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, not_le.2 h]

theorem q10 {α : Type*} [LinearOrder α] (a b : α) : q85 a b ≠ 0 ↔ b ≤ a := by
  unfold q85
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_le.2 h]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, h.le]

/-- `rel d x y` : `x ≤ y` when `d`, else `y ≤ x`. -/
def rel {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Prop := if d then x ≤ y else y ≤ x

instance {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Decidable (rel d x y) := by
  unfold rel; split <;> infer_instance

/-- monotone when `d`, antitone otherwise -/
def q86 {α : Type*} [Preorder α] {n : ℕ} (d : Bool) (f : Fin n → α) : Prop :=
  if d then Monotone f else Antitone f

theorem q29 {α : Type*} [LinearOrder α] {n : ℕ} (d : Bool) (f : Fin n → α) :
    q86 d f ↔ ∀ (i : ℕ) (h : i + 1 < n), rel d (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩) := by
  rcases n with _ | n
  · simp only [q86]; split <;> simp [Monotone, Antitone]
  · cases d
    · simp only [q86, rel, Bool.false_eq_true, ↓reduceIte, Fin.antitone_iff_succ_le]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)
    · simp only [q86, rel, ↓reduceIte, Fin.monotone_iff_le_succ]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)


/-! ## Words of letters -/

abbrev Ltr (w m : ℕ) := Fin w → Fin (m + 1)

variable {w m : ℕ}

def q74 {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : List (Fin (m + 1)) :=
  List.ofFn (fun t => W t s)

def q37 (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Prop :=
  q86 dL (fun t => List.ofFn (W t)) ∧ q86 dT (fun s => q74 W s)

def stW {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then q85 (q74 W s) (q74 W ⟨s.1 + 1, h⟩) else 1

def upd (st : Fin w → Fin 3) (x : Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then (if st s = 1 then q85 (x s) (x ⟨s.1 + 1, h⟩) else st s) else 1

def bad (dT : Bool) : Fin 3 := if dT then 2 else 0

def q87 (dT : Bool) (st : Fin w → Fin 3) : Prop := ∀ s : Fin w, s.1 + 1 < w → st s ≠ bad dT

instance (dT : Bool) (st : Fin w → Fin 3) : Decidable (q87 dT st) := by
  unfold q87; infer_instance

def q36 {n : ℕ} (W : Fin n → Ltr w m) : Option (Ltr w m) :=
  if h : 0 < n then some (W ⟨n - 1, by omega⟩) else none

theorem q38 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (k : ℕ) (hk : k < n) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨k, by omega⟩ = W ⟨k, hk⟩ := by
  simp [Fin.snoc, hk]

theorem q41 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨n, by omega⟩ = x := by
  simp [Fin.snoc]

theorem q16 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (s : Fin w) :
    q74 (Fin.snoc W x : Fin (n + 1) → Ltr w m) s = q74 W s ++ [x s] := by
  simp only [q74, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem q27 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    stW (Fin.snoc W x : Fin (n + 1) → Ltr w m) = upd (stW W) x := by
  funext s
  unfold stW upd
  split
  · rename_i h
    rw [q16, q16, q15 _ _ _ _ (by simp [q74])]
    simp only [dif_pos h]
  · rfl

theorem q26 (W : Fin 0 → Ltr w m) : stW W = fun _ => 1 := by
  funext s; unfold stW; split
  · simp [q74, q85]
  · rfl

theorem q7 {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    q36 (Fin.snoc W x : Fin (n + 1) → Ltr w m) = some x := by
  simp only [q36, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  rw [q41]

theorem q8 (W : Fin 0 → Ltr w m) : q36 W = none := by simp [q36]

theorem q3 (dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) :
    q86 dT (fun s => q74 W s) ↔ q87 dT (stW W) := by
  rw [q29]
  constructor
  · intro h s hs
    unfold stW bad
    rw [dif_pos hs]
    · have := h s.1 hs
      cases dT
      · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact (q10 _ _).2 this
      · simp only [rel, ↓reduceIte] at this ⊢
        exact (q12 _ _).2 this
  · intro h i hi
    have := h ⟨i, by omega⟩ hi
    simp only [stW, bad, hi, ↓reduceDIte] at this
    cases dT
    · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
      exact (q10 _ _).1 this
    · simp only [rel, ↓reduceIte] at this ⊢
      exact (q12 _ _).1 this

theorem q14 (dT : Bool) (st : Fin w → Fin 3) (x : Ltr w m) :
    q87 dT (upd st x) → q87 dT st := by
  intro h s hs
  have := h s hs
  unfold upd at this
  rw [dif_pos hs] at this
  split at this
  · rename_i h1; rw [h1]; cases dT <;> decide
  · exact this


theorem q6 (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    q37 dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m) ↔
      q37 dL dT W ∧ (∀ y, q36 W = some y → rel dL (List.ofFn y) (List.ofFn x)) ∧
        q87 dT (upd (stW W) x) := by
  unfold q37
  rw [q3, q3, q27, q29, q29]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, q14 _ _ _ h2⟩, fun y hy => ?_, h2⟩
    · have := h1 i (by omega)
      rwa [q38 W x i (by omega), q38 W x (i + 1) hi] at this
    · simp only [q36] at hy
      split at hy
      · rename_i hn
        cases hy
        have := h1 (n - 1) (by omega)
        rw [q38 W x (n - 1) (by omega)] at this
        have e : n - 1 + 1 = n := by omega
        simp only [e] at this
        rwa [q41] at this
      · cases hy
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    refine ⟨fun i hi => ?_, h4⟩
    by_cases hin : i + 1 < n
    · rw [q38 W x i (by omega), q38 W x (i + 1) hin]
      exact h1 i hin
    · have e : i + 1 = n := by omega
      subst e
      rw [q38 W x i (by omega), q41]
      apply h3
      simp [q36]

instance (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Decidable (q37 dL dT W) := by
  unfold q37 q86; split <;> split <;> infer_instance

/-! ## Window outputs -/

def val (o : Option (Ltr w m)) (s : Fin w) : Fin (m + 1) :=
  match o with
  | none => ⊤
  | some y => y s

def q89 (dd : Fin 3) (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) :
    Option (Ltr w m) :=
  if dd.1 = 0 then l else if dd.1 = 1 then some x else q

section Window
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)]

/-- Output letter at a position whose left, own and right letters are `l`, `x`, `q`. -/
def out (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) : Ltr w m := fun s =>
  ((univ : Finset (Fin 3 × Fin w)).filter (fun p => nbL 1 s p.1 p.2)).inf
    (fun p => val (q89 p.1 l x q) p.2)

def q59 {n : ℕ} (W : Fin n → Ltr w m) (t : Fin n) : Option (Ltr w m) :=
  if h : t.1 = 0 then none else some (W ⟨t.1 - 1, by omega⟩)

def q60 {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (t : Fin n) :
    Option (Ltr w m) :=
  if h : t.1 + 1 < n then some (W ⟨t.1 + 1, h⟩) else q

/-- Window outputs of `W`, the letter after the end being `q`. -/
def Fs {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) : Fin n → Ltr w m :=
  fun t => out nbL (q59 W t) (W t) (q60 q W t)

/-- The neighbourhood minimum of `W` itself. -/
def q90 {n : ℕ} (W : Fin n → Ltr w m) : Fin n → Ltr w m := fun t s =>
  ((univ : Finset (Fin n × Fin w)).filter (fun p => nbL t s p.1 p.2)).inf (fun p => W p.1 p.2)

theorem q46 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (W : Fin n → Ltr w m) : q90 nbL W = Fs nbL none W := by
  funext t s
  simp only [q90, Fs, out]
  apply le_antisymm
  · apply Finset.le_inf
    rintro ⟨dd, s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [q89]
    fin_cases dd
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, q59]
      split
      · exact le_top
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 - 1, by omega⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; left; exact ⟨by omega, hp⟩
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      apply Finset.inf_le (b := (t, s'))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hnb]; right; left; exact ⟨rfl, hp⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, q60]
      split
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 + 1, ht⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; right; right; exact ⟨rfl, hp⟩
      · exact le_top
  · apply Finset.le_inf
    rintro ⟨t', s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hnb] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q89 p.1 (q59 W t) (W t)
        (q60 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (0, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q89, Fin.isValue, Fin.val_zero, ↓reduceIte, q59]
      rw [dif_neg (by omega)]
      simp only [val]
      have e : (⟨t.1 - 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q89 p.1 (q59 W t) (W t)
        (q60 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (1, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q89, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      have e : t = t' := Fin.ext h1.symm
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (q89 p.1 (q59 W t) (W t)
        (q60 none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (2, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [q89, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, q60]
      rw [dif_pos (by omega)]
      simp only [val]
      have e : (⟨t.1 + 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]

theorem q45 {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (x : Ltr w m) :
    Fs nbL q (Fin.snoc W x : Fin (n + 1) → Ltr w m) =
      Fin.snoc (Fs nbL (some x) W) (out nbL (q36 W) x q) := by
  funext t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last]
    simp only [Fs, Fin.snoc_last]
    congr 1
    · simp only [q59, Fin.val_last, q36]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [dif_neg hn, dif_pos (by omega), q38 W x (n - 1) (by omega)]
    · simp [q60]
  · rw [Fin.snoc_castSucc]
    simp only [Fs, Fin.snoc_castSucc]
    congr 1
    · simp only [q59, Fin.val_castSucc]
      split
      · rfl
      · rw [q38 W x (i.1 - 1) (by omega)]
    · simp only [q60, Fin.val_castSucc]
      by_cases hi : i.1 + 1 < n
      · rw [dif_pos (by omega), dif_pos hi, q38 W x (i.1 + 1) hi]
      · rw [dif_pos (by omega), dif_neg hi]
        have e : i.1 + 1 = n := by omega
        simp only [e]; rw [q41]


/-! ## Configurations -/

/-- (guessed next letter, last letter, q74 statuses) -/
abbrev Cfg (w m : ℕ) := Option (Ltr w m) × Option (Ltr w m) × (Fin w → Fin 3)

variable (dL dT : Bool)

def q32 {n : ℕ} (W : Fin n → Ltr w m) (q : Option (Ltr w m)) : Prop :=
  q37 dL dT W ∧ ∀ x, q = some x → q37 dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m)

/-- `c` is realized by the output prefix `B`. -/
def Rz {n : ℕ} (B : Fin n → Ltr w m) (c : Cfg w m) : Prop :=
  ∃ W : Fin n → Ltr w m, q32 dL dT W c.1 ∧ stW W = c.2.2 ∧ q36 W = c.2.1 ∧
    Fs nbL c.1 W = B

def q78 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : Option (Ltr w m)) : Prop :=
  ∀ y, q' = some y → rel dL (List.ofFn x) (List.ofFn y) ∧ q87 dT (upd st' y)

def q39 (c : Cfg w m) (b : Ltr w m) (c' : Cfg w m) : Prop :=
  ∃ x, c.1 = some x ∧ c'.2.1 = some x ∧ c'.2.2 = upd c.2.2 x ∧ out nbL c.2.1 x c'.1 = b ∧
    q78 dL dT x c'.2.2 c'.1

theorem q33 {n : ℕ} {B B' : Fin n → Ltr w m} {b b' : Ltr w m}
    (h : (Fin.snoc B b : Fin (n + 1) → Ltr w m) = Fin.snoc B' b') : B = B' ∧ b = b' := by
  constructor
  · have := congrArg Fin.init h; simpa only [Fin.init_snoc] using this
  · have := congrFun h (Fin.last n); simpa only [Fin.snoc_last] using this

theorem q54 {n : ℕ} (B : Fin n → Ltr w m) (b : Ltr w m) (c' : Cfg w m) :
    Rz nbL dL dT (Fin.snoc B b : Fin (n + 1) → Ltr w m) c' ↔
      ∃ c, Rz nbL dL dT B c ∧ q39 nbL dL dT c b c' := by
  constructor
  · rintro ⟨W'', ⟨hs1, hs2⟩, hst, hl, hF⟩
    rw [← Fin.snoc_init_self W''] at hs1 hs2 hst hl hF
    set W := Fin.init W''
    set x := W'' (Fin.last n)
    rw [q45] at hF
    obtain ⟨hB, hb⟩ := q33 hF
    obtain ⟨hW, _, _⟩ := (q6 dL dT W x).1 hs1
    refine ⟨(some x, q36 W, stW W), ⟨W, ⟨hW, ?_⟩, rfl, rfl, hB⟩, x, rfl, ?_, ?_, hb, ?_⟩
    · rintro x' ⟨⟩; exact hs1
    · rw [← hl, q7]
    · rw [← hst, q27]
    · intro y hy
      obtain ⟨_, h2, h3⟩ := (q6 dL dT _ y).1 (hs2 y hy)
      refine ⟨h2 x (q7 W x), ?_⟩
      rw [← hst]; exact h3
  · rintro ⟨c, ⟨W, ⟨hs1, hs2⟩, hst, hl, hF⟩, x, hx, h1, h2, h3, h4⟩
    refine ⟨Fin.snoc W x, ⟨hs2 x hx, fun y hy => ?_⟩, ?_, ?_, ?_⟩
    · rw [q6]
      obtain ⟨g1, g2⟩ := h4 y hy
      refine ⟨hs2 x hx, ?_, ?_⟩
      · intro y' hy'; rw [q7] at hy'; cases hy'; exact g1
      · rw [q27, hst, ← h2]; exact g2
    · rw [q27, hst, h2]
    · rw [q7, h1]
    · rw [q45, ← hx, hF, hl, h3]

def q70 (q : Option (Ltr w m)) : Prop := ∀ y, q = some y → q87 dT (upd (fun _ => 1) y)

theorem q9 (W : Fin 0 → Ltr w m) : q37 dL dT W := by
  refine ⟨?_, ?_⟩
  · rw [q29]; intro i hi; omega
  · rw [q3, q26]; intro s _; cases dT <;> simp [bad]

theorem q53 (B : Fin 0 → Ltr w m) (c : Cfg w m) :
    Rz nbL dL dT B c ↔ c.2.1 = none ∧ c.2.2 = (fun _ => 1) ∧ q70 dT c.1 := by
  constructor
  · rintro ⟨W, ⟨_, hs2⟩, hst, hl, _⟩
    refine ⟨by rw [← hl, q8], by rw [← hst, q26], fun y hy => ?_⟩
    have := (q6 dL dT W y).1 (hs2 y hy)
    rw [q26] at this; exact this.2.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨B, ⟨q9 dL dT B, fun y hy => ?_⟩, by rw [q26, h2], by rw [q8, h1],
      funext (fun i => i.elim0)⟩
    rw [q6]
    refine ⟨q9 dL dT B, ⟨(fun y' hy' => by rw [q8] at hy'; cases hy'), ?_⟩⟩
    rw [q26]; exact h3 y hy

theorem q25 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (B : Fin n → Ltr w m) :
    (∃ W, q37 dL dT W ∧ q90 nbL W = B) ↔ ∃ c, Rz nbL dL dT B c ∧ c.1 = none := by
  constructor
  · rintro ⟨W, hW, hF⟩
    refine ⟨(none, q36 W, stW W), ⟨W, ⟨hW, fun x hx => by cases hx⟩, rfl, rfl, ?_⟩, rfl⟩
    rw [← hF, q46 nbL hnb]
  · rintro ⟨c, ⟨W, ⟨hW, _⟩, _, _, hF⟩, hc⟩
    refine ⟨W, hW, ?_⟩
    rw [q46 nbL hnb, ← hc, hF]


end Window

/-! ## Codes -/

def dec (x : ℕ) : Ltr w m := fun s => ⟨x / (m + 1) ^ s.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def enc (f : Ltr w m) : ℕ := ∑ i, (f i : ℕ) * (m + 1) ^ (i : ℕ)

theorem q62 (f : Ltr w m) : enc f = (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem q43 (f : Ltr w m) : dec (enc f) = f := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) s
  rw [Equiv.symm_apply_apply] at this
  simp only [dec, q62]
  exact this.symm

theorem q68 (f : Ltr w m) : enc f < (m + 1) ^ w := by
  rw [q62]; exact (finFunctionFinEquiv f).2

theorem q50 (x : ℕ) (hx : x < (m + 1) ^ w) : enc (dec x : Ltr w m) = x := by
  have h1 : (dec x : Ltr w m) = finFunctionFinEquiv.symm ⟨x, hx⟩ := by
    funext s; apply Fin.ext; rw [finFunctionFinEquiv_symm_apply_val]; rfl
  rw [h1, q62, Equiv.apply_symm_apply]

def q91 (z : ℕ) : Fin w → Fin 3 := fun s => ⟨z / 3 ^ s.1 % 3, Nat.mod_lt _ (by norm_num)⟩

def q93 (st : Fin w → Fin 3) : ℕ := ∑ i, (st i : ℕ) * 3 ^ (i : ℕ)

theorem q22 (st : Fin w → Fin 3) : q91 (q93 st) = st := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv st) s
  rw [Equiv.symm_apply_apply] at this
  simp only [q91, q93]
  rw [this, finFunctionFinEquiv_apply]

def q83 (x : ℕ) : Option (Ltr w m) := if x = 0 then none else some (dec (x - 1))

def q88 : Option (Ltr w m) → ℕ
  | none => 0
  | some f => enc f + 1

theorem q23 (o : Option (Ltr w m)) : q83 (q88 o) = o := by
  cases o <;> simp [q83, q88, q43]

theorem q42 (o : Option (Ltr w m)) : q88 o < (m + 1) ^ w + 1 := by
  cases o <;> simp [q88, q68]

variable (w m) in
abbrev KO : ℕ := (m + 1) ^ w + 1

def q84 (c : ℕ) : Cfg w m :=
  (q83 (c % KO w m), q83 (c / KO w m % KO w m), q91 (c / KO w m / KO w m))

variable (w m) in
def mkC (q l z : ℕ) : ℕ := q + KO w m * (l + KO w m * z)

theorem q30 (q l z : ℕ) (hq : q < KO w m) (hl : l < KO w m) :
    (q84 (mkC w m q l z) : Cfg w m) = (q83 q, q83 l, q91 z) := by
  have hK : 0 < KO w m := by positivity
  simp only [q84, mkC]
  have e1 : (q + KO w m * (l + KO w m * z)) % KO w m = q := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have e2 : (q + KO w m * (l + KO w m * z)) / KO w m = l + KO w m * z := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hq, zero_add]
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hK,
    Nat.div_eq_of_lt hl, zero_add]

theorem q11 {q : ℕ} : (q83 q : Option (Ltr w m)) = none ↔ q = 0 := by
  unfold q83; split <;> simp_all

section CodeStep
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)

def q64 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) : Bool :=
  q' == 0 || (decide (rel dL (List.ofFn x) (List.ofFn (dec (q' - 1) : Ltr w m))) &&
    decide (q87 dT (upd st' (dec (q' - 1) : Ltr w m))))

theorem q19 (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) :
    q64 dL dT x st' q' = true ↔ q78 dL dT x st' (q83 q') := by
  unfold q64 q78 q83
  by_cases h : q' = 0
  · simp [h]
  · simp [h]

variable (w m) in
/-- Code successors of configuration code `c` on output letter code `b`. -/
def q76 (c b : ℕ) : List ℕ :=
  if c % KO w m = 0 then [] else
    ((List.range (KO w m)).filter (fun q' =>
      enc (out nbL (q83 (c / KO w m % KO w m)) (dec (c % KO w m - 1) : Ltr w m) (q83 q')) == b &&
      q64 dL dT (dec (c % KO w m - 1) : Ltr w m)
        (upd (q91 (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m)) q')).map
      (fun q' => mkC w m q' (c % KO w m)
        (q93 (upd (q91 (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m))))

open Classical in
noncomputable def δ (b : Ltr w m) (S : Finset (Cfg w m)) : Finset (Cfg w m) :=
  univ.filter (fun c' => ∃ c ∈ S, q39 nbL dL dT c b c')

theorem q17 (c b : ℕ) (hb : b < (m + 1) ^ w) (c' : Cfg w m) :
    q39 nbL dL dT (q84 c) (dec b) c' ↔ ∃ c₂ ∈ q76 w m nbL dL dT c b, q84 c₂ = c' := by
  obtain ⟨q', l', st'⟩ := c'
  have hq : c % KO w m < KO w m := Nat.mod_lt _ (by positivity)
  simp only [q39, q84, q76]
  by_cases h0 : c % KO w m = 0
  · simp [h0, q83]
  · simp only [h0, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, q19]
    have hd : (q83 (c % KO w m) : Option (Ltr w m)) = some (dec (c % KO w m - 1)) := by
      simp [q83, h0]
    rw [hd]
    constructor
    · rintro ⟨x, ⟨⟩, rfl, rfl, h3, h4⟩
      refine ⟨mkC w m (q88 q') (c % KO w m) (q93 (upd (q91 (c / KO w m / KO w m))
        (dec (c % KO w m - 1)))), ⟨q88 q', ⟨q42 q', ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [q23, h3, q50 b hb]
      · rw [q23]; exact h4
      · rw [← q84, q30 _ _ _ (q42 q') hq, q23, hd, q22]
    · rintro ⟨c₂, ⟨q₂, ⟨hq₂, h3, h4⟩, rfl⟩, he⟩
      rw [← q84, q30 _ _ _ hq₂ hq, hd, q22] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨_, rfl, rfl, rfl, ?_, h4⟩
      rw [← h3, q43]

theorem q69 (L : List ℕ) (b : ℕ) (hb : b < (m + 1) ^ w) :
    δ nbL dL dT (dec b) ((L.map (fun c => (q84 c : Cfg w m))).toFinset) =
      ((L.flatMap (fun c => q76 w m nbL dL dT c b)).map (fun c => (q84 c : Cfg w m))).toFinset := by
  ext c'
  simp only [δ, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hs⟩
    obtain ⟨c₂, h1, h2⟩ := (q17 nbL dL dT c b hb c').1 hs
    exact ⟨c₂, ⟨c, hc, h1⟩, h2⟩
  · rintro ⟨c₂, ⟨c, hc, h1⟩, h2⟩
    exact ⟨q84 c, ⟨c, hc, rfl⟩, (q17 nbL dL dT c b hb c').2 ⟨c₂, h1, h2⟩⟩


end CodeStep

/-! ## Bit masks -/

def q57 (L : List ℕ) : ℕ := L.foldr (fun c acc => acc ||| (1 <<< c)) 0

theorem q4 (L : List ℕ) (j : ℕ) : (q57 L).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp [q57]
  | cons c L ih =>
    simp only [q57, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    tauto

theorem q2 {L₁ L₂ : List ℕ} (h : q57 L₁ = q57 L₂) (j : ℕ) :
    j ∈ L₁ ↔ j ∈ L₂ := by
  rw [← q4, ← q4, h]

theorem q1 {α : Type*} [DecidableEq α] (f : ℕ → α) {L₁ L₂ : List ℕ}
    (h : q57 L₁ = q57 L₂) : (L₁.map f).toFinset = (L₂.map f).toFinset := by
  ext a; simp only [List.mem_toFinset, List.mem_map, q2 h]

/-! ## The automaton tables -/

section DFA
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)
variable (stT nxT : List (List ℕ)) (D : ℕ)

variable (w m) in
def SD (d : ℕ) : Finset (Cfg w m) := ((stT.getD d []).map (fun c => (q84 c : Cfg w m))).toFinset

def q73 (d b : ℕ) : ℕ := (nxT.getD d []).getD b 0

variable (w m) in
def q77 : List ℕ :=
  ((List.range (KO w m)).filter (fun q => q == 0 ||
    decide (q87 dT (upd (fun _ => 1) (dec (q - 1) : Ltr w m))))).map
    (fun q => mkC w m q 0 (q93 (fun _ : Fin w => (1 : Fin 3))))

variable (w m) in
def q80 (d : ℕ) : Bool :=
  (List.range ((m + 1) ^ w)).all (fun b =>
    decide (q73 nxT d b < D) &&
    q57 ((stT.getD d []).flatMap (fun c => q76 w m nbL dL dT c b)) ==
      q57 (stT.getD (q73 nxT d b) []))

variable (w m) in
def q58 : Bool :=
  q57 (q77 w m dT) == q57 (stT.getD 0 []) && decide (0 < D) &&
  (List.range D).all (fun d => q80 w m nbL dL dT stT nxT D d)

variable (w m) in
def run : {n : ℕ} → (Fin n → Ltr w m) → ℕ
  | 0, _ => 0
  | n + 1, B => q73 nxT (run (Fin.init B)) (enc (B (Fin.last n)))

theorem q34 {n : ℕ} (B : Fin n → Ltr w m) (x : Ltr w m) :
    run w m nxT (Fin.snoc B x : Fin (n + 1) → Ltr w m) = q73 nxT (run w m nxT B) (enc x) := by
  simp only [run, Fin.init_snoc, Fin.snoc_last]

variable {nbL dL dT stT nxT D}

theorem q13 (hT : q58 w m nbL dL dT stT nxT D = true) :
    q57 (q77 w m dT) = q57 (stT.getD 0 []) ∧ 0 < D ∧
    ∀ d < D, ∀ b < (m + 1) ^ w, q73 nxT d b < D ∧
      q57 ((stT.getD d []).flatMap (fun c => q76 w m nbL dL dT c b)) =
        q57 (stT.getD (q73 nxT d b) []) := by
  simp only [q58, q80, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hT
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT
  exact ⟨h1, h2, fun d hd b hb => h3 d hd b hb⟩

open Classical in
theorem q28 (hT : q58 w m nbL dL dT stT nxT D = true) :
    ∀ {n : ℕ} (B : Fin n → Ltr w m),
      run w m nxT B < D ∧ univ.filter (Rz nbL dL dT B) = SD w m stT (run w m nxT B)
  | 0, B => by
    obtain ⟨h1, h2, _⟩ := q13 hT
    refine ⟨h2, ?_⟩
    simp only [run, SD]
    rw [← q1 _ h1]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q53, List.mem_toFinset,
      List.mem_map, q77, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨q, l, st⟩ := c
    constructor
    · rintro ⟨rfl, rfl, hg⟩
      refine ⟨mkC w m (q88 q) 0 (q93 (fun _ : Fin w => (1 : Fin 3))),
        ⟨q88 q, ⟨q42 q, ?_⟩, rfl⟩, ?_⟩
      · cases q with
        | none => left; rfl
        | some y =>
          right
          simp only [q88, Nat.add_sub_cancel, q43]
          exact hg y rfl
      · rw [q30 _ _ _ (q42 q) (by positivity), q23, q22]; rfl
    · rintro ⟨c₂, ⟨q₂, ⟨hq, hg⟩, rfl⟩, he⟩
      rw [q30 _ _ _ hq (by positivity), q22] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨by simp [q83], rfl, fun y hy => ?_⟩
      rcases hg with hg | hg
      · subst hg; simp [q83] at hy
      · have hq0 : q₂ ≠ 0 := by rintro rfl; simp [q83] at hy
        simp only [q83, hq0, ↓reduceIte, Option.some.injEq] at hy
        rw [← hy]; exact hg
  | n + 1, B => by
    obtain ⟨_, _, h3⟩ := q13 hT
    obtain ⟨ih1, ih2⟩ := q28 hT (Fin.init B)
    have hB : B = Fin.snoc (Fin.init B) (B (Fin.last n)) := (Fin.snoc_init_self B).symm
    have hb := q68 (B (Fin.last n))
    obtain ⟨g1, g2⟩ := h3 _ ih1 _ hb
    have hrun : run w m nxT B = q73 nxT (run w m nxT (Fin.init B)) (enc (B (Fin.last n))) := rfl
    refine ⟨by rw [hrun]; exact g1, ?_⟩
    rw [hrun, SD, ← q1 _ g2, ← q69 nbL dL dT _ _ hb, q43, ← SD, ← ih2]
    ext c'
    conv_lhs => rw [hB]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q54, δ]


variable (w m stT) in
def q92 (d : ℕ) : Bool := (stT.getD d []).any (fun c => c % KO w m == 0)

variable (w m nxT) in
/-- Number of output words of length `n` whose run ends in state `d`. -/
def NC (n d : ℕ) : ℕ := (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card

variable (w m nbL dL dT) in
/-- Number of distinct neighbourhood-minimum words of sorted words of length `n`. -/
def AC (n : ℕ) : ℕ := ((univ.filter (fun W : Fin n → Ltr w m => q37 dL dT W)).image
  (q90 nbL)).card

open Classical in
theorem q81 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q58 w m nbL dL dT stT nxT D = true) (n : ℕ) :
    AC w m nbL dL dT n = ∑ d ∈ range D, if q92 w m stT d then NC w m nxT n d else 0 := by
  have himg : (univ.filter (fun W : Fin n → Ltr w m => q37 dL dT W)).image (q90 nbL) =
      univ.filter (fun B : Fin n → Ltr w m => q92 w m stT (run w m nxT B) = true) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [q25 nbL dL dT hnb B]
    obtain ⟨_, h2⟩ := q28 hT B
    constructor
    · rintro ⟨c, hc, hc1⟩
      have : c ∈ univ.filter (Rz nbL dL dT B) := by simp [hc]
      rw [h2, SD] at this
      simp only [List.mem_toFinset, List.mem_map] at this
      obtain ⟨c₀, hc₀, rfl⟩ := this
      simp only [q92, List.any_eq_true, beq_iff_eq]
      refine ⟨c₀, hc₀, ?_⟩
      simp only [q84] at hc1
      exact q11.1 hc1
    · intro h
      simp only [q92, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨c₀, hc₀, h0⟩ := h
      have : (q84 c₀ : Cfg w m) ∈ univ.filter (Rz nbL dL dT B) := by
        rw [h2, SD]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨c₀, hc₀, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨_, this, by simp [q84, h0, q83]⟩
  unfold AC
  rw [himg, Finset.card_eq_sum_card_fiberwise (f := fun B => run w m nxT B) (t := range D)]
  · apply Finset.sum_congr rfl
    intro d _
    unfold NC
    split
    · congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; assumption, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rw [h] at hB; simp_all
  · intro B _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact (q28 hT B).1

theorem q48 (g : ℕ → ℕ) :
    ∑ x : Ltr w m, g (enc x) = ∑ b ∈ range ((m + 1) ^ w), g b := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [q62]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun _ => rfl)

theorem q55 (d : ℕ) : NC w m nxT 0 d = if d = 0 then 1 else 0 := by
  unfold NC
  split
  · rename_i h; subst h
    rw [Finset.filter_true_of_mem]
    · simp
    · intro B _; rfl
  · rename_i h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _; exact fun h' => h h'.symm

theorem q44 (hT : q58 w m nbL dL dT stT nxT D = true) (n d' : ℕ) :
    NC w m nxT (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if q73 nxT d b = d' then NC w m nxT n d else 0 := by
  unfold NC
  rw [Finset.card_filter, ← (Fin.snocEquiv (fun _ => Ltr w m)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ x (y : Fin n → Ltr w m),
      (Fin.snocEquiv (fun _ => Ltr w m)) (x, y) = Fin.snoc y x := fun _ _ => rfl
  simp only [hs, q34]
  have key : ∀ b, ∑ y : Fin n → Ltr w m, (if q73 nxT (run w m nxT y) b = d' then 1 else 0) =
      ∑ d ∈ range D, if q73 nxT d b = d' then
        (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0 := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range D)
      (g := fun y => run w m nxT y) (fun y _ => by simpa using (q28 hT y).1)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_congr rfl (g := fun _ => if q73 nxT d b = d' then 1 else 0)
      (fun y hy => by simp only [Finset.mem_filter] at hy; rw [hy.2])]
    rw [Finset.sum_const, smul_eq_mul]
    split <;> simp
  rw [Finset.sum_congr rfl (fun x _ => key (enc x)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact q48 (fun b => if q73 nxT d b = d' then
    (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0)


/-! ## Count vectors and the annihilation certificate -/

variable (w m nxT D) in
def q79 (v : List ℕ) : List ℕ :=
  (List.range D).map (fun d' => ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
    if q73 nxT d b = d' then v.getD d 0 else 0)

variable (w m nxT D) in
def q67 (q82 : List (List ℕ)) (k : ℕ) : Bool :=
  q82.getD (k + 1) [] == q79 w m nxT D (q82.getD k [])

variable (w m nxT D) in
def q61 (q82 : List (List ℕ)) : Bool :=
  q82.getD 0 [] == (List.range D).map (fun d => if d = 0 then 1 else 0) &&
  (List.range (q82.length - 1)).all (fun k => q67 w m nxT D q82 k)

theorem q5 (f : ℕ → ℕ) (D d : ℕ) (hd : d < D) :
    ((List.range D).map f).getD d 0 = f d := by
  rw [List.getD_eq_getElem _ _ (by simpa using hd)]
  simp

theorem q31 (hT : q58 w m nbL dL dT stT nxT D = true) (q82 : List (List ℕ))
    (hV : q61 w m nxT D q82 = true) :
    ∀ k < q82.length, ∀ d < D, (q82.getD k []).getD d 0 = NC w m nxT k d := by
  simp only [q61, q67, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hV
  obtain ⟨h0, hs⟩ := hV
  intro k
  induction k with
  | zero =>
    intro _ d hd
    rw [h0, q5 _ _ _ hd, q55]
  | succ k ih =>
    intro hk d' hd'
    rw [hs k (by omega), q79, q5 _ _ _ hd', q44 hT]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro b _
    rw [ih (by omega) d (by simpa using hd)]

variable (stT) in
def q75 (d : ℕ) : Bool := !(stT.getD d []).isEmpty

variable (w m stT nxT D) in
def q21 : Bool :=
  (List.range D).all (fun d => (List.range ((m + 1) ^ w)).all (fun b =>
    q75 stT d || !q75 stT (q73 nxT d b)))

variable (w m nxT) in
/-- `e`-th difference of the state counts. -/
def UC (e n d : ℕ) : ℤ :=
  ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ)

theorem q52 (hT : q58 w m nbL dL dT stT nxT D = true) (e n d' : ℕ) :
    UC w m nxT e (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if q73 nxT d b = d' then UC w m nxT e n d else 0 := by
  unfold UC
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + 1 + e - i) d' : ℤ) =
      ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w), if q73 nxT d b = d' then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have e1 : n + 1 + e - i = (n + e - i) + 1 := by omega
    rw [e1, q44 hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  split <;> simp

theorem q51 (hT : q58 w m nbL dL dT stT nxT D = true)
    (hL : q21 w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, q75 stT d = true → UC w m nxT e n₁ d = 0) :
    ∀ n, n₁ ≤ n → ∀ d < D, q75 stT d = true → UC w m nxT e n d = 0 := by
  simp only [q21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hL
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₁
  | succ n _ ih =>
    intro d' _ hd'
    rw [q52 hT]
    apply Finset.sum_eq_zero; intro d hd
    apply Finset.sum_eq_zero; intro b hb
    simp only [Finset.mem_range] at hd hb
    split
    · rename_i hn
      rcases hL d hd b hb with h | h
      · exact ih d hd h
      · rw [hn] at h; simp [h] at hd'
    · rfl

theorem q71 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q58 w m nbL dL dT stT nxT D = true)
    (hL : q21 w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, q75 stT d = true → UC w m nxT e n₁ d = 0) (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) =
      ∑ d ∈ range D, if q92 w m stT d then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i _
    rw [q81 hnb hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_eq_zero; intro d hd
  simp only [Finset.mem_range] at hd
  split
  · rename_i ha
    have hl : q75 stT d = true := by
      simp only [q92, List.any_eq_true] at ha
      obtain ⟨c, hc, _⟩ := ha
      simp only [q75, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      rintro h; rw [h] at hc; simp at hc
    have := q51 hT hL e n₁ h₁ n hn d hd hl
    unfold UC at this
    exact this
  · simp


variable (w m stT D) in
def q66 (q82 : List (List ℕ)) (k : ℕ) : ℕ :=
  ∑ d ∈ range D, if q92 w m stT d then (q82.getD k []).getD d 0 else 0

theorem q56 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q58 w m nbL dL dT stT nxT D = true) (q82 : List (List ℕ))
    (hV : q61 w m nxT D q82 = true) (k : ℕ) (hk : k < q82.length) :
    AC w m nbL dL dT k = q66 w m stT D q82 k := by
  rw [q81 hnb hT, q66]
  apply Finset.sum_congr rfl; intro d hd
  rw [q31 hT q82 hV k hk d (by simpa using hd)]

variable (stT D) in
def q65 (q82 : List (List ℕ)) (e n₁ : ℕ) : Bool :=
  decide (n₁ + e < q82.length) &&
  (List.range D).all (fun d => !q75 stT d || decide ((∑ i ∈ range (e + 1),
    (-1) ^ i * (e.choose i : ℤ) * ((q82.getD (n₁ + e - i) []).getD d 0 : ℤ)) = 0))

theorem q18 (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : q58 w m nbL dL dT stT nxT D = true)
    (hL : q21 w m stT nxT D = true) (q82 : List (List ℕ))
    (hV : q61 w m nxT D q82 = true) (e n₁ : ℕ) (hU : q65 stT D q82 e n₁ = true)
    (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  simp only [q65, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨hlen, hU⟩ := hU
  refine q71 hnb hT hL e n₁ (fun d hd hl => ?_) n hn
  rcases hU d hd with h | h
  · rw [h] at hl; cases hl
  · rw [← h]; unfold UC
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [q31 hT q82 hV _ (by omega) d hd]

end DFA

/-! ## Generating functions -/

section GF
open PowerSeries

theorem q0 (c : ℕ → ℚ) (e k : ℕ) :
    coeff k (mk c * (1 - X) ^ e) = ∑ i ∈ range (e + 1),
      if i ≤ k then (-1) ^ i * (e.choose i : ℚ) * c (k - i) else 0 := by
  have h1 : (1 - X : PowerSeries ℚ) ^ e = ∑ i ∈ range (e + 1), C ((-1) ^ i * (e.choose i : ℚ)) * X ^ i := by
    rw [show (1 - X : PowerSeries ℚ) = -X + 1 by ring, add_pow]
    apply Finset.sum_congr rfl; intro i _
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [neg_pow]; ring
  rw [h1, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm (C _), ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  split <;> ring

theorem q20 (P : List ℚ) (k : ℕ) :
    coeff k (∑ j ∈ range P.length, C (P.getD j 0) * X ^ j) = P.getD k 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h; simp only [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]

theorem q49 (a : ℕ → ℕ) (e n₁ K₁ : ℕ) (P : List ℤ)
    (q95 : ∀ n, n₁ ≤ n → ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (a (n + e - i) : ℤ) = 0)
    (hK : n₁ + e ≤ K₁) (hK' : e + 1 ≤ K₁) (hP : P.length ≤ K₁)
    (q63 : ∀ k < K₁, (∑ i ∈ range (e + 1), if i ≤ k then (-1) ^ i * (e.choose i : ℤ) *
      (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = P.getD k 0) :
    mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ e =
      ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j := by
  have hP' : ∀ j, (((P.map (Int.cast : ℤ → ℚ)).getD j 0) : ℚ) = ((P.getD j 0 : ℤ) : ℚ) := by
    intro j
    by_cases hj : j < P.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]; simp
    · simp only [not_lt] at hj
      rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]; simp
  have e1 : ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j =
      ∑ j ∈ range (P.map (Int.cast : ℤ → ℚ)).length,
        C ((P.map (Int.cast : ℤ → ℚ)).getD j 0) * X ^ j := by
    rw [List.length_map]; apply Finset.sum_congr rfl; intro j _; rw [hP']
  rw [e1]
  ext k
  rw [q0, q20, hP']
  by_cases hk : k < K₁
  · rw [← q63 k hk]; push_cast
    apply Finset.sum_congr rfl; intro i _
    by_cases h1 : i ≤ k
    · by_cases h2 : k - i = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  · simp only [not_lt] at hk
    rw [List.getD_eq_default _ _ (by omega)]
    have := q95 (k - e) (by omega)
    have e2 : k - e + e = k := by omega
    rw [e2] at this
    have e3 : ((0 : ℤ) : ℚ) = ((∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) *
        (a (k - i) : ℤ) : ℤ) : ℚ) := by rw [this]
    rw [e3]; push_cast
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [if_pos (by omega), if_neg (by omega)]

end GF

/-! ## Arrays read column by column -/

section Transpose
variable (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nb a b c d)]

def nbT (t s t' s' : ℕ) : Prop := nb s t s' t'

instance (t s t' s' : ℕ) : Decidable (nbT nb t s t' s') := by unfold nbT; infer_instance

def q40 (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ q86 dL (fun j => List.ofFn (fun i => A i j))

instance (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Decidable (q40 dL A) := by
  unfold q40 q86; split <;> infer_instance

def q94 {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Fin w → Fin n → Fin (m + 1) := fun i j =>
  ((univ : Finset (Fin w × Fin n)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

variable (w m) in
def ACT (dL : Bool) (n : ℕ) : ℕ :=
  ((univ.filter (fun A : Fin w → Fin n → Fin (m + 1) => q40 dL A)).image (q94 nb)).card

def tau {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Fin n → Ltr w m := fun t s => A s t

theorem q47 {n : ℕ} : Function.Injective (tau (w := w) (m := m) (n := n)) := by
  intro A B h; funext s t; exact congrFun (congrFun h t) s

theorem q35 {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) :
    q90 (nbT nb) (tau A) = tau (q94 nb A) := by
  funext t s
  simp only [q90, tau, q94, nbT]
  apply le_antisymm
  · apply Finset.le_inf; rintro ⟨i, j⟩ hp
    exact Finset.inf_le (b := (j, i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
  · apply Finset.le_inf; rintro ⟨j, i⟩ hp
    exact Finset.inf_le (b := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)

theorem q72 (dL : Bool) (n : ℕ) : ACT w m nb dL n = AC w m (nbT nb) dL true n := by
  unfold ACT AC
  rw [← Finset.card_image_of_injective _ q47, Finset.image_image]
  have h1 : (tau ∘ q94 nb : (Fin w → Fin n → Fin (m + 1)) → Fin n → Ltr w m) =
      q90 (nbT nb) ∘ tau := by funext A; exact (q35 nb A).symm
  rw [h1, ← Finset.image_image]
  congr 2
  ext W
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s t => W t s, ⟨h2, h1⟩, rfl⟩

end Transpose

end MinNbLib


namespace OMA.P_oeis_a219774

open OMA.S_oeis_a219774 MinNbLib Finset PowerSeries

theorem q96 (n : ℕ) : a n = AC 3 1 (nbT nb) true true n := by
  rw [← q72]
  unfold a ACT IsSorted minNb q40 q94
  rfl

theorem hnb : ∀ t s t' s', (nbT nb) t s t' s' ↔ (t' + 1 = t ∧ (nbT nb) 1 s 0 s') ∨
    (t' = t ∧ (nbT nb) 1 s 1 s') ∨ (t' = t + 1 ∧ (nbT nb) 1 s 2 s') := by
  intro t s t' s'
  unfold nbT nb
  have e1 : ∀ x : ℕ, (x = x + 1 + 1) = False := fun x => by simp; omega
  have e2 : ∀ x : ℕ, (x + 1 + 1 = x) = False := fun x => by simp; omega
  rcases (by omega : t' + 1 = t ∨ t' = t ∨ t' = t + 1 ∨ (t' ≠ t ∧ t' + 1 ≠ t ∧ t' ≠ t + 1)) with
    h | h | h | ⟨h1, h2, h3⟩
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · simp [h1, h2, h3]

/-- Configuration codes of the automaton states. -/
def stT : List (List ℕ) := [[1053, 1054, 1058, 1060, 1061], [858, 859, 860, 1037, 1041, 1062, 1063, 1067, 1069, 1070], [], [855, 862, 863, 1042], [1035, 1043], [1125, 1133], [756, 758, 759, 760, 762, 763, 764, 787, 789, 846, 850, 854, 855, 858, 859, 860, 862, 863, 990, 992, 996, 998, 1035, 1037, 1041, 1042, 1043, 1062, 1063, 1067, 1069, 1070, 1125, 1133], [783, 791, 855, 862, 863], [794, 796, 798, 1037, 1041], [792, 799, 800, 882, 890, 1042], [1044, 1052], [747, 749, 751, 753, 755, 756, 758, 759, 760, 762, 763, 764, 765, 769, 773, 783, 787, 789, 791, 792, 794, 796, 798, 799, 800, 801, 809, 846, 850, 854, 855, 858, 859, 860, 862, 863, 990, 992, 996, 998, 1035, 1037, 1041, 1042, 1043, 1044, 1052, 1062, 1063, 1067, 1069, 1070, 1125, 1133], [846, 850, 854, 882, 890], [783, 791, 792, 799, 800, 855, 862, 863, 882, 890, 1042], [1035, 1043, 1044, 1052], [794, 796, 798], [792, 799, 800, 801, 809, 882, 890], [747, 749, 751, 753, 755, 787, 789, 990, 992, 996, 998], [765, 769, 773], [783, 791], [794, 798, 1037, 1041], [796], [799, 1042], [792, 800, 801, 809, 1035, 1043], [882, 890], [765, 769, 773, 801, 809, 846, 850, 854, 882, 890], [765, 769, 773, 796], [783, 791, 792, 799, 800, 801, 809, 855, 862, 863, 882, 890, 1042], [792, 800, 801, 809, 1035, 1043, 1044, 1052], [801, 809, 1044, 1052, 1125, 1133], [792, 799, 800, 801, 809, 882, 890, 1042], [747, 749, 751, 753, 755, 787, 789], [794, 798], [799], [792, 800, 801, 809], [801, 809, 882, 890], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791, 801, 809, 990, 992, 996, 998, 1044, 1052], [765, 769, 773, 801, 809], [801, 809], [792, 800, 1035, 1043], [801, 809, 1044, 1052], [747, 749, 751, 753, 755, 765, 769, 773, 783, 787, 789, 791, 801, 809], [792, 800], [783, 791, 801, 809]]

/-- Transitions of the automaton, indexed by output letter code. -/
def nxT : List (List ℕ) := [[1, 2, 2, 2, 3, 2, 4, 5], [6, 2, 2, 2, 7, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2], [8, 2, 2, 2, 9, 2, 4, 2], [2, 2, 2, 2, 2, 2, 10, 2], [2, 2, 2, 2, 2, 2, 2, 5], [11, 12, 2, 2, 13, 2, 14, 5], [15, 2, 2, 2, 16, 2, 2, 2], [17, 2, 18, 2, 19, 2, 2, 2], [20, 2, 21, 2, 22, 2, 23, 24], [2, 2, 2, 2, 2, 2, 2, 10], [11, 25, 26, 2, 27, 2, 28, 29], [2, 12, 2, 2, 2, 2, 2, 24], [8, 2, 21, 2, 30, 2, 23, 24], [2, 2, 2, 2, 2, 2, 10, 10], [31, 2, 18, 2, 19, 2, 2, 2], [32, 2, 21, 2, 33, 2, 34, 35], [36, 2, 2, 2, 19, 2, 2, 2], [2, 37, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 38, 2, 2, 2], [17, 2, 2, 2, 19, 2, 2, 2], [2, 2, 18, 2, 2, 2, 2, 2], [20, 2, 21, 2, 22, 2, 39, 2], [2, 2, 2, 2, 2, 2, 40, 38], [2, 2, 2, 2, 2, 2, 2, 24], [2, 25, 2, 2, 2, 2, 2, 35], [2, 37, 18, 2, 2, 2, 2, 2], [8, 2, 21, 2, 30, 2, 23, 35], [2, 2, 2, 2, 2, 2, 40, 40], [2, 2, 2, 2, 2, 2, 2, 29], [20, 2, 21, 2, 22, 2, 23, 35], [41, 2, 2, 2, 19, 2, 2, 2], [31, 2, 2, 2, 19, 2, 2, 2], [32, 2, 21, 2, 33, 2, 42, 2], [2, 2, 2, 2, 2, 2, 38, 38], [2, 2, 2, 2, 2, 2, 2, 35], [36, 37, 2, 2, 43, 2, 2, 40], [2, 37, 2, 2, 2, 2, 2, 38], [2, 2, 2, 2, 2, 2, 2, 38], [2, 2, 2, 2, 2, 2, 40, 2], [2, 2, 2, 2, 2, 2, 2, 40], [41, 37, 2, 2, 43, 2, 2, 38], [2, 2, 2, 2, 2, 2, 38, 2], [2, 2, 2, 2, 38, 2, 2, 38]]

/-- State count vectors for lengths 0 to 11. -/
def q82 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 4, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 57, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 494, 0, 0, 2, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4055, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 1, 2, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0], [0, 0, 32692, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 2, 5, 5, 2, 4, 2, 2, 4, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0, 4, 2, 5, 9, 1, 6, 1, 1, 1], [0, 0, 262016, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 3, 6, 7, 3, 5, 3, 2, 5, 3, 1, 1, 1, 3, 1, 1, 1, 1, 0, 8, 4, 14, 25, 2, 13, 2, 1, 3], [0, 0, 2096946, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 4, 7, 9, 4, 6, 4, 2, 6, 4, 1, 1, 1, 4, 1, 1, 1, 1, 0, 13, 7, 27, 57, 3, 23, 3, 1, 6], [0, 0, 16776898, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 5, 8, 11, 5, 7, 5, 2, 7, 5, 1, 1, 1, 5, 1, 1, 1, 1, 0, 19, 11, 45, 111, 4, 37, 4, 1, 10], [0, 0, 134217255, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 6, 9, 13, 6, 8, 6, 2, 8, 6, 1, 1, 1, 6, 1, 1, 1, 1, 0, 26, 16, 69, 194, 5, 56, 5, 1, 15], [0, 0, 1073741143, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 7, 10, 15, 7, 9, 7, 2, 9, 7, 1, 1, 1, 7, 1, 1, 1, 1, 0, 34, 22, 100, 314, 6, 81, 6, 1, 21], [0, 0, 8589933639, 0, 0, 2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 0, 8, 11, 17, 8, 10, 8, 2, 10, 8, 1, 1, 1, 8, 1, 1, 1, 1, 0, 43, 29, 139, 480, 7, 113, 7, 1, 28]]

theorem hT : q58 3 1 (nbT nb) true true stT nxT 44 = true := by decide +kernel

theorem hL : q21 3 1 stT nxT 44 = true := by decide +kernel

theorem hV : q61 3 1 nxT 44 q82 = true := by decide +kernel

theorem hU : q65 stT 44 q82 5 5 = true := by decide +kernel

theorem hv : ∀ k < 10, a k = [1, 4, 6, 14, 33, 65, 114, 189, 298, 450].getD k 0 := by
  intro k hk
  rw [q96, q56 hnb hT q82 hV k (by simp [q82]; omega)]
  interval_cases k <;> decide +kernel

theorem q95 (n : ℕ) (hn : 5 ≤ n) :
    ∑ i ∈ range (5 + 1), (-1) ^ i * ((5 : ℕ).choose i : ℤ) * (a (n + 5 - i) : ℤ) = 0 := by
  have := q18 hnb hT hL q82 hV 5 5 hU n hn
  simpa only [q96] using this

theorem q63 : ∀ k < 10, (∑ i ∈ range (5 + 1), if i ≤ k then (-1) ^ i * ((5 : ℕ).choose i : ℤ) *
    (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = ([0, 4, -14, 24, -17, 0, 5, 3, -6, 2] : List ℤ).getD k 0 := by
  intro k hk
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose, hv]

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
    X * (4 - 14 * X + 24 * X ^ 2 - 17 * X ^ 3 + 5 * X ^ 5 + 3 * X ^ 6 - 6 * X ^ 7 + 2 * X ^ 8) := by
  rw [q49 a 5 5 10 [0, 4, -14, 24, -17, 0, 5, 3, -6, 2] q95 (by norm_num) (by norm_num) (by norm_num) q63]
  simp [Finset.sum_range_succ]
  ring

theorem rec (n : ℕ) (hn : 9 < n) : (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  by_cases h : 10 ≤ n
  · have := q95 (n - 5) (by omega)
    have e0 : n - 5 + 5 = n := by omega
    simp only [e0] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num [Nat.choose] at this
    linarith
  · omega

end OMA.P_oeis_a219774

theorem OMA.solution : type_of% @OMA.S_oeis_a219774.main :=
  ⟨OMA.P_oeis_a219774.gf, OMA.P_oeis_a219774.rec⟩
