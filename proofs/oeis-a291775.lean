import OMAStatements.S_oeis_a291775
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CarpetCoordinates
open OMA.S_oeis_a291775

def side (n : ℕ) : ℤ := 3 ^ n

@[simp] theorem q117 : side 0 = 1 := by simp [side]

theorem q3 (n : ℕ) : side (n+1) = 3 * side n := by
  simp [side, pow_succ, mul_comm]

theorem q24 (n : ℕ) : 0 < side n := by
  induction n with
  | zero => simp
  | succ n ih => rw [q3]; omega

theorem q2 {x y : ℤ} :
    (x,y) ∈ offsets ↔ 0 ≤ x ∧ x < 3 ∧ 0 ≤ y ∧ y < 3 ∧ (x ≠ 1 ∨ y ≠ 1) := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem q98 {o : Cell} (ho : o ∈ offsets) :
    o = (0,0) ∨ o = (1,0) ∨ o = (2,0) ∨ o = (2,1) ∨
      o = (2,2) ∨ o = (1,2) ∨ o = (0,2) ∨ o = (0,1) := by
  simpa only [offsets, Finset.mem_insert, Finset.mem_singleton] using ho

theorem q9 {n : ℕ} {p o : Cell} (hp : p ∈ cells n) (ho : o ∈ offsets) :
    refineCell (p,o) ∈ cells (n+1) := by
  exact Finset.mem_image.mpr ⟨(p,o), Finset.mem_product.mpr ⟨hp,ho⟩, rfl⟩

theorem q17 {n : ℕ} {q : Cell} (hq : q ∈ cells (n+1)) :
    ∃ p ∈ cells n, ∃ o ∈ offsets, q = refineCell (p,o) := by
  obtain ⟨⟨p,o⟩, hpo, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp,ho⟩ := Finset.mem_product.mp hpo
  exact ⟨p,hp,o,ho,rfl⟩

theorem q18 {p o : Cell} (ho : o ∈ offsets) :
    ((refineCell (p,o)).1 / 3, (refineCell (p,o)).2 / 3) = p ∧
      ((refineCell (p,o)).1 % 3, (refineCell (p,o)).2 % 3) = o := by
  rcases p with ⟨x,y⟩
  rcases o with ⟨u,v⟩
  have hb := q2.mp ho
  simp only [refineCell, Prod.mk.injEq]
  omega

theorem q5 {n : ℕ} {q : Cell} :
    q ∈ cells (n+1) ↔
      (q.1 / 3, q.2 / 3) ∈ cells n ∧ (q.1 % 3, q.2 % 3) ∈ offsets := by
  constructor
  · intro hq
    obtain ⟨p,hp,o,ho,rfl⟩ := q17 hq
    obtain ⟨hp',ho'⟩ := q18 ho (p := p)
    rw [hp',ho']
    exact ⟨hp,ho⟩
  · rintro ⟨hp,ho⟩
    have hq : refineCell ((q.1 / 3, q.2 / 3), (q.1 % 3, q.2 % 3)) = q := by
      obtain ⟨x,y⟩ := q
      simp only [refineCell, Prod.mk.injEq]
      omega
    exact hq ▸ q9 hp ho

theorem mem_refine {n : ℕ} {p o : Cell} (ho : o ∈ offsets) :
    refineCell (p,o) ∈ cells (n+1) ↔ p ∈ cells n := by
  rw [q5, (q18 ho).1, (q18 ho).2]
  simp [ho]

theorem q7 {p q : Cell × Cell} (hp : p.2 ∈ offsets)
    (hq : q.2 ∈ offsets) (he : refineCell p = refineCell q) : p = q := by
  obtain ⟨p,o⟩ := p
  obtain ⟨q,u⟩ := q
  obtain ⟨ha₁,ha₂⟩ := q18 hp (p := p)
  obtain ⟨hb₁,hb₂⟩ := q18 hq (p := q)
  rw [he, hb₁] at ha₁
  rw [he, hb₂] at ha₂
  exact Prod.ext ha₁.symm ha₂.symm

theorem q86 (n : ℕ) : (cells n).card = 8 ^ n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    have hi : Set.InjOn refineCell ↑(cells n ×ˢ offsets) := by
      intro p hp q hq he
      exact q7 (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
        (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2 he
    have ho : offsets.card = 8 := by decide
    rw [cells, Finset.card_image_of_injOn hi, Finset.card_product, ih, ho, pow_succ]

theorem q22 {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    0 ≤ p.1 ∧ p.1 < side n ∧ 0 ≤ p.2 ∧ p.2 < side n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    subst p
    simp
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := q17 hp
    have h := ih hparent
    have ho' := q2.mp ho
    rw [q3]
    simp only [refineCell] at h ⊢
    omega

theorem q13 {n : ℕ} {p : Cell}
    (hx0 : 0 ≤ p.1) (hx1 : p.1 < side n)
    (hy0 : 0 ≤ p.2) (hy1 : p.2 < side n)
    (hb : p.1 = 0 ∨ p.1 = side n - 1 ∨ p.2 = 0 ∨ p.2 = side n - 1) :
    p ∈ cells n := by
  induction n generalizing p with
  | zero =>
    rcases p with ⟨x,y⟩
    simp only [q117] at hx1 hy1
    have h : (x,y) = (0,0) := by
      simp only [Prod.mk.injEq]
      dsimp at hx0 hx1 hy0 hy1
      omega
    rw [h]
    simp [cells]
  | succ n ih =>
    rcases p with ⟨x,y⟩
    rw [q3] at hx1 hy1 hb
    rw [q5, q2]
    dsimp at hx0 hx1 hy0 hy1 hb ⊢
    refine ⟨ih (p := (x / 3, y / 3)) ?_ ?_ ?_ ?_ ?_, ?_⟩ <;> (try dsimp) <;> omega

theorem q43 {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (p.2,p.1) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h,cells]
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := q17 hp
    have hb := q2.mp ho
    exact q9 (ih hparent) (q2.mpr (by omega) : (v,u) ∈ offsets)

theorem q12 {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (side n - 1 - p.1,p.2) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h,cells]
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hparent, ⟨u,v⟩, ho, rfl⟩ := q17 hp
    have hb := q2.mp ho
    have ho' : (2-u,v) ∈ offsets := q2.mpr (by omega)
    have he : refineCell ((side n-1-x,y),(2-u,v)) =
        (side (n+1)-1-(refineCell ((x,y),(u,v))).1,(refineCell ((x,y),(u,v))).2) := by
      simp only [refineCell, q3, Prod.mk.injEq, and_true]
      omega
    rw [← he]
    exact q9 (ih hparent) ho'

theorem q19 {n : ℕ} {p : Cell} (hp : p ∈ cells n) :
    (p.1,side n - 1 - p.2) ∈ cells n :=
  q43 (q12 (q43 hp))

theorem q87 {n : ℕ} {p : Cell} (hp : p ∈ cells n)
    (hne : p ≠ (side n-1,side n-1)) :
    (p.1+1,p.2) ∈ cells n ∨ (p.1,p.2+1) ∈ cells n := by
  induction n generalizing p with
  | zero =>
    have h : p = (0,0) := by simpa [cells] using hp
    simp [h] at hne
  | succ n ih =>
    obtain ⟨⟨x,y⟩, hxy, ⟨u,v⟩, huv, rfl⟩ := q17 hp
    by_cases h : (u,v) = ((2,2) : Cell)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hu,hv⟩ := h
      subst u
      subst v
      have hne' : (x,y) ≠ (side n-1,side n-1) := by
        rintro he
        apply hne
        rw [he, q3]
        simp only [refineCell, Prod.mk.injEq]
        omega
      rcases ih hxy hne' with hR | hU
      · left
        have he : refineCell ((x+1,y),(0,2)) =
            ((refineCell ((x,y),(2,2))).1+1,(refineCell ((x,y),(2,2))).2) := by
          simp only [refineCell, Prod.mk.injEq, and_true]
          omega
        rw [← he]
        exact q9 hR (by decide)
      · right
        have he : refineCell ((x,y+1),(2,0)) =
            ((refineCell ((x,y),(2,2))).1,(refineCell ((x,y),(2,2))).2+1) := by
          simp only [refineCell, Prod.mk.injEq, true_and]
          omega
        rw [← he]
        exact q9 hU (by decide)
    · have hlocal : (u+1,v) ∈ offsets ∨ (u,v+1) ∈ offsets := by
        simp only [Prod.mk.injEq] at h
        rw [q2, q2]
        have hb := q2.mp huv
        omega
      rcases hlocal with hR | hU
      · left
        have he : refineCell ((x,y),(u+1,v)) =
            ((refineCell ((x,y),(u,v))).1+1,(refineCell ((x,y),(u,v))).2) := by
          simp only [refineCell, Prod.mk.injEq, and_true]
          omega
        rw [← he]
        exact q9 hxy hR
      · right
        have he : refineCell ((x,y),(u,v+1)) =
            ((refineCell ((x,y),(u,v))).1,(refineCell ((x,y),(u,v))).2+1) := by
          simp only [refineCell, Prod.mk.injEq, true_and]
          omega
        rw [← he]
        exact q9 hxy hU

theorem q111 {n : ℕ} {p : Cell} (hp : p ∈ cells n) (hsw : p ≠ (0,0)) :
    (p.1-1,p.2) ∈ cells n ∨ (p.1,p.2-1) ∈ cells n := by
  let t := side n-1
  have hq : (t-p.1,t-p.2) ∈ cells n := q19 (q12 hp)
  have hn : ((t-p.1,t-p.2) : Cell) ≠ (t,t) := by
    intro h
    apply hsw
    rcases p with ⟨x,y⟩
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rcases q87 hq hn with hR | hU
  · left
    have he : (t-(t-p.1+1),t-(t-p.2)) = (p.1-1,p.2) := by
      simp only [Prod.mk.injEq]
      omega
    rw [← he]
    exact q19 (q12 hR)
  · right
    have he : (t-(t-p.1),t-(t-p.2+1)) = (p.1,p.2-1) := by
      simp only [Prod.mk.injEq]
      omega
    rw [← he]
    exact q19 (q12 hU)

theorem q92 {p q : Cell} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at h ⊢
  omega

theorem q6 {p q : Cell} : adjacent p q ↔
    q = (p.1+1,p.2) ∨ q = (p.1-1,p.2) ∨
      q = (p.1,p.2+1) ∨ q = (p.1,p.2-1) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [adjacent, Prod.mk.injEq]
  omega

end CarpetCoordinates

namespace CarpetCount
open OMA.S_oeis_a291775 Finset

def q28 (p : Cell) : Finset Cell :=
  {p, (p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)}

theorem q16 {p q : Cell} : q ∈ q28 p ↔ p = q ∨ adjacent p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [q28, mem_insert, mem_singleton, Prod.mk.injEq, adjacent]
  omega

theorem q112 {p q : Cell} : q ∈ q28 p ↔ p ∈ q28 q := by
  rw [q16, q16]
  unfold adjacent
  grind

def q29 (p : Cell) : Prop :=
  (p.1%3 = 1 ∧ p.2%3 ≠ 1) ∨ (p.1%3 ≠ 1 ∧ p.2%3 = 1)

instance (p : Cell) : Decidable (q29 p) := by unfold q29; infer_instance

def q20 (n : ℕ) : Finset Cell := (cells n).filter q29
def q60 (D : Finset Cell) (p : Cell) : ℕ := (D ∩ q28 p).card
def cap (n : ℕ) (p : Cell) : ℕ := (q20 n ∩ q28 p).card
def q4 (n : ℕ) (D : Finset Cell) (p : Cell) : ℕ :=
  (if p ∈ D then 2 - cap n p else 0) + (if p ∈ q20 n then q60 D p - 1 else 0)

theorem q57 (n : ℕ) : q20 n ⊆ cells n := filter_subset _ _

theorem q118 {n : ℕ} {D : Finset Cell} (hd : dominates n D)
    {p : Cell} (hp : p ∈ cells n) : 0 < q60 D p := by
  obtain ⟨q, hq, h⟩ := hd p hp
  exact card_pos.mpr ⟨q, mem_inter.mpr ⟨hq, q16.mpr h⟩⟩

theorem q119 (n : ℕ) (D : Finset Cell) :
    ∑ p ∈ D, cap n p = ∑ q ∈ q20 n, q60 D q := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := D) (t := q20 n) (fun p q : Cell => q ∈ q28 p)
  convert h using 1
  · apply sum_congr rfl
    intro p _
    unfold cap
    congr 1
  · apply sum_congr rfl
    intro q _
    unfold q60
    congr 1
    ext p
    simp [q112 (p := p) (q := q)]

private def q88 (x : ℤ) : ℤ := if x%3 = 0 then 1 else -1
private def q61 (p : Cell) : Cell × Cell :=
  if p.1%3 = 1 then (p, (p.1,p.2-q88 p.2))
  else if p.2%3 = 1 then (p, (p.1-q88 p.1,p.2))
  else ((p.1+q88 p.1,p.2), (p.1,p.2+q88 p.2))

theorem q64 (n : ℕ) (p : Cell) (h : p.1%3 ≠ 1 ∨ p.2%3 ≠ 1) :
    cap n p ≤ 2 := by
  let t := q61 p
  have hs : q20 n ∩ q28 p ⊆ ({t.1,t.2} : Finset Cell) := by
    intro q hq
    obtain ⟨hq, hnear⟩ := mem_inter.mp hq
    have hport := (mem_filter.mp hq).2
    have hh := q16.mp hnear
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    simp only [q29] at hport
    simp only [adjacent, Prod.mk.injEq] at hh
    simp only [mem_insert, mem_singleton, t, q61, q88]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  exact (card_le_card hs).trans (card_le_two)

theorem q81 {n : ℕ} {p : Cell} (hp : p ∈ cells (n+1)) :
    p.1%3 ≠ 1 ∨ p.2%3 ≠ 1 := by
  obtain ⟨⟨⟨x,y⟩,o⟩, h, rfl⟩ := mem_image.mp hp
  have ho := (mem_product.mp h).2
  simp only [offsets, mem_insert, mem_singleton] at ho
  rcases ho with h|h|h|h|h|h|h|h <;> subst o <;> simp [refineCell]

theorem q126 {n : ℕ} {p : Cell} (hp : p ∈ cells (n+1)) : cap (n+1) p ≤ 2 :=
  q64 _ _ (q81 hp)

theorem q127 (n : ℕ) (D : Finset Cell) (hs : D ⊆ cells (n+1)) (hd : dominates (n+1) D) :
    (∑ p ∈ cells (n+1), q4 (n+1) D p) + (q20 (n+1)).card = 2*D.card := by
  have h₁ : (∑ p ∈ D, (2 - cap (n+1) p)) + (∑ p ∈ D, cap (n+1) p) = 2*D.card := by
    rw [← sum_add_distrib]
    trans ∑ _p ∈ D, 2
    · exact sum_congr rfl (fun p hp => Nat.sub_add_cancel (q126 (hs hp)))
    · simp [Nat.mul_comm]
  have h₂ : (∑ p ∈ q20 (n+1), (q60 D p - 1)) + (q20 (n+1)).card =
      ∑ p ∈ q20 (n+1), q60 D p := by
    conv_lhs => rhs; rw [card_eq_sum_ones]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p hp => Nat.sub_add_cancel (q118 hd (q57 _ hp)))
  have h₃ := q119 (n+1) D
  simp only [q4, sum_add_distrib, ← sum_filter]
  have heq (s : Finset Cell) (hs' : s ⊆ cells (n+1)) :
      ((cells (n+1)).filter (· ∈ s)) = s := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs' h,h⟩⟩
  rw [heq D hs, heq _ (q57 _)]
  omega

end CarpetCount

namespace CarpetUpper
open OMA.S_oeis_a291775 CarpetCoordinates

private def q26 : Finset Cell := {(0,2),(2,0)}

private theorem q44 : q26 ⊆ offsets := by decide

private def core (m : ℕ) : Finset Cell := ((cells m) ×ˢ q26).image refineCell

private def q62 (m : ℕ) : Finset Cell := {(0,0),(side (m+1)-1,side (m+1)-1)}

private def q48 (m : ℕ) : Finset Cell := core m ∪ q62 m

private theorem q124 {m : ℕ} {p o : Cell} (hp : p ∈ cells m) (ho : o ∈ q26) :
    refineCell (p,o) ∈ core m :=
  Finset.mem_image.mpr ⟨(p,o),Finset.mem_product.mpr ⟨hp,ho⟩,rfl⟩

private theorem q77 (m : ℕ) : core m ⊆ cells (m+1) := by
  intro q hq
  obtain ⟨⟨p,o⟩, h, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp,ho⟩ := Finset.mem_product.mp h
  exact q9 hp (q44 ho)

private theorem q38 {m : ℕ} {p : Cell} (hp : p ∈ core m) :
    (p.1+p.2) % 3 = 2 := by
  obtain ⟨⟨⟨x,y⟩,o⟩,h,rfl⟩ := Finset.mem_image.mp hp
  have ho := (Finset.mem_product.mp h).2
  simp only [q26, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl <;> simp only [refineCell] <;> omega

private theorem q33 {m : ℕ} {p : Cell} (hp : p ∈ q62 m) :
    p = (0,0) ∨ p = (side (m+1)-1,side (m+1)-1) := by
  simpa only [q62, Finset.mem_insert, Finset.mem_singleton] using hp

private theorem q99 (m : ℕ) : q62 m ⊆ cells (m+1) := by
  intro p hp
  have hs := q24 (m+1)
  rcases q33 hp with rfl | rfl
  · exact q13 (by simp) (by simpa using hs) (by simp) (by simpa using hs)
      (Or.inl rfl)
  · exact q13 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (Or.inr (Or.inl rfl))

private theorem q93 (m : ℕ) : q48 m ⊆ cells (m+1) :=
  Finset.union_subset (q77 m) (q99 m)

private theorem q120 (m : ℕ) : (core m).card = 2 * 8^m := by
  have hi : Set.InjOn refineCell ↑(cells m ×ˢ q26) := by
    intro p hp q hq he
    apply q7 _ _ he
    · exact q44 (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    · exact q44 (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
  have hc : q26.card = 2 := by decide
  rw [core, Finset.card_image_of_injOn hi, Finset.card_product, q86, hc, Nat.mul_comm]

private theorem q113 (m : ℕ) : (q62 m).card = 2 := by
  have hs := q24 m
  have he : ((0,0) : Cell) ≠ (side (m+1)-1,side (m+1)-1) := by
    intro heq
    have hx := congrArg (fun p : Cell => p.1) heq
    simp only [q3] at hx
    omega
  simp [q62,he]

private theorem q58 (m : ℕ) : Disjoint (core m) (q62 m) := by
  rw [Finset.disjoint_left]
  intro p hp he
  have hmod := q38 hp
  rcases q33 he with rfl | rfl <;> simp only [q3] at hmod <;> omega

private theorem q107 (m : ℕ) : (q48 m).card = 2 * 8^m + 2 := by
  rw [q48, Finset.card_union_of_disjoint (q58 m), q120, q113]

private theorem q47 {m : ℕ} {p q : Cell}
    (hp : p ∈ q62 m) (hq : q ∈ core m) : ¬ adjacent p q := by
  have hmod := q38 hq
  have hq' := q22 (q77 m hq)
  intro h
  rcases q33 hp with rfl | rfl
  · simp only [adjacent] at h
    omega
  · simp only [adjacent, q3] at h hq'
    omega

private theorem q65 (m : ℕ) : independent (q48 m) := by
  intro p hp q hq h
  rcases Finset.mem_union.mp hp with hp' | hp'
  · rcases Finset.mem_union.mp hq with hq' | hq'
    · have hpmod := q38 hp'
      have hqmod := q38 hq'
      unfold adjacent at h
      omega
    · exact q47 hq' hp' (q92 h)
  · rcases Finset.mem_union.mp hq with hq' | hq'
    · exact q47 hp' hq' h
    · have hs := q24 m
      rcases q33 hp' with rfl | rfl <;> rcases q33 hq' with rfl | rfl <;>
        simp only [adjacent, q3] at h <;> omega

private theorem q21 {m : ℕ} {p o : Cell} (hp : p ∈ cells m) (ho : o ∈ q26) :
    refineCell (p,o) ∈ q48 m :=
  Finset.mem_union_left _ (q124 hp ho)

private theorem q39 {m : ℕ} {p o c : Cell}
    (hp : p ∈ cells m) (hc : c ∈ q26) (hoc : adjacent o c) :
    ∃ q ∈ q48 m, refineCell (p,o) = q ∨ adjacent (refineCell (p,o)) q := by
  refine ⟨refineCell (p,c),q21 hp hc,Or.inr ?_⟩
  simp only [adjacent, refineCell] at hoc ⊢
  omega

private theorem q100 {m : ℕ} {x y : ℤ} (hp : (x,y) ∈ cells m) :
    ∃ q ∈ q48 m, refineCell ((x,y),(2,2)) = q ∨ adjacent (refineCell ((x,y),(2,2))) q := by
  by_cases he : ((x,y) : Cell) = (side m-1,side m-1)
  · have h : refineCell ((x,y),(2,2)) = (side (m+1)-1,side (m+1)-1) := by
      rw [he, q3]
      simp only [refineCell, Prod.mk.injEq]
      omega
    refine ⟨_, Finset.mem_union_right _ ?_, Or.inl h⟩
    simp [q62]
  · rcases q87 hp he with hR | hU
    · refine ⟨refineCell ((x+1,y),(0,2)),q21 hR (by decide),Or.inr ?_⟩
      refine q6.mpr (Or.inl ?_)
      simp only [refineCell, Prod.mk.injEq, and_true]
      omega
    · refine ⟨refineCell ((x,y+1),(2,0)),q21 hU (by decide),Or.inr ?_⟩
      refine q6.mpr (Or.inr (Or.inr (Or.inl ?_)))
      simp only [refineCell, Prod.mk.injEq, true_and]
      omega

private theorem q101 {m : ℕ} {x y : ℤ} (hp : (x,y) ∈ cells m) :
    ∃ q ∈ q48 m, refineCell ((x,y),(0,0)) = q ∨ adjacent (refineCell ((x,y),(0,0))) q := by
  by_cases he : ((x,y) : Cell) = (0,0)
  · have h : refineCell ((x,y),(0,0)) = (0,0) := by rw [he]; decide
    refine ⟨_, Finset.mem_union_right _ ?_, Or.inl h⟩
    simp [q62]
  · rcases q111 hp he with hL | hD
    · refine ⟨refineCell ((x-1,y),(2,0)),q21 hL (by decide),Or.inr ?_⟩
      refine q6.mpr (Or.inr (Or.inl ?_))
      simp only [refineCell, Prod.mk.injEq, and_true]
      omega
    · refine ⟨refineCell ((x,y-1),(0,2)),q21 hD (by decide),Or.inr ?_⟩
      refine q6.mpr (Or.inr (Or.inr (Or.inr ?_)))
      simp only [refineCell, Prod.mk.injEq, true_and]
      omega

private theorem q75 (m : ℕ) : dominates (m+1) (q48 m) := by
  intro q hq
  obtain ⟨⟨x,y⟩, hp, o, ho, rfl⟩ := q17 hq
  rcases q98 ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q101 hp
  · exact q39 hp (c := (2,0)) (by decide) (by unfold adjacent; decide)
  · exact ⟨_,q21 hp (by decide),Or.inl rfl⟩
  · exact q39 hp (c := (2,0)) (by decide) (by unfold adjacent; decide)
  · exact q100 hp
  · exact q39 hp (c := (0,2)) (by decide) (by unfold adjacent; decide)
  · exact ⟨_,q21 hp (by decide),Or.inl rfl⟩
  · exact q39 hp (c := (0,2)) (by decide) (by unfold adjacent; decide)

/-- The two selected q26 per block, together with two q26 on the outside square. -/
theorem q40 (m : ℕ) :
    ∃ D : Finset Cell, D ⊆ cells (m+1) ∧ dominates (m+1) D ∧ independent D ∧
      D.card = 2 * 8^m + 2 :=
  ⟨q48 m,q93 m,q75 m,q65 m,q107 m⟩

theorem q102 (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : Finset Cell, D ⊆ cells n ∧ dominates n D ∧ independent D ∧
      D.card = 2^(3*n-2)+2 := by
  cases n with
  | zero => omega
  | succ m =>
    have he : 3*(m+1)-2 = 3*m+1 := by omega
    have h8 : (8:ℕ)^m = 2^(3*m) := by rw [pow_mul]; rfl
    have h := q40 m
    rwa [he, pow_succ, Nat.mul_comm _ 2, ← h8]

end CarpetUpper

namespace CarpetSymmetry
open OMA.S_oeis_a291775 CarpetCoordinates

private theorem q10 {f : Cell → Cell} (hf : Function.Involutive f)
    {D : Finset Cell} {p : Cell} : p ∈ D.image f ↔ f p ∈ D := by
  constructor
  · rintro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    rw [hf q]
    exact hq
  · intro h
    exact Finset.mem_image.mpr ⟨f p,h,hf p⟩

private theorem q34 {n : ℕ} {D : Finset Cell} {f : Cell → Cell}
    (hf : Function.Involutive f)
    (hcell : ∀ {p : Cell}, p ∈ cells n → f p ∈ cells n)
    (hadj : ∀ {p q : Cell}, adjacent p q → adjacent (f p) (f q))
    (hD : D ⊆ cells n) (hd : dominates n D) :
    D.image f ⊆ cells n ∧ dominates n (D.image f) ∧ (D.image f).card = D.card := by
  refine ⟨?_, ?_, Finset.card_image_of_injective _ hf.injective⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hcell (hD hq)
  · intro p hp
    obtain ⟨q,hq,hcover⟩ := hd (f p) (hcell hp)
    refine ⟨f q, Finset.mem_image_of_mem _ hq, ?_⟩
    rcases hcover with he | ha
    · exact Or.inl ((hf p).symm.trans (congrArg f he))
    · exact Or.inr (by simpa only [hf p] using hadj ha)

private def q11 (n : ℕ) (x y : ℤ) (p : Cell) : Cell :=
  (if x = 0 then p.1 else side n-1-p.1, if y = 0 then p.2 else side n-1-p.2)

private theorem q59 (n : ℕ) (x y : ℤ) : Function.Involutive (q11 n x y) := by
  rintro ⟨u,v⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [q11, hx, hy]

private theorem q89 {n : ℕ} (x y : ℤ) {p : Cell} (hp : p ∈ cells n) :
    q11 n x y p ∈ cells n := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simpa only [q11, hx, hy, if_true, Prod.eta] using hp
    · simpa only [q11, hx, hy, if_true, if_false] using q19 hp
  · by_cases hy : y = 0
    · simpa only [q11, hx, hy, if_false, if_true] using q12 hp
    · simpa only [q11, hx, hy, if_false] using q19 (q12 hp)

private theorem q68 {n : ℕ} (x y : ℤ) {p q : Cell} (hp : adjacent p q) :
    adjacent (q11 n x y p) (q11 n x y q) := by
  rcases p with ⟨u,v⟩
  rcases q with ⟨r,s⟩
  simp only [adjacent] at hp
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [q11, hx, hy, adjacent] <;> omega

private theorem q82 {n : ℕ} {x y : ℤ}
    (hx : x=0 ∨ x=side n-1) (hy : y=0 ∨ y=side n-1) :
    q11 n x y (0,0) = (x,y) := by
  by_cases h₁ : x=0 <;> by_cases h₂ : y=0 <;>
    simp [q11, h₁, h₂] <;> omega

private def swap (p : Cell) : Cell := (p.2,p.1)

private theorem q35 : Function.Involutive swap := fun _ => rfl

private theorem q94 {p q : Cell} (h : adjacent p q) : adjacent (swap p) (swap q) := by
  simpa only [adjacent, swap, or_comm] using h

private theorem q83 {n : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells n) (hd : dominates n D) (hmiss : ((0,0) : Cell) ∉ D) :
    ((1,0) : Cell) ∈ D ∨ ((0,1) : Cell) ∈ D := by
  have hs := q24 n
  have hzero : ((0,0) : Cell) ∈ cells n :=
    q13 (by simp) (by simpa using hs) (by simp) (by simpa using hs) (Or.inl rfl)
  obtain ⟨q,hq,he | ha⟩ := hd (0,0) hzero
  · exact (hmiss (he.symm ▸ hq)).elim
  · have hb := q22 (hD hq)
    rcases q6.mp ha with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using hq)
    · exact (by omega : False).elim
    · exact Or.inr (by simpa using hq)
    · exact (by omega : False).elim

/-- Arrange an omitted outside corner at the origin and a selected neighbor on the bottom edge. -/
theorem q49 {n : ℕ} {D : Finset Cell} {x y : ℤ}
    (hD : D ⊆ cells n) (hd : dominates n D)
    (hx : x=0 ∨ x=side n-1) (hy : y=0 ∨ y=side n-1) (hmiss : (x,y) ∉ D) :
    ∃ E : Finset Cell, E ⊆ cells n ∧ dominates n E ∧ E.card = D.card ∧
      ((0,0) : Cell) ∉ E ∧ ((1,0) : Cell) ∈ E := by
  let f := q11 n x y
  let F := D.image f
  have hf := q59 n x y
  obtain ⟨hF,hFd,hFc⟩ :=
    q34 hf (q89 x y) (q68 x y) hD hd
  have hFmiss : ((0,0) : Cell) ∉ F := by
    intro hp
    have hp' := (q10 hf).mp hp
    rw [q82 hx hy] at hp'
    exact hmiss hp'
  rcases q83 hF hFd hFmiss with h1 | h2
  · exact ⟨F,hF,hFd,hFc,hFmiss,h1⟩
  · obtain ⟨hE,hEd,hEc⟩ := q34 q35 q43 q94 hF hFd
    exact ⟨F.image swap,hE,hEd,hEc.trans hFc,
      fun hp => hFmiss ((q10 q35).mp hp),
      (q10 q35).mpr h2⟩

end CarpetSymmetry

namespace CarpetLocal
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount Finset

private def q55 : Finset Cell := offsets.filter q29

theorem q114 (n : ℕ) : (q20 (n+1)).card = 4*8^n := by
  have him : q20 (n+1) = ((cells n) ×ˢ q55).image refineCell := by
    ext q
    constructor
    · intro hq
      obtain ⟨hc,hp⟩ := mem_filter.mp hq
      obtain ⟨p,hp',o,ho,rfl⟩ := q17 hc
      refine mem_image.mpr ⟨(p,o),mem_product.mpr ⟨hp',mem_filter.mpr ⟨ho,?_⟩⟩,rfl⟩
      simpa [q29, refineCell] using hp
    · intro hq
      obtain ⟨⟨p,o⟩,h,rfl⟩ := mem_image.mp hq
      obtain ⟨hp,ho⟩ := mem_product.mp h
      obtain ⟨ho,hpo⟩ := mem_filter.mp ho
      exact mem_filter.mpr ⟨q9 hp ho,by simpa [q29,refineCell] using hpo⟩
  have hi : Set.InjOn refineCell ↑(cells n ×ˢ q55) := by
    intro a ha b hb he
    exact q7 (mem_filter.mp (mem_product.mp ha).2).1
      (mem_filter.mp (mem_product.mp hb).2).1 he
  have hc : q55.card = 4 := by decide
  rw [him,card_image_of_injOn hi,card_product,q86,hc,Nat.mul_comm]

theorem q125 (n : ℕ) : ((0,0) : Cell) ∈ cells n :=
  q13 (by decide) (q24 _) (by decide) (q24 _) (Or.inl rfl)

/-- Every larger carpet has exactly the same lower-left 9-by-9 corner. -/
theorem q41 (n : ℕ) (p : Cell) (hx : p.1 < 9) (hy : p.2 < 9) :
    p ∈ cells (n+2) ↔ p ∈ cells 2 := by
  by_cases hn : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rw [q5, q5 (n := 1), q5 (n := n), q5 (n := 0)]
    have h₁ : p.1 / 3 / 3 = 0 := by omega
    have h₂ : p.2 / 3 / 3 = 0 := by omega
    simp [h₁,h₂,q125]
  · constructor <;> intro h <;> obtain ⟨hx,_,hy,_⟩ := q22 h <;> omega

def q53 (n : ℕ) : Finset Cell := (cells n).filter (fun p => p.2 ≤ 3)

theorem q54 {n : ℕ} {D : Finset Cell} {p q : Cell}
    (hp : p ∈ q53 n) (hq : q ∈ q53 n) (hne : p ≠ q)
    (hwp : 0 < q4 n D p) (hwq : 0 < q4 n D q) :
    2 ≤ ∑ u ∈ q53 n, q4 n D u := by
  have hs : ({p,q} : Finset Cell) ⊆ q53 n := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hp
    · exact (mem_singleton.mp h) ▸ hq
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := q4 n D) (by intros; omega)
  rw [sum_pair hne] at h
  omega

theorem q90 {p q : Cell} (hp : p.1 < 8 ∧ p.2 < 8) (hq : q ∈ q28 p) :
    q.1 < 9 ∧ q.2 < 9 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  have h := q16.mp hq
  simp only [Prod.mk.injEq,adjacent] at h
  omega

theorem q97 (n : ℕ) {p : Cell} (hp : p.1 < 8 ∧ p.2 < 8) :
    cap (n+2) p = cap 2 p := by
  unfold cap
  congr 1
  ext q
  simp only [mem_inter, q20, mem_filter]
  by_cases h : q ∈ q28 p
  · have hb := q90 hp h
    rw [q41 n q hb.1 hb.2]
  · simp [h]

theorem q115 {p a b : Cell} {D : Finset Cell} (ha : a ∈ D) (hb : b ∈ D)
    (h₁ : a ∈ q28 p) (h₂ : b ∈ q28 p) (hne : a ≠ b) : 2 ≤ q60 D p := by
  have hs : ({a,b} : Finset Cell) ⊆ D ∩ q28 p := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact mem_inter.mpr ⟨ha,h₁⟩
    · exact (mem_singleton.mp h) ▸ mem_inter.mpr ⟨hb,h₂⟩
  simpa [q60,hne] using card_le_card hs

private def q56 (p : Cell) : Prop :=
  0 ≤ p.1 ∧ p.1 < 9 ∧ 0 ≤ p.2 ∧ p.2 < 9 ∧
  (p.1%3 ≠ 1 ∨ p.2%3 ≠ 1) ∧ (p.1/3%3 ≠ 1 ∨ p.2/3%3 ≠ 1)
private instance (p : Cell) : Decidable (q56 p) := by unfold q56; infer_instance

private theorem q69 (p : Cell) : p ∈ cells 2 ↔ q56 p := by
  rw [q5,q5]
  simp only [cells,mem_singleton,Prod.mk.injEq,q2,q56]
  omega

private def q91 (p : Cell) :=
  ((q28 p).filter (fun q => q56 q ∧ q29 q)).card

private theorem q78 (p : Cell) : cap 2 p = q91 p := by
  unfold cap q91
  congr 1
  ext q
  simp only [q20,mem_inter,mem_filter,q69]
  tauto

private theorem q42 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (p : Cell) (hp : q56 p)
    (hw : p.1 < 8 ∧ p.2 < 8) (t : Finset Cell) (ht : (q28 p).filter q56 = t) :
    ∃ q ∈ t, q ∈ D := by
  obtain ⟨q,hq,hnear⟩ := hd p ((q41 n _ (by omega) (by omega)).mpr ((q69 p).mpr hp))
  have h := q16.mpr hnear
  have hsmall := q90 hw h
  exact ⟨q,ht ▸ mem_filter.mpr ⟨h,(q69 q).mp ((q41 n _ hsmall.1 hsmall.2).mp (hs hq))⟩,hq⟩

private def q27 (p : Cell) : Prop :=
  (q56 p ∧ q29 p) ∧ p.1 < 8 ∧ p.2 ≤ 3

private instance (p : Cell) : Decidable (q27 p) := by unfold q27; infer_instance

/-- A selected bottom port adjacent to a missing corner forces at least two
units in the bottom strip. Only the first two bottom blocks enter the proof. -/
theorem q108 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (h00 : ((0,0) : Cell) ∉ D) (h10 : ((1,0) : Cell) ∈ D) :
    2 ≤ ∑ p ∈ q53 (n+2), q4 (n+2) D p := by
  classical
  by_contra! hsmall
  let base : Cell := (1,0)
  have liftPort (p : Cell) (hp : q27 p) : p ∈ q20 (n+2) ∧ p ∈ q53 (n+2) := by
    obtain ⟨hc,ht⟩ := hp.1
    replace hc := (q69 p).mpr hc
    have hm := (q41 n p (by have := hp.2.1; omega) (by have := hp.2.2; omega)).mpr hc
    exact ⟨mem_filter.mpr ⟨hm,ht⟩,mem_filter.mpr ⟨hm,hp.2.2⟩⟩
  have hb : q27 base := by decide
  have cb : cap (n+2) base = 1 :=
    (q97 n (p := base) (by decide)).trans ((q78 _).trans (by decide))
  have bw : 0 < q4 (n+2) D base := by
    have hsel : base ∈ D := h10
    simp [q4,hsel,cb]
  have noOther (p : Cell) (hp : q27 p) (hne : base ≠ p) :
      q4 (n+2) D p = 0 := by
    by_contra! h
    have := q54 (liftPort base hb).2 (liftPort p hp).2 hne bw (Nat.pos_of_ne_zero h)
    omega
  have noSingle (p : Cell) (hp : q27 p) (hc : q91 p = 1) (hne : base ≠ p) :
      p ∉ D := by
    intro h
    have he := noOther p hp hne
    have hw : p.1 < 8 ∧ p.2 < 8 := ⟨hp.2.1, by have := hp.2.2; omega⟩
    simp [q4,h,q97 n hw,q78,hc] at he
  have atMost (p : Cell) (hp : q27 p) : q60 D p ≤ 1 := by
    by_cases h : base = p
    · subst p
      have hh := single_le_sum (f := q4 (n+2) D) (fun _ _ => Nat.zero_le _) (liftPort base hb).2
      have hsel : base ∈ D := h10
      have hle : q4 (n+2) D base ≤ 1 := by omega
      simp [q4,hsel,cb,(liftPort base hb).1] at hle
      omega
    · have hh := noOther p hp h
      simp [q4,(liftPort p hp).1] at hh
      omega
  have exclude (p a b : Cell) (hp : q27 p) (ha : a ∈ q28 p) (hb' : b ∈ q28 p)
      (hne : a ≠ b) : ¬ (a ∈ D ∧ b ∈ D) := by
    rintro ⟨had,hbd⟩
    have := q115 had hbd ha hb' hne
    have := atMost p hp
    omega
  have s01 := noSingle (0,1) (by decide) (by decide) (by decide)
  have s40 := noSingle (4,0) (by decide) (by decide) (by decide)
  have s42 := noSingle (4,2) (by decide) (by decide) (by decide)
  have d01 := q42 hs hd (0,1) (by decide) (by decide) {(0,0),(0,1),(0,2)} (by decide)
  have d21 := q42 hs hd (2,1) (by decide) (by decide) {(2,0),(2,1),(2,2),(3,1)} (by decide)
  have d40 := q42 hs hd (4,0) (by decide) (by decide) {(3,0),(4,0),(5,0)} (by decide)
  have d42 := q42 hs hd (4,2) (by decide) (by decide) {(3,2),(4,2),(5,2)} (by decide)
  simp only [exists_mem_insert, mem_singleton, exists_eq_left] at d01 d21 d40 d42
  have a := exclude (1,0) (1,0) (2,0) (by decide) (by decide) (by decide) (by decide)
  have b := exclude (1,2) (0,2) (2,2) (by decide) (by decide) (by decide) (by decide)
  have c := exclude (3,1) (2,1) (3,0) (by decide) (by decide) (by decide) (by decide)
  have d := exclude (3,1) (2,1) (3,2) (by decide) (by decide) (by decide) (by decide)
  have e := exclude (3,1) (3,1) (3,0) (by decide) (by decide) (by decide) (by decide)
  have f := exclude (3,1) (3,1) (3,2) (by decide) (by decide) (by decide) (by decide)
  have g := exclude (5,1) (5,0) (5,2) (by decide) (by decide) (by decide) (by decide)
  have h02 := (d01.resolve_left h00).resolve_left s01
  have h20 : ((2,0):Cell) ∉ D := fun h => a ⟨h10,h⟩
  have h22 : ((2,2):Cell) ∉ D := fun h => b ⟨h02,h⟩
  have hbridge : ((2,1):Cell) ∈ D ∨ ((3,1):Cell) ∈ D := by
    rcases d21.resolve_left h20 with h|h
    · exact Or.inl h
    · exact Or.inr (h.resolve_left h22)
  have h30 : ((3,0):Cell) ∉ D := fun h => hbridge.elim (fun z => c ⟨z,h⟩) (fun z => e ⟨z,h⟩)
  have h32 : ((3,2):Cell) ∉ D := fun h => hbridge.elim (fun z => d ⟨z,h⟩) (fun z => f ⟨z,h⟩)
  exact g ⟨(d40.resolve_left h30).resolve_left s40,(d42.resolve_left h32).resolve_left s42⟩

end CarpetLocal

namespace CarpetBoundary

open OMA.S_oeis_a291775
open CarpetCoordinates CarpetCount

inductive Side where
  | bottom | top | left | right
  deriving DecidableEq

instance : Fintype Side where
  elems := {.bottom, .top, .left, .right}
  complete e := by cases e <;> simp

/-- The first coordinate runs along an edge and the second points into the square. -/
def q8 (e : Side) (width : ℤ) (p : Cell) : Cell :=
  match e with
  | .bottom => p
  | .top => (p.1, width - 1 - p.2)
  | .left => (p.2, p.1)
  | .right => (width - 1 - p.2, p.1)

def q31 (e : Side) (width : ℤ) (p : Cell) : Cell :=
  match e with
  | .bottom => p
  | .top => (p.1, width - 1 - p.2)
  | .left => (p.2, p.1)
  | .right => (p.2, width - 1 - p.1)

@[simp] theorem q95 (e : Side) (width : ℤ) (p : Cell) :
    q8 e width (q31 e width p) = p := by
  rcases p with ⟨x, y⟩
  cases e <;> simp [q8, q31]

@[simp] theorem q32 (e : Side) (width : ℤ) (p : Cell) :
    q31 e width (q8 e width p) = p := by
  rcases p with ⟨x, y⟩
  cases e <;> simp [q8, q31]

theorem q84 (e : Side) (width : ℤ) : Function.Injective (q8 e width) := by
  intro p q h
  simpa only [q32] using congrArg (q31 e width) h

theorem q50 (e : Side) {n : ℕ} {p : Cell} :
    q8 e (side n) p ∈ cells n ↔ p ∈ cells n := by
  have forward (e : Side) {q : Cell} (hq : q ∈ cells n) : q8 e (side n) q ∈ cells n := by
    cases e with
    | bottom => exact hq
    | top => exact q19 hq
    | left => exact q43 hq
    | right => exact q12 (q43 hq)
  refine ⟨?_, forward e⟩
  intro hp
  have hu (e : Side) {q : Cell} (hq : q ∈ cells n) : q31 e (side n) q ∈ cells n := by
    cases e with
    | bottom => exact hq
    | top => exact q19 hq
    | left => exact q43 hq
    | right => exact q43 (q12 hq)
  simpa only [q32] using hu e hp

theorem q14 (e : Side) (width : ℤ) (p q : Cell) :
    adjacent (q8 e width p) (q8 e width q) ↔ adjacent p q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  cases e <;> simp only [q8, adjacent] <;> omega

def q1 (e : Side) (n i : ℕ) (x y : ℤ) : Cell :=
  q8 e (side (n+1)) (3 * (i : ℤ) + x, y)

private lemma q25 {e : Side} {width x x' y : ℤ} (hx : x = x') :
    q8 e width (x,y) = q8 e width (x',y) := by rw [hx]

theorem q52 {e : Side} {n i : ℕ} {x y : ℤ}
    (hi : i < 3^n) (hoff : (x,y) ∈ offsets) : q1 e n i x y ∈ cells (n+1) := by
  have hi' : (i : ℤ) < side n := by
    change (i : ℤ) < (3 : ℤ)^n
    exact_mod_cast hi
  have hb : ((i : ℤ),0) ∈ cells n :=
    q13 (by positivity) hi' (by simp) (q24 n) (Or.inr (Or.inr (Or.inl rfl)))
  apply (q50 e).mpr
  simpa [refineCell] using q9 hb hoff

def q103 (p q : Cell) : Prop := p = q ∨ adjacent p q

def q85 (D : Finset Cell) (p : Cell) : Prop :=
  ∃ q ∈ D, ∃ r ∈ D, q ≠ r ∧ q103 p q ∧ q103 p r

def q121 (e : Side) (n : ℕ) (D : Finset Cell) : Prop :=
  (∃ i < 3^n, q1 e n i 1 0 ∈ D) ∨
  (∃ i < 3^n, q85 D (q1 e n i 1 0)) ∨
  (∃ i, i + 1 < 3^n ∧ q1 e n i 2 1 ∈ D ∧ q1 e n (i+1) 0 1 ∈ D)

/-- An exclusive sequence that starts on the left and ends on the right switches
from left to right between consecutive indices. -/
theorem q70 (L R : ℕ → Prop) (k : ℕ) (hfirst : L 0) (hlast : R k)
    (hchoose : ∀ i ≤ k, (L i ∨ R i) ∧ ¬ (L i ∧ R i)) :
    ∃ i < k, L i ∧ R (i+1) := by
  induction k with
  | zero => exact ((hchoose 0 (by omega)).2 ⟨hfirst, hlast⟩).elim
  | succ k ih =>
    rcases (hchoose k (by omega)).1 with hl | hr
    · exact ⟨k, by omega, hl, hlast⟩
    · obtain ⟨i, hi, hil, hir⟩ := ih hr (fun j hj => hchoose j (by omega))
      exact ⟨i, by omega, hil, hir⟩

private lemma q30 {e : Side} {n : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) {x : ℤ} {q : Cell} (hq : q ∈ D)
    (hc : q103 (q8 e (side (n+1)) (x,0)) q) :
    q = q8 e (side (n+1)) (x,0) ∨ q = q8 e (side (n+1)) (x+1,0) ∨
    q = q8 e (side (n+1)) (x-1,0) ∨ q = q8 e (side (n+1)) (x,1) := by
  let W := side (n+1)
  let q' := q31 e W q
  have hq' : q8 e W q' = q := q95 e W q
  have hgrid : q' ∈ cells (n+1) := (q50 e).mp (hq'.symm ▸ hD hq)
  obtain heq | hAdj := hc
  · exact Or.inl heq.symm
  have hadj' : adjacent (x,0) q' := (q14 e W _ _).mp (hq'.symm ▸ hAdj)
  rcases q6.mp hadj' with hr | hl | hu | hd
  · exact Or.inr (Or.inl (hq'.symm.trans (congrArg (q8 e W) hr)))
  · exact Or.inr (Or.inr (Or.inl (hq'.symm.trans (congrArg (q8 e W) hl))))
  · exact Or.inr (Or.inr (Or.inr (hq'.symm.trans (congrArg (q8 e W) hu))))
  · have h := (q22 hgrid).2.2.1
    rw [hd] at h
    norm_num at h

theorem q45 {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) {q : Cell} (hq : q ∈ D) (hc : q103 (q1 e n i 1 0) q) :
    q = q1 e n i 0 0 ∨ q = q1 e n i 1 0 ∨ q = q1 e n i 2 0 := by
  rcases q30 (e := e) hD hq hc with he | hr | hl | hi
  · exact Or.inr (Or.inl he)
  · right
    right
    rw [hr, q1]
    exact q25 (by omega)
  · exact Or.inl (by simpa [q1] using hl)
  · have hhole : (3 * (i : ℤ) + 1, (1 : ℤ)) ∈ cells (n+1) :=
      (q50 e).mp (hi ▸ hD hq)
    have hbad := (q5.mp hhole).2
    change ((3 * (i : ℤ) + 1) % 3, (1 : ℤ) % 3) ∈ offsets at hbad
    have heq : (3 * (i : ℤ) + 1) % 3 = 1 := by omega
    rw [heq] at hbad
    exact (by decide : (1, (1 : ℤ)) ∉ offsets) hbad |>.elim

private lemma q71 {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D) (hi : i < 3^n)
    (hr : q1 e n i 2 0 ∉ D) (hm : q1 e n i 1 0 ∉ D)
    (hn : q1 e n (i+1) 0 0 ∉ D) : q1 e n i 2 1 ∈ D := by
  obtain ⟨q, hq, hc⟩ := hdom _ (q52 (e := e) hi (by decide : (2, (0 : ℤ)) ∈ offsets))
  rcases q30 (e := e) hD hq hc with he | hx | hy | hz
  · rw [he] at hq
    exact (hr hq).elim
  · apply False.elim
    apply hn
    have eq : q = q1 e n (i+1) 0 0 := by
      rw [hx, q1]
      apply q25
      simp [Nat.cast_add]
      omega
    exact eq ▸ hq
  · have he : q = q1 e n i 1 0 := by
      rw [hy, q1]
      exact q25 (by omega)
    exact (hm (he ▸ hq)).elim
  · rw [hz] at hq
    exact hq

private lemma q76 {e : Side} {n i : ℕ} {D : Finset Cell}
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D) (hi : i+1 < 3^n)
    (hl : q1 e n (i+1) 0 0 ∉ D) (hm : q1 e n (i+1) 1 0 ∉ D)
    (hp : q1 e n i 2 0 ∉ D) : q1 e n (i+1) 0 1 ∈ D := by
  obtain ⟨q, hq, hc⟩ := hdom _ (q52 (e := e) hi (by decide : (0, (0 : ℤ)) ∈ offsets))
  rcases q30 (e := e) hD hq hc with he | hx | hy | hz
  · rw [he] at hq
    exact (hl hq).elim
  · exact (hm ((by simpa [q1] using hx : q = q1 e n (i+1) 1 0) ▸ hq)).elim
  · apply False.elim
    apply hp
    have eq : q = q1 e n i 2 0 := by
      rw [hy, q1]
      apply q25
      simp [Nat.cast_add]
      omega
    exact eq ▸ hq
  · rw [hz] at hq
    exact hq

/-- Two selected global q26 force a selected boundary middle, double coverage of
a middle, or selection of two opposing q20 at one interior seam. -/
theorem q66 (e : Side) (n : ℕ) (D : Finset Cell)
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D)
    (hfirst : q1 e n 0 0 0 ∈ D) (hlast : q1 e n (3^n-1) 2 0 ∈ D) :
    q121 e n D := by
  classical
  by_contra hbad
  have hmid (i : ℕ) (hi : i < 3^n) : q1 e n i 1 0 ∉ D := fun h =>
    hbad (Or.inl ⟨i, hi, h⟩)
  let L (i : ℕ) : Prop := q1 e n i 0 0 ∈ D
  let R (i : ℕ) : Prop := q1 e n i 2 0 ∈ D
  have hone (i : ℕ) (hi : i < 3^n) : (L i ∨ R i) ∧ ¬ (L i ∧ R i) := by
    constructor
    · obtain ⟨q, hq, hc⟩ := hdom _ (q52 (e := e) hi (by decide : (1, (0 : ℤ)) ∈ offsets))
      rcases q45 (e := e) hD hq hc with hl | hm | hr
      · rw [hl] at hq
        exact Or.inl hq
      · exact ((hmid i hi) (hm ▸ hq)).elim
      · rw [hr] at hq
        exact Or.inr hq
    · rintro ⟨hl, hr⟩
      apply hbad
      refine Or.inr (Or.inl ⟨i, hi, _, hl, _, hr, ?_, ?_, ?_⟩)
      · intro eq
        have h := q84 e (side (n+1)) eq
        simp only [Prod.mk.injEq] at h
        omega
      · exact Or.inr ((q14 e (side (n+1)) _ _).mpr (by simp [adjacent]))
      · exact Or.inr ((q14 e (side (n+1)) _ _).mpr (by
          simp [adjacent]
          omega))
  have ht : 0 < (3 : ℕ)^n := by positivity
  obtain ⟨i, hi, hL, hR⟩ := q70 L R (3^n-1) hfirst hlast
    (fun j hj => hone j (by omega))
  have h1 : i < 3^n := by omega
  have h2 : i+1 < 3^n := by omega
  have hnR : ¬ R i := fun hr => (hone i h1).2 ⟨hL, hr⟩
  have hnL : ¬ L (i+1) := fun hl => (hone (i+1) h2).2 ⟨hl, hR⟩
  have hr := q71 hD hdom h1 hnR (hmid i h1) hnL
  have hl := q76 hD hdom h2 hnL (hmid (i+1) h2) hnR
  exact hbad (Or.inr (Or.inr ⟨i, h2, hr, hl⟩))

/-- The boundary middles and interior seam q20 occupy disjoint strips on distinct sides. -/
def q51 (e : Side) (n : ℕ) (p : Cell) : Prop :=
  let q := q31 e (side (n+1)) p
  (q.2 = 0 ∧ 1 ≤ q.1 ∧ q.1 ≤ side (n+1)-2) ∨
    (q.2 = 1 ∧ 2 ≤ q.1 ∧ q.1 ≤ side (n+1)-3)

theorem q63 {e : Side} {n i : ℕ} (hi : i < 3^n) :
    q51 e n (q1 e n i 1 0) := by
  have hi' : (i : ℤ) < side n := by
    change (i : ℤ) < (3 : ℤ)^n
    exact_mod_cast hi
  simp only [q51, q1, q32, q3]
  left
  exact ⟨trivial, by omega, by omega⟩

theorem q109 {e : Side} {n i : ℕ} (hi : i+1 < 3^n) :
    q51 e n (q1 e n i 2 1) := by
  have hi' : (i : ℤ)+1 < side n := by
    change (i : ℤ)+1 < (3 : ℤ)^n
    exact_mod_cast hi
  simp only [q51, q1, q32, q3]
  right
  exact ⟨trivial, by omega, by omega⟩

theorem q36 {e f : Side} {n : ℕ} {p : Cell} (hn : 1 ≤ n) (hef : e ≠ f)
    (he : q51 e n p) (hf : q51 f n p) : False := by
  have hw : 9 ≤ side (n+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [q3, q3]
    have hj := q24 j
    omega
  rcases p with ⟨x,y⟩
  cases e <;> cases f <;> simp [q51, q31] at he hf <;> first | exact hef rfl | omega

theorem q96 (e : Side) (n i : ℕ) :
    adjacent (q1 e n i 2 1) (q1 e n (i+1) 0 1) := by
  apply (q14 e (side (n+1)) _ _).mpr
  unfold adjacent
  refine Or.inl ⟨rfl, Or.inl ?_⟩
  change 3 * (i : ℤ) + 2 + 1 = 3 * ((i+1 : ℕ) : ℤ) + 0
  simp [Nat.cast_add]
  omega

@[simp] theorem q110 (e : Side) (n : ℕ) :
    q1 e n 0 0 0 = q8 e (side (n+1)) (0,0) := by simp [q1]

theorem q116 (e : Side) (n : ℕ) :
    q1 e n (3^n-1) 2 0 = q8 e (side (n+1)) (side (n+1)-1,0) := by
  have h : 1 ≤ (3 : ℕ)^n := Nat.succ_le_of_lt (by positivity)
  unfold q1
  apply q25
  rw [Nat.cast_sub h, Nat.cast_one, Nat.cast_pow, q3]
  change 3 * ((3 : ℤ)^n - 1) + 2 = 3 * (3 : ℤ)^n - 1
  omega

private lemma q23 (e : Side) (n i : ℕ) (x y : ℤ) :
    q29 (q1 e n i x y) ↔ q29 (x,y) := by
  cases e <;> simp [q1, q8, q29, q3] <;> omega

private lemma q79 {e : Side} {n i : ℕ} (hi : i < 3^n) :
    q1 e n i 1 0 ∈ q20 (n+1) :=
  Finset.mem_filter.mpr ⟨q52 hi (by decide), (q23 e n i 1 0).mpr (by decide)⟩

private lemma q122 {e : Side} {n i : ℕ} (hi : i < 3^n) :
    q1 e n i 2 1 ∈ q20 (n+1) :=
  Finset.mem_filter.mpr ⟨q52 hi (by decide), (q23 e n i 2 1).mpr (by decide)⟩

theorem q46 {e : Side} {n i : ℕ} (hi : i < 3^n) :
    cap (n+1) (q1 e n i 1 0) = 1 := by
  have heq : q20 (n+1) ∩ q28 (q1 e n i 1 0) = {q1 e n i 1 0} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hq, hc⟩
      have hqport := (Finset.mem_filter.mp hq).2
      rcases q45 (e := e) (q57 (n+1)) hq (q16.mp hc) with h | h | h
      · rw [h] at hqport
        exact ((by decide : ¬ q29 ((0,0) : Cell))
          ((q23 e n i 0 0).mp hqport)).elim
      · exact h
      · rw [h] at hqport
        exact ((by decide : ¬ q29 ((2,0) : Cell))
          ((q23 e n i 2 0).mp hqport)).elim
    · rintro rfl
      exact ⟨q79 hi, q16.mpr (Or.inl rfl)⟩
  simp [cap, heq]

private lemma q104 {D : Finset Cell} {p : Cell} (h : q85 D p) : 2 ≤ q60 D p := by
  obtain ⟨q, hqD, r, hrD, hne, hq, hr⟩ := h
  have hs : ({q,r} : Finset Cell) ⊆ D ∩ q28 p := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_inter.mpr ⟨hqD, q16.mpr hq⟩
    · obtain rfl := Finset.mem_singleton.mp hw
      exact Finset.mem_inter.mpr ⟨hrD, q16.mpr hr⟩
  calc
    2 = ({q,r} : Finset Cell).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hs

private lemma q37 {D : Finset Cell} {n : ℕ} {p : Cell}
    (hp : p ∈ q20 n) (h : q85 D p) : 0 < q4 n D p := by
  have hh := q104 h
  unfold q4
  rw [if_pos hp]
  omega

/-- When both q26 are selected, the side contains a positive contribution to waste. -/
theorem q15 (e : Side) (n : ℕ) (D : Finset Cell)
    (hD : D ⊆ cells (n+1)) (hdom : dominates (n+1) D)
    (hfirst : q1 e n 0 0 0 ∈ D) (hlast : q1 e n (3^n-1) 2 0 ∈ D) :
    ∃ p ∈ cells (n+1), q51 e n p ∧ 0 < q4 (n+1) D p := by
  rcases q66 e n D hD hdom hfirst hlast with h | h | h
  · obtain ⟨i, hi, hp⟩ := h
    refine ⟨q1 e n i 1 0, hD hp, q63 hi, ?_⟩
    unfold q4
    rw [if_pos hp, q46 hi]
    omega
  · obtain ⟨i, hi, hp⟩ := h
    have hm : q1 e n i 1 0 ∈ q20 (n+1) := q79 hi
    exact ⟨q1 e n i 1 0, q57 (n+1) hm, q63 hi, q37 hm hp⟩
  · obtain ⟨i, hi, hp, hq⟩ := h
    have hadj := q96 e n i
    have hne : q1 e n i 2 1 ≠ q1 e n (i+1) 0 1 := by
      intro h
      rw [h] at hadj
      simp [adjacent] at hadj
    have hd : q85 D (q1 e n i 2 1) :=
      ⟨_, hp, _, hq, hne, Or.inl rfl, Or.inr hadj⟩
    have hm : q1 e n i 2 1 ∈ q20 (n+1) := q122 (by omega)
    exact ⟨q1 e n i 2 1, hD hp, q109 hi, q37 hm hd⟩

end CarpetBoundary

namespace CarpetLocal
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount CarpetBoundary

/-- The top side consumes at least one unit, including the case where its
endpoint is dominated by a singleton on the perpendicular side. -/
theorem q105 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) :
    ∃ p ∈ cells (n+2), side (n+2)-2 ≤ p.2 ∧ 0 < q4 (n+2) D p := by
  let m := n+1
  let W := side (m+1)
  let k := 3^m-1
  have hpow : 0 < (3 : ℕ)^m := Nat.pow_pos (by decide)
  have hlast : k < 3^m := by dsimp [k]; omega
  have hk : (k : ℤ) + 1 = side m := by
    have h : k+1 = 3^m := by dsimp [k]; omega
    change (k:ℤ)+1 = (3:ℤ)^m
    exact_mod_cast h
  have hw : W = 3*side m := q3 m
  have hWp : 0 < W := q24 _
  have xy₁ : q1 .top m 0 0 0 = (0,W-1) := by simp [q1,q8,W]
  have xy₂ : q1 .top m k 2 0 = (W-1,W-1) := by
    simp only [q1,q8,sub_zero,Prod.mk.injEq]
    change 3*(k:ℤ)+2 = W-1 ∧ W-1 = W-1
    omega
  have capA : cap (n+2) (1,W-1) = 1 := by
    simpa [q1,q8,W,m] using q46 (e := .top) (i := 0) (n := m) hpow
  have capB : cap (n+2) (W-2,W-1) = 1 := by
    have eq : q1 .top m k 1 0 = (W-2,W-1) := by
      change (3*(k:ℤ)+1,W-1-0) = (W-2,W-1)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact q46 hlast
  have capC : cap (n+2) (0,W-2) = 1 := by
    have eq : q1 .left m k 1 0 = (0,W-2) := by
      change (0,3*(k:ℤ)+1) = (0,W-2)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact q46 hlast
  have capF : cap (n+2) (W-1,W-2) = 1 := by
    have eq : q1 .right m k 1 0 = (W-1,W-2) := by
      change (W-1-0,3*(k:ℤ)+1) = (W-1,W-2)
      apply Prod.ext <;> dsimp <;> omega
    rw [← eq]; exact q46 hlast
  have found (p : Cell) (hp : p ∈ D) (hy : W-2 ≤ p.2) (hc : cap (n+2) p = 1) :
      ∃ q ∈ cells (n+2), side (n+2)-2 ≤ q.2 ∧ 0 < q4 (n+2) D q :=
    ⟨p,hs hp,hy,by simp [q4,hp,hc]⟩
  by_cases h₁ : (0,W-1) ∈ D
  · by_cases h₂ : (W-1,W-1) ∈ D
    · obtain ⟨p,hp,hr,hpos⟩ := q15 .top m D hs hd
        (xy₁ ▸ h₁) (xy₂ ▸ h₂)
      refine ⟨p,hp,?_,hpos⟩
      simp only [q51,q31] at hr
      change W-2 ≤ p.2
      change ((W-1-p.2 = 0 ∧ _) ∨ (W-1-p.2 = 1 ∧ _)) at hr
      omega
    · have hm : (W-1,W-1) ∈ cells (n+2) :=
        q13 (by omega) (by change W-1 < W; omega) (by omega)
          (by change W-1 < W; omega) (Or.inr (Or.inl rfl))
      obtain ⟨⟨x,y⟩,hq,hnear⟩ := hd _ hm
      have hb := q22 (hs hq)
      change 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < W at hb
      simp only [Prod.mk.injEq,adjacent] at hnear
      have he : ((x,y):Cell) = (W-1,W-1) ∨ ((x,y):Cell) = (W-2,W-1) ∨
          ((x,y):Cell) = (W-1,W-2) := by simp only [Prod.mk.injEq]; omega
      rcases he with h|h|h
      · exact (h₂ (h ▸ hq)).elim
      · exact found _ (h ▸ hq) (by dsimp; omega) capB
      · exact found _ (h ▸ hq) (by rfl) capF
  · have hm : (0,W-1) ∈ cells (n+2) :=
      q13 (by change (0 : ℤ) ≤ 0; rfl) hWp (by omega)
        (by change W-1 < W; omega) (Or.inl rfl)
    obtain ⟨⟨x,y⟩,hq,hnear⟩ := hd _ hm
    have hb := q22 (hs hq)
    change 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < W at hb
    simp only [Prod.mk.injEq,adjacent] at hnear
    have he : ((x,y):Cell) = (0,W-1) ∨ ((x,y):Cell) = (1,W-1) ∨
        ((x,y):Cell) = (0,W-2) := by simp only [Prod.mk.injEq]; omega
    rcases he with h|h|h
    · exact (h₁ (h ▸ hq)).elim
    · exact found _ (h ▸ hq) (by dsimp; omega) capA
    · exact found _ (h ▸ hq) (by rfl) capC

end CarpetLocal

namespace CarpetConclusion
open OMA.S_oeis_a291775 CarpetCoordinates CarpetCount CarpetBoundary CarpetLocal

private theorem q67 (n : ℕ) : 9 ≤ side (n+2) := by
  rw [q3, q3]
  have hs := q24 n
  omega

private theorem q72 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D)
    (hall : ∀ x y : ℤ, (x=0 ∨ x=side (n+2)-1) → (y=0 ∨ y=side (n+2)-1) → (x,y) ∈ D) :
    3 ≤ ∑ p ∈ cells (n+2), q4 (n+2) D p := by
  have hside (e : Side) : ∃ p ∈ cells (n+2), q51 e (n+1) p ∧ 0 < q4 (n+2) D p := by
    apply q15 e (n+1) D hs hd
    · rw [q110]
      cases e <;> simp only [q8, sub_zero] <;> apply hall <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    · rw [q116]
      cases e <;> simp only [q8, sub_zero] <;> apply hall <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨b,hb,hbr,hwB⟩ := hside .bottom
  obtain ⟨t,ht,htr,hwT⟩ := hside .top
  obtain ⟨l,hl,hlr,hwL⟩ := hside .left
  have hbt : b ≠ t := by
    intro he
    subst t
    exact q36 (by omega) (by decide) hbr htr
  have hbl : b ≠ l := by
    intro he
    subst l
    exact q36 (by omega) (by decide) hbr hlr
  have htl : t ≠ l := by
    intro he
    subst l
    exact q36 (by omega) (by decide) htr hlr
  have hsubset : ({b,t,l} : Finset Cell) ⊆ cells (n+2) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hb
    · exact ht
    · exact hl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := q4 (n+2) D)
    (by intros; omega)
  rw [Finset.sum_insert (by simp [hbt,hbl]), Finset.sum_pair htl] at hsum
  omega

private theorem q73 {n : ℕ} {D : Finset Cell}
    (hLow : 2 ≤ ∑ p ∈ q53 (n+2), q4 (n+2) D p)
    (hTop : ∃ p ∈ cells (n+2), side (n+2)-2 ≤ p.2 ∧ 0 < q4 (n+2) D p) :
    3 ≤ ∑ p ∈ cells (n+2), q4 (n+2) D p := by
  obtain ⟨p,hp,hTop,hw⟩ := hTop
  have hn : p ∉ q53 (n+2) := by
    intro h
    have hy := (Finset.mem_filter.mp h).2
    have hb := q67 n
    omega
  have hsubset : insert p (q53 (n+2)) ⊆ cells (n+2) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (Finset.mem_filter.mp hq).1
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset (f := q4 (n+2) D)
    (by intros; omega)
  rw [Finset.sum_insert hn] at hsum
  omega

private theorem q80 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) (hW : 3 ≤ ∑ p ∈ cells (n+2), q4 (n+2) D p) :
    2 * 8^(n+1) + 2 ≤ D.card := by
  have ht := q127 (n+1) D hs hd
  rw [q114 (n+1)] at ht
  change (∑ p ∈ cells (n+2), q4 (n+2) D p) + 4*8^(n+1) = 2*D.card at ht
  omega

theorem q74 {n : ℕ} {D : Finset Cell} (hs : D ⊆ cells (n+2))
    (hd : dominates (n+2) D) :
    2 * 8^(n+1) + 2 ≤ D.card := by
  by_cases hMiss : ∃ x y : ℤ, (x=0 ∨ x=side (n+2)-1) ∧ (y=0 ∨ y=side (n+2)-1) ∧ (x,y) ∉ D
  · obtain ⟨x,y,hx,hy,hxy⟩ := hMiss
    obtain ⟨E,hE,hEd,hCard,h00,h10⟩ := CarpetSymmetry.q49 hs hd hx hy hxy
    rw [← hCard]
    exact q80 hE hEd (q73 (q108 hE hEd h00 h10) (q105 hE hEd))
  · apply q80 hs hd
    apply q72 hs hd
    intro x y hx hy
    by_contra hn
    exact hMiss ⟨x,y,hx,hy,hn⟩

private theorem q123 (n : ℕ) :
    2^(3*(n+2)-2)+2 = 2 * 8^(n+1)+2 := by
  have he : 3*(n+2)-2 = 3*(n+1)+1 := by omega
  have h8 : (8:ℕ)^(n+1) = 2^(3*(n+1)) := by rw [pow_mul]; rfl
  rw [he, pow_succ, ← h8, Nat.mul_comm]

theorem q106 (n : ℕ) (hn : 2 ≤ n) {D : Finset Cell}
    (hs : D ⊆ cells n) (hd : dominates n D) :
    2^(3*n-2)+2 ≤ D.card := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  rw [q123]
  exact q74 hs hd

theorem carpet_exact (n : ℕ) (hn : 2 ≤ n) : exactMinimum n (2^(3*n-2)+2) :=
  ⟨fun _ hs hd => q106 n hn hs hd, CarpetUpper.q102 n hn⟩

end CarpetConclusion

theorem OMA.solution : type_of% @OMA.S_oeis_a291775.main := CarpetConclusion.carpet_exact
