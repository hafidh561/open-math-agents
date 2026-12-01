import OMAStatements.S_oeis_a283401

-- Sections 1-4 (the symmetries, the light cone, the verified grid evaluator, the periodic moving
-- front triangle and the stable axis strip of Rule 633) are taken from @longling12's proof of
-- A283407 (pull request #24203), with Rule 633 in place of Rule 637. Section 5 and the bridge are new.

namespace Adapt283401

open PowerSeries


def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 633 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def q0 : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (q0 n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (q0 n (i : ℤ) 0).toNat * 10 ^ (n - i)


section StripProof_S_oeis_a283401
open Adapt283401
open PowerSeries

-- 1. Basic symmetries and light-cone bound
lemma q1 (t : ℕ) : ∀ x y : ℤ, q0 t (-x) y = q0 t x y := by
  induction t with
  | zero => intro x y; simp only [q0, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (q0 t) (-x) y = step (q0 t) x y
    unfold step
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1; omega

lemma q2 (t : ℕ) : ∀ x y : ℤ, q0 t x (-y) = q0 t x y := by
  induction t with
  | zero => intro x y; simp only [q0, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (q0 t) x (-y) = step (q0 t) x y
    unfold step
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

lemma q3 (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma q4 (x y : ℤ) (h : (0 : ℤ) < |x| + |y|) : q0 0 x y = false := by
  have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  simp [q0, hne]

lemma q5 (t : ℕ) (ht : 1 ≤ t) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → q0 t x y = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro x y h
    change step (q0 t) x y = true
    unfold step
    have hx := q3 x
    have hy := q3 y
    cases t with
    | zero =>
      rw [q4 x y (by omega), q4 (x - 1) y (by omega),
          q4 (x + 1) y (by omega), q4 x (y - 1) (by omega),
          q4 x (y + 1) (by omega)]
      decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [ih hk x y (by omega), ih hk (x - 1) y (by omega), ih hk (x + 1) y (by omega),
          ih hk x (y - 1) (by omega), ih hk x (y + 1) (by omega)]
      decide

-- 2. O(1)-per-cell sliding-window grid evaluator
def q6 {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: bs, i + 1, d => q6 bs i d

def q7 {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: q7 n (fun i => f (i + 1))

lemma q8 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) :
    q6 (q7 n f) i d = if i < n then f i else d := by
  induction n generalizing f i with
  | zero => simp [q7, q6]
  | succ n ih =>
    cases i with
    | zero => simp [q7, q6]
    | succ i => simp only [q7, q6, ih, Nat.succ_lt_succ_iff]

lemma q9 {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (da : α) (db : β)
    (hi : i < xs.length) :
    q6 (xs.map f) i db = f (q6 xs i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

lemma q10 {α : Type} (xs ys : List α) (i : ℕ) (d : α) :
    q6 (xs ++ ys) i d = if i < xs.length then q6 xs i d else q6 ys (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [q6]
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.cons_append, q6, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ih]

lemma q11 {α : Type} (n i : ℕ) (v : α) :
    q6 (List.replicate n v) i v = v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma q12 {α : Type} (xs : List α) (i : ℕ) (d : α) (h : xs.length ≤ i) :
    q6 xs i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

lemma q13 {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    q6 xs i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [q6]
    | succ i => exact List.mem_cons_of_mem x (ih i (by simp at hi; omega))

lemma q14 {α : Type} (xs : List α) (i : ℕ) (d1 d2 : α) (hi : i < xs.length) :
    q6 xs i d1 = q6 xs i d2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

def pad1 {α : Type} (v : α) (xs : List α) : List α :=
  v :: v :: (xs ++ [v, v])

lemma q15 {α : Type} (v : α) (xs : List α) : (pad1 v xs).length = xs.length + 4 := by
  simp [pad1]

lemma q16 {α : Type} (v : α) (xs : List α) (n i : ℕ) (h : xs.length = n) :
    q6 (pad1 v xs) i v = if 2 ≤ i ∧ i < n + 2 then q6 xs (i - 2) v else v := by
  subst h
  cases i with
  | zero => simp [pad1, q6]
  | succ i =>
    cases i with
    | zero => simp [pad1, q6]
    | succ j =>
      simp only [pad1, q6, q10]
      by_cases hj : j < xs.length
      · have hcond : 2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2 := by omega
        simp [hj, hcond]
      · have hcond : ¬(2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2) := by omega
        simp only [if_neg hj, if_neg hcond]
        rcases (show j - xs.length = 0 ∨ j - xs.length = 1 ∨ 2 ≤ j - xs.length by omega) with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · exact q12 [v, v] (j - xs.length) v (by simp; omega)

def q17 : List Bool → List Bool → List Bool → List Bool
  | _ :: d :: ds, l :: c :: r :: cs, _ :: u :: us =>
      Nat.testBit 633 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) ::
        q17 (d :: ds) (c :: r :: cs) (u :: us)
  | _, _, _ => []

lemma q18 (r1 r2 r3 : List Bool) (n : ℕ)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) :
    (q17 r1 r2 r3).length = n := by
  induction n generalizing r1 r2 r3 with
  | zero =>
    match r2 with
    | [_, _] => simp [q17]
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  | succ n ih =>
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q17, List.length_cons]
      rw [ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3)
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega)]
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3

lemma q19 (r1 r2 r3 : List Bool) (n i : ℕ) (d : Bool)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) (hi : i < n) :
    q6 (q17 r1 r2 r3) i d =
      Nat.testBit 633 ((q6 r2 (i + 1) d).toNat + 2 *
        ((q6 r2 i d).toNat + (q6 r2 (i + 2) d).toNat +
         (q6 r1 (i + 1) d).toNat + (q6 r3 (i + 1) d).toNat)) := by
  induction i generalizing r1 r2 r3 n with
  | zero =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: _ :: _, _ :: _ :: _ :: _, _ :: _ :: _ => rfl
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3
  | succ i ih =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [q17, q6]
      exact ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3) n
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega) (by omega)

def q20 : List (List Bool) → List (List Bool)
  | r1 :: r2 :: r3 :: rs => q17 r1 r2 r3 :: q20 (r2 :: r3 :: rs)
  | _ => []

lemma q21 (ps : List (List Bool)) (m w : ℕ)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2) :
    (q20 ps).length = m ∧ ∀ r ∈ q20 ps, r.length = w := by
  induction m generalizing ps with
  | zero =>
    match ps with
    | [_, _] => simp [q20]
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  | succ m ih =>
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      have hr1 : r1.length = w + 2 := hrow r1 (by simp)
      have hr2 : r2.length = w + 2 := hrow r2 (by simp)
      have hr3 : r3.length = w + 2 := hrow r3 (by simp)
      have hsub := ih (r2 :: r3 :: rs) (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr))
      simp only [q20, List.length_cons, hsub.1, true_and, List.mem_cons]
      rintro r (rfl | hr)
      · exact q18 r1 r2 r3 w hr1 hr2 hr3
      · exact hsub.2 r hr
    | [] | [_] | [_, _] => simp at hlen

lemma q22 (ps : List (List Bool)) (m w iy ix : ℕ) (bg : Bool)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2)
    (hiy : iy < m) (hix : ix < w) :
    q6 (q6 (q20 ps) iy []) ix bg =
      Nat.testBit 633 ((q6 (q6 ps (iy + 1) []) (ix + 1) bg).toNat + 2 *
        ((q6 (q6 ps (iy + 1) []) ix bg).toNat +
         (q6 (q6 ps (iy + 1) []) (ix + 2) bg).toNat +
         (q6 (q6 ps iy []) (ix + 1) bg).toNat +
         (q6 (q6 ps (iy + 2) []) (ix + 1) bg).toNat)) := by
  induction iy generalizing ps m with
  | zero =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q20, q6]
      exact q19 r1 r2 r3 w ix bg
        (hrow r1 (by simp)) (hrow r2 (by simp)) (hrow r3 (by simp)) hix
    | [] | [_] | [_, _] => simp at hlen
  | succ iy ih =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [q20, q6]
      exact ih (r2 :: r3 :: rs) m (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr)) (by omega)
    | [] | [_] | [_, _] => simp at hlen

def q23 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then
    q6 (q6 rows (y + ↑t).toNat []) (x + ↑t).toNat bg
  else bg

lemma q24 (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ)
    (h : ¬(-↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t)) :
    q23 rows t bg x y = bg :=
  if_neg h

def q25 (t : ℕ) (c : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let bg := c.1
  let bg' := Nat.testBit 633 (bg.toNat + 2 * (bg.toNat + bg.toNat + bg.toNat + bg.toNat))
  let blank := List.replicate (2 * t + 5) bg
  let padded := pad1 blank (c.2.map (pad1 bg))
  (bg', q20 padded)

def cfg : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => q25 t (cfg t)

def q26 (t : ℕ) (c : Bool × List (List Bool)) : Prop :=
  c.2.length = 2 * t + 1 ∧ ∀ r ∈ c.2, r.length = 2 * t + 1

lemma q27 (t : ℕ) (c : Bool × List (List Bool)) (hwf : q26 t c) :
    let blank := List.replicate (2 * t + 5) c.1
    let padded := pad1 blank (c.2.map (pad1 c.1))
    padded.length = (2 * (t + 1) + 1) + 2 ∧
      ∀ r ∈ padded, r.length = (2 * (t + 1) + 1) + 2 := by
  dsimp only
  refine ⟨by rw [q15, List.length_map, hwf.1]; omega, ?_⟩
  intro r hr
  simp only [pad1, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨⟨row, hmem, rfl⟩ | hr2⟩
  · simp; omega
  · simp; omega
  · simp [hwf.2 row hmem]; omega
  · simp only [List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl <;> (simp; omega)

lemma q28 (t : ℕ) : q26 t (cfg t) := by
  induction t with
  | zero => simp [q26, cfg]
  | succ t ih =>
    unfold q26 cfg q25
    dsimp only
    have hp := q27 t (cfg t) ih
    exact q21 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2

lemma q29 (t : ℕ) (c : Bool × List (List Bool)) (hwf : q26 t c) (ky kx : ℕ) :
    q6 (q6 (pad1 (List.replicate (2 * t + 5) c.1) (c.2.map (pad1 c.1))) ky []) kx c.1 =
      q23 c.2 t c.1 ((kx : ℤ) - ↑t - 2) ((ky : ℤ) - ↑t - 2) := by
  set blank := List.replicate (2 * t + 5) c.1
  have hmap_len : (c.2.map (pad1 c.1)).length = 2 * t + 1 := by simp [hwf.1]
  have hp_len : (pad1 blank (c.2.map (pad1 c.1))).length = 2 * t + 5 := by
    rw [q15, hmap_len]
  have hswap : q6 (q6 (pad1 blank (c.2.map (pad1 c.1))) ky []) kx c.1 =
      q6 (q6 (pad1 blank (c.2.map (pad1 c.1))) ky blank) kx c.1 := by
    by_cases hky : ky < 2 * t + 5
    · rw [q14 _ ky [] blank (by omega)]
    · rw [q12 _ ky [] (by omega), q12 _ ky blank (by omega),
          q11]
      rfl
  rw [hswap, q16 blank (c.2.map (pad1 c.1)) (2 * t + 1) ky hmap_len]
  by_cases hky : 2 ≤ ky ∧ ky < (2 * t + 1) + 2
  · rw [if_pos hky, q9 (pad1 c.1) c.2 (ky - 2) [] blank (by rw [hwf.1]; omega)]
    have hrow_len : (q6 c.2 (ky - 2) []).length = 2 * t + 1 :=
      hwf.2 _ (q13 c.2 (ky - 2) [] (by rw [hwf.1]; omega))
    rw [q16 c.1 _ (2 * t + 1) kx hrow_len]
    unfold q23
    by_cases hkx : 2 ≤ kx ∧ kx < (2 * t + 1) + 2
    · have hbox : -(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t := by omega
      rw [if_pos hkx, if_pos hbox]
      have ey : ((ky : ℤ) - ↑t - 2 + ↑t).toNat = ky - 2 := by omega
      have ex : ((kx : ℤ) - ↑t - 2 + ↑t).toNat = kx - 2 := by omega
      rw [ey, ex]
    · have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
          -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
      rw [if_neg hkx, if_neg hbox]
  · rw [if_neg hky, q11]
    unfold q23
    have hbox : ¬(-(t : ℤ) ≤ (kx : ℤ) - ↑t - 2 ∧ (kx : ℤ) - ↑t - 2 ≤ ↑t ∧
        -(t : ℤ) ≤ (ky : ℤ) - ↑t - 2 ∧ (ky : ℤ) - ↑t - 2 ≤ ↑t) := by omega
    rw [if_neg hbox]

lemma q30 (t : ℕ) : q0 t = q23 (cfg t).2 t (cfg t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [q0, cfg, q23, Nat.cast_zero, neg_zero, add_zero]
    by_cases h : 0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by omega, by omega⟩
      simp [q6]
    · have hxy : ¬(x = 0 ∧ y = 0) := by omega
      simp [h, hxy]
  | succ t ih =>
    funext x y
    change step (q0 t) x y = q23 (q25 t (cfg t)).2 (t + 1) (q25 t (cfg t)).1 x y
    rw [ih]
    have hwf := q28 t
    have hp := q27 t (cfg t) hwf
    have hsg := q21 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2
    by_cases h : -↑(t + 1) ≤ x ∧ x ≤ ↑(t + 1) ∧ -↑(t + 1) ≤ y ∧ y ≤ ↑(t + 1)
    · unfold q23 q25
      rw [if_pos h]
      dsimp only
      set iy := (y + ↑(t + 1)).toNat
      set ix := (x + ↑(t + 1)).toNat
      have hrow_len : (q6 (q20 (pad1 (List.replicate (2 * t + 5) (cfg t).1)
          ((cfg t).2.map (pad1 (cfg t).1)))) iy []).length = 2 * (t + 1) + 1 :=
        hsg.2 _ (q13 _ iy [] (by rw [hsg.1]; omega))
      rw [q14 _ ix _ (cfg t).1 (by rw [hrow_len]; omega)]
      rw [q22 _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) iy ix (cfg t).1
        hp.1 hp.2 (by omega) (by omega)]
      rw [q29 t (cfg t) hwf (iy + 1) (ix + 1),
          q29 t (cfg t) hwf (iy + 1) ix,
          q29 t (cfg t) hwf (iy + 1) (ix + 2),
          q29 t (cfg t) hwf iy (ix + 1),
          q29 t (cfg t) hwf (iy + 2) (ix + 1)]
      unfold step
      have cx : ((ix + 1 : ℕ) : ℤ) - ↑t - 2 = x := by omega
      have cy : ((iy + 1 : ℕ) : ℤ) - ↑t - 2 = y := by omega
      have lx : (ix : ℤ) - ↑t - 2 = x - 1 := by omega
      have rx : ((ix + 2 : ℕ) : ℤ) - ↑t - 2 = x + 1 := by omega
      have dy : (iy : ℤ) - ↑t - 2 = y - 1 := by omega
      have uy : ((iy + 2 : ℕ) : ℤ) - ↑t - 2 = y + 1 := by omega
      rw [cx, cy, lx, rx, dy, uy]
      rfl
    · rw [q24 _ _ _ _ _ h]
      unfold step q25
      dsimp only
      rw [q24 _ _ _ x y (by omega),
          q24 _ _ _ (x - 1) y (by omega),
          q24 _ _ _ (x + 1) y (by omega),
          q24 _ _ _ x (y - 1) (by omega),
          q24 _ _ _ x (y + 1) (by omega)]

def q31 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => q31 f k + f k

lemma q32 (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) = q31 f k := by
  induction k with
  | zero => simp [q31]
  | succ k ih => rw [Finset.sum_range_succ, ih, q31]

def q33 (t : ℕ) (c : Bool × List (List Bool)) : ℕ :=
  q31 (fun i => (q23 c.2 t c.1 (i : ℤ) 0).toNat * 10 ^ (t - i)) (t + 1)

lemma q34 (t : ℕ) : a t = q33 t (cfg t) := by
  unfold a q33
  rw [q30, q32]

def q35 : ℕ → Bool × List (List Bool) → List ℕ → Bool
  | _, _, [] => true
  | t, c, v :: vs => (q33 t c == v) && q35 (t + 1) (q25 t c) vs

lemma q36 (t : ℕ) (vals : List ℕ) (h : q35 t (cfg t) vals = true) :
    ∀ i, i < vals.length → a (t + i) = q6 vals i 0 := by
  induction vals generalizing t with
  | nil => intro i hi; simp at hi
  | cons v vs ih =>
    simp only [q35, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero, q6]
      rw [q34]; exact h.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [q6]
      have hj := ih (t + 1) h.2 j hi
      have ht : t + (j + 1) = t + 1 + j := by omega
      rw [ht]; exact hj

def q37 : List ℕ := [1, 0, 110, 1000, 1110, 11000, 111110, 111000, 110111110, 1000111000, 1111111110, 11111111000, 111111111110, 1111111111000, 11111111111110, 111111111111000, 1111111111111110, 11111111111111000, 111111111111111110, 1111111111111111000, 11111111111111111110, 111111111111111111000, 1111111111111111111110, 1111111111111111111000, 1111111111111111111111110, 11111111111111111111111000, 111111111111111111111111110, 1111111111111111111111111000, 11111111111111111111111111110, 111111111111111111111111111000, 1111111111111111111111111111110, 11111111111111111111111111111000, 111111111111111111111111111111110, 1111111111111111111111111111111000]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q38 : q35 0 (cfg 0) q37 = true := by decide

lemma q39 : a 0 = 1 := by
  have h := q36 0 q37 q38 0 (by decide)
  simpa [q37, q6] using h
lemma q40 : a 1 = 0 := by
  have h := q36 0 q37 q38 1 (by decide)
  simpa [q37, q6] using h
lemma q41 : a 2 = 110 := by
  have h := q36 0 q37 q38 2 (by decide)
  simpa [q37, q6] using h
lemma q42 : a 3 = 1000 := by
  have h := q36 0 q37 q38 3 (by decide)
  simpa [q37, q6] using h
lemma q43 : a 4 = 1110 := by
  have h := q36 0 q37 q38 4 (by decide)
  simpa [q37, q6] using h
lemma q44 : a 5 = 11000 := by
  have h := q36 0 q37 q38 5 (by decide)
  simpa [q37, q6] using h
lemma q45 : a 6 = 111110 := by
  have h := q36 0 q37 q38 6 (by decide)
  simpa [q37, q6] using h
lemma q46 : a 7 = 111000 := by
  have h := q36 0 q37 q38 7 (by decide)
  simpa [q37, q6] using h
lemma q47 : a 8 = 110111110 := by
  have h := q36 0 q37 q38 8 (by decide)
  simpa [q37, q6] using h
lemma q48 : a 9 = 1000111000 := by
  have h := q36 0 q37 q38 9 (by decide)
  simpa [q37, q6] using h
lemma q49 : a 10 = 1111111110 := by
  have h := q36 0 q37 q38 10 (by decide)
  simpa [q37, q6] using h
lemma q50 : a 11 = 11111111000 := by
  have h := q36 0 q37 q38 11 (by decide)
  simpa [q37, q6] using h
lemma q51 : a 12 = 111111111110 := by
  have h := q36 0 q37 q38 12 (by decide)
  simpa [q37, q6] using h
lemma q52 : a 13 = 1111111111000 := by
  have h := q36 0 q37 q38 13 (by decide)
  simpa [q37, q6] using h
lemma q53 : a 14 = 11111111111110 := by
  have h := q36 0 q37 q38 14 (by decide)
  simpa [q37, q6] using h
lemma q54 : a 15 = 111111111111000 := by
  have h := q36 0 q37 q38 15 (by decide)
  simpa [q37, q6] using h
lemma q55 : a 16 = 1111111111111110 := by
  have h := q36 0 q37 q38 16 (by decide)
  simpa [q37, q6] using h
lemma q56 : a 17 = 11111111111111000 := by
  have h := q36 0 q37 q38 17 (by decide)
  simpa [q37, q6] using h
lemma q57 : a 18 = 111111111111111110 := by
  have h := q36 0 q37 q38 18 (by decide)
  simpa [q37, q6] using h
lemma q58 : a 19 = 1111111111111111000 := by
  have h := q36 0 q37 q38 19 (by decide)
  simpa [q37, q6] using h
lemma q59 : a 20 = 11111111111111111110 := by
  have h := q36 0 q37 q38 20 (by decide)
  simpa [q37, q6] using h
lemma q60 : a 21 = 111111111111111111000 := by
  have h := q36 0 q37 q38 21 (by decide)
  simpa [q37, q6] using h
lemma q61 : a 22 = 1111111111111111111110 := by
  have h := q36 0 q37 q38 22 (by decide)
  simpa [q37, q6] using h
lemma q62 : a 23 = 1111111111111111111000 := by
  have h := q36 0 q37 q38 23 (by decide)
  simpa [q37, q6] using h
lemma q63 : a 24 = 1111111111111111111111110 := by
  have h := q36 0 q37 q38 24 (by decide)
  simpa [q37, q6] using h
lemma q64 : a 25 = 11111111111111111111111000 := by
  have h := q36 0 q37 q38 25 (by decide)
  simpa [q37, q6] using h
lemma q65 : a 26 = 111111111111111111111111110 := by
  have h := q36 0 q37 q38 26 (by decide)
  simpa [q37, q6] using h
lemma q66 : a 27 = 1111111111111111111111111000 := by
  have h := q36 0 q37 q38 27 (by decide)
  simpa [q37, q6] using h
lemma q67 : a 28 = 11111111111111111111111111110 := by
  have h := q36 0 q37 q38 28 (by decide)
  simpa [q37, q6] using h
lemma q68 : a 29 = 111111111111111111111111111000 := by
  have h := q36 0 q37 q38 29 (by decide)
  simpa [q37, q6] using h
lemma q69 : a 30 = 1111111111111111111111111111110 := by
  have h := q36 0 q37 q38 30 (by decide)
  simpa [q37, q6] using h
lemma q70 : a 31 = 11111111111111111111111111111000 := by
  have h := q36 0 q37 q38 31 (by decide)
  simpa [q37, q6] using h
lemma q71 : a 32 = 111111111111111111111111111111110 := by
  have h := q36 0 q37 q38 32 (by decide)
  simpa [q37, q6] using h
lemma q72 : a 33 = 1111111111111111111111111111111000 := by
  have h := q36 0 q37 q38 33 (by decide)
  simpa [q37, q6] using h

-- 3. Moving right-front triangle T_5
def q73 (tr : List (List Bool)) (dx y : ℤ) : Bool :=
  if 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx then
    q6 (q6 tr dx.toNat []) (y + dx).toNat true
  else true

def q74 (t : ℕ) (tr : List (List Bool)) : Prop :=
  ∀ dx y : ℤ, 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx →
    q0 t ((t : ℤ) - dx) y = q73 tr dx y

lemma q75 (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q74 t tr)
    (dx' y' : ℤ) (hdx : dx' ≤ 5) :
    q0 t ((t : ℤ) - dx') y' = q73 tr dx' y' := by
  by_cases hin : 0 ≤ dx' ∧ dx' ≤ 5 ∧ -dx' ≤ y' ∧ y' ≤ dx'
  · exact hm dx' y' hin
  · unfold q73
    rw [if_neg hin]
    apply q5 t (by omega)
    cases abs_cases ((t : ℤ) - dx') <;> cases abs_cases y' <;> omega

def q76 (tr : List (List Bool)) : List (List Bool) :=
  q7 (5 + 1) fun idx =>
    let dx : ℤ := idx
    q7 (2 * idx + 1) fun iy =>
      let y : ℤ := (iy : ℤ) - dx
      let c := q73 tr (dx - 1) y
      let l := q73 tr dx y
      let r := q73 tr (dx - 2) y
      let d := q73 tr (dx - 1) (y - 1)
      let u := q73 tr (dx - 1) (y + 1)
      Nat.testBit 633 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q77 (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : q74 t tr) :
    q74 (t + 1) (q76 tr) := by
  intro dx y h
  change step (q0 t) (((t + 1 : ℕ) : ℤ) - dx) y = q73 (q76 tr) dx y
  unfold q73 q76
  rw [if_pos h]
  rw [q8, if_pos (by omega : dx.toNat < 5 + 1)]
  rw [q8, if_pos (by omega : (y + dx).toNat < 2 * dx.toNat + 1)]
  have hdx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have hy : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  simp only [hdx, hy]
  unfold step
  have el : ((t + 1 : ℕ) : ℤ) - dx - 1 = (t : ℤ) - dx := by omega
  have er : ((t + 1 : ℕ) : ℤ) - dx + 1 = (t : ℤ) - (dx - 2) := by omega
  have ec : ((t + 1 : ℕ) : ℤ) - dx = (t : ℤ) - (dx - 1) := by omega
  rw [el, er, ec,
      q75 t ht tr hm (dx - 1) y (by omega),
      q75 t ht tr hm dx y (by omega),
      q75 t ht tr hm (dx - 2) y (by omega),
      q75 t ht tr hm (dx - 1) (y - 1) (by omega),
      q75 t ht tr hm (dx - 1) (y + 1) (by omega)]

def tri0 : List (List Bool) := [[false], [false, false, false], [false, true, false, true, false], [false, false, false, true, false, false, false], [false, true, false, true, true, true, false, true, false], [false, false, false, true, false, true, false, true, false, false, false]]

def q78 : ℕ → List (List Bool)
  | 0 => tri0
  | k + 1 => q76 (q78 k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q79 : q78 8 = tri0 := by decide

lemma q80 (k : ℕ) : q78 (k + 8) = q78 k := by
  induction k with
  | zero => simpa [q78] using q79
  | succ k ih =>
    have heq : k + 1 + 8 = (k + 8) + 1 := by omega
    rw [heq, q78, ih, ← q78]

lemma q81 (k : ℕ) : q78 k = q78 (k % 8) := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hdiv]
  generalize k / 8 = q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 8 * (q + 1) + k % 8 = (8 * q + k % 8) + 8 := by ring
    rw [heq, q80, ih]

-- 4. Self-preserving interior strip
def q82 : Bool :=
  let c := cfg 31
  (List.range (5 + 1)).all (fun idx =>
    (List.range (2 * idx + 1)).all (fun iy =>
      q23 c.2 31 c.1 ((31 : ℤ) - idx) ((iy : ℤ) - idx) ==
        q73 tri0 idx ((iy : ℤ) - idx))) &&
  (List.range (55)).all (fun ix =>
    q23 c.2 31 c.1 ((ix : ℤ) - 27) 0 == true)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q83 : q82 = true := by decide

lemma q84 : q74 31 tri0 := by
  have hc := q83
  unfold q82 at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  intro dx y h
  rw [q30 31]
  have h1 := hc.1 dx.toNat (by omega) (y + dx).toNat (by omega)
  have edx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have ey : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  rw [edx, ey] at h1
  exact h1

lemma q85 (k : ℕ) : q74 (31 + k) (q78 k) := by
  induction k with
  | zero => simpa [q78] using q84
  | succ k ih =>
    have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
    rw [heq]
    exact q77 (31 + k) (by omega) (q78 k) ih

lemma q86 (t : ℕ) (x : ℤ)
    (hl : q0 t (x - 1) 0 = true) (hc : q0 t x 0 = true) (hr : q0 t (x + 1) 0 = true) :
    q0 (t + 1) x 0 = true := by
  change step (q0 t) x 0 = true
  unfold step
  have hd : q0 t x (0 - 1) = q0 t x 1 := by
    have : (0 : ℤ) - 1 = -(1 : ℤ) := by omega
    rw [this, q2]
  have hu : (0 : ℤ) + 1 = 1 := by omega
  rw [hc, hl, hr, hd, hu]
  cases q0 t x 1 <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q87 : ∀ r ∈ List.range 8,
    q73 (q78 r) 4 0 = true ∧ q73 (q78 r) 5 0 = true := by decide

lemma q88 (t : ℕ) (ht : 31 ≤ t) :
    ∀ x : ℤ, |x| ≤ (t : ℤ) - 4 → q0 t x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  induction k with
  | zero =>
    have hc := q83
    unfold q82 at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    intro x hx
    rw [Nat.add_zero, q30 31]
    have hix : (x + 27).toNat < 55 := by
      cases abs_cases x <;> omega
    have h2 := hc.2 (x + 27).toNat hix
    have ex : (((x + 27).toNat : ℕ) : ℤ) - 27 = x := by
      cases abs_cases x <;> omega
    rw [ex] at h2
    exact h2
  | succ k ih =>
    intro x hx
    have ihk := ih (by omega)
    by_cases hin : |x| ≤ ((31 + k : ℕ) : ℤ) - 4 - 1
    · have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
      rw [heq]
      apply q86 (31 + k) x
      · exact ihk (x - 1) (by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega)
      · exact ihk x (by omega)
      · exact ihk (x + 1) (by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega)
    · have hwlog : ∀ u : ℤ, 0 ≤ u →
          (u = ((31 + (k + 1) : ℕ) : ℤ) - 5 ∨ u = ((31 + (k + 1) : ℕ) : ℤ) - 4) →
          q0 (31 + (k + 1)) u 0 = true := by
        intro u _ hcases
        have hm := q85 (k + 1)
        rw [q81] at hm
        have hf := q87 ((k + 1) % 8) (by rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
        rcases hcases with rfl | rfl
        · rw [hm 5 0 (by omega)]; exact hf.2
        · rw [hm 4 0 (by omega)]; exact hf.1
      by_cases hnn : 0 ≤ x
      · exact hwlog x hnn (by rw [abs_of_nonneg hnn] at hx hin; omega)
      · rw [← q1 (31 + (k + 1)) x 0]
        exact hwlog (-x) (by omega) (by cases abs_cases x <;> omega)

-- 5. Origin-to-right-edge reading: decomposition, recurrence, and generating function
def q89 (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 4, ((q73 (q78 r) ((3 - j : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (3 - j)

def H (k : ℕ) : ℤ := ∑ i ∈ Finset.range (k - 3), (10 : ℤ) ^ (k - i)

lemma q90 (k : ℕ) (hk : 3 ≤ k) : H (k + 1) = 10 * H k + 10000 := by
  unfold H
  rw [show k + 1 - 3 = (k - 3) + 1 by omega, Finset.sum_range_succ, Finset.mul_sum]
  have hl : (10 : ℤ) ^ (k + 1 - (k - 3)) = 10000 := by
    rw [show k + 1 - (k - 3) = 4 by omega]; norm_num
  rw [hl]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

lemma q91 (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = H n + q89 ((n - 31) % 8) := by
  unfold a q89 H
  push_cast
  have hsplit : n + 1 = (n - 3) + 4 := by omega
  rw [hsplit, Finset.sum_range_add]
  have hm := q85 (n - 31)
  have htn : 31 + (n - 31) = n := by omega
  rw [htn, q81] at hm
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : q0 n (i : ℤ) 0 = true :=
      q88 n hn (i : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega)
    simp [hs]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (n - 3 + j) = 3 - j := by omega
    have hx : ((n - 3 + j : ℕ) : ℤ) = (n : ℤ) - ((3 - j : ℕ) : ℤ) := by omega
    rw [hsub, hx, hm ((3 - j : ℕ) : ℤ) 0 (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma q92 : ∀ r0 ∈ List.range 8,
    q89 ((r0 + 3) % 8) - 10 * q89 ((r0 + 2) % 8) - 1 * q89 ((r0 + 1) % 8) -
      (-10) * q89 r0 = 0 := by decide

lemma q93 (m : ℕ) :
    (a (m + 34) : ℤ) = 10 * a (m + 34 - 1) + a (m + 34 - 2) - 10 * a (m + 34 - 3) := by
  rw [q91 (m + 34) (by omega), q91 (m + 34 - 1) (by omega),
    q91 (m + 34 - 2) (by omega), q91 (m + 34 - 3) (by omega)]
  have e0 : (m + 34 - 31) % 8 = (m % 8 + 3) % 8 := by omega
  have e1 : (m + 34 - 1 - 31) % 8 = (m % 8 + 2) % 8 := by omega
  have e2 : (m + 34 - 2 - 31) % 8 = (m % 8 + 1) % 8 := by omega
  have e3 : (m + 34 - 3 - 31) % 8 = m % 8 := by omega
  rw [e0, e1, e2, e3]
  rw [show m + 34 - 1 = (m + 31) + 1 + 1 by omega, show m + 34 - 2 = (m + 31) + 1 by omega,
    show m + 34 - 3 = m + 31 by omega, show m + 34 = (m + 31) + 1 + 1 + 1 by omega]
  rw [q90 ((m + 31) + 1 + 1) (by omega), q90 ((m + 31) + 1) (by omega), q90 (m + 31) (by omega)]
  have hr_lt : m % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp := q92 (m % 8) (by rw [List.mem_range]; exact hr_lt)
  generalize m % 8 = r at hp ⊢
  generalize q89 = tv at hp ⊢
  generalize H (m + 31) = h
  linear_combination hp

lemma q94 (n : ℕ) (hn : 26 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  by_cases hbig : 34 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
    exact q93 m
  · interval_cases n <;> norm_num [q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67, q68, q69, q70, q71, q72]

lemma q95 :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (X + 1) * (10 * X - 1)) =
      -1100000000000000000000000 * X ^ 26 + 10000000000000000000000 * X ^ 25 + 1100000000000000000000000 * X ^ 24 - 10000000000000000000000 * X ^ 23 + 8890000000 * X ^ 12 + 101000000 * X ^ 11 - 8999000000 * X ^ 10 - 100000000 * X ^ 9 + 109000000 * X ^ 8 - 1000000 * X ^ 7 + 10000 * X ^ 6 - 9000 * X ^ 4 - 90 * X ^ 3 + 109 * X ^ 2 - 10 * X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * ((X - 1) * (X + 1) * (10 * X - 1)) =
      C (1 : ℤ) * (s * X ^ 0) + C (-10 : ℤ) * (s * X ^ 1) + C (-1 : ℤ) * (s * X ^ 2) + C (10 : ℤ) * (s * X ^ 3) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1100000000000000000000000 * X ^ 26 + 10000000000000000000000 * X ^ 25 + 1100000000000000000000000 * X ^ 24 - 10000000000000000000000 * X ^ 23 + 8890000000 * X ^ 12 + 101000000 * X ^ 11 - 8999000000 * X ^ 10 - 100000000 * X ^ 9 + 109000000 * X ^ 8 - 1000000 * X ^ 7 + 10000 * X ^ 6 - 9000 * X ^ 4 - 90 * X ^ 3 + 109 * X ^ 2 - 10 * X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (-10 : ℤ) * X ^ 1 + C (109 : ℤ) * X ^ 2 + C (-90 : ℤ) * X ^ 3 + C (-9000 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 6 + C (-1000000 : ℤ) * X ^ 7 + C (109000000 : ℤ) * X ^ 8 + C (-100000000 : ℤ) * X ^ 9 + C (-8999000000 : ℤ) * X ^ 10 + C (101000000 : ℤ) * X ^ 11 + C (8890000000 : ℤ) * X ^ 12 + C (-10000000000000000000000 : ℤ) * X ^ 23 + C (1100000000000000000000000 : ℤ) * X ^ 24 + C (10000000000000000000000 : ℤ) * X ^ 25 + C (-1100000000000000000000000 : ℤ) * X ^ 26 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hrhs]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n ≤ 26
  · interval_cases n <;> norm_num [q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67, q68, q69, q70, q71, q72]
  · have hrec := q94 n (by omega)
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega, show n ≠ 25 by omega, show n ≠ 26 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
    linarith

end StripProof_S_oeis_a283401


lemma q96 : (∀ n : ℕ, 26 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (X + 1) * (10 * X - 1)) = -1100000000000000000000000 * X ^ 26 + 10000000000000000000000 * X ^ 25 + 1100000000000000000000000 * X ^ 24 - 10000000000000000000000 * X ^ 23 + 8890000000 * X ^ 12 + 101000000 * X ^ 11 - 8999000000 * X ^ 10 - 100000000 * X ^ 9 + 109000000 * X ^ 8 - 1000000 * X ^ 7 + 10000 * X ^ 6 - 9000 * X ^ 4 - 90 * X ^ 3 + 109 * X ^ 2 - 10 * X + 1 :=
  ⟨q94, q95⟩

lemma q97 (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283401.cell 633 n x y = q0 n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283401.cell, q0, step, ih]
    congr 1
    omega

lemma q98 (n : ℕ) : OMA.S_oeis_a283401.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283401.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [q97]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

lemma q99 (f : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
  ext n
  simp
end Adapt283401

open Adapt283401 (q98 q99 q96)

theorem OMA.solution : type_of% @OMA.S_oeis_a283401.main := by
  simp only [q98]
  obtain ⟨hrec, hgf⟩ := q96
  refine ⟨?_ , ?_ ⟩
  · intro n hn
    exact_mod_cast hrec n (by omega)
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat, PowerSeries.map_X, q99, Int.cast_natCast] using h
