import OMAStatements.S_mo_380373

/-!
The lamplighter quotient records a binary lamp at each integer. The extension records
commutators of lamps at q7 `d_i` by their starting position modulo `p_i`.
The distances are sparse enough that along a subsequence of radii the added records contribute
zero exponential growth rate. The periods are large enough to give many lifts of a quotient
element by inserting one commutator at different q8 along a word.
-/

namespace OMA.Mo380373

open S_mo_380373
open scoped BigOperators

noncomputable section

private def choices (d : ℕ) : ℕ := 2 ^ (d * d)
private def periodAt (d : ℕ) : ℕ := choices d ^ 4
private def gap (i d : ℕ) : ℕ := (i + 1) * (periodAt d + 1) + d + 1
private def q7 : ℕ → ℕ
  | 0 => 2
  | i + 1 => gap i (q7 i) ^ 2

private abbrev q9 (i : ℕ) := periodAt (q7 i)
private abbrev cutoff (i : ℕ) := gap i (q7 i)

private theorem choices_pos (d : ℕ) : 0 < choices d := by
  unfold choices
  positivity

private theorem period_pos (i : ℕ) : 0 < q9 i := pow_pos (choices_pos _) _

private instance (i : ℕ) : NeZero (q9 i) := ⟨(period_pos i).ne'⟩

private theorem distance_succ (i : ℕ) : q7 (i + 1) = cutoff i ^ 2 := rfl

private theorem distance_mono : StrictMono q7 := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [distance_succ]
  have h : q7 i < cutoff i := by
    change q7 i < gap i (q7 i)
    unfold gap
    omega
  nlinarith [Nat.le_mul_self (cutoff i)]

private theorem index_le_distance (i : ℕ) : i ≤ q7 i :=
  distance_mono.id_le i

private theorem distance_pos (i : ℕ) : 0 < q7 i :=
  (show 0 < q7 0 by decide).trans_le (distance_mono.monotone (Nat.zero_le i))

private theorem period_mono : Monotone q9 := by
  intro i j hij
  have h := distance_mono.monotone hij
  change periodAt (q7 i) ≤ periodAt (q7 j)
  unfold periodAt choices
  gcongr
  decide

private theorem period_bound (i : ℕ) : (i + 1) * q9 i ≤ cutoff i := by
  change (i + 1) * periodAt (q7 i) ≤ gap i (q7 i)
  unfold gap
  rw [Nat.mul_add]
  omega

private theorem index_le_cutoff (i : ℕ) : i ≤ cutoff i := by
  have h := index_le_distance i
  change i ≤ gap i (q7 i)
  unfold gap
  omega

private abbrev Bits := ZMod 2
private abbrev Lamps := ℤ →₀ Bits
private abbrev Records := (i : ℕ) → ZMod (q9 i) → Bits

private def q5 (h : ℤ) : Lamps ≃+ Lamps := Finsupp.domCongr (Equiv.addRight h)

@[simp] private theorem q6 (h : ℤ) (f : Lamps) (x : ℤ) :
    q5 h f x = f (x - h) := rfl

@[simp] private theorem translate_zero (f : Lamps) : q5 0 f = f := by
  ext x
  simp

private theorem translate_add (h k : ℤ) (f : Lamps) :
    q5 (h + k) f = q5 h (q5 k f) := by
  ext x
  simp only [q6]
  congr 1
  omega

private def q3 (h : ℤ) (c : Records) : Records :=
  fun i r => c i (r - (h : ZMod (q9 i)))

@[simp] private theorem translateRecords_zero (c : Records) : q3 0 c = c := by
  funext i r
  simp [q3]

@[simp] private theorem translateRecords_zero_right (h : ℤ) : q3 h 0 = 0 := rfl

private theorem q4 (h : ℤ) (c e : Records) :
    q3 h (c + e) = q3 h c + q3 h e := rfl

private theorem translateRecords_add_left (h k : ℤ) (c : Records) :
    q3 (h + k) c = q3 h (q3 k c) := by
  funext i r
  simp only [q3, Int.cast_add, sub_sub]

private def q11 (f g : Lamps) : Records := fun i r =>
  f.sum fun x z => if (x : ZMod (q9 i)) = r then z * g (x + (q7 i : ℤ)) else 0

@[simp] private theorem record_zero_left (g : Lamps) : q11 0 g = 0 := by
  funext i r
  simp [q11]

@[simp] private theorem record_zero_right (f : Lamps) : q11 f 0 = 0 := by
  funext i r
  classical
  simp [q11, Finsupp.sum]

private theorem record_add_left (f g k : Lamps) : q11 (f + g) k = q11 f k + q11 g k := by
  classical
  funext i r
  simp only [q11, Pi.add_apply]
  apply Finsupp.sum_add_index'
  · intro x
    split_ifs <;> simp
  · intro x a b
    split_ifs <;> simp [add_mul]

private theorem record_add_right (f g k : Lamps) : q11 f (g + k) = q11 f g + q11 f k := by
  classical
  funext i r
  simp only [q11, Finsupp.sum, Finsupp.coe_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp [mul_add]

private theorem record_translate (h : ℤ) (f g : Lamps) :
    q11 (q5 h f) (q5 h g) = q3 h (q11 f g) := by
  classical
  funext i r
  simp only [q11, q3, Finsupp.sum]
  change ∑ x ∈ f.support.map (Equiv.addRight h).toEmbedding, _ = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  change (if ((x + h : ℤ) : ZMod (q9 i)) = r then
      q5 h f (x + h) * q5 h g (x + h + (q7 i : ℤ)) else 0) = _
  simp only [q6, add_sub_cancel_right, Int.cast_add]
  have hr : ((x : ZMod (q9 i)) + (h : ZMod (q9 i)) = r) ↔
      (x : ZMod (q9 i)) = r - (h : ZMod (q9 i)) := eq_sub_iff_add_eq.symm
  have hx' : x + h + (q7 i : ℤ) - h = x + (q7 i : ℤ) := by omega
  simp only [hx', hr]

private theorem lamps_neg (f : Lamps) : -f = f := by
  ext x
  exact ZModModule.neg_eq_self (f x)

private theorem records_add_self (c : Records) : c + c = 0 := by
  funext i r
  exact ZModModule.add_self (c i r)

private structure Base where
  lamps : Lamps
  height : ℤ

private theorem Base.ext {x y : Base} (hf : x.lamps = y.lamps) (hh : x.height = y.height) :
    x = y := by
  cases x
  cases y
  cases hf
  cases hh
  rfl

private instance : Group Base where
  mul x y := ⟨x.lamps + q5 x.height y.lamps, x.height + y.height⟩
  one := ⟨0, 0⟩
  inv x := ⟨q5 (-x.height) (-x.lamps), -x.height⟩
  mul_assoc x y z := by
    apply Base.ext
    · change (x.lamps + q5 x.height y.lamps) + q5 (x.height + y.height) z.lamps =
        x.lamps + q5 x.height (y.lamps + q5 y.height z.lamps)
      rw [translate_add, map_add, add_assoc]
    · exact add_assoc _ _ _
  one_mul x := by
    apply Base.ext
    · change 0 + q5 0 x.lamps = x.lamps
      simp
    · exact zero_add _
  mul_one x := by
    apply Base.ext
    · change x.lamps + q5 x.height 0 = x.lamps
      simp
    · exact add_zero _
  inv_mul_cancel x := by
    apply Base.ext
    · change q5 (-x.height) (-x.lamps) + q5 (-x.height) x.lamps = 0
      rw [← map_add, neg_add_cancel, map_zero]
    · exact neg_add_cancel _

@[simp] private theorem base_one_lamps : (1 : Base).lamps = 0 := rfl
@[simp] private theorem base_one_height : (1 : Base).height = 0 := rfl
@[simp] private theorem base_mul_lamps (x y : Base) :
    (x * y).lamps = x.lamps + q5 x.height y.lamps := rfl
@[simp] private theorem base_mul_height (x y : Base) :
    (x * y).height = x.height + y.height := rfl
@[simp] private theorem base_inv_lamps (x : Base) :
    x⁻¹.lamps = q5 (-x.height) (-x.lamps) := rfl
@[simp] private theorem base_inv_height (x : Base) : x⁻¹.height = -x.height := rfl

private structure q1 where
  base : Base
  records : Records

private theorem q2 {x y : q1} (hb : x.base = y.base)
    (hr : x.records = y.records) : x = y := by
  cases x
  cases y
  cases hb
  cases hr
  rfl

private instance : Group q1 where
  mul x y := ⟨x.base * y.base, x.records + q3 x.base.height y.records +
    q11 x.base.lamps (q5 x.base.height y.base.lamps)⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.base⁻¹, q3 (-x.base.height)
    (x.records + q11 x.base.lamps x.base.lamps)⟩
  mul_assoc x y z := by
    refine q2 (mul_assoc _ _ _) ?_
    change (x.records + q3 x.base.height y.records +
      q11 x.base.lamps (q5 x.base.height y.base.lamps)) +
      q3 (x.base.height + y.base.height) z.records +
      q11 (x.base.lamps + q5 x.base.height y.base.lamps)
        (q5 (x.base.height + y.base.height) z.base.lamps) =
      x.records + q3 x.base.height
        (y.records + q3 y.base.height z.records +
          q11 y.base.lamps (q5 y.base.height z.base.lamps)) +
      q11 x.base.lamps (q5 x.base.height
        (y.base.lamps + q5 y.base.height z.base.lamps))
    rw [translateRecords_add_left, translate_add, record_add_left, map_add, record_add_right,
      q4, q4, record_translate]
    abel
  one_mul x := by
    refine q2 (one_mul _) ?_
    change 0 + q3 0 x.records + q11 0 (q5 0 x.base.lamps) = x.records
    simp
  mul_one x := by
    refine q2 (mul_one _) ?_
    change x.records + q3 x.base.height 0 + q11 x.base.lamps
      (q5 x.base.height 0) = x.records
    simp
  inv_mul_cancel x := by
    refine q2 (inv_mul_cancel _) ?_
    change q3 (-x.base.height) (x.records + q11 x.base.lamps x.base.lamps) +
      q3 (-x.base.height) x.records +
      q11 (q5 (-x.base.height) (-x.base.lamps)) (q5 (-x.base.height) x.base.lamps) = 0
    rw [lamps_neg, record_translate, ← q4, ← q4,
      add_assoc (x.records + _), records_add_self, translateRecords_zero_right]

@[simp] private theorem ext_one_base : (1 : q1).base = 1 := rfl
@[simp] private theorem ext_one_records : (1 : q1).records = 0 := rfl
@[simp] private theorem ext_mul_base (x y : q1) : (x * y).base = x.base * y.base := rfl
@[simp] private theorem ext_mul_records (x y : q1) :
    (x * y).records = x.records + q3 x.base.height y.records +
      q11 x.base.lamps (q5 x.base.height y.base.lamps) := rfl
@[simp] private theorem ext_inv_base (x : q1) : x⁻¹.base = x.base⁻¹ := rfl
@[simp] private theorem ext_inv_records (x : q1) :
    x⁻¹.records = q3 (-x.base.height)
      (x.records + q11 x.base.lamps x.base.lamps) := rfl

private def move (h : ℤ) : q1 := ⟨⟨0, h⟩, 0⟩
private def lamp (h : ℤ) : q1 := ⟨⟨Finsupp.single h 1, 0⟩, 0⟩
private def stored (c : Records) : q1 := ⟨1, c⟩

private theorem move_add (h k : ℤ) : move (h + k) = move h * move k := by
  apply q2
  · apply Base.ext <;> simp [move]
  · simp [move]

private def movement : Multiplicative ℤ →* q1 where
  toFun h := move h.toAdd
  map_one' := rfl
  map_mul' h k := move_add h.toAdd k.toAdd

private theorem move_eq_zpow (h : ℤ) : move h = move 1 ^ h := by
  change movement (Multiplicative.ofAdd h) = movement (Multiplicative.ofAdd 1) ^ h
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change h = h • (1 : ℤ)
  simp

private theorem move_conj_lamp (h : ℤ) : lamp h = move h * lamp 0 * (move h)⁻¹ := by
  classical
  apply q2
  · apply Base.ext
    · ext x
      simp only [move, lamp, ext_mul_base, ext_inv_base, base_mul_lamps, base_mul_height,
        base_inv_lamps, neg_zero, map_zero, zero_add, add_zero,
        q6, Finsupp.single_apply]
      simp only [show (0 : ℤ) = x - h ↔ h = x by omega]
    · simp [lamp, move]
  · simp [move, lamp]

private theorem stored_conj (x : q1) (c : Records) :
    x * stored c * x⁻¹ = stored (q3 x.base.height c) := by
  apply (mul_left_inj (a := x)).mp
  rw [inv_mul_cancel_right]
  apply q2
  · simp [stored]
  · simp [stored, add_comm]

private theorem record_single (x y : ℤ) (i : ℕ) (r : ZMod (q9 i)) :
    q11 (Finsupp.single x 1) (Finsupp.single y 1) i r =
      if (x : ZMod (q9 i)) = r ∧ y = x + (q7 i : ℤ) then 1 else 0 := by
  classical
  unfold q11
  rw [Finsupp.sum_single_index]
  · simp only [one_mul, Finsupp.single_apply]
    split_ifs <;> simp_all
  · split_ifs <;> simp

private def commRecord (i : ℕ) : Records :=
  q11 (Finsupp.single 0 1) (Finsupp.single (q7 i : ℤ) 1) +
    q11 (Finsupp.single (q7 i : ℤ) 1) (Finsupp.single 0 1)

private theorem commRecord_apply (i : ℕ) (r : ZMod (q9 i)) :
    commRecord i i r = if (0 : ZMod (q9 i)) = r then 1 else 0 := by
  have h : (0 : ℤ) ≠ (q7 i : ℤ) + (q7 i : ℤ) := by
    have := distance_pos i
    exact_mod_cast (show (0 : ℕ) ≠ q7 i + q7 i by omega)
  simp [commRecord, record_single, h]

private theorem lamp_comm (i : ℕ) :
    lamp 0 * lamp (q7 i) * (lamp (q7 i) * lamp 0)⁻¹ = stored (commRecord i) := by
  rw [← mul_left_inj (a := lamp (q7 i) * lamp 0), inv_mul_cancel_right]
  apply q2
  · apply Base.ext <;> simp [lamp, stored, add_comm]
  · simp only [ext_mul_records, lamp, stored, base_one_height, base_one_lamps,
      translateRecords_zero, add_zero, zero_add, translate_zero, record_zero_left, commRecord]
    rw [add_assoc, records_add_self, add_zero]

private def generated : Subgroup q1 := Subgroup.closure {lamp 0, move 1}

private abbrev G := generated

private def a : G := ⟨lamp 0, Subgroup.subset_closure (by simp)⟩
private def t : G := ⟨move 1, Subgroup.subset_closure (by simp)⟩

private def step (j : ℤ) : G := t ^ j

@[simp] private theorem coe_step (j : ℤ) : (step j : q1) = move j :=
  (move_eq_zpow j).symm

private def q13 : G →* Base where
  toFun x := x.val.base
  map_one' := rfl
  map_mul' _ _ := rfl

private def height (x : G) : ℤ := (q13 x).height

@[simp] private theorem height_one : height 1 = 0 := rfl
@[simp] private theorem height_mul (x y : G) : height (x * y) = height x + height y := rfl
@[simp] private theorem height_inv (x : G) : height x⁻¹ = -height x := rfl
@[simp] private theorem height_step (j : ℤ) : height (step j) = j := by
  change (step j : q1).base.height = j
  rw [coe_step]
  rfl

private def marker (i : ℕ) : G :=
  let v := step (q7 i) * a * (step (q7 i))⁻¹
  a * v * (v * a)⁻¹

private theorem coe_marker (i : ℕ) : (marker i : q1) = stored (commRecord i) := by
  change lamp 0 * (↑(step (q7 i)) * lamp 0 * (↑(step (q7 i)))⁻¹) *
    ((↑(step (q7 i)) * lamp 0 * (↑(step (q7 i)))⁻¹) * lamp 0)⁻¹ = _
  simp only [coe_step, ← move_conj_lamp, lamp_comm]

@[simp] private theorem project_marker (i : ℕ) : q13 (marker i) = 1 := by
  change (marker i : q1).base = 1
  rw [coe_marker]
  rfl

private theorem marker_conj_coord (i : ℕ) (x : G) (r : ZMod (q9 i)) :
    ((x * marker i * x⁻¹ : G) : q1).records i r =
      if (height x : ZMod (q9 i)) = r then 1 else 0 := by
  change ((x : q1) * (marker i : q1) * (x : q1)⁻¹).records i r = _
  rw [coe_marker, stored_conj]
  change commRecord i i (r - (height x : ZMod (q9 i))) = _
  rw [commRecord_apply]
  have h : (0 : ZMod (q9 i)) = r - (height x : ZMod (q9 i)) ↔
      (height x : ZMod (q9 i)) = r := by rw [eq_sub_iff_add_eq, zero_add]
  simp only [h]

section WordBalls

open scoped Pointwise

variable {H J : Type} [Group H] [Group J]

private def letters (S : Finset H) : Finset H := by
  classical
  exact insert 1 (S ∪ S.image Inv.inv)

private theorem mem_letters {S : Finset H} {x : H} :
    x ∈ letters S ↔ x = 1 ∨ x ∈ S ∨ x⁻¹ ∈ S := by
  classical
  simp only [letters, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simpa using hy))
  · rintro (rfl | h | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x⁻¹, h, inv_inv x⟩)

private def q16 (S : Finset H) (n : ℕ) : Finset H := by
  classical
  exact letters S ^ n

private theorem fball_zero (S : Finset H) : q16 S 0 = by classical exact {1} := by
  classical
  simp only [q16, pow_zero]
  rfl

private theorem fball_succ (S : Finset H) (n : ℕ) :
    q16 S (n+1) = by classical exact letters S * q16 S n := by
  classical
  exact pow_succ' _ _

private theorem mem_fball {S : Finset H} {n : ℕ} {x : H} :
    x ∈ q16 S n ↔ x ∈ ball S n := by
  classical
  induction n generalizing x with
  | zero =>
    rw [fball_zero, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], by simp, by simp, rfl⟩
    · rintro ⟨l, hl, -, h⟩
      have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      simpa [this] using h.symm
  | succ n ih =>
    rw [fball_succ, Finset.mem_mul]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨l, hl, hs, rfl⟩ := ih.mp hz
      rcases mem_letters.mp hy with rfl | hy
      · rw [one_mul]
        exact ⟨l, by omega, hs, rfl⟩
      · refine ⟨y :: l, by simpa using hl, ?_, rfl⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hy
        · exact hs u hu
    · rintro ⟨l, hl, hs, rfl⟩
      cases l with
      | nil =>
        exact ⟨1, mem_letters.mpr (Or.inl rfl), 1,
          ih.mpr ⟨[], by simp, by simp, rfl⟩, one_mul _⟩
      | cons y l =>
        refine ⟨y, mem_letters.mpr (Or.inr (hs y (by simp))), l.prod, ih.mpr ?_, rfl⟩
        exact ⟨l, by simpa using hl, fun u hu => hs u (List.mem_cons_of_mem _ hu), rfl⟩

private theorem b_eq_card (S : Finset H) (n : ℕ) : b S n = (q16 S n).card := by
  have e : ball S n = (q16 S n : Set H) := Set.ext fun _ => mem_fball.symm
  rw [b, e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem ball_mono {S : Finset H} {m n : ℕ} (hmn : m ≤ n) :
    ball S m ⊆ ball S n := by
  rintro x ⟨l, hl, hs, rfl⟩
  exact ⟨l, hl.trans hmn, hs, rfl⟩

private theorem ball_one (S : Finset H) (n : ℕ) : (1 : H) ∈ ball S n :=
  ⟨[], by simp, by simp, rfl⟩

private theorem ball_of_mem {S : Finset H} {x : H} (hx : x ∈ S) : x ∈ ball S 1 :=
  ⟨[x], by simp, by simpa using Or.inl hx, by simp⟩

private theorem ball_mul {S : Finset H} {m n : ℕ} {x y : H}
    (hx : x ∈ ball S m) (hy : y ∈ ball S n) : x * y ∈ ball S (m+n) := by
  obtain ⟨l, hl, hs, rfl⟩ := hx
  obtain ⟨k, hk, ht, rfl⟩ := hy
  exact ⟨l ++ k, by simpa using Nat.add_le_add hl hk, fun z hz =>
    (List.mem_append.mp hz).elim (hs z) (ht z), List.prod_append⟩

private theorem ball_inv {S : Finset H} {n : ℕ} {x : H} (hx : x ∈ ball S n) :
    x⁻¹ ∈ ball S n := by
  obtain ⟨l, hl, hs, rfl⟩ := hx
  refine ⟨(l.map Inv.inv).reverse, by simpa, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    simpa [or_comm] using hs x hx
  · exact (List.prod_inv_reverse l).symm

private theorem ball_pow {S : Finset H} {n : ℕ} {x : H} (hx : x ∈ ball S n) (k : ℕ) :
    x ^ k ∈ ball S (n*k) := by
  induction k with
  | zero => simpa using ball_one S 0
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ball_mul ih hx

private theorem exists_ball {S : Finset H} (hS : Generates S) (x : H) :
    ∃ n, x ∈ ball S n := by
  let U : Subgroup H :=
    { carrier := {x | ∃ n, x ∈ ball S n}
      one_mem' := ⟨0, ball_one S 0⟩
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m+n, ball_mul hm hn⟩
      inv_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, ball_inv hn⟩ }
  have HU : Subgroup.closure (S : Set H) ≤ U :=
    (Subgroup.closure_le U).mpr fun _ hx => ⟨1, ball_of_mem hx⟩
  rw [hS] at HU
  exact HU (Subgroup.mem_top x)

private theorem b_mul (S : Finset H) (n k : ℕ) : b S (n*k) ≤ (b S n)^k := by
  classical
  simp only [b_eq_card]
  have h (x y : ℕ) : (q16 S (x+y)).card ≤ (q16 S x).card * (q16 S y).card := by
    simpa only [q16, pow_add] using Finset.card_mul_le (s := q16 S x) (t := q16 S y)
  norm_cast
  induction k with
  | zero => simp [fball_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (h _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem image_fball (p : H →* J) (S : Finset H) (n : ℕ) :
    (by classical exact (q16 S n).image p) = q16 (by classical exact S.image p) n := by
  classical
  have h : (letters S).image p = letters (S.image p) := by
    simp only [letters, Finset.image_insert, map_one, Finset.image_union, Finset.image_image]
    rw [show (⇑p ∘ Inv.inv) = Inv.inv ∘ ⇑p from funext (map_inv p)]
  induction n with
  | zero => simp [fball_zero]
  | succ n ih => rw [fball_succ, fball_succ, Finset.image_mul p, h, ih]

end WordBalls

private def fits (W : ℕ) (f : Lamps) : Prop :=
  ∀ x : ℤ, (W : ℤ) < |x| → f x = 0

private theorem fits_mono {V W : ℕ} (h : V ≤ W) {f : Lamps} (hf : fits V f) : fits W f :=
  fun x hx => hf x ((Int.ofNat_le.mpr h).trans_lt hx)

private theorem fits_zero (W : ℕ) : fits W 0 := by
  intro x hx
  simp

private theorem fits_add {W : ℕ} {f g : Lamps} (hf : fits W f) (hg : fits W g) :
    fits W (f + g) := by
  intro x hx
  simp [hf x hx, hg x hx]

private theorem fits_translate {V W : ℕ} {h : ℤ} (hh : |h| ≤ (V : ℤ))
    {f : Lamps} (hf : fits W f) : fits (V + W) (q5 h f) := by
  intro x hx
  rw [q6]
  apply hf
  have ht := abs_add_le (x-h) h
  rw [sub_add_cancel] at ht
  simp only [Nat.cast_add] at hx
  omega

private theorem fits_single (x : ℤ) {W : ℕ} (hx : |x| ≤ (W : ℤ)) :
    fits W (Finsupp.single x 1) := by
  intro y hy
  exact Finsupp.single_eq_of_ne (by rintro rfl; omega)

private theorem record_outside {V W : ℕ} {f g : Lamps} (hf : fits V f) (hg : fits W g)
    {i : ℕ} (hi : V + W < q7 i) : q11 f g i = 0 := by
  classical
  funext r
  change (∑ x ∈ f.support, if (x : ZMod (q9 i)) = r then f x * g (x + (q7 i : ℤ))
    else 0) = 0
  apply Finset.sum_eq_zero
  intro x hx
  have hhi : (V : ℤ) + (W : ℤ) < (q7 i : ℤ) := by exact_mod_cast hi
  by_cases h : (V : ℤ) < |x|
  · simp [hf x h]
  · have hx' := abs_le.mp (le_of_not_gt h)
    have hg' : (W : ℤ) < |x + (q7 i : ℤ)| := by
      exact lt_of_lt_of_le (by omega) (le_abs_self _)
    simp [hg _ hg']

private structure q14 (W : ℕ) (x : q1) : Prop where
  height_le : |x.base.height| ≤ (W : ℤ)
  lamps_fit : fits W x.base.lamps
  records_zero : ∀ i, W + W < q7 i → x.records i = 0

private theorem bounded_mono {V W : ℕ} (h : V ≤ W) {x : q1} (hx : q14 V x) :
    q14 W x :=
  ⟨hx.height_le.trans (Int.ofNat_le.mpr h), fits_mono h hx.lamps_fit,
    fun i hi => hx.records_zero i (by omega)⟩

private theorem bounded_one : q14 0 (1 : q1) :=
  ⟨by simp, fits_zero _, by simp⟩

private theorem bounded_mul {V W : ℕ} {x y : q1} (hx : q14 V x) (hy : q14 W y) :
    q14 (V+W) (x*y) := by
  have hf := fits_mono (Nat.le_add_right V W) hx.lamps_fit
  have hg := fits_translate hx.height_le hy.lamps_fit
  refine ⟨?_, fits_add hf hg, ?_⟩
  · rw [ext_mul_base, base_mul_height, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hx.height_le hy.height_le)
  · intro i hi
    have e₁ := hx.records_zero i (by omega)
    have e₂ := hy.records_zero i (by omega)
    have e₃ := record_outside hf hg hi
    funext r
    simp [ext_mul_records, q3, e₁, e₂, e₃]

private theorem bounded_inv {W : ℕ} {x : q1} (hx : q14 W x) :
    q14 (W+W) x⁻¹ := by
  have hh : |-x.base.height| ≤ (W : ℤ) := by simpa using hx.height_le
  refine ⟨?_, ?_, ?_⟩
  · simpa using hh.trans (Int.ofNat_le.mpr (Nat.le_add_right W W))
  · simpa only [ext_inv_base, base_inv_lamps, lamps_neg] using fits_translate hh hx.lamps_fit
  · intro i hi
    have h : W + W < q7 i := by omega
    have e₁ := hx.records_zero i h
    have e₂ := record_outside hx.lamps_fit hx.lamps_fit h
    funext r
    simp [q3, e₁, e₂]

private theorem exists_bound (x : G) : ∃ W, q14 W (x : q1) := by
  apply Subgroup.closure_induction (p := fun g _ => ∃ W, q14 W g) _ _ _ _ x.property
  · intro g hg
    rcases (show g = lamp 0 ∨ g = move 1 by simpa using hg) with rfl | rfl
    · exact ⟨0, by refine ⟨by simp [lamp], fits_single 0 (by simp), by simp [lamp]⟩⟩
    · exact ⟨1, by refine ⟨by simp [move], fits_zero _, by simp [move]⟩⟩
  · exact ⟨0, bounded_one⟩
  · rintro x y hx hy ⟨V, hV⟩ ⟨W, hW⟩
    exact ⟨V+W, bounded_mul hV hW⟩
  · rintro x hx ⟨W, hW⟩
    exact ⟨W+W, bounded_inv hW⟩

private theorem finite_bound (S : Finset G) : ∃ W, 0 < W ∧
    ∀ x ∈ S, q14 W (x : q1) := by
  classical
  choose w hw using exists_bound
  refine ⟨S.sup w + 1, by omega, fun x hx => ?_⟩
  apply bounded_mono (show w x ≤ S.sup w + 1 from (Finset.le_sup hx).trans (Nat.le_succ _))
  exact hw x

private theorem words_bound {S : Finset G} {W : ℕ}
    (hW : ∀ x ∈ S, q14 W (x : q1)) {l : List G}
    (hl : ∀ x ∈ l, x ∈ S) : q14 (W*l.length) (l.prod : q1) := by
  induction l with
  | nil => simpa using bounded_one
  | cons x l ih =>
    have h₁ := hW x (hl x (by simp))
    have h₂ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [List.length_cons, List.prod_cons, Subgroup.coe_mul, Nat.mul_succ, Nat.add_comm] using
      bounded_mul h₁ h₂

private theorem ball_bound {S : Finset G} {W n : ℕ}
    (hW : ∀ x ∈ letters S, q14 W (x : q1)) {x : G}
    (hx : x ∈ ball S n) : q14 (W*n) (x : q1) := by
  obtain ⟨l, hl, hs, rfl⟩ := hx
  apply bounded_mono (Nat.mul_le_mul_left W hl)
  exact words_bound hW (fun y hy => mem_letters.mpr (Or.inr (hs y hy)))

private def q17 (W : ℕ) : Finset ℤ := Finset.Icc (-(W : ℤ)) W

private theorem mem_window {W : ℕ} {z : ℤ} : z ∈ q17 W ↔ |z| ≤ (W : ℤ) := by
  rw [q17, Finset.mem_Icc, abs_le]

private theorem window_card (W : ℕ) : (q17 W).card = 2*W+1 := by
  simp only [q17, Int.card_Icc]
  omega

private theorem lamps_ext {W : ℕ} {f g : Lamps} (hf : fits W f) (hg : fits W g)
    (h : ∀ j : q17 W, f j = g j) : f = g := by
  ext j
  by_cases hj : j ∈ q17 W
  · exact h ⟨j, hj⟩
  · have hj' := lt_of_not_ge (mt mem_window.mpr hj)
    rw [hf j hj', hg j hj']

private abbrev Truncated (i : ℕ) := (j : Fin (i+1)) → ZMod (q9 j.val) → Bits

private def truncate (i : ℕ) (c : Records) : Truncated i := fun j => c j.val

private theorem records_ext {i : ℕ} {c e : Records}
    (hc : ∀ j, i < j → c j = 0) (he : ∀ j, i < j → e j = 0)
    (h : truncate i c = truncate i e) : c = e := by
  funext j
  by_cases hj : i < j
  · rw [hc j hj, he j hj]
  · exact congrFun h ⟨j, by omega⟩

private theorem truncated_card_le (i : ℕ) : Fintype.card (Truncated i) ≤ 2 ^ cutoff i := by
  classical
  rw [Fintype.card_pi]
  calc
    (∏ j : Fin (i+1), Fintype.card (ZMod (q9 j.val) → Bits)) ≤
        ∏ _j : Fin (i+1), 2 ^ q9 i := by
      apply Finset.prod_le_prod'
      intro j hj
      rw [Fintype.card_fun, ZMod.card, ZMod.card]
      exact Nat.pow_le_pow_right (by decide) (period_mono (show (j : ℕ) ≤ i by
        have := j.isLt
        omega))
    _ = 2 ^ ((i+1) * q9 i) := by simp [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ cutoff i := Nat.pow_le_pow_right (by decide) (period_bound i)

private theorem bounded_ball_card {S : Finset G} {W n i : ℕ}
    (hW : ∀ x ∈ letters S, q14 W (x : q1))
    (hi : W*n + W*n < q7 (i+1)) :
    b S n ≤ b (by classical exact S.image q13) n * (2 : ℝ) ^ cutoff i := by
  classical
  let T := S.image q13
  have p_mem (x : q16 S n) : q13 x.val ∈ q16 T n := by
    rw [← image_fball]
    exact Finset.mem_image_of_mem q13 x.property
  let e (x : q16 S n) : ↥(q16 T n) × Truncated i :=
    ((⟨q13 x.val, p_mem x⟩ : ↥(q16 T n)), truncate i (x.val : q1).records)
  have he : Function.Injective e := by
    intro x y heq
    have hbase := congrArg (fun w : ↥(q16 T n) × Truncated i => w.1.val) heq
    apply Subtype.ext
    apply Subtype.ext
    apply q2 hbase
    apply records_ext (h := congrArg Prod.snd heq)
    · intro j hj
      exact (ball_bound hW (mem_fball.mp x.property)).records_zero j
        (hi.trans_le (distance_mono.monotone (by omega)))
    · intro j hj
      exact (ball_bound hW (mem_fball.mp y.property)).records_zero j
        (hi.trans_le (distance_mono.monotone (by omega)))
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  rw [b_eq_card, b_eq_card]
  exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ (truncated_card_le i))

private def zeroBox (W : ℕ) : Subgroup G where
  carrier := {x | height x = 0 ∧ q14 W (x : q1)}
  one_mem' := ⟨height_one, bounded_mono (Nat.zero_le W) bounded_one⟩
  mul_mem' := by
    rintro x y ⟨hx, hX⟩ ⟨hy, hY⟩
    have hh : height (x*y) = 0 := by simp [hx, hy]
    have hx' : (x : q1).base.height = 0 := hx
    refine ⟨hh, ⟨by change |height (x*y)| ≤ _; simp [hh], ?_, ?_⟩⟩
    · simpa only [Subgroup.coe_mul, ext_mul_base, base_mul_lamps, hx', translate_zero] using
        fits_add hX.lamps_fit hY.lamps_fit
    · intro i hi
      have e := record_outside hX.lamps_fit hY.lamps_fit hi
      funext r
      simp only [Subgroup.coe_mul, ext_mul_records, hx', translate_zero, translateRecords_zero,
        Pi.add_apply, hX.records_zero i hi, hY.records_zero i hi, e, Pi.zero_apply, add_zero]
  inv_mem' := by
    rintro x ⟨hx, hX⟩
    have hh : height x⁻¹ = 0 := by simp [hx]
    have hx' : (x : q1).base.height = 0 := hx
    refine ⟨hh, ⟨by change |height x⁻¹| ≤ _; simp [hh], ?_, ?_⟩⟩
    · simpa only [Subgroup.coe_inv, ext_inv_base, base_inv_lamps, hx', neg_zero, translate_zero,
        lamps_neg] using hX.lamps_fit
    · intro i hi
      have e := record_outside hX.lamps_fit hX.lamps_fit hi
      funext r
      simp only [Subgroup.coe_inv, ext_inv_records, hx', neg_zero, translateRecords_zero,
        Pi.add_apply, hX.records_zero i hi, e, Pi.zero_apply, add_zero]

private instance (W : ℕ) : Finite (zeroBox W) := by
  let e (x : zeroBox W) : (↥(q17 W) → Bits) × Truncated (2*W) :=
    (fun j => (x.val : q1).base.lamps j, truncate (2*W) (x.val : q1).records)
  have he : Function.Injective e := by
    intro x y heq
    have hx : height x.val = 0 ∧ q14 W (x.val : q1) := x.property
    have hy : height y.val = 0 ∧ q14 W (y.val : q1) := y.property
    apply Subtype.ext
    apply Subtype.ext
    apply q2
    · exact Base.ext (lamps_ext hx.2.lamps_fit hy.2.lamps_fit
        (congrFun (congrArg Prod.fst heq))) (hx.1.trans hy.1.symm)
    · apply records_ext (h := congrArg Prod.snd heq)
      · intro j hj
        exact hx.2.records_zero j (by have := index_le_distance j; omega)
      · intro j hj
        exact hy.2.records_zero j (by have := index_le_distance j; omega)
  exact Finite.of_injective e he

private def layer (R N : ℕ) : (↥(q17 N) × zeroBox R) ↪ G where
  toFun x := step x.1.val * x.2.val
  inj' := by
    intro x y h
    have h₁ : x.1.val = y.1.val := by
      have hx : height x.2.val = 0 := (show height x.2.val = 0 ∧ _ from x.2.property).1
      have hy : height y.2.val = 0 := (show height y.2.val = 0 ∧ _ from y.2.property).1
      simpa only [height_mul, height_step, hx, hy, add_zero] using congrArg height h
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext (mul_left_cancel (by simpa only [h₁] using h)))

private def rectangle (R N : ℕ) : Finset G :=
  letI := Fintype.ofFinite (zeroBox R)
  Finset.univ.map (layer R N)

private theorem mem_rectangle {R N : ℕ} {x : G} :
    x ∈ rectangle R N ↔ ∃ j ∈ q17 N, ∃ k ∈ zeroBox R, step j * k = x := by
  unfold rectangle
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, h⟩
    exact ⟨j, hj, k, hk, h⟩
  · rintro ⟨j, hj, k, hk, rfl⟩
    exact ⟨(⟨j, hj⟩, ⟨k, hk⟩), rfl⟩

private theorem rectangle_card (R N : ℕ) :
    (rectangle R N).card = (2*N+1) * Nat.card (zeroBox R) := by
  let _ := Fintype.ofFinite (zeroBox R)
  simp only [rectangle, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    window_card, Nat.card_eq_fintype_card]

/-- Følner sets are rectangles of translates of finite subgroups of the lamp layer. -/
private theorem folner : Folner G := by
  classical
  let _ : DecidableEq G := fun _ _ => Classical.propDecidable _
  intro S ε hε
  obtain ⟨W, _, hW⟩ := finite_bound S
  obtain ⟨m, hm⟩ := exists_nat_gt ((2*(W : ℝ))/ε)
  let N := W + m
  have hN : W ≤ N := Nat.le_add_right _ _
  have hεN : 2*(W : ℝ) ≤ ε * (2*(N : ℝ)+1) := by
    have h := (div_lt_iff₀ hε).mp hm
    have hmN : (m : ℝ) ≤ 2*(N : ℝ)+1 := by
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_left m W
      linarith
    exact (h.trans_le (mul_le_mul_of_nonneg_right hmN hε.le)).le.trans (by rw [mul_comm])
  let correction (s : G) (j : ℤ) := (step (height s + j))⁻¹ * s * step j
  let C := (S.product (q17 N)).image (fun x => correction x.1 x.2)
  obtain ⟨R, _, hR⟩ := finite_bound C
  have correction_mem {s : G} (hs : s ∈ S) {j : ℤ} (hj : j ∈ q17 N) :
      correction s j ∈ zeroBox R := by
    refine ⟨by simp [correction], hR (correction s j) ?_⟩
    change correction s j ∈ (S.product (q17 N)).image (fun x : G × ℤ =>
      correction x.1 x.2)
    exact Finset.mem_image.mpr ⟨(s,j), Finset.mem_product.mpr ⟨hs,hj⟩, rfl⟩
  let F := rectangle R N
  let E := rectangle R (N-W)
  have hEF : E ⊆ F := by
    intro x hx
    obtain ⟨j, hj, k, hk, rfl⟩ := mem_rectangle.mp hx
    exact mem_rectangle.mpr ⟨j, mem_window.mpr ((mem_window.mp hj).trans
      (Int.ofNat_le.mpr (Nat.sub_le _ _))), k, hk, rfl⟩
  refine ⟨F, ⟨step 0 * 1, mem_rectangle.mpr ⟨0, mem_window.mpr (by simp), 1,
    (zeroBox R).one_mem, rfl⟩⟩, ?_⟩
  intro s hs
  have hsafe {x : G} (hx : x ∈ E) : s*x ∈ F := by
    obtain ⟨j, hj, k, hk, rfl⟩ := mem_rectangle.mp hx
    have hh : |height s| ≤ (W : ℤ) := (hW s hs).height_le
    have hjN : j ∈ q17 N := mem_window.mpr ((mem_window.mp hj).trans
      (Int.ofNat_le.mpr (Nat.sub_le _ _)))
    have hhj : height s + j ∈ q17 N := by
      apply mem_window.mpr
      have hj' := mem_window.mp hj
      rw [Int.ofNat_sub hN] at hj'
      exact (abs_add_le _ _).trans (by omega)
    refine mem_rectangle.mpr ⟨height s+j, hhj, correction s j * k,
      (zeroBox R).mul_mem (correction_mem hs hjN) hk, ?_⟩
    simp [correction, mul_assoc]
  have hsub : F.image (s * ·) \ F ⊆ (F \ E).image (s * ·) := by
    intro x hx
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hyF, fun hyE => hn (hsafe hyE)⟩)
  have hcard : (F.image (s * ·) \ F).card ≤ (F \ E).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hdiff : (F \ E).card = 2*W * Nat.card (zeroBox R) := by
    rw [Finset.card_sdiff_of_subset hEF]
    change (rectangle R N).card - (rectangle R (N-W)).card = _
    rw [rectangle_card, rectangle_card, ← Nat.sub_mul]
    congr 1
    omega
  calc
    ((F.image (s * ·) \ F).card : ℝ) ≤ ((F \ E).card : ℝ) := by exact_mod_cast hcard
    _ = (2*(W : ℝ)) * (Nat.card (zeroBox R) : ℝ) := by rw [hdiff]; push_cast; ring
    _ ≤ (ε * (2*(N : ℝ)+1)) * (Nat.card (zeroBox R) : ℝ) :=
      mul_le_mul_of_nonneg_right hεN (Nat.cast_nonneg _)
    _ = ε * (F.card : ℝ) := by
      change _ = ε * ((rectangle R N).card : ℝ)
      rw [rectangle_card]
      push_cast
      ring

private def initial : Finset G := by classical exact {t, a*t}

private theorem initial_generates : Generates initial := by
  classical
  let K := Subgroup.closure (initial : Set G)
  have ht : t ∈ K := Subgroup.subset_closure (by simp [initial])
  have hat : a*t ∈ K := Subgroup.subset_closure (by simp [initial])
  have ha : a ∈ K := by simpa using K.mul_mem hat (K.inv_mem ht)
  apply top_unique
  intro x _
  have hh : generated ≤ K.map generated.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    rcases (show y = lamp 0 ∨ y = move 1 by simpa using hy) with rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨t, ht, rfl⟩
  obtain ⟨y, hy, he⟩ := hh x.property
  exact (show y = x from Subtype.ext he) ▸ hy

private def q15 (u : Bool) : G := if u then a*t else t

private theorem binary_mem (u : Bool) : q15 u ∈ initial := by
  cases u <;> simp [q15, initial]

private theorem binary_height (u : Bool) : height (q15 u) = 1 := by
  cases u <;> rfl

private theorem binary_lamps (u : Bool) (x : ℤ) :
    (q13 (q15 u)).lamps x = if u = true ∧ x = 0 then 1 else 0 := by
  classical
  cases u <;> simp [q15, q13, t, a, move, lamp, Finsupp.single_apply, eq_comm]

private def q10 : (n : ℕ) → (Fin n → Bool) → List G
  | 0, _ => []
  | n+1, u => q15 (u 0) :: q10 n (fun j => u j.succ)

private theorem binary_length (n : ℕ) (u : Fin n → Bool) : (q10 n u).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [q10, ih]

private theorem binary_letters {n : ℕ} {u : Fin n → Bool} {x : G} (hx : x ∈ q10 n u) :
    x ∈ initial := by
  induction n with
  | zero => simp [q10] at hx
  | succ n ih =>
    rw [q10, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact binary_mem _
    · exact ih hx

private theorem binary_negative (n : ℕ) (u : Fin n → Bool) {x : ℤ} (hx : x < 0) :
    (q13 (q10 n u).prod).lamps x = 0 := by
  induction n generalizing x with
  | zero => simp [q10]
  | succ n ih =>
    simp only [q10, List.prod_cons, map_mul, base_mul_lamps, Finsupp.coe_add, Pi.add_apply,
      binary_lamps, q6]
    change (if u 0 = true ∧ x = 0 then 1 else 0) +
      (q13 (q10 n _).prod).lamps (x-height (q15 (u 0))) = 0
    rw [binary_height, ih _ (by omega), if_neg (by omega), add_zero]

private theorem binary_zero (n : ℕ) (u : Fin (n+1) → Bool) :
    (q13 (q10 (n+1) u).prod).lamps 0 = if u 0 then 1 else 0 := by
  simp only [q10, List.prod_cons, map_mul, base_mul_lamps, Finsupp.coe_add, Pi.add_apply,
    binary_lamps, q6]
  change (if u 0 = true ∧ True then 1 else 0) +
    (q13 (q10 n _).prod).lamps (0-height (q15 (u 0))) = _
  rw [binary_height, binary_negative _ _ (by omega)]
  simp

private theorem binary_injective (n : ℕ) :
    Function.Injective (fun u : Fin n → Bool => q13 (q10 n u).prod) := by
  induction n with
  | zero =>
    intro u v _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro u v huv
    have h0 := congrArg (fun x : Base => x.lamps 0) huv
    simp only [binary_zero] at h0
    have hbit : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all
    simp only [q10, List.prod_cons, map_mul, hbit] at huv
    have htail := ih (mul_left_cancel huv)
    funext j
    exact Fin.cases hbit (fun k => congrFun htail k) j

private theorem exponential (n : ℕ) : (2 : ℝ) ^ n ≤ b initial n := by
  classical
  let e (u : Fin n → Bool) : ↥(q16 initial n) :=
    ⟨(q10 n u).prod, mem_fball.mpr ⟨q10 n u, (binary_length n u).le,
      fun x hx => Or.inl (binary_letters hx), rfl⟩⟩
  have he : Function.Injective e := fun _ _ h =>
    binary_injective n (congrArg (fun y : q16 initial n => q13 y.val) h)
  have h := Fintype.card_le_of_injective e he
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at h
  rw [b_eq_card]
  exact_mod_cast h

private def q12 (S : Finset G) : Finset Base := by
  classical
  exact S.image q13

private theorem quotient_b_nonneg (S : Finset G) (n : ℕ) :
    0 ≤ b (q12 S) n := by
  rw [b_eq_card]
  positivity

/-- A pinched lower bound must already hold at the level of exponential rates in the
lamplighter quotient, by submultiplicativity and the radii below the next recorded q7. -/
private theorem quotient_lower {S : Finset G} {W : ℕ} {K M : ℝ} (hK : 0 < K)
    (hW : ∀ x ∈ letters S, q14 W (x : q1))
    (h : ∀ n : ℕ, K * Real.exp (M*n) ≤ b S n) (n : ℕ) :
    Real.exp (M*n) ≤ b (q12 S) n := by
  by_contra! hbad
  let T := q12 S
  let u := b T n / Real.exp (M*n)
  have hu₀ : 0 ≤ u := div_nonneg (quotient_b_nonneg S n) (Real.exp_pos _).le
  have hu₁ : u < 1 := (div_lt_one (Real.exp_pos _)).mpr hbad
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (1/4 : ℝ) by norm_num) hu₁
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hK (show (1/2 : ℝ) < 1 by norm_num)
  let i := max (2*W*(n*m)+1) j
  let c := cutoff i
  have hic : i ≤ c := index_le_cutoff i
  have hjc : j ≤ c := (le_max_right _ _).trans hic
  have hlt : 2*W*(n*m) < c := (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans hic)
  let N := n*(m*c)
  have hN : W*N + W*N < q7 (i+1) := by
    rw [distance_succ]
    change W*N + W*N < c^2
    calc
      W*N + W*N = (2*W*(n*m))*c := by dsimp [N]; ring
      _ < c*c := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ = c^2 := by ring
  have hexp : Real.exp (M*(N : ℝ)) = (Real.exp (M*(n : ℝ)))^(m*c) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [N]
    push_cast
    ring
  have hpow : b T n = u * Real.exp (M*n) :=
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
  have hsmall : u^m * 2 ≤ (1/2 : ℝ) := by linarith
  have hpos : 0 ≤ u^m * 2 := by positivity
  have hn := calc
    K * Real.exp (M*(N : ℝ)) ≤ b S N := h N
    _ ≤ b T N * 2^c := bounded_ball_card hW hN
    _ ≤ (b T n)^(m*c) * 2^c := by gcongr; exact b_mul T n (m*c)
    _ = (u^m * 2)^c * Real.exp (M*(N : ℝ)) := by
      rw [hpow, hexp, mul_pow, pow_mul u, mul_pow]
      ring
    _ ≤ (1/2 : ℝ)^c * Real.exp (M*(N : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hsmall _) (Real.exp_pos _).le
    _ < K * Real.exp (M*(N : ℝ)) := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjc).trans_lt hj
  exact (lt_irrefl _ hn)

private def q8 : List G → Finset ℤ
  | [] => {0}
  | x :: l => insert 0 ((q8 l).map (Equiv.addLeft (height x)).toEmbedding)

private theorem zero_mem_positions (l : List G) : (0 : ℤ) ∈ q8 l := by
  cases l <;> simp [q8]

private theorem mem_positions {j : ℤ} {l : List G} :
    j ∈ q8 l ↔ ∃ u v : List G, u ++ v = l ∧ height u.prod = j := by
  induction l generalizing j with
  | nil => simp [q8, eq_comm]
  | cons x l ih =>
    rw [q8, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨[], x::l, rfl, height_one⟩
      · obtain ⟨u, v, huv, hu⟩ := ih.mp hk
        exact ⟨x::u, v, by simp [huv], by simp [hu, Equiv.addLeft]⟩
    · rintro ⟨u, v, huv, hu⟩
      cases u with
      | nil => exact Or.inl (by simpa using hu.symm)
      | cons y u =>
        simp only [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, huv⟩ := huv
        exact Or.inr ⟨height u.prod, ih.mpr ⟨u, v, huv, rfl⟩,
          by simpa [Equiv.addLeft] using hu⟩

private theorem height_mem_positions (l : List G) : height l.prod ∈ q8 l :=
  mem_positions.mpr ⟨l, [], by simp, rfl⟩

private theorem diameter_positions {W : ℕ} (l : List G) (hl : ∀ x ∈ l, |height x| ≤ (W : ℤ)) :
    ∀ x ∈ q8 l, ∀ y ∈ q8 l, |x-y| ≤ (W : ℤ) * (q8 l).card := by
  induction l with
  | nil => simp [q8]
  | cons a l ih =>
    let P := (q8 l).map (Equiv.addLeft (height a)).toEmbedding
    have hc : P.card = (q8 l).card := Finset.card_map _
    have ha : height a ∈ P := by
      apply Finset.mem_map.mpr
      exact ⟨0, zero_mem_positions _, by simp [Equiv.addLeft]⟩
    have hP (x : ℤ) (hx : x ∈ P) (y : ℤ) (hy : y ∈ P) :
        |x-y| ≤ (W : ℤ) * P.card := by
      change x ∈ (q8 l).map (Equiv.addLeft (height a)).toEmbedding at hx
      change y ∈ (q8 l).map (Equiv.addLeft (height a)).toEmbedding at hy
      obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, hv'⟩ := Finset.mem_map.mp hy
      rw [← hu', ← hv', hc]
      change |height a + u - (height a + v)| ≤ _
      rw [show height a + u - (height a + v) = u-v by omega]
      exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ hu _ hv
    change ∀ x ∈ insert 0 P, ∀ y ∈ insert 0 P, |x-y| ≤ (W : ℤ) * (insert 0 P).card
    by_cases h0 : (0 : ℤ) ∈ P
    · simpa only [Finset.insert_eq_of_mem h0] using hP
    rw [Finset.card_insert_of_notMem h0, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hnear (x : ℤ) (hx : x ∈ P) : |x| ≤ (W : ℤ) * P.card + W := by
      have hh := abs_add_le (x-height a) (height a)
      rw [sub_add_cancel] at hh
      exact hh.trans (add_le_add (hP x hx _ ha) (hl a (by simp)))
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [sub_self, abs_zero]
      positivity
    · simpa only [zero_sub, abs_neg] using hnear y hy
    · simpa only [sub_zero] using hnear x hx
    · exact (hP x hx y hy).trans (le_add_of_nonneg_right (by positivity))

private theorem fits_walk {R W : ℕ} (l : List G) (h : ℤ)
    (hW : ∀ x ∈ l, fits W (q13 x).lamps)
    (hR : ∀ j ∈ q8 l, |h+j| ≤ (R : ℤ)) :
    fits (R+W) (q5 h (q13 l.prod).lamps) := by
  induction l generalizing h with
  | nil => simpa only [List.prod_nil, map_one, base_one_lamps, map_zero] using fits_zero (R+W)
  | cons a l ih =>
    have hh : |h| ≤ (R : ℤ) := by simpa only [add_zero] using hR 0 (zero_mem_positions _)
    have htail (j : ℤ) (hj : j ∈ q8 l) : |h+height a+j| ≤ (R : ℤ) := by
      rw [add_assoc]
      apply hR
      rw [q8, Finset.mem_insert, Finset.mem_map]
      exact Or.inr ⟨j, hj, rfl⟩
    rw [List.prod_cons, map_mul, base_mul_lamps, map_add, ← translate_add]
    exact fits_add (fits_translate hh (hW a (by simp)))
      (ih _ (fun x hx => hW x (List.mem_cons_of_mem _ hx)) htail)

private def narrow (R : ℕ) (x : Base) : Prop :=
  |x.height| ≤ (R : ℤ) ∧ fits R x.lamps

private theorem too_few_positions {W k : ℕ} (l : List G)
    (hW : ∀ x ∈ l, q14 W (x : q1)) (hk : (q8 l).card ≤ k) :
    narrow (W*k + W) (q13 l.prod) := by
  have hz (j : ℤ) (hj : j ∈ q8 l) : |j| ≤ ((W*k : ℕ) : ℤ) := by
    have hh := diameter_positions l (fun x hx => (hW x hx).height_le) j hj
      0 (zero_mem_positions _)
    rw [sub_zero] at hh
    exact hh.trans (by push_cast; gcongr)
  refine ⟨(hz _ (height_mem_positions l)).trans (by push_cast; omega), ?_⟩
  have hh := fits_walk l 0 (fun x hx => (hW x hx).lamps_fit) (R := W*k)
    (fun j hj => by simpa only [zero_add] using hz j hj)
  simpa only [translate_zero] using hh

private theorem le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < 2 ^ n := by positivity
    omega

private theorem narrow_card (F : Finset Base) (R : ℕ) :
    (by classical exact (F.filter (narrow R)).card) ≤ 2 ^ (4*R+2) := by
  classical
  let E := F.filter (narrow R)
  have h (x : E) : narrow R x.val := (Finset.mem_filter.mp x.property).2
  let e (x : E) : ↥(q17 R) × (↥(q17 R) → Bits) :=
    ((⟨x.val.height, mem_window.mpr (h x).1⟩ : ↥(q17 R)), fun j => x.val.lamps j)
  have he : Function.Injective e := by
    intro x y heq
    apply Subtype.ext
    apply Base.ext
    · exact lamps_ext (h x).2 (h y).2 (congrFun (congrArg Prod.snd heq))
    · exact congrArg (fun q : ↥(q17 R) × (↥(q17 R) → Bits) => q.1.val) heq
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    window_card] at hc
  refine hc.trans ?_
  have h₂ := le_two_pow (2*R+1)
  calc
    (2*R+1)*2^(2*R+1) ≤ 2^(2*R+1)*2^(2*R+1) := Nat.mul_le_mul_right _ h₂
    _ = 2^(4*R+2) := by rw [← pow_add]; congr 1; omega

private theorem cast_height_inj {i W n : ℕ} (hp : W*n + W*n < q9 i)
    {x y : ℤ} (hx : |x| ≤ ((W*n : ℕ) : ℤ)) (hy : |y| ≤ ((W*n : ℕ) : ℤ))
    (h : (x : ZMod (q9 i)) = (y : ZMod (q9 i))) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (q9 i)).mp h
  have hh : |y-x| ≤ ((W*n + W*n : ℕ) : ℤ) := by
    rw [Nat.cast_add, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add hy (by simpa only [abs_neg] using hx))
  have hs : (y-x).natAbs < (q9 i : ℤ).natAbs := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
    exact hh.trans_lt (Int.ofNat_lt.mpr hp)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hs)).symm

private def wideBall (S : Finset G) (R n : ℕ) : Finset Base := by
  classical
  exact (q16 (q12 S) n).filter (fun x => ¬ narrow R x)

private theorem marker_ball {S : Finset G} (hS : Generates S) :
    ∃ B : ℕ, ∀ i, marker i ∈ ball S (B*(q7 i+1)) := by
  obtain ⟨m, hm⟩ := exists_ball hS a
  obtain ⟨n, hn⟩ := exists_ball hS t
  refine ⟨4*(m+n), fun i => ?_⟩
  let d := q7 i
  have ht : step d ∈ ball S (n*d) := by
    simpa only [step, zpow_natCast] using ball_pow hn d
  have hV := ball_mul (ball_mul ht hm) (ball_inv ht)
  apply ball_mono _ (ball_mul (ball_mul hm hV) (ball_inv (ball_mul hV hm)))
  change m + (n*d + m + n*d) + (n*d + m + n*d + m) ≤ 4*(m+n)*(d+1)
  nlinarith [Nat.zero_le (m*d)]

/-- Each visited height contributes a distinct lift when the q9 exceeds the width
of the word's range of heights. -/
private theorem wide_lifts {S : Finset G} {W n k i C : ℕ}
    (hW : ∀ x ∈ letters S, q14 W (x : q1))
    (hp : W*n + W*n < q9 i)
    (hmarker : marker i ∈ ball S C) :
    ((wideBall S (W*k+W) n).card : ℝ) * (k : ℝ) ≤ b S (n+C) := by
  classical
  let Q := wideBall S (W*k+W) n
  have hex (q : Q) : ∃ l : List G, l.length ≤ n ∧
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ q13 l.prod = q.val := by
    have hq : q.val ∈ q16 (q12 S) n :=
      (Finset.mem_filter.mp q.property).1
    rw [q12, ← image_fball] at hq
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hq
    obtain ⟨l, hl, hs, rfl⟩ := mem_fball.mp hx
    exact ⟨l, hl, hs, e⟩
  choose l hl hs hq using hex
  have hcnt (q : Q) : k ≤ (q8 (l q)).card := by
    by_contra! h
    have hsmall := too_few_positions (l q) (fun x hx =>
      hW x (mem_letters.mpr (Or.inr (hs q x hx)))) h.le
    rw [hq q] at hsmall
    exact (Finset.mem_filter.mp q.property).2 hsmall
  let pick (q : Q) : Fin k ↪ ↥(q8 (l q)) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hcnt q))
  have hspl (q : Q) (j : Fin k) : ∃ u v : List G,
      u ++ v = l q ∧ height u.prod = (pick q j).val :=
    mem_positions.mp (pick q j).property
  choose u v huv hu using hspl
  have hlen (q : Q) (j : Fin k) : (u q j).length + (v q j).length ≤ n := by
    rw [← List.length_append, huv]
    exact hl q
  have hU (q : Q) (j : Fin k) (x : G) (hx : x ∈ u q j) : x ∈ S ∨ x⁻¹ ∈ S := by
    apply hs q
    rw [← huv q j]
    exact List.mem_append_left _ hx
  have hV (q : Q) (j : Fin k) (x : G) (hx : x ∈ v q j) : x ∈ S ∨ x⁻¹ ∈ S := by
    apply hs q
    rw [← huv q j]
    exact List.mem_append_right _ hx
  let e (x : ↥Q × Fin k) : ↥(q16 S (n+C)) :=
    ⟨(u x.1 x.2).prod * marker i * (v x.1 x.2).prod, mem_fball.mpr (by
      have h₁ : (u x.1 x.2).prod ∈ ball S (u x.1 x.2).length :=
        ⟨_, le_rfl, hU x.1 x.2, rfl⟩
      have h₂ : (v x.1 x.2).prod ∈ ball S (v x.1 x.2).length :=
        ⟨_, le_rfl, hV x.1 x.2, rfl⟩
      have hh := hlen x.1 x.2
      exact ball_mono (by omega) (ball_mul (ball_mul h₁ hmarker) h₂))⟩
  have heproj (q : Q) (j : Fin k) : q13 (e (q,j)).val = q.val := by
    change q13 ((u q j).prod * marker i * (v q j).prod) = q.val
    simp only [map_mul, project_marker, mul_one]
    rw [← map_mul, ← List.prod_append, huv, hq]
  have hheight (q : Q) (j : Fin k) :
      |height (u q j).prod| ≤ ((W*n : ℕ) : ℤ) := by
    have hw := words_bound hW (l := u q j)
      (fun x hx => mem_letters.mpr (Or.inr (hU q j x hx)))
    have hh := hlen q j
    exact (bounded_mono (Nat.mul_le_mul_left W (by omega)) hw).height_le
  have hrew (q : Q) (j : Fin k) : (e (q,j)).val =
      ((u q j).prod * marker i * (u q j).prod⁻¹) * (l q).prod := by
    change (u q j).prod * marker i * (v q j).prod = _
    rw [← huv q j, List.prod_append]
    simp [mul_assoc]
  have he : Function.Injective e := by
    rintro ⟨q,j⟩ ⟨q',j'⟩ heq
    have eq : q = q' := Subtype.ext (by
      simpa only [heproj] using congrArg (fun z : q16 S (n+C) => q13 z.val) heq)
    subst q'
    have hconj := congrArg Subtype.val heq
    rw [hrew, hrew] at hconj
    have hconj := mul_right_cancel hconj
    have hcast : ((height (u q j).prod : ℤ) : ZMod (q9 i)) = (height (u q j').prod : ℤ) := by
      by_contra hne
      have hcoord := congrArg (fun z : G =>
        (z : q1).records i (height (u q j).prod : ZMod (q9 i))) hconj
      rw [marker_conj_coord, marker_conj_coord, if_pos rfl, if_neg (Ne.symm hne)] at hcoord
      exact one_ne_zero hcoord
    have hz := cast_height_inj hp (hheight q j) (hheight q j') hcast
    rw [hu, hu] at hz
    exact Prod.ext rfl ((pick q).injective (Subtype.ext hz))
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_coe] at hc
  rw [b_eq_card]
  exact_mod_cast hc

private theorem choices_ge (d : ℕ) : d ≤ choices d :=
  (Nat.le_mul_self d).trans (le_two_pow (d*d))

private theorem two_pow_exp (n : ℕ) : (2 : ℝ)^n = Real.exp ((n : ℝ)*Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem suitable_period (W B : ℕ) {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    ∃ i : ℕ,
      let d := q7 i
      let k := choices d
      let n := k*k
      let R := W*k+W
      W*n+W*n < q9 i ∧
        2*(2 : ℝ)^(4*R+2) ≤ Real.exp (M*(n : ℝ)) ∧
        2*L*Real.exp (M*(↑(B*(d+1)) : ℝ)) < (k : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := ((8*(W : ℝ)+3)*Real.log 2) / M
  let D := (|Real.log (2*L)|+2*M*B) / Real.log 2
  obtain ⟨i, hi⟩ := exists_nat_gt (max (2*(W : ℝ)+1) (max A D))
  let d := q7 i
  let k := choices d
  let n := k*k
  let R := W*k+W
  have hid : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast index_le_distance i
  have hdk : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast choices_ge d
  have hA : A < (k : ℝ) := ((le_max_left A D).trans (le_max_right _ _)).trans_lt
    (hi.trans_le (hid.trans hdk))
  have hD : D < (d : ℝ) := ((le_max_right A D).trans (le_max_right _ _)).trans_lt
    (hi.trans_le hid)
  have hkW : 2*W < k := by
    have h := (le_max_left (2*(W : ℝ)+1) (max A D)).trans_lt (hi.trans_le (hid.trans hdk))
    exact_mod_cast (show (↑(2*W) : ℝ) < (k : ℝ) by push_cast; linarith)
  have hk : 1 ≤ k := choices_pos d
  have hd : 1 ≤ d := distance_pos i
  refine ⟨i, ?_, ?_, ?_⟩
  · have hn : 0 < n := Nat.mul_pos hk hk
    have hnk : k ≤ n := by
      change k ≤ k*k
      exact Nat.le_mul_self k
    change W*n+W*n < k^4
    calc
      W*n+W*n = (2*W)*n := by ring
      _ < n*n := Nat.mul_lt_mul_of_pos_right (hkW.trans_le hnk) hn
      _ = k^4 := by dsimp [n]; ring
  · have hA' := (div_lt_iff₀ hM).mp hA
    have hR : (4*R+3 : ℕ) ≤ (8*W+3)*k := by
      change 4*(W*k+W)+3 ≤ (8*W+3)*k
      nlinarith [Nat.mul_le_mul_left W hk]
    have hR' : (↑(4*R+3 : ℕ) : ℝ) ≤ (8*(W : ℝ)+3)*k := by exact_mod_cast hR
    change 2*(2 : ℝ)^(4*R+2) ≤ Real.exp (M*(n : ℝ))
    rw [← pow_succ', show 4*R+2+1 = 4*R+3 by omega, two_pow_exp]
    apply Real.exp_le_exp.mpr
    have h := (mul_le_mul_of_nonneg_right hR' hlog.le).trans
      (show (8*(W : ℝ)+3)*k*Real.log 2 ≤ M*(n : ℝ) by
        dsimp [n]
        push_cast
        calc
          _ = (((8*(W : ℝ)+3)*Real.log 2) * k) := by ring
          _ ≤ ((k : ℝ)*M) * k := mul_le_mul_of_nonneg_right hA'.le (Nat.cast_nonneg _)
          _ = _ := by ring)
    exact h
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hD' := (div_lt_iff₀ hlog).mp hD
    have hdpos : 0 < (d : ℝ) := by positivity
    have hlogL : Real.log (2*L) ≤ |Real.log (2*L)| * (d : ℝ) := by
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hd')
    have hlinear : M * (↑(B*(d+1)) : ℝ) ≤ (2*M*B)*(d : ℝ) := by
      push_cast
      calc
        M*(B*((d : ℝ)+1)) = (M*B)*((d : ℝ)+1) := by ring
        _ ≤ (M*B)*(2*(d : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    change 2*L*Real.exp (M*(↑(B*(d+1)) : ℝ)) < (↑(choices d) : ℝ)
    rw [choices, Nat.cast_pow, Nat.cast_ofNat, two_pow_exp]
    rw [← Real.exp_log (by positivity : 0 < 2*L), ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    calc
      Real.log (2*L) + M * (↑(B*(d+1)) : ℝ) ≤
          (|Real.log (2*L)|+2*M*B)*(d : ℝ) := by linarith [add_le_add hlogL hlinear]
      _ < ((d : ℝ) * Real.log 2) * d := mul_lt_mul_of_pos_right hD' hdpos
      _ = (↑(d*d) : ℝ) * Real.log 2 := by push_cast; ring

private theorem never_pinched (S : Finset G) (hS : Generates S) : ¬ Pinched S := by
  classical
  rintro ⟨K,L,M,hK,hKL,hM,h⟩
  have hL : 0 < L := hK.trans hKL
  obtain ⟨W, _, hW⟩ := finite_bound (letters S)
  obtain ⟨B,hB⟩ := marker_ball hS
  obtain ⟨i,hperiod,hnarrow,hlarge⟩ := suitable_period W B hM hL
  let d := q7 i
  let k := choices d
  let n := k*k
  let R := W*k+W
  let C := B*(d+1)
  let Q := wideBall S R n
  let T := q12 S
  let F := q16 T n
  let E := F.filter (narrow R)
  have hsum : (E.card : ℝ) + (Q.card : ℝ) = b T n := by
    rw [b_eq_card]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (p := narrow R)
  have hE : (E.card : ℝ) ≤ (2 : ℝ)^(4*R+2) := by
    exact_mod_cast narrow_card F R
  have hQ : Real.exp (M*(n : ℝ))/2 ≤ (Q.card : ℝ) := by
    have h₀ := quotient_lower hK hW (fun j => (h j).1) n
    change 2*(2 : ℝ)^(4*R+2) ≤ Real.exp (M*(n : ℝ)) at hnarrow
    linarith
  have hlifts : (Q.card : ℝ) * (k : ℝ) ≤ b S (n+C) :=
    wide_lifts hW hperiod (hB i)
  have hcontr := calc
    L*Real.exp (M*((n+C : ℕ) : ℝ)) <
        (Real.exp (M*(n : ℝ))/2) * (k : ℝ) := by
      change 2*L*Real.exp (M*(C : ℝ)) < (k : ℝ) at hlarge
      rw [Nat.cast_add, mul_add, Real.exp_add]
      have h' := mul_lt_mul_of_pos_left hlarge (Real.exp_pos (M*(n : ℝ)))
      linarith
    _ ≤ (Q.card : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg _)
    _ ≤ b S (n+C) := hlifts
    _ ≤ L*Real.exp (M*((n+C : ℕ) : ℝ)) := (h (n+C)).2
  exact lt_irrefl _ hcontr

end

end OMA.Mo380373

theorem OMA.solution : type_of% @OMA.S_mo_380373.main := by
  exact ⟨Mo380373.G, inferInstance, ⟨Mo380373.initial, Mo380373.initial_generates⟩,
    Mo380373.folner, ⟨Mo380373.initial, Mo380373.initial_generates, 2, by norm_num,
      Mo380373.exponential⟩, Mo380373.never_pinched⟩
