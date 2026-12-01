import OMAReductions.R_oeis_a146123_R1
import Mathlib

/-!
Axis-compression proof of OMA.R_oeis_a146123_R1.H1.
Adapts the support-rank gap-embedding framework from A146125/A146126
to the sixteen (n-3) x (n-3) windows of sum four (boundary width 3 on each side),
showing that the count is a polynomial of degree at most four for all n >= 12.
-/

namespace A146123H1

open Finset Polynomial OMA.S_oeis_a146123

private abbrev v0 (n : ℕ) := Fin n × Fin n

private def v1 (n r c : ℕ) : Finset (v0 n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧
    c ≤ p.2.val ∧ p.2.val < c + (n - 3)

private def v2 {n : ℕ} (s : Finset (v0 n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def v3 {n : ℕ} (s : Finset (v0 n)) : Prop :=
  (∀ r ≤ 3, ∀ c ≤ 3, ((v1 n r c) ∩ s).card = 4) ∧ v2 s

private def v4 {n : ℕ} (i : Fin n) : Prop := 3 ≤ i.val ∧ i.val < n - 3

private instance {n : ℕ} (i : Fin n) : Decidable (v4 i) := by
  unfold v4; infer_instance

private theorem v5 {n : ℕ} (hn : 6 ≤ n) {s : Finset (v0 n)}
    (hw : ∀ r ≤ 3, ∀ c ≤ 3, ((v1 n r c) ∩ s).card = 4) :
    (s.filter fun p => v4 p.1).card + (s.filter fun p => v4 p.2).card ≤ 8 := by
  have w (r : ℕ) (hr : r ≤ 3) : (s.filter fun p => p ∈ v1 n r r).card = 4 := by
    rw [filter_mem_eq_inter, inter_comm]
    exact hw r hr r hr
  have two : (s.filter fun p => p ∈ v1 n 0 0).card +
      (s.filter fun p => p ∈ v1 n 3 3).card = 8 := by
    rw [w _ (by decide), w _ (by decide)]
  rw [← two]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have ar := p.1.isLt
  have ac := p.2.isLt
  by_cases r0 : 3 ≤ p.1.val <;> by_cases r3 : p.1.val < n - 3 <;>
    by_cases c0 : 3 ≤ p.2.val <;> by_cases c3 : p.2.val < n - 3 <;>
    simp [v1, v4, r0, r3, c0, c3, show 3 + (n - 3) = n by omega] <;> omega

private abbrev v6 (r : ℕ) := Finset (Fin (r + 1))
private abbrev v7 (r c : ℕ) := Finset (Fin r × Fin c)

private def v8 {r : ℕ} (g : v6 r) (i j : Fin r) : Prop :=
  (i.val + 1 = j.val ∧ j.castSucc ∉ g) ∨ (j.val + 1 = i.val ∧ i.castSucc ∉ g)

private def v9 {r c : ℕ} (R : v6 r) (C : v6 c) (p q : Fin r × Fin c) : Prop :=
  (p.1 = q.1 ∧ v8 C p.2 q.2) ∨ (p.2 = q.2 ∧ v8 R p.1 q.1)

private def v10 {r c : ℕ} (R : v6 r) (C : v6 c) (p : Fin r × Fin c) : Prop :=
  p.1.castSucc ∈ R ∨ p.1.succ ∈ R ∨ p.2.castSucc ∈ C ∨ p.2.succ ∈ C

private def v11 {r c : ℕ} (S : v7 r c) (R : v6 r) (C : v6 c) : Prop :=
  ∀ p, (p ∉ S ∧ v10 R C p) ∨ ∃ q, v9 R C p q ∧ (q ∈ S ↔ p ∈ S)

private instance {r c : ℕ} (S : v7 r c) (R : v6 r) (C : v6 c) : Decidable (v11 S R C) := by
  unfold v11 v9 v8 v10
  infer_instance

private def v12 (n r b : ℕ) : ℕ :=
  if b = 0 then (if n = r then 1 else 0)
  else if r + b ≤ n then (n - r - 1).choose (b - 1) else 0

private def v13 {n r : ℕ} (e : Fin r ↪o Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (e ⟨j, h⟩).val else n

private def v14 {n r : ℕ} (e : Fin r ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => v13 e j + 1

private def v15 {n r : ℕ} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) : ℕ :=
  v13 e j - v14 e j

private def v16 {n r : ℕ} (e : Fin r ↪o Fin n) : v6 r :=
  univ.filter (fun j => 0 < v15 e j)

private theorem v17 {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) :
    j ∈ v16 e ↔ v14 e j < v13 e j := by
  simp [v16, v15]

private theorem v18 {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j < r) :
    v13 e j < v13 e (j + 1) := by
  simp only [v13, dif_pos h]
  split <;> rename_i hj
  · exact e.strictMono (show (⟨j, h⟩ : Fin r) < ⟨j + 1, hj⟩ by exact Nat.lt_succ_self _)
  · exact (e ⟨j, h⟩).isLt

private def v19 {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ r then g ⟨j, by omega⟩ else 0

private def v20 {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i ∈ range (j + 1), v19 g i

private theorem v21 {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) :
    v20 g (j + 1) = v20 g j + 1 + v19 g (j + 1) := by
  simp only [v20, sum_range_succ _ (j + 1)]; omega

private theorem v22 {r : ℕ} (g : Fin (r + 1) → ℕ) : StrictMono (v20 g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [v21]; omega

private theorem v23 {r : ℕ} (g : Fin (r + 1) → ℕ) : v20 g r = r + ∑ i, g i := by
  unfold v20
  rw [← Fin.sum_univ_eq_sum_range (v19 g) (r + 1)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [v19, Nat.le_of_lt_succ i.isLt]

private theorem v24 {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    v20 (v15 e) j = v13 e j := by
  induction j with
  | zero => simp [v20, v19, v15, v14]
  | succ j ih =>
    rw [v21, ih (by omega)]
    have hh := v18 e j (by omega)
    simp only [v19, dif_pos h, v15, v14]
    omega

private def v25 (n r : ℕ) := {g : Fin (r + 1) → ℕ // r + ∑ i, g i = n}

private def v26 {n r} (g : v25 n r) : Fin r ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j : Fin r => ⟨v20 g.val j, by
    have h := v22 g.val j.isLt
    rw [v23, g.prop] at h
    exact h⟩) (fun _ _ h => v22 g.val h)

private theorem v27 {n r} (g : v25 n r) (j : ℕ) (h : j ≤ r) :
    v13 (v26 g) j = v20 g.val j := by
  by_cases hh : j < r
  · simp [v13, hh, v26, OrderEmbedding.ofStrictMono]
  · have hj : j = r := by omega
    subst j
    simp [v13, v23, g.prop]

private def v28 (n r : ℕ) : (Fin r ↪o Fin n) ≃ v25 n r where
  toFun e := ⟨v15 e, by
    have h := v24 e r le_rfl
    simpa [v23, v13] using h⟩
  invFun := v26
  left_inv e := by
    ext i
    change v20 (v15 e) i.val = (e i).val
    simpa [v13, i.isLt] using v24 e i.val (Nat.le_of_lt i.isLt)
  right_inv g := by
    apply Subtype.ext
    funext i
    change v15 (v26 g) i = g.val i
    obtain ⟨j, hj⟩ := i
    have hjr := Nat.le_of_lt_succ hj
    unfold v15
    change v13 (v26 g) j - v14 (v26 g) j = _
    rw [v27 g j hjr]
    cases j with
    | zero => simp [v20, v14, v19]
    | succ k =>
      rw [v21]; simp only [v14, v27 g k (by omega)]
      simp [v19, hjr]

private def v29 (n r : ℕ) (s : v6 r) :=
  {g : v25 n r // ∀ i, i ∈ s ↔ 0 < g.val i}

private def v30 (n r : ℕ) (s : v6 r) :
    {e : Fin r ↪o Fin n // v16 e = s} ≃ v29 n r s :=
  (v28 n r).subtypeEquiv <| by
    intro e
    change v16 e = s ↔ ∀ i, i ∈ s ↔ 0 < v15 e i
    constructor
    · rintro rfl i; simp [v16]
    · intro h; ext i; simpa [v16] using (h i).symm

private def v31 {r : ℕ} (s : v6 r) (f : s → ℕ) (i : Fin (r + 1)) :=
  if h : i ∈ s then f ⟨i, h⟩ + 1 else 0

private theorem v32 {r : ℕ} (s : v6 r) (f : s → ℕ) :
    ∑ i, v31 s f i = (∑ i, f i) + s.card := by
  unfold v31
  rw [← sum_attach_eq_sum_dite s (fun i => f i + 1)]
  simp [sum_add_distrib]

private def v33 {n r} {s : v6 r} (g : v29 n r s) (i : s) : ℕ := g.val.val i - 1

private theorem v34 {n r} {s : v6 r} (g : v29 n r s) :
    v31 s (v33 g) = g.val.val := by
  funext i
  by_cases h : i ∈ s
  · have hp := (g.prop i).mp h
    simp [v31, v33, h]; omega
  · have hp := (g.prop i).not.mp h
    simp [v31, h]; omega

private theorem v35 {n r} {s : v6 r} (g : v29 n r s) :
    n = r + (∑ i, v33 g i) + s.card := by
  have h := g.val.prop
  rw [← v34 g, v32] at h
  omega

private def v36 {n r} (s : v6 r) (hn : r + s.card ≤ n) :
    v29 n r s ≃ {f : s → ℕ // ∑ i, f i = n - r - s.card} where
  toFun g := ⟨v33 g, by have h := v35 g; omega⟩
  invFun f := ⟨⟨v31 s f.val, by rw [v32, f.prop]; omega⟩, by
    intro i; by_cases h : i ∈ s <;> simp [v31, h]⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact v34 g
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [v33, v31, i.prop]

private theorem v37 (n r : ℕ) (s : v6 r) :
    Nat.card {e : Fin r ↪o Fin n // v16 e = s} = v12 n r s.card := by
  classical
  rw [Nat.card_congr (v30 n r s)]
  by_cases hn : r + s.card ≤ n
  · let e := (v36 s hn).trans (Sym.equivNatSumOfFintype s (n - r - s.card)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_coe]
    unfold v12
    by_cases hb : s.card = 0
    · simp only [hb, zero_add, Nat.sub_zero, ↓reduceIte]
      by_cases he : n = r
      · simp [he]
      · rw [if_neg he, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_neg hb, if_pos hn]
      have h := Nat.choose_symm (n := s.card + (n - r - s.card) - 1) (k := n - r - s.card) (by omega)
      rw [← h]; congr 1 <;> omega
  · have : IsEmpty (v29 n r s) := ⟨fun g => by have h := v35 g; omega⟩
    simp only [Nat.card_of_isEmpty, v12, if_neg hn]
    split_ifs <;> omega

private theorem v38 {n r} (e : Fin r ↪o Fin n) (i : Fin r) : v13 e i = (e i).val := by
  simp [v13, i.isLt]

private theorem v39 {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) (v : Fin n)
    (hlo : v14 e j ≤ v.val) (hhi : v.val < v13 e j) : v ∉ Set.range e := by
  rintro ⟨u, rfl⟩
  by_cases h : j.val ≤ u.val
  · have hj : j.val < r := lt_of_le_of_lt h u.isLt
    have hh := e.monotone (show (⟨j.val, hj⟩ : Fin r) ≤ u from h)
    simp only [v13, dif_pos hj] at hhi
    exact (not_lt_of_ge hh) hhi
  · obtain ⟨j, hj⟩ := j
    cases j with
    | zero => simp at h
    | succ j =>
      change ¬ j + 1 ≤ u.val at h
      have hjr : j < r := by omega
      have hh := e.monotone (show u ≤ (⟨j, hjr⟩ : Fin r) from by change u.val ≤ j; omega)
      change v13 e j + 1 ≤ (e u).val at hlo
      simp only [v13, dif_pos hjr] at hlo
      exact (not_lt_of_ge hh) hlo

private theorem v40 {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.castSucc ∈ v16 e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ v.val + 1 = (e i).val := by
  rw [v17]
  change v14 e i.val < v13 e i.val ↔ _
  rw [v38]
  constructor
  · intro h
    let v : Fin n := ⟨(e i).val - 1, by have := (e i).isLt; omega⟩
    have hv : v.val + 1 = (e i).val := by dsimp [v]; omega
    refine ⟨v, v39 e i.castSucc v ?_ ?_, hv⟩
    · change v14 e i.val ≤ v.val; omega
    · change v.val < v13 e i.val; rw [v38]; omega
  · rintro ⟨v, hn, hv⟩
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => change 0 < _; omega
    | succ k =>
      have hkr : k < r := by omega
      let l : Fin r := ⟨k, hkr⟩
      have hlt : (e l).val < (e ⟨k + 1, hk⟩).val := e.strictMono (Nat.lt_succ_self k)
      change v13 e k + 1 < _
      rw [v13, dif_pos hkr]
      by_contra! he
      apply hn
      exact ⟨l, Fin.ext (by change (e l).val + 1 ≥ (e ⟨k + 1, hk⟩).val at he; omega)⟩

private theorem v41 {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.succ ∈ v16 e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ (e i).val + 1 = v.val := by
  rw [v17]
  change v13 e i.val + 1 < v13 e (i.val + 1) ↔ _
  rw [v38]
  constructor
  · intro h
    have hb : v13 e (i.val + 1) ≤ n := by
      unfold v13; split <;> first | exact Nat.le_of_lt (Fin.isLt _) | exact le_rfl
    let v : Fin n := ⟨(e i).val + 1, by omega⟩
    exact ⟨v, v39 e i.succ v (by change v13 e i.val + 1 ≤ _; rw [v38]) h, rfl⟩
  · rintro ⟨v, hn, hv⟩
    have hh := v18 e i.val i.isLt
    rw [v38] at hh
    by_contra! he
    have heq : v13 e (i.val + 1) = v.val := by omega
    by_cases hs : i.val + 1 < r
    · exact hn ⟨⟨i.val + 1, hs⟩, Fin.ext (by simpa [v13, hs] using heq)⟩
    · simp [v13, hs] at heq; have := v.isLt; omega

private theorem v42 {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    (i.castSucc ∈ v16 e ∨ i.succ ∈ v16 e) ↔
      ∃ k : Fin n, k ∉ Set.range e ∧ ((e i).val + 1 = k.val ∨ k.val + 1 = (e i).val) := by
  rw [v40, v41]; grind

private theorem v43 {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    (i.val + 1 = j.val ∧ j.castSucc ∉ v16 e) ↔ (e i).val + 1 = (e j).val := by
  rw [v17]
  change (i.val + 1 = j.val ∧ ¬ v14 e j.val < v13 e j.val) ↔ _
  rw [v38]
  constructor
  · rintro ⟨h, hg⟩
    rw [← h] at hg
    change ¬ v13 e i.val + 1 < (e j).val at hg
    rw [v38] at hg
    have hh : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    omega
  · intro h
    have hij : i < j :=
      e.lt_iff_lt.mp (show e i < e j by change (e i).val < (e j).val; omega)
    have hval : i.val < j.val := hij
    have hrank : i.val + 1 = j.val := by
      by_contra! hg
      let u : Fin r := ⟨i.val + 1, by have := j.isLt; omega⟩
      have ha : (e i).val < (e u).val := e.strictMono (Nat.lt_succ_self _)
      have hb : (e u).val < (e j).val :=
        e.strictMono (show u < j from by change i.val + 1 < j.val; omega)
      omega
    refine ⟨hrank, ?_⟩
    rw [← hrank]; change ¬ v13 e i.val + 1 < (e j).val; rw [v38]; omega

private theorem v44 {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    v8 (v16 e) i j ↔ (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  simp only [v8, v43]

private def v45 {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : v7 r c) : v7 n n :=
  S.image fun p => (er p.1, ec p.2)

private theorem v46 {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n) :
    Function.Injective (fun p : Fin r × Fin c => (er p.1, ec p.2)) :=
  fun _ _ h => Prod.ext (er.injective (congrArg Prod.fst h)) (ec.injective (congrArg Prod.snd h))

private theorem v47 {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : v7 r c) : (v45 er ec S).card = S.card :=
  card_image_of_injective _ (v46 er ec)

private def v48 {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) : Prop :=
  e 0 = 0 ∧ e (Fin.last (r + 1)) = Fin.last (m + 1)

private def v49 {r : ℕ} (g : v6 r) : Prop :=
  (0 : Fin (r + 1)) ∉ g ∧ Fin.last r ∉ g

private theorem v50 {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) :
    v49 (v16 e) ↔ v48 e := by
  have hi : 0 < r + 2 := by omega
  have hfirst : v13 e 0 = (e 0).val := by simp [v13, hi]
  have hlast : v13 e (r + 1) = (e (Fin.last (r + 1))).val := by
    simp only [v13, dif_pos (by omega : r + 1 < r + 2)]; rfl
  have hprevious : v14 e (r + 2) = (e (Fin.last (r + 1))).val + 1 := by
    simp only [v14, hlast]
  change (¬ (0 : Fin (r + 2 + 1)) ∈ v16 e) ∧ (¬ Fin.last (r + 2) ∈ v16 e) ↔ _
  simp only [v17, Fin.val_zero, Fin.val_last, hfirst, hprevious]
  have hend : v13 e (r + 2) = m + 2 := by simp only [v13, dif_neg (Nat.lt_irrefl _)]
  rw [hend]
  change (¬ 0 < (e 0).val) ∧ (¬ (e (Fin.last (r + 1))).val + 1 < m + 2) ↔ v48 e
  simp only [v48, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  omega

private def v51 {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) := (er p.1, ec p.2)

private theorem v52 {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : v7 r c) (p : Fin r × Fin c) : v51 er ec p ∈ v45 er ec S ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    have h1 := er.injective (congrArg Prod.fst he)
    have h2 := ec.injective (congrArg Prod.snd he)
    exact (Prod.ext h1 h2 : q = p) ▸ hq
  · exact fun h => mem_image.mpr ⟨_, h, rfl⟩

private theorem v53 {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p q : Fin r × Fin c) :
    Adj (v51 er ec p) (v51 er ec q) ↔ v9 (v16 er) (v16 ec) p q := by
  simp only [Adj, v51, v9, v44, er.injective.eq_iff, ec.injective.eq_iff]

private theorem v54 {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : v7 r c) (q : Fin n × Fin n)
    (hout : q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) : q ∉ v45 er ec S := by
  rintro h
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact hout.elim (fun h => h ⟨p.1, rfl⟩) (fun h => h ⟨p.2, rfl⟩)

private theorem v55 {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) :
    v10 (v16 er) (v16 ec) p ↔
      ∃ q : Fin n × Fin n, Adj (v51 er ec p) q ∧
        (q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) := by
  have hh : v10 (v16 er) (v16 ec) p ↔
      (p.1.castSucc ∈ v16 er ∨ p.1.succ ∈ v16 er) ∨
        (p.2.castSucc ∈ v16 ec ∨ p.2.succ ∈ v16 ec) := by
    unfold v10
    tauto
  rw [hh, v42, v42]
  constructor
  · rintro (⟨k, hk, hd⟩ | ⟨k, hk, hd⟩)
    · exact ⟨(k, ec p.2), Or.inr ⟨rfl, hd⟩, Or.inl hk⟩
    · exact ⟨(er p.1, k), Or.inl ⟨rfl, hd⟩, Or.inr hk⟩
  · rintro ⟨⟨u, v⟩, ha, hout⟩
    change ((er p.1 = u ∧ _) ∨ (ec p.2 = v ∧ _)) at ha
    rcases ha with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact Or.inr ⟨v, hout.resolve_left (fun h => h ⟨_, rfl⟩), hd⟩
    · exact Or.inl ⟨u, hout.resolve_right (fun h => h ⟨_, rfl⟩), hd⟩

private theorem v56 {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ∃ y : Fin n, x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  by_cases h : x.val + 1 < n
  · exact ⟨⟨_, h⟩, Or.inl rfl⟩
  · exact ⟨⟨x.val - 1, by omega⟩, Or.inr (by simp; omega)⟩

private theorem v57 {n r c : ℕ} (hn : 2 ≤ n) (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : v7 r c) :
    v2 (v45 er ec S) ↔ v11 S (v16 er) (v16 ec) := by
  constructor
  · intro h p
    obtain ⟨q, had, hm⟩ := h (v51 er ec p)
    by_cases hr : q.1 ∈ Set.range er
    · by_cases hc : q.2 ∈ Set.range ec
      · obtain ⟨i, hi⟩ := hr
        obtain ⟨j, hj⟩ := hc
        have hq : v51 er ec (i, j) = q := Prod.ext hi hj
        rw [← hq] at had hm
        exact Or.inr ⟨(i, j), (v53 er ec _ _).mp had,
          by simpa only [v52] using hm⟩
      · have hout := Or.inr (a := q.1 ∉ Set.range er) hc
        exact Or.inl ⟨fun hp => v54 er ec S q hout
          (hm.mpr ((v52 er ec S p).mpr hp)),
          (v55 er ec p).mpr ⟨q, had, hout⟩⟩
    · have hout := Or.inl (b := q.2 ∉ Set.range ec) hr
      exact Or.inl ⟨fun hp => v54 er ec S q hout
        (hm.mpr ((v52 er ec S p).mpr hp)),
        (v55 er ec p).mpr ⟨q, had, hout⟩⟩
  · intro hv ⟨x, y⟩
    by_cases hx : x ∈ Set.range er
    · by_cases hy : y ∈ Set.range ec
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        change ∃ q, Adj (v51 er ec (i, j)) q ∧ (_ ↔ v51 er ec (i, j) ∈ _)
        rcases hv (i, j) with ⟨hp, hd⟩ | ⟨q, hq, hm⟩
        · obtain ⟨q, hq, hout⟩ := (v55 er ec _).mp hd
          exact ⟨q, hq, by simp [v54 er ec S q hout, v52, hp]⟩
        · exact ⟨v51 er ec q, (v53 er ec _ _).mpr hq,
            by simpa only [v52] using hm⟩
      · obtain ⟨z, hz⟩ := v56 hn x
        exact ⟨(z, y), Or.inr ⟨rfl, hz⟩, by
          simp [v54 er ec S (z, y) (Or.inr hy),
            v54 er ec S (x, y) (Or.inr hy)]⟩
    · obtain ⟨z, hz⟩ := v56 hn y
      exact ⟨(x, z), Or.inl ⟨rfl, hz⟩, by
        simp [v54 er ec S (x, z) (Or.inl hx),
          v54 er ec S (x, y) (Or.inl hx)]⟩

private noncomputable instance v58 (r n : ℕ) : Fintype (Fin r ↪o Fin n) :=
  Fintype.ofInjective (fun e : Fin r ↪o Fin n => (e : Fin r → Fin n)) DFunLike.coe_injective

private theorem v59 {n r : ℕ} (f : v6 r → ℕ) :
    (∑ e : Fin r ↪o Fin n, f (v16 e)) =
      ∑ g : v6 r, v12 n r g.card * f g := by
  classical
  let g := @v16 n r
  calc
    _ = ∑ z : (s : v6 r) × {e : Fin r ↪o Fin n // g e = s}, f (g z.2.val) :=
      ((Equiv.sigmaFiberEquiv g).sum_comp (fun e => f (g e))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      have hs (x : {e : Fin r ↪o Fin n // g e = s}) : g x.val = s := x.property
      simp_rw [hs]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, v37]
      rfl

private theorem v60 {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∑ x : {x // P x}, f x.val) = ∑ x, if P x then f x else 0 := by
  rw [← sum_subtype (univ.filter P) (by simp) f, sum_filter]

/-! Six boundary positions: three at the front (0, 1, 2) and three at the back (r+3, r+4, r+5). -/

private def v61 (r : ℕ) : Fin (r + 6) := ⟨2, by omega⟩
private def v62 (r : ℕ) : Fin (r + 6) := ⟨r + 3, by omega⟩
private def v63 (r : ℕ) : Fin (r + 6) := ⟨r + 4, by omega⟩
private def v64 (r : ℕ) : Fin (r + 6) := Fin.last (r + 5)

private def v65 {m} (s : Finset (Fin (m + 6))) : Finset (Fin (m + 6)) :=
  insert 0 (insert 1 (insert (v61 m) (insert (v62 m) (insert (v63 m) (insert (v64 m) s)))))

private def v66 {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Prop :=
  e 0 = 0 ∧ e 1 = 1 ∧ e (v61 r) = v61 m ∧ e (v62 r) = v62 m ∧ e (v63 r) = v63 m ∧ e (v64 r) = v64 m

private instance {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Decidable (v66 e) := by
  unfold v66; infer_instance

private def v67 {r : ℕ} (g : v6 (r + 6)) : Prop :=
  v49 g ∧ (1 : Fin (r + 7)) ∉ g ∧ (v61 r).castSucc ∉ g ∧
    (v63 r).castSucc ∉ g ∧ (v64 r).castSucc ∉ g

private instance {r} (g : v6 (r + 6)) : Decidable (v67 g) := by
  unfold v67 v49; infer_instance

private theorem v68 {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) :
    v67 (v16 e) ↔ v66 e := by
  have hc (i j : Fin (r + 6)) (hj : i.val + 1 = j.val) :
      j.castSucc ∉ v16 e ↔ (e i).val + 1 = (e j).val := by
    have h := v44 e i j
    have he : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    unfold v8 at h
    grind
  have l1 := hc 0 1 (by simp)
  have l2 := hc 1 (v61 r) (by simp [v61])
  have h1 := hc (v62 r) (v63 r) (by simp [v62, v63])
  have h2 := hc (v63 r) (v64 r) (by simp [v63, v64])
  have hb := @v50 (r + 4) (m + 4) e
  change v49 (v16 e) ↔ e 0 = 0 ∧ e (v64 r) = v64 m at hb
  change (1 : Fin (r + 7)) ∉ v16 e ↔ (e 0).val + 1 = (e 1).val at l1
  simp only [v67, v66, hb, l1, l2, h1, h2, Fin.ext_iff]
  simp only [v61, v62, v63, v64, Fin.val_zero, Fin.val_one, Fin.val_last]
  omega

private theorem v69 {r m} (e : Fin (r + 6) ↪o Fin (m + 6))
    (s : Finset (Fin (m + 6))) (hr : univ.image e = v65 s) : v66 e := by
  have ex (i : Fin (m + 6)) (hi : i ∈ v65 s) : ∃ j, e j = i := by
    simpa [← hr] using hi
  obtain ⟨i0, hi0⟩ := ex 0 (by simp [v65])
  obtain ⟨i1, hi1⟩ := ex 1 (by simp [v65])
  obtain ⟨i2, hi2⟩ := ex (v61 m) (by simp [v65])
  obtain ⟨u3, hu3⟩ := ex (v62 m) (by simp [v65])
  obtain ⟨u4, hu4⟩ := ex (v63 m) (by simp [v65])
  obtain ⟨u5, hu5⟩ := ex (v64 m) (by simp [v65])
  have h0 : e 0 = 0 := le_antisymm (hi0 ▸ e.monotone (Fin.zero_le i0)) (Fin.zero_le _)
  have h5 : e (v64 r) = v64 m := le_antisymm (Fin.le_last _) (hu5 ▸ e.monotone (Fin.le_last u5))
  have lt01 : (e 0).val < (e 1).val :=
    e.strictMono (show (0 : Fin (r + 6)) < 1 from by change (0 : Fin (r + 6)).val < (1 : Fin (r + 6)).val; simp)
  have lt12 : (e 1).val < (e (v61 r)).val :=
    e.strictMono (show (1 : Fin (r + 6)) < v61 r from by change (1 : Fin (r + 6)).val < 2; simp)
  have lt34 : (e (v62 r)).val < (e (v63 r)).val :=
    e.strictMono (show v62 r < v63 r from by change r + 3 < r + 4; omega)
  have lt45 : (e (v63 r)).val < (e (v64 r)).val :=
    e.strictMono (show v63 r < v64 r from by change r + 4 < r + 5; omega)
  have hi1_pos : 1 ≤ i1.val := by
    by_contra! H
    have J : i1 = 0 := Fin.ext (by change i1.val = 0; omega)
    rw [J, h0] at hi1
    have := congrArg Fin.val hi1
    simp at this
  have h1_le : (e 1).val ≤ 1 := by
    have h := e.monotone (show (1 : Fin (r + 6)) ≤ i1 from by change 1 ≤ i1.val; omega)
    rw [hi1] at h; exact h
  have h1 : e 1 = 1 := Fin.ext (by simp [h0] at lt01; change (e 1).val = 1; omega)
  have hi2_ge : 2 ≤ i2.val := by
    by_contra! H
    have hle : i2 ≤ 1 := by change i2.val ≤ 1; omega
    have hm := e.monotone hle
    rw [hi2, h1] at hm
    change (v61 m).val ≤ (1 : Fin (m + 6)).val at hm
    simp [v61] at hm
  have h2_le : (e (v61 r)).val ≤ 2 := by
    have h := e.monotone (show v61 r ≤ i2 from by change 2 ≤ i2.val; omega)
    rw [hi2] at h; exact h
  have h2 : e (v61 r) = v61 m := Fin.ext (by
    simp [h1] at lt12; change (e (v61 r)).val = 2; omega)
  have hu4_le : u4 ≤ v63 r := by
    by_contra! H
    have eq : u4 = v64 r := Fin.ext (by
      have := u4.isLt; change r + 4 < u4.val at H; change u4.val = r + 5; omega)
    rw [eq, h5] at hu4
    have := congrArg Fin.val hu4
    change m + 5 = m + 4 at this
    omega
  have h4_ge := e.monotone hu4_le
  rw [hu4] at h4_ge
  have h4 : e (v63 r) = v63 m := Fin.ext (by
    change m + 4 ≤ (e (v63 r)).val at h4_ge
    rw [h5] at lt45
    change (e (v63 r)).val < m + 5 at lt45
    change (e (v63 r)).val = m + 4
    omega)
  have hu3_le : u3 ≤ v62 r := by
    by_contra! H
    have hge : v63 r ≤ u3 := by change r + 4 ≤ u3.val; change r + 3 < u3.val at H; omega
    have hm := e.monotone hge
    rw [h4, hu3] at hm
    change m + 4 ≤ m + 3 at hm
    omega
  have h3_ge := e.monotone hu3_le
  rw [hu3] at h3_ge
  have h3 : e (v62 r) = v62 m := Fin.ext (by
    change m + 3 ≤ (e (v62 r)).val at h3_ge
    rw [h4] at lt34
    change (e (v62 r)).val < m + 4 at lt34
    change (e (v62 r)).val = m + 3
    omega)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def v70 {n : ℕ} (s : Fin 4) (i : Fin n) : Prop :=
  s.val ≤ i.val ∧ i.val + (3 - s.val) < n

private instance {n} (s : Fin 4) (i : Fin n) : Decidable (v70 s i) := by
  unfold v70; infer_instance

private theorem v71 {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) (he : v66 e)
    (s : Fin 4) (i : Fin (r + 6)) : v70 s (e i) ↔ v70 s i := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  have H (t : Fin (r + 6)) : e i = e t ↔ i = t := e.injective.eq_iff
  have h0 := H 0; have h1 := H 1; have h2 := H (v61 r)
  have h3 := H (v62 r); have h4 := H (v63 r); have h5 := H (v64 r)
  rw [a0] at h0; rw [a1] at h1; rw [a2] at h2
  rw [a3] at h3; rw [a4] at h4; rw [a5] at h5
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, v61, v62, v63, v64, Fin.val_last] at h0 h1 h2 h3 h4 h5
  have := (e i).isLt; have := i.isLt
  fin_cases s <;> unfold v70 <;> simp <;> omega

private def v72 (n : ℕ) (s : Finset (Fin n)) := s.filter (fun i => 3 ≤ i.val ∧ i.val + 3 < n)
private def v73 {r : ℕ} (i : Fin (r + 6)) : Prop := 3 ≤ i.val ∧ i.val + 3 < r + 6

private def v74 {r c : ℕ} (S : v7 (r + 6) (c + 6)) : Prop :=
  (∀ i, v73 i → i ∈ S.image Prod.fst) ∧
  (∀ j, v73 j → j ∈ S.image Prod.snd)

private def v75 {r c : ℕ} (S : v7 r c) : Prop :=
  ∀ u v : Fin 4, (S.filter (fun p => v70 u p.1 ∧ v70 v p.2)).card = 4

private instance {r c} (S : v7 r c) : Decidable (v75 S) := by unfold v75; infer_instance
private instance {r c} (S : v7 (r + 6) (c + 6)) : Decidable (v74 S) := by
  unfold v74 v73; infer_instance

private def v76 (r c : ℕ) : Finset (v7 (r + 6) (c + 6)) :=
  univ.filter (fun S => v74 S ∧ v75 S)

private def v77 (n : ℕ) : ℕ :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ v76 r c, ∑ R : v6 (r.val + 6), ∑ C : v6 (c.val + 6),
      if v67 R ∧ v67 C ∧ v11 S R C then
        v12 n (r.val + 6) R.card * v12 n (c.val + 6) C.card else 0
    else 0

private theorem v78 {r} (s : Finset (Fin (r + 6))) :
    (∀ i, v73 i → i ∈ s) ↔ v65 s = univ := by
  rw [eq_univ_iff_forall]
  simp only [v65, mem_insert, Fin.ext_iff, Fin.val_zero, Fin.val_one, v61,
    v62, v63, v64, Fin.val_last, v73]
  constructor
  · intro hr i
    have := i.isLt
    by_cases hi : 3 ≤ i.val ∧ i.val + 3 < r + 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr i hi))))))
    · omega
  · intro hr i hi
    specialize hr i
    grind

private theorem v79 {m} (s : Finset (Fin (m + 6))) :
    (v65 s).card = (v72 (m + 6) s).card + 6 := by
  have h : v65 s = v65 (v72 (m + 6) s) := by
    ext i
    simp only [v65, v72, mem_insert, mem_filter, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, v61, v62, v63, v64, Fin.val_last]
    have := i.isLt
    grind
  rw [h]
  simp [v65, v72, v61, v62, v63, v64, Fin.ext_iff]

private theorem v80 {r m} (s : Finset (Fin (r + 6)))
    (e : Fin (r + 6) ↪o Fin (m + 6)) (he : v66 e) :
    v65 (s.image e) = (v65 s).image e := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  simp [v65, a0, a1, a2, a3, a4, a5]

private theorem v81 {n : ℕ} (hn : 6 ≤ n) (s : v7 n n) :
    v75 s ↔ ∀ r ≤ 3, ∀ c ≤ 3, ((v1 n r c) ∩ s).card = 4 := by
  have eq (u v : Fin 4) : s.filter (fun p => v70 u p.1 ∧ v70 v p.2) =
      v1 n u.val v.val ∩ s := by
    ext p
    simp only [mem_filter, v1, mem_inter, mem_univ, true_and, v70]
    have := u.isLt; have := v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r, by omega⟩ ⟨c, by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)

private theorem v82 {n : ℕ} (s : v7 n n) (f : v0 n → Fin n) :
    (v72 n (s.image f)).card ≤ (s.filter fun p => v4 (f p)).card := by
  have eq : v72 n (s.image f) = (s.filter (fun p => v4 (f p))).image f := by
    ext i
    simp only [v72, mem_filter, mem_image, v4]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, b, c⟩
      exact ⟨p, mem_filter.mpr ⟨hp, b, by omega⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp, b, c⟩ := mem_filter.mp hp
      exact ⟨⟨_, hp, rfl⟩, b, by omega⟩
  rw [eq]
  exact card_image_le

private theorem v83 {n : ℕ} (T : v7 n n) (hn : 6 ≤ n) (ht : v75 T) :
    (v72 n (T.image Prod.fst)).card + (v72 n (T.image Prod.snd)).card ≤ 8 :=
  (Nat.add_le_add (v82 T Prod.fst) (v82 T Prod.snd)).trans
    (v5 hn ((v81 hn T).mp ht))

private theorem v84 {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : v66 er) (hec : v66 ec)
    (S : v7 (r + 6) (c + 6)) (h : v74 S) :
    v65 ((v45 er ec S).image Prod.fst) = univ.image er ∧
    v65 ((v45 er ec S).image Prod.snd) = univ.image ec := by
  have hr := (v78 _).mp h.1
  have hc := (v78 _).mp h.2
  constructor
  · rw [← hr, ← v80 _ _ her]
    simp only [v45, image_image, Function.comp_def]
  · rw [← hc, ← v80 _ _ hec]
    simp only [v45, image_image, Function.comp_def]

private theorem v85 {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : v66 er) (hec : v66 ec)
    (S : v7 (r + 6) (c + 6)) :
    v75 (v45 er ec S) ↔ v75 S := by
  have h (u v : Fin 4) :
      (v45 er ec S).filter (fun p => v70 u p.1 ∧ v70 v p.2) =
        v45 er ec (S.filter (fun p => v70 u p.1 ∧ v70 v p.2)) := by
    classical
    simp only [v45, filter_image, v71 er her, v71 ec hec]
  unfold v75
  simp_rw [h, v47]

private abbrev v86 (r m : ℕ) := {e : Fin (r + 6) ↪o Fin (m + 6) // v66 e}

private abbrev v87 (m : ℕ) := (r : Fin 9) × (c : Fin 9) ×
  (_S : {S : v7 (r.val + 6) (c.val + 6) // S ∈ v76 r c ∧ r.val + c.val ≤ 8}) ×
  (v86 r m × v86 c m)

private def v88 {m} (x : v87 m) : v7 (m + 6) (m + 6) :=
  v45 x.2.2.2.1.val x.2.2.2.2.val x.2.2.1.val

private theorem v89 {m} (u : v87 m) : v75 (v88 u) :=
  (v85 _ _ u.2.2.2.1.property u.2.2.2.2.property _).mpr
    ((mem_filter.mp u.2.2.1.property.1).2.2)

private theorem v90 {m} : Function.Injective (@v88 m) := by
  rintro ⟨r, c, ⟨S, hS⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩ ⟨r', c', ⟨T, hT⟩, ⟨fr, hfr⟩, ⟨fc, hfc⟩⟩ he
  change v45 er ec S = v45 fr fc T at he
  obtain ⟨hr, hc⟩ := v84 er ec her hec S (mem_filter.mp hS.1).2.1
  obtain ⟨hr', hc'⟩ := v84 fr fc hfr hfc T (mem_filter.mp hT.1).2.1
  rw [he, hr'] at hr
  rw [he, hc'] at hc
  have rr : r = r' := by
    apply Fin.ext
    have eq := congrArg card hr
    simp only [card_image_of_injective _ er.injective, card_image_of_injective _ fr.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  have cc : c = c' := by
    apply Fin.ext
    have eq := congrArg card hc
    simp only [card_image_of_injective _ ec.injective, card_image_of_injective _ fc.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  subst r'
  subst c'
  have uniqueMap {k : ℕ} (f g : Fin k ↪o Fin (m + 6))
      (hg : univ.image f = univ.image g) : f = g := by
    have hcard : (univ.image f).card = k := by simp [card_image_of_injective _ f.injective]
    apply (orderEmbOfFin_unique' hcard (f := f) (by simp)).trans
    symm
    apply orderEmbOfFin_unique' hcard
    rw [hg]
    simp
  obtain rfl := uniqueMap fr er hr
  obtain rfl := uniqueMap fc ec hc
  have st : S = T := Finset.image_injective (v46 fr fc) he
  subst T
  rfl

private theorem v91 {m : ℕ} (T : v7 (m + 6) (m + 6)) (ht : v75 T) :
    ∃ u : v87 m, v88 u = T := by
  let rows := v65 (T.image Prod.fst)
  let cols := v65 (T.image Prod.snd)
  have hsum := v83 T (by omega) ht
  let r : Fin 9 := ⟨(v72 (m + 6) (T.image Prod.fst)).card, by omega⟩
  let c : Fin 9 := ⟨(v72 (m + 6) (T.image Prod.snd)).card, by omega⟩
  have hr : rows.card = r.val + 6 := v79 _
  have hc : cols.card = c.val + 6 := v79 _
  let er := rows.orderEmbOfFin hr
  let ec := cols.orderEmbOfFin hc
  have erange : univ.image er = rows := image_orderEmbOfFin_univ ..
  have ecrange : univ.image ec = cols := image_orderEmbOfFin_univ ..
  have her := v69 er _ erange
  have hec := v69 ec _ ecrange
  let S : v7 (r.val + 6) (c.val + 6) := univ.filter fun p => (er p.1, ec p.2) ∈ T
  have rang {a b : Fin (m + 6)} (h : (a, b) ∈ T) :
      (∃ i, er i = a) ∧ (∃ j, ec j = b) := by
    constructor
    · have ha : a ∈ rows := by
        simpa [rows, v65] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.fst h))))))
      simpa [← erange] using ha
    · have hb : b ∈ cols := by
        simpa [cols, v65] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.snd h))))))
      simpa [← ecrange] using hb
  have same : v45 er ec S = T := by
    ext ⟨a, b⟩
    constructor
    · rintro hp
      rcases mem_image.mp hp with ⟨⟨i, j⟩, h, he⟩
      rw [← he]
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := rang h
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have marked_mem {k} {e : Fin (k + 6) ↪o Fin (m + 6)} {Z : Finset (Fin (m + 6))}
      (he : v66 e) (i : Fin (k + 6)) (hi : v73 i) (hs : e i ∈ v65 Z) :
      e i ∈ Z := by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = 0 := e.injective (h.trans a0.symm)
      subst i; simp [v73] at hi
    rcases mem_insert.mp hs with h | hs
    · have e1 : i = 1 := e.injective (h.trans a1.symm)
      subst i; simp [v73] at hi
    rcases mem_insert.mp hs with h | hs
    · have e2 : i = v61 k := e.injective (h.trans a2.symm)
      subst i; simp [v73, v61] at hi
    rcases mem_insert.mp hs with h | hs
    · have e3' : i = v62 k := e.injective (h.trans a3.symm)
      subst i; simp [v73, v62] at hi
    rcases mem_insert.mp hs with h | hs
    · have e4' : i = v63 k := e.injective (h.trans a4.symm)
      subst i; simp [v73, v63] at hi
    rcases mem_insert.mp hs with h | hs
    · have e5' : i = v64 k := e.injective (h.trans a5.symm)
      subst i; simp [v73, v64] at hi
    exact hs
  have full : v74 S := by
    constructor
    · intro i hi
      have hrm : er i ∈ rows := erange ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨⟨a, b⟩, htab, ha⟩ := mem_image.mp (marked_mem her i hi hrm)
      change a = er i at ha
      subst a
      obtain ⟨_, ⟨j, rfl⟩⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
    · intro j hj
      have hcm : ec j ∈ cols := ecrange ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨⟨a, b⟩, htab, hb⟩ := mem_image.mp (marked_mem hec j hj hcm)
      change b = ec j at hb
      subst b
      obtain ⟨⟨i, rfl⟩, _⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
  have hblock := (v85 er ec her hec S).mp (same.symm ▸ ht)
  exact ⟨⟨r, c, ⟨S, by simpa [v76, full, hblock] using hsum⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩, same⟩

private noncomputable def v92 {m : ℕ} :
    v87 m ≃ {T : v7 (m + 6) (m + 6) // v75 T} :=
  Equiv.ofBijective (fun u => ⟨v88 u, v89 u⟩)
    ⟨fun _ _ he => v90 (congrArg Subtype.val he), fun ⟨T, hT⟩ => by
      obtain ⟨u, hu⟩ := v91 T hT
      exact ⟨u, Subtype.ext hu⟩⟩

private theorem v93 {m r} (f : v6 (r + 6) → ℕ) :
    (∑ e : v86 r m, f (v16 e.val)) =
      ∑ g : v6 (r + 6), v12 (m + 6) (r + 6) g.card * (if v67 g then f g else 0) := by
  classical
  change (∑ e : {e : Fin (r + 6) ↪o Fin (m + 6) // v66 e}, f (v16 e.val)) = _
  rw [v60 v66 (fun e => f (v16 e))]
  simpa only [v68] using
    v59 (n := m + 6) (r := r + 6) (fun g => if v67 g then f g else 0)

private theorem v94 {r c m} (S : v7 (r + 6) (c + 6)) :
    (∑ er : v86 r m, ∑ ec : v86 c m,
      if v11 S (v16 er.val) (v16 ec.val) then 1 else 0) =
    ∑ R : v6 (r + 6), ∑ C : v6 (c + 6),
      if v67 R ∧ v67 C ∧ v11 S R C then
        v12 (m + 6) (r + 6) R.card * v12 (m + 6) (c + 6) C.card else 0 := by
  classical
  rw [v93 (m := m) (r := r) (fun R => ∑ ec : v86 c m,
      if v11 S R (v16 ec.val) then 1 else 0)]
  apply sum_congr rfl
  intro R _
  by_cases hr : v67 R
  · simp only [hr, if_true, true_and]
    rw [v93 (m := m) (r := c) (fun C => if v11 S R C then 1 else 0), mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hc : v67 C <;> by_cases hv : v11 S R C <;> simp [hc, hv]
  · simp [hr]

set_option maxHeartbeats 1500000 in
private theorem v95 (n : ℕ) (hn : 6 ≤ n) : a n = v77 n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  let ind (T : v7 (m + 6) (m + 6)) : ℕ := if v2 T then 1 else 0
  calc
    _ = ∑ T : {T : v7 (m + 6) (m + 6) // v75 T}, ind T.val := by
      have localCount : a (m + 6) =
          Nat.card {s : Finset (v0 (m + 6)) // v3 s} :=
        SquareWindows.source_binary_count (by omega)
      rw [localCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype (v3 (n := m + 6)), v60, card_filter]
      apply sum_congr rfl
      intro T _
      have bor : v3 T ↔ v75 T ∧ v2 T :=
        and_congr_left fun _ => (v81 hn T).symm
      by_cases h : v75 T <;> by_cases h' : v2 T <;> simp [ind, bor, h, h']
    _ = ∑ u : v87 m, ind (v88 u) :=
      ((v92 (m := m)).sum_comp (fun T => ind T.val)).symm
    _ = v77 (m + 6) := by
      unfold v77 v87
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [Fintype.sum_sigma]
      let count (S : v7 (r.val + 6) (c.val + 6)) :=
        ∑ R : v6 (r.val + 6), ∑ C : v6 (c.val + 6),
          if v67 R ∧ v67 C ∧ v11 S R C then
            v12 (m + 6) (r.val + 6) R.card * v12 (m + 6) (c.val + 6) C.card else 0
      calc
        _ = ∑ S : {S : v7 (r.val + 6) (c.val + 6) // S ∈ v76 r c ∧ r.val + c.val ≤ 8},
              count S.val := by
          apply sum_congr rfl
          intro S _
          rw [Fintype.sum_prod_type]
          simpa only [count, ind, v88, v57 (show 2 ≤ m + 6 by omega)] using
            v94 (m := m) S.val
        _ = _ := by
          rw [v60]
          by_cases h : r.val + c.val ≤ 8
          · simp only [h, and_true, if_pos]
            exact Fintype.sum_extend_by_zero (v76 r c) count
          · simp [h]

private noncomputable def v96 (r b : ℕ) : ℚ[X] :=
  if b = 0 then 0 else C ((b - 1).factorial : ℚ)⁻¹ *
    (descPochhammer ℚ (b - 1)).comp (X - C (↑(r + 1) : ℚ))

private theorem v97 {n r b : ℕ} (hn : r < n) :
    (v96 r b).eval (n : ℚ) = v12 n r b := by
  by_cases hb : b = 0
  · simp [v96, v12, hb, hn.ne']
  have e : (n : ℚ) - (r + 1 : ℕ) = (↑(n - r - 1) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - r), Nat.cast_sub hn.le]; push_cast; ring
  have fac : ((b - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [v96, hb, if_false, eval_mul, eval_C, eval_comp, eval_sub, eval_X, e,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ fac]
  unfold v12
  rw [if_neg hb]
  by_cases h : r + b ≤ n
  · rw [if_pos h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega : n - r - 1 < b - 1)]

private theorem v98 (r b : ℕ) : (v96 r b).natDegree ≤ b - 1 := by
  by_cases hb : b = 0
  · simp [v96, hb]
  rw [v96, if_neg hb]
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add]
  apply natDegree_comp_le.trans
  rw [descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

private noncomputable def v99 : ℚ[X] :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ v76 r c, ∑ R : v6 (r.val + 6), ∑ C : v6 (c.val + 6),
      if v67 R ∧ v67 C ∧ v11 S R C then
        v96 (r.val + 6) R.card * v96 (c.val + 6) C.card else 0
    else 0

private theorem v100 {r} {G : v6 (r + 6)} (hg : v67 G) (j : Fin (r + 7))
    (hj : j ∈ G) : 3 ≤ j.val ∧ j.val ≤ r + 3 := by
  obtain ⟨⟨hz, hl⟩, h1, h2, h4, h5⟩ := hg
  have a0 : j.val ≠ 0 := fun h => hz ((show j = 0 from Fin.ext h) ▸ hj)
  have a1 : j.val ≠ 1 := fun h => h1 ((show j = 1 from Fin.ext h) ▸ hj)
  have a2 : j.val ≠ 2 := fun h => h2 ((show j = (v61 r).castSucc from Fin.ext h) ▸ hj)
  have a4 : j.val ≠ r + 4 := fun h => h4 ((show j = (v63 r).castSucc from Fin.ext h) ▸ hj)
  have a5 : j.val ≠ r + 5 := fun h => h5 ((show j = (v64 r).castSucc from Fin.ext h) ▸ hj)
  have a6 : j.val ≠ r + 6 := fun h => hl ((show j = Fin.last (r + 6) from Fin.ext h) ▸ hj)
  have := j.isLt
  omega

private theorem v101 {m} {G : v6 m} {i j : Fin m} (ht : v8 G i j)
    (k : Fin (m + 1)) (hk : k ∈ G) : (k.val ≤ i.val ↔ k.val ≤ j.val) := by
  rcases ht with ⟨he, ha⟩ | ⟨he, ha⟩
  · have hn : k.val ≠ j.val := fun h => ha ((show k = j.castSucc from Fin.ext h) ▸ hk)
    omega
  · have hn : k.val ≠ i.val := fun h => ha ((show k = i.castSucc from Fin.ext h) ▸ hk)
    omega

private theorem v102 {α : Type*} [DecidableEq α] {r} (S : Finset α) (f : α → Fin (r + 6))
    (G : v6 (r + 6)) (hg : v67 G) (hs : ∀ i, v73 i → i ∈ S.image f)
    (neighbor : ∀ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ k ∈ G, (k.val ≤ (f p).val ↔ k.val ≤ (f q).val)) :
    2 * (G.card - 1) ≤ (S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6)).card := by
  classical
  by_cases h0 : G.card = 0
  · simp [h0]
  have hh : G.card = (G.card - 1) + 1 := by omega
  let e := G.orderEmbOfFin hh
  have mem (i) : e i ∈ G := orderEmbOfFin_mem ..
  let band (i : Fin (G.card - 1)) := S.filter fun p =>
    (e i.castSucc).val ≤ (f p).val ∧ (f p).val < (e i.succ).val
  have valid (i : Fin (G.card - 1)) : 2 ≤ (band i).card := by
    have lt : (e i.castSucc).val < (e i.succ).val := e.strictMono Fin.castSucc_lt_succ
    have hl := v100 hg _ (mem i.castSucc)
    have hr := v100 hg _ (mem i.succ)
    let j : Fin (r + 6) := ⟨(e i.castSucc).val, by omega⟩
    have hi : v73 j := by
      change 3 ≤ (e i.castSucc).val ∧ (e i.castSucc).val + 3 < r + 6; omega
    obtain ⟨p, hp, hf⟩ := mem_image.mp (hs j hi)
    have hpv : (f p).val = (e i.castSucc).val := congrArg Fin.val hf
    obtain ⟨q, hq, hn, hside⟩ := neighbor p hp
    have x := hside _ (mem i.castSucc)
    have y := hside _ (mem i.succ)
    have b1 : p ∈ band i := mem_filter.mpr ⟨hp, by omega⟩
    have v61 : q ∈ band i := mem_filter.mpr ⟨hq, by omega⟩
    have sub : {p, q} ⊆ band i := by simpa [insert_subset_iff] using And.intro b1 v61
    simpa [hn] using card_le_card sub
  have dis : (↑(univ : Finset (Fin (G.card - 1))) : Set (Fin (G.card - 1))).PairwiseDisjoint band := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    have x := (mem_filter.mp hp).2
    have y := (mem_filter.mp hq).2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (e i.succ).val ≤ (e j.castSucc).val :=
        e.monotone (by simpa using h : i.succ ≤ j.castSucc)
      omega
    · have : (e j.succ).val ≤ (e i.castSucc).val :=
        e.monotone (by simpa using h : j.succ ≤ i.castSucc)
      omega
  have sub : univ.biUnion band ⊆ S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨hm, x⟩ := mem_filter.mp hi
    have hl := v100 hg _ (mem i.castSucc)
    have hr := v100 hg _ (mem i.succ)
    exact mem_filter.mpr ⟨hm, by omega⟩
  calc
    2 * (G.card - 1) = ∑ _i : Fin (G.card - 1), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin (G.card - 1), (band i).card := sum_le_sum fun i _ => valid i
    _ = (univ.biUnion band).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

private theorem v103 {r c} (S : v7 (r + 6) (c + 6)) (hs : v75 S) :
    (S.filter (fun p => 3 ≤ p.1.val ∧ p.1.val + 3 < r + 6)).card +
    (S.filter (fun p => 3 ≤ p.2.val ∧ p.2.val + 3 < c + 6)).card ≤ 8 := by
  have a := hs 0 0
  have b := hs 3 3
  rw [← (show _ + _ = 8 from (congrArg₂ Nat.add a b))]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [v70, Fin.isValue, Fin.val_zero, zero_le, true_and,
    Nat.sub_zero, show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero]
  have hr := p.1.isLt
  have hc := p.2.isLt
  split_ifs <;> omega

private theorem v104 {r c} (S : v7 (r + 6) (c + 6))
    (R : v6 (r + 6)) (C : v6 (c + 6))
    (hs : S ∈ v76 r c) (hg : v67 R ∧ v67 C ∧ v11 S R C) :
    (R.card - 1) + (C.card - 1) ≤ 4 := by
  obtain ⟨hfill, hblocks⟩ := (mem_filter.mp hs).2
  have hn (p) (hp : p ∈ S) : ∃ q ∈ S, q ≠ p ∧ v9 R C p q := by
    rcases hg.2.2 p with h | ⟨q, ha, hq⟩
    · exact False.elim (h.1 hp)
    · refine ⟨q, hq.mpr hp, ?_, ha⟩
      rintro rfl
      rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have a := v102 S Prod.fst R hg.1 hfill.1 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · simp [h]
    · exact v101 h k hk)
  have b := v102 S Prod.snd C hg.2.1 hfill.2 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact v101 h k hk
    · simp [h])
  have z := v103 S hblocks
  omega

private theorem v105 : v99.natDegree ≤ 4 := by
  unfold v99
  apply natDegree_sum_le_of_forall_le; intro r _
  apply natDegree_sum_le_of_forall_le; intro c _
  split <;> rename_i h
  · apply natDegree_sum_le_of_forall_le; intro S hS
    apply natDegree_sum_le_of_forall_le; intro R _
    apply natDegree_sum_le_of_forall_le; intro C _
    split <;> rename_i hrc
    · exact natDegree_mul_le.trans ((Nat.add_le_add (v98 _ _) (v98 _ _)).trans
        (v104 S R C hS hrc))
    · simp
  · simp

/-! Row-charge bounds, boundary row pairing, and optional cuts for r in {6, 7, 8}. -/

private theorem v106 {r c} (S : v7 (r + 6) (c + 6)) (hs : v75 S) (u : Fin 4) :
    (S.filter (fun p => v70 u p.1)).card ≤ 8 := by
  have e := congrArg₂ (fun x y : ℕ => x + y) (hs u 0) (hs u 3)
  rw [← (show _ = 8 from e)]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hv := p.2.isLt
  by_cases x : v70 u p.1 <;> by_cases y : v70 0 p.2 <;> by_cases z : v70 3 p.2 <;>
    simp [x, y, z]
  simp only [v70, Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 by decide,
    zero_le, true_and, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at *
  omega

private theorem v107 {r c} (S : v7 (r + 6) (c + 6)) (hs : v75 S) (u : Fin 4)
    (A : Finset (Fin (r + 6))) (hA : ∀ i ∈ A, v70 u i) :
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
  have dis : (↑A : Set (Fin (r + 6))).PairwiseDisjoint (fun i => S.filter (fun p => p.1 = i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have sub : A.biUnion (fun i => S.filter (fun p => p.1 = i)) ⊆ S.filter (fun p => v70 u p.1) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    obtain ⟨hpS, rfl⟩ := mem_filter.mp hpi
    exact mem_filter.mpr ⟨hpS, hA _ hi⟩
  calc
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card
      = (A.biUnion (fun i => S.filter (fun p => p.1 = i))).card := (card_biUnion dis).symm
    _ ≤ (S.filter (fun p => v70 u p.1)).card := card_le_card sub
    _ ≤ 8 := v106 S hs u

private theorem v108 {r c} (S : v7 (r + 6) (c + 6)) (hs : v75 S) (u : Fin 3)
    (v : Fin 4) : (S.filter (fun p => p.1.val = u.val ∧ v70 v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ v70 v p.2)).card := by
  have eq : (S.filter (fun p => p.1.val = u.val ∧ v70 v p.2)).card +
      (S.filter (fun p => v70 u.succ p.1 ∧ v70 v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ v70 v p.2)).card +
      (S.filter (fun p => v70 u.castSucc p.1 ∧ v70 v p.2)).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hu := u.isLt
    by_cases xy : v70 v p.2 <;> by_cases a : p.1.val = u.val <;>
      by_cases b : p.1.val = r + 3 + u.val <;> by_cases x : v70 u.succ p.1 <;>
      by_cases y : v70 u.castSucc p.1 <;> simp [xy, a, b, x, y] <;>
      simp only [v70, Fin.val_succ, Fin.val_castSucc] at x y <;> omega
  rw [hs, hs] at eq
  omega

private theorem v109 {r c} (S : v7 (r + 6) (c + 6)) (hs : v75 S) (u : Fin 3)
    (i j : Fin (r + 6)) (hi : i.val = u.val) (hj : j.val = r + 3 + u.val) :
    i ∈ S.image Prod.fst ↔ j ∈ S.image Prod.fst := by
  have support (k : Fin (r + 6)) : k ∈ S.image Prod.fst ↔
      ∃ v : Fin 4, 0 < (S.filter (fun p => p.1.val = k.val ∧ v70 v p.2)).card := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨v, hv⟩ : ∃ v : Fin 4, v70 v p.2 := by
        by_cases h : p.2.val + 3 < c + 6
        · exact ⟨0, by simpa [v70] using h⟩
        · refine ⟨3, ?_⟩
          have := p.2.isLt
          change 3 ≤ p.2.val ∧ p.2.val + (3 - 3) < c + 6
          omega
      exact ⟨v, card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl, hv⟩⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨p, hp⟩ := card_pos.mp hv
      obtain ⟨h, he, _⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p, h, Fin.ext he⟩
  rw [support, support]
  simp only [hi, hj, v108 S hs u]

private def v110 {m c} (S : v7 m c) (G : v6 m) (C : v6 c) (p : Fin m × Fin c) : Prop :=
  (p ∉ S ∧ v10 G C p) ∨ ∃ q, v9 G C p q ∧ (q ∈ S ↔ p ∈ S)

private theorem v111 {m c} (S : v7 m (c + 6)) (G : v6 m) (C : v6 (c + 6))
    {p : Fin m × Fin (c + 6)} (hm : p.1 ∉ S.image Prod.fst) : v110 S G C p := by
  have hem (j : Fin (c + 6)) : (p.1, j) ∉ S := fun h => hm (mem_image.mpr ⟨_, h, rfl⟩)
  have hp : p ∉ S := hem _
  obtain ⟨j, hj⟩ : ∃ j : Fin (c + 6), p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val := by
    by_cases h : p.2.val + 1 < c + 6
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · have := p.2.isLt; exact ⟨⟨p.2.val - 1, by omega⟩, Or.inr (by simp; omega)⟩
  rcases hj with hj | hj
  · by_cases cut : j.castSucc ∈ C
    · have h : j.castSucc = p.2.succ := Fin.ext (by simpa using hj.symm)
      exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr (h ▸ cut)))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩
  · by_cases cut : p.2.castSucc ∈ C
    · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl cut))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩

private theorem v112 {m c} (S : v7 m (c + 6)) (G T : v6 m) (C : v6 (c + 6))
    (i : Fin m) (k : Fin (m + 1)) (hem : i ∉ S.image Prod.fst)
    (he : i.val = k.val ∨ i.val + 1 = k.val)
    (same : ∀ j, j ≠ k → (j ∈ G ↔ j ∈ T)) : v11 S G C → v11 S T C := by
  intro old p
  have empty (j : Fin (c + 6)) : (i, j) ∉ S := fun hm => hem (mem_image.mpr ⟨_, hm, rfl⟩)
  by_cases onrow : p.1 = i
  · apply v111
    rwa [onrow]
  have near (a : p.1.castSucc = k ∨ p.1.succ = k) : p.1.val + 1 = i.val ∨ i.val + 1 = p.1.val := by
    have hne : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
    rcases a with a | a <;> have hh := congrArg Fin.val a <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at hh <;> omega
  by_cases easy : p ∉ S ∧ (p.1.castSucc = k ∨ p.1.succ = k)
  · obtain ⟨hp, a⟩ := easy
    have ha := near a
    rcases ha with hj | hj
    · by_cases cut : i.castSucc ∈ T
      · have h : i.castSucc = p.1.succ := Fin.ext (by simpa using hj.symm)
        exact Or.inl ⟨hp, Or.inr (Or.inl (h ▸ cut))⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
    · by_cases cut : p.1.castSucc ∈ T
      · exact Or.inl ⟨hp, Or.inl cut⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
  rcases old p with ⟨hp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hp, Or.inl ((same _ (fun heq => easy ⟨hp, Or.inl heq⟩)).mp hg)⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inl ((same _ (fun heq => easy ⟨hp, Or.inr heq⟩)).mp hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ht | ht⟩
    · exact Or.inl hq
    · obtain ⟨step, free⟩ := ht
      by_cases hj : q.1.castSucc = k
      · have hpnear : p.1.succ = k := (Fin.ext step).trans hj
        have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inr hpnear⟩).elim
      · exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩
    · obtain ⟨step, free⟩ := ht
      by_cases hj : p.1.castSucc = k
      · have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inl hj⟩).elim
      · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩

private theorem v113 {r c} (S : v7 (r + 6) (c + 6)) (G : v6 (r + 6)) (C : v6 (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) :
    v11 S (insert k G) C ↔ v11 S (G.erase k) C :=
  ⟨v112 S _ _ C i k hem h (by intro j hj; simp [hj]),
   v112 S _ _ C i k hem h (by intro j hj; simp [hj])⟩

private def v114 {r c} (S : v7 (r + 6) (c + 6)) (G : v6 (r + 6)) (C : v6 (c + 6)) : ℚ :=
  if v67 G ∧ v67 C ∧ v11 S G C then 1 else 0

private theorem v115 {r} (k : Fin (r + 7)) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3)
    (G : v6 (r + 6)) : v67 (insert k G) ↔ v67 (G.erase k) := by
  have z0 : (0 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z1 : (1 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z2 : (v61 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [v61] at this; omega
  have z4 : (v63 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [v63] at this; omega
  have z5 : (v64 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [v64] at this; omega
  have z6 : Fin.last (r + 6) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp [v67, v49, z0, z1, z2, z4, z5, z6]

private theorem v116 {r c} (S : v7 (r + 6) (c + 6)) (C : v6 (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3) :
    ∀ G : v6 (r + 6), v114 S (insert k G) C = v114 S (G.erase k) C := by
  intro G
  simp only [v114, v113 S G C i k hem h, v115 k lo hi G]

private theorem v117 {r c} (S : v7 (r + 6) (c + 6)) (G : v6 (r + 6))
    (C : v6 (c + 6)) (i : Fin (r + 6))
    (hone : (S.filter (fun p => p.1 = i)).card = 1)
    (hup : ∀ j : Fin (r + 6), j.val + 1 = i.val → j ∉ S.image Prod.fst)
    (hdn : ∀ j : Fin (r + 6), i.val + 1 = j.val → j ∉ S.image Prod.fst) :
    ¬ v11 S G C := by
  intro hv
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (S.filter (fun p => p.1 = i)).card)
  obtain ⟨hpS, hpi⟩ := mem_filter.mp hp
  rcases hv p with ⟨hnp, _⟩ | ⟨q, hq, hbits⟩
  · exact hnp hpS
  · have hqS : q ∈ S := hbits.mpr hpS
    rcases hq with ⟨hrow, ht | ht⟩ | ⟨_, ht | ht⟩
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · exact hdn q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)
    · exact hup q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)

private theorem v118 {r c} (S : v7 (r + 6) (c + 6)) (G T : v6 (r + 6))
    (C : v6 (c + 6)) (k : Fin (r + 7)) (hklo : 4 ≤ k.val) (hkhi : k.val ≤ r + 2)
    (hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst)
    (hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst)
    (huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1)
    (hsplit : ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S))
    (same : ∀ u, u ≠ k → (u ∈ G ↔ u ∈ T)) :
    v11 S G C → v11 S T C := by
  intro hv
  let iL : Fin (r + 6) := ⟨k.val - 1, by omega⟩
  let iR : Fin (r + 6) := ⟨k.val, by omega⟩
  have row_unique {i : Fin (r + 6)} (h1 : 3 ≤ i.val) (h2 : i.val < r + 3)
      {a b : Fin (c + 6)} (ha : (i, a) ∈ S) (hb : (i, b) ∈ S) : a = b := by
    by_contra hne
    have hpne : (i, a) ≠ (i, b) := fun h => hne (congrArg Prod.snd h)
    have hsub : ({(i, a), (i, b)} : Finset _) ⊆ S.filter (fun p => p.1 = i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, rfl⟩
    have hc := card_le_card hsub
    simp [hpne, huniq i h1 h2] at hc
  have hiL_lo : 3 ≤ iL.val := by dsimp [iL]; omega
  have hiL_hi : iL.val < r + 3 := by dsimp [iL]; omega
  have hiR_lo : 3 ≤ iR.val := by dsimp [iR]; omega
  have hiR_hi : iR.val < r + 3 := by dsimp [iR]; omega
  have hL_pair : ∃ (iLL : Fin (r + 6)), iLL.val + 1 = iL.val ∧ iL.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iL, j) ∈ S ↔ (iLL, j) ∈ S := by
    obtain ⟨⟨pL1, pL2⟩, hpL⟩ := card_pos.mp (by rw [huniq iL hiL_lo hiL_hi]; omega)
    obtain ⟨hpLS, hpLi⟩ := mem_filter.mp hpL
    dsimp at hpLi; subst hpLi
    rcases hv (iL, pL2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpLS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpLS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pL2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiL_lo hiL_hi hpLS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqR : q1 = iR := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqR
        exact (hsplit pL2 ⟨hpLS, hqS⟩).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hge3 : 3 ≤ q1.val := by
            by_contra! H
            exact hem_lo q1 H (mem_image.mpr ⟨(q1, pL2), hqS, rfl⟩)
          have := ht.1; dsimp [iL] at this; omega
        have hne_k : iL.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          dsimp [iL] at this; omega
        have hcutT : iL.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiL_lo hiL_hi hj hpLS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpLS
  have hR_pair : ∃ (iRR : Fin (r + 6)), iR.val + 1 = iRR.val ∧ iRR.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iR, j) ∈ S ↔ (iRR, j) ∈ S := by
    obtain ⟨⟨pR1, pR2⟩, hpR⟩ := card_pos.mp (by rw [huniq iR hiR_lo hiR_hi]; omega)
    obtain ⟨hpRS, hpRi⟩ := mem_filter.mp hpR
    dsimp at hpRi; subst hpRi
    rcases hv (iR, pR2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpRS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpRS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pR2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiR_lo hiR_hi hpRS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hlt : q1.val < r + 3 := by
            by_contra! H
            exact hem_hi q1 H (mem_image.mpr ⟨(q1, pR2), hqS, rfl⟩)
          have := ht.1; dsimp [iR] at this; omega
        have hne_k : q1.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          have hst := ht.1; dsimp [iR] at hst; omega
        have hcutT : q1.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiR_lo hiR_hi hj hpRS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpRS
      · dsimp at hcol ht
        subst hcol
        have hqL : q1 = iL := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqL
        exact (hsplit pR2 ⟨hqS, hpRS⟩).elim
  obtain ⟨iLL, hLL_step, hLL_cut, hLL_iff⟩ := hL_pair
  obtain ⟨iRR, hRR_step, hRR_cut, hRR_iff⟩ := hR_pair
  intro p
  by_cases hpL : p.1 = iL
  · refine Or.inr ⟨(iLL, p.2), Or.inr ⟨rfl, Or.inr ⟨by rw [hpL]; exact hLL_step, by simpa [hpL] using hLL_cut⟩⟩, ?_⟩
    have : p = (iL, p.2) := Prod.ext hpL rfl
    rw [this]
    exact (hLL_iff p.2).symm
  by_cases hpR : p.1 = iR
  · refine Or.inr ⟨(iRR, p.2), Or.inr ⟨rfl, Or.inl ⟨by rw [hpR]; exact hRR_step, hRR_cut⟩⟩, ?_⟩
    have : p = (iR, p.2) := Prod.ext hpR rfl
    rw [this]
    exact (hRR_iff p.2).symm
  have hcast : p.1.castSucc ≠ k := by
    intro he; apply hpR; apply Fin.ext
    have := congrArg Fin.val he; simpa [iR] using this
  have hsucc : p.1.succ ≠ k := by
    intro he; apply hpL; apply Fin.ext
    have := congrArg Fin.val he; simp [iL] at this ⊢; omega
  rcases hv p with ⟨hnp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hnp, Or.inl ((same _ hcast).mp hg)⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inl ((same _ hsucc).mp hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ⟨step, free⟩ | ⟨step, free⟩⟩
    · exact Or.inl hq
    · have hqne : q.1.castSucc ≠ k := by
        intro he; apply hsucc; exact (Fin.ext step).trans he
      exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hqne).mpr h)⟩⟩
    · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hcast).mpr h)⟩⟩

private def v119 (r : ℕ) (f : v6 (r + 6) → ℚ) : Prop :=
  ∃ free : v6 (r + 6), r + 6 < 12 + free.card ∧ ∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)

private theorem v120 {r c : ℕ} (hr : r ≤ 8) (S : v7 (r + 6) (c + 6))
    (hs : S ∈ v76 r c) (C : v6 (c + 6)) :
    v119 r (fun G => v114 S G C) := by
  by_cases h6 : r < 6
  · exact ⟨∅, by simp; omega, by simp⟩
  obtain ⟨fill, blocks⟩ := (mem_filter.mp hs).2
  let mid : Finset (Fin (r + 6)) := Icc ⟨3, by omega⟩ ⟨r + 2, by omega⟩
  have hmid_card : mid.card = r := by simp [mid, Fin.card_Icc]
  have hmid_pos : ∀ i ∈ mid, 1 ≤ (S.filter (fun p => p.1 = i)).card := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    obtain ⟨p, hpS, hpi⟩ := mem_image.mp (fill.1 i ⟨hl, by omega⟩)
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpS, hpi⟩⟩
  have hmid_sum : r ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := by
    calc r = ∑ _i ∈ mid, 1 := by simp [hmid_card]
      _ ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := sum_le_sum hmid_pos
  have hnot_mid (i : Fin (r + 6)) (hi : i.val < 3 ∨ r + 3 ≤ i.val) : i ∉ mid := by
    intro hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    omega
  have hA0 : (S.filter (fun p => p.1 = 0)).card + (S.filter (fun p => p.1 = 1)).card +
      (S.filter (fun p => p.1 = v61 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A0 : Finset (Fin (r + 6)) := insert 0 (insert 1 (insert (v61 r) mid))
    have hsum := v107 S blocks 0 A0 (by
      intro i hi
      simp only [A0, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [v70]
      · simp [v70]
      · simp [v70, v61]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [v70]; omega)
    have h01 : (0 : Fin (r + 6)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have h02 : (0 : Fin (r + 6)) ≠ v61 r := by intro h; have := congrArg Fin.val h; simp [v61] at this
    have h12 : (1 : Fin (r + 6)) ≠ v61 r := by intro h; have := congrArg Fin.val h; simp [v61] at this
    have h0m : (0 : Fin (r + 6)) ∉ mid := hnot_mid 0 (by simp)
    have h1m : (1 : Fin (r + 6)) ∉ mid := hnot_mid 1 (by simp)
    have h2m : v61 r ∉ mid := hnot_mid (v61 r) (by simp [v61])
    simpa [A0, sum_insert, h01, h02, h12, h0m, h1m, h2m, add_assoc] using hsum
  have hA3 : (S.filter (fun p => p.1 = v62 r)).card + (S.filter (fun p => p.1 = v63 r)).card +
      (S.filter (fun p => p.1 = v64 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A3 : Finset (Fin (r + 6)) := insert (v62 r) (insert (v63 r) (insert (v64 r) mid))
    have hsum := v107 S blocks 3 A3 (by
      intro i hi
      simp only [A3, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [v70, v62]
      · simp [v70, v63]
      · simp [v70, v64]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [v70]; omega)
    have h34 : v62 r ≠ v63 r := by intro h; have := congrArg Fin.val h; simp [v62, v63] at this
    have h35 : v62 r ≠ v64 r := by intro h; have := congrArg Fin.val h; simp [v62, v64] at this
    have h45 : v63 r ≠ v64 r := by intro h; have := congrArg Fin.val h; simp [v63, v64] at this
    have h3m : v62 r ∉ mid := hnot_mid (v62 r) (by simp [v62])
    have h4m : v63 r ∉ mid := hnot_mid (v63 r) (by simp [v63])
    have h5m : v64 r ∉ mid := hnot_mid (v64 r) (by simp [v64])
    simpa [A3, sum_insert, h34, h35, h45, h3m, h4m, h5m, add_assoc] using hsum
  have mem_iff_pos (i : Fin (r + 6)) : i ∈ S.image Prod.fst ↔ 0 < (S.filter (fun p => p.1 = i)).card := by
    rw [card_pos]
    constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨p, hp⟩; obtain ⟨hpS, rfl⟩ := mem_filter.mp hp; exact mem_image.mpr ⟨p, hpS, rfl⟩
  let front : Fin (r + 7) := ⟨3, by omega⟩
  let back : Fin (r + 7) := ⟨r + 3, by omega⟩
  have hFront (he : v61 r ∉ S.image Prod.fst) :=
    v116 S C (v61 r) front he (Or.inr (by simp [v61, front])) (by simp [front]) (by simp [front])
  have hBack (he : v62 r ∉ S.image Prod.fst) :=
    v116 S C (v62 r) back he (Or.inl (by simp [v62, back])) (by simp [back]) (by simp [back])
  have hpair0 := v109 S blocks 0 (0 : Fin (r + 6)) (v62 r) rfl (by simp [v62])
  have hpair2 := v109 S blocks 2 (v61 r) (v64 r) (by simp [v61]) (by simp [v64])
  have hZeroOpt (hinv : ∀ G, ¬ v11 S G C) :
      v119 r (fun G => v114 S G C) := by
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, ?_, ?_⟩
    · simp; omega
    · intro j _ G; simp [v114, hinv]
  by_cases hr6 : r = 6
  · by_cases h2 : v61 r ∉ S.image Prod.fst
    · exact ⟨{front}, by simp; omega, by simpa using hFront h2⟩
    by_cases h0 : (0 : Fin (r + 6)) ∉ S.image Prod.fst
    · exact ⟨{back}, by simp; omega, by simpa using hBack (fun he => h0 (hpair0.mpr he))⟩
    have h0' : (0 : Fin (r + 6)) ∈ S.image Prod.fst := Classical.not_not.mp h0
    have h2' : v61 r ∈ S.image Prod.fst := Classical.not_not.mp h2
    have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0'
    have c2 : 0 < (S.filter (fun p => p.1 = v61 r)).card := (mem_iff_pos (v61 r)).mp h2'
    have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
    have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
    apply hZeroOpt
    intro G
    apply v117 S G C 0 c0eq
    · intro j hj; simp at hj
    · intro j hj
      have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
      subst hj1; rw [mem_iff_pos]; omega
  by_cases hr7 : r = 7
  · by_cases h0 : (0 : Fin (r + 6)) ∈ S.image Prod.fst
    · have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0
      have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
      have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply v117 S G C 0 c0eq
      · intro j hj; simp at hj
      · intro j hj
        have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
        subst hj1; rw [mem_iff_pos]; omega
    by_cases h2 : v61 r ∈ S.image Prod.fst
    · have h5 : v64 r ∈ S.image Prod.fst := hpair2.mp h2
      have c5 : 0 < (S.filter (fun p => p.1 = v64 r)).card := (mem_iff_pos (v64 r)).mp h5
      have c5eq : (S.filter (fun p => p.1 = v64 r)).card = 1 := by omega
      have c4eq : (S.filter (fun p => p.1 = v63 r)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply v117 S G C (v64 r) c5eq
      · intro j hj
        have hj4 : j = v63 r := Fin.ext (by simp [v63, v64] at hj ⊢; omega)
        subst hj4; rw [mem_iff_pos]; omega
      · intro j hj
        have := j.isLt; simp [v64] at hj; omega
    have hfb : front ≠ back := by
      intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
    refine ⟨{front, back}, by simp [hfb]; omega, ?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hFront h2
    · exact hBack (fun he => h0 (hpair0.mpr he))
  have hr8 : r = 8 := by omega
  have hmid_eq : ∀ i ∈ mid, (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i hi
    have hge := hmid_pos i hi
    have hrest : r - 1 ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card := by
      calc r - 1 = (mid.erase i).card := by rw [card_erase_of_mem hi, hmid_card]
        _ = ∑ _j ∈ mid.erase i, 1 := by simp
        _ ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card :=
          sum_le_sum fun j hj => hmid_pos j (mem_of_mem_erase hj)
    have htot := add_sum_erase mid (fun j => (S.filter (fun p => p.1 = j)).card) hi
    omega
  have hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = 0 ∨ i = 1 ∨ i = v61 r := by
      have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext (by simp [v61, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = v62 r ∨ i = v63 r ∨ i = v64 r := by
      have := i.isLt
      rcases (show i.val = r + 3 ∨ i.val = r + 4 ∨ i.val = r + 5 by omega) with h | h | h
      · exact Or.inl (Fin.ext (by simp [v62, h]))
      · exact Or.inr (Or.inl (Fin.ext (by simp [v63, h])))
      · exact Or.inr (Or.inr (Fin.ext (by simp [v64, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i h1 h2
    exact hmid_eq i (mem_Icc.mpr ⟨h1, by change i.val ≤ r + 2; omega⟩)
  have hsplit_ex : ∃ k : Fin (r + 7), ∃ hklo : 4 ≤ k.val, ∃ hkhi : k.val ≤ r + 2,
      ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S) := by
    by_contra! hall
    obtain ⟨p3, hp3⟩ := card_pos.mp (by rw [huniq ⟨3, by omega⟩ (by simp) (by simp; omega)]; omega)
    obtain ⟨hp3S, hp3i⟩ := mem_filter.mp hp3
    let j0 : Fin (c + 6) := p3.2
    have hcol : ∀ t : ℕ, (ht : t < r) → (⟨3 + t, by omega⟩, j0) ∈ S := by
      intro t
      induction t with
      | zero =>
        intro _
        have hp3eq : p3 = (⟨3, by omega⟩, j0) := Prod.ext hp3i rfl
        rwa [← hp3eq]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        obtain ⟨j, hj1, hj2⟩ := hall ⟨4 + t, by omega⟩ (by simp) (by simp; omega)
        have hrow : (⟨3 + t, by omega⟩ : Fin (r + 6)) = ⟨(4 + t) - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hrow] at hj1
        have hjeq : j = j0 := by
          by_contra hne
          let ri : Fin (r + 6) := ⟨3 + t, by omega⟩
          have hpne : (ri, j) ≠ (ri, j0) := fun h => hne (congrArg Prod.snd h)
          have hsub : ({(ri, j), (ri, j0)} : Finset _) ⊆
              S.filter (fun p => p.1 = ri) := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.mpr ⟨hj1, rfl⟩
            · exact mem_filter.mpr ⟨hprev, rfl⟩
          have hc := card_le_card hsub
          simp [hpne, huniq ri (by simp [ri]) (by simp [ri]; omega)] at hc
        subst hjeq
        have hrow2 : (⟨3 + (t + 1), by omega⟩ : Fin (r + 6)) = ⟨4 + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hrow2]
        exact hj2
    let colPts : Finset (Fin (r + 6) × Fin (c + 6)) :=
      (univ : Finset (Fin r)).image (fun t => (⟨3 + t.val, by omega⟩, j0))
    have hcol_card : colPts.card = r := by
      rw [card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have := congrArg (fun p => p.1.val) hab
        simp at this; omega
    by_cases hj : v70 0 j0
    · have hsub : colPts ⊆ S.filter (fun p => v70 0 p.1 ∧ v70 0 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [v70]; omega, hj⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 0 0] at hc
      omega
    · have hj3 : v70 3 j0 := by
        have := j0.isLt
        simp only [v70, Fin.val_zero, zero_le, true_and, Nat.sub_zero,
          show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero] at hj ⊢
        omega
      have hsub : colPts ⊆ S.filter (fun p => v70 3 p.1 ∧ v70 3 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [v70]; omega, hj3⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 3 3] at hc
      omega
  obtain ⟨k, hklo, hkhi, hsplit⟩ := hsplit_ex
  have hk_opt : ∀ G : v6 (r + 6), v114 S (insert k G) C = v114 S (G.erase k) C := by
    intro G
    have hv : v11 S (insert k G) C ↔ v11 S (G.erase k) C :=
      ⟨v118 S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu]),
       v118 S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu])⟩
    simp only [v114, hv, v115 k (by omega) (by omega) G]
  have hfk : front ≠ k := by intro h; have := congrArg Fin.val h; dsimp [front] at this; omega
  have hfb : front ≠ back := by intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
  have hkb : k ≠ back := by intro h; have := congrArg Fin.val h; dsimp [back] at this; omega
  refine ⟨{front, k, back}, by simp [hfk, hfb, hkb]; omega, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hFront (hem_lo (v61 r) (by simp [v61]))
  · exact hk_opt
  · exact hBack (hem_hi (v62 r) (by simp [v62]))

/-! Pascal shift and polynomial evaluation from n = 12 onward. -/

private theorem v121 {n r : ℕ} (h : r < n) (g : ℕ) :
    v12 n r (g + 1) = (n - r - 1).choose g := by
  unfold v12
  by_cases he : r + (g + 1) ≤ n
  · simp [he]
  · simp [he, Nat.choose_eq_zero_of_lt (show n - r - 1 < g by omega)]

private theorem v122 (n r g : ℕ) :
    v12 n r g + v12 n r (g + 1) = v12 (n + 1) r (g + 1) := by
  cases g with
  | zero =>
    simp only [v12, if_true, zero_add, one_ne_zero,
      if_false, Nat.sub_self, Nat.choose_zero_right]
    split_ifs <;> omega
  | succ g =>
    by_cases h : r < n
    · rw [v121 h, v121 h, v121 (by omega : r < n + 1)]
      rw [show n + 1 - r - 1 = (n - r - 1) + 1 by omega, Nat.choose_succ_succ]
    · simp [v12, show ¬ r + (g + 1) ≤ n by omega, show ¬ r + (g + 1 + 1) ≤ n by omega,
        show ¬ r + (g + 1 + 1) ≤ n + 1 by omega]

private theorem v123 (r g : ℕ) :
    v96 r g + v96 r (g + 1) = (v96 r (g + 1)).comp (X + 1) := by
  let e (i : ℕ) : ℚ := ((i + r + 1 : ℕ) : ℚ)
  have hinj : Function.Injective e := by
    intro a b h
    have : a + r + 1 = b + r + 1 := Nat.cast_injective (R := ℚ) h
    omega
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_comp, eval_X, eval_one, e]
  rw [← Nat.cast_add_one, v97 (by omega), v97 (by omega), v97 (by omega)]
  exact_mod_cast v122 (i + r + 1) r g

private theorem v124 {α : Type*} [DecidableEq α] {U : Finset α} {j : α}
    (hj : j ∈ U) (f : Finset α → ℚ) (hf : ∀ G, f (insert j G) = f (G.erase j))
    (w v : ℕ → ℚ) (hw : ∀ g, w g + w (g + 1) = v (g + 1)) (offset : ℕ) :
    ∑ G ∈ U.powerset, f G * w (G.card + offset) =
      ∑ G ∈ (U.erase j).powerset, f G * v (G.card + (offset + 1)) := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_congr rfl
  intro G hG
  have hnot : j ∉ G := fun h => (notMem_erase _ _) (mem_powerset.mp hG h)
  rw [hf, erase_eq_of_notMem hnot, card_insert_of_notMem hnot,
    show G.card + 1 + offset = G.card + offset + 1 by omega, ← mul_add, hw]
  rw [Nat.add_assoc]

private theorem v125 {α : Type*} [DecidableEq α] (f : Finset α → ℚ)
    (r : ℕ) (free : Finset α) :
    ∀ (U : Finset α) (n offset : ℕ), free ⊆ U → r < n + free.card →
    (∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)) →
    (∑ G ∈ U.powerset, f G * (v96 r (G.card + offset)).eval (n : ℚ)) =
      ∑ G ∈ U.powerset, f G * (v12 n r (G.card + offset) : ℚ) := by
  induction free using Finset.induction_on with
  | empty =>
    intro U n d _ hn _
    have h : r < n := by simpa using hn
    simp only [v97 h]
  | @insert j free hj ih =>
    intro U n d hsub hn hinv
    have hjU := hsub (mem_insert_self j free)
    have shiftB (g : ℕ) :
        (v96 r g).eval (n : ℚ) + (v96 r (g + 1)).eval (n : ℚ) =
          (v96 r (g + 1)).eval ((n + 1 : ℕ) : ℚ) := by
      rw [← eval_add, v123, eval_comp]
      simp
    have shiftW (g : ℕ) :
        (v12 n r g : ℚ) + (v12 n r (g + 1) : ℚ) =
          (v12 (n + 1) r (g + 1) : ℚ) := by
      exact_mod_cast v122 n r g
    rw [v124 hjU f (hinv _ (mem_insert_self ..))
      (fun k => (v96 r k).eval (n : ℚ)) (fun k => (v96 r k).eval ((n + 1 : ℕ) : ℚ)) shiftB d,
      v124 hjU f (hinv _ (mem_insert_self ..))
      (fun k => (v12 n r k : ℚ)) (fun k => (v12 (n + 1) r k : ℚ)) shiftW d]
    apply ih
    · intro i hi
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hi), hsub (mem_insert_of_mem hi)⟩
    · rw [card_insert_of_notMem hj] at hn
      omega
    · intro i hi
      exact hinv i (mem_insert_of_mem hi)

private theorem v126 (n r : ℕ) (f : v6 (r + 6) → ℚ) (hn : 12 ≤ n)
    (hopt : v119 r f) :
    (∑ G : v6 (r + 6), f G * (v96 (r + 6) G.card).eval (n : ℚ)) =
      ∑ G : v6 (r + 6), f G * (v12 n (r + 6) G.card : ℚ) := by
  obtain ⟨free, hsize, hinv⟩ := hopt
  simpa using v125 f (r + 6) free univ n 0 (subset_univ _) (by omega) hinv

private def v127 {r c} (S : v7 r c) : v7 c r :=
  S.map (Equiv.prodComm _ _).toEmbedding

private theorem v128 {r c} (S : v7 r c) (x : Fin c × Fin r) :
    x ∈ v127 S ↔ x.swap ∈ S := by
  change x ∈ S.map (Equiv.prodComm _ _).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

private theorem v129 {r c : ℕ} {S : v7 (r + 6) (c + 6)} (hs : S ∈ v76 r c) :
    v127 S ∈ v76 c r := by
  simp only [v76, mem_filter, mem_univ, true_and] at hs ⊢
  constructor
  · obtain ⟨hr, hc⟩ := hs.1
    constructor
    · intro j hj
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hc j hj)
      exact mem_image.mpr ⟨q.swap, (v128 _ _).mpr hq, eq⟩
    · intro i hi
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hr i hi)
      exact mem_image.mpr ⟨q.swap, (v128 _ _).mpr hq, eq⟩
  · intro u v
    rw [v127, filter_map, card_map, ← hs.2 v u]
    congr 1
    ext p
    simp [and_comm]

private theorem v130 {r c} {S : v7 r c} {R : v6 r} {C : v6 c}
    (h : v11 S R C) : v11 (v127 S) C R := by
  intro p
  rcases h p.swap with ⟨hem, hd⟩ | ⟨q, hq, he⟩
  · refine Or.inl ⟨fun hp => hem ((v128 _ _).mp hp), ?_⟩
    simpa [v10, or_comm, or_left_comm, or_assoc] using hd
  · refine Or.inr ⟨q.swap, ?_, ?_⟩
    · simpa [v9, or_comm] using hq
    · simpa only [v128, Prod.swap_swap] using he

private theorem v131 {r c} (S : v7 r c) (R : v6 r) (C : v6 c) :
    v11 (v127 S) C R ↔ v11 S R C := by
  have twice : v127 (v127 S) = S := by ext x; simp only [v128, Prod.swap_swap]
  exact ⟨fun h => twice ▸ v130 h, v130⟩

private def v132 {r c : ℕ} (S : v7 (r + 6) (c + 6)) (R : v6 (r + 6)) (C : v6 (c + 6)) : ℚ :=
  if v67 R ∧ v67 C ∧ v11 S R C then 1 else 0

private theorem v133 {r c} (S : v7 (r + 6) (c + 6)) (R : v6 (r + 6)) (C : v6 (c + 6)) :
    v132 (v127 S) C R = v132 S R C := by
  simp [v132, v131, and_left_comm]

private theorem v134 {r c n : ℕ} (hn : 12 ≤ n)
    (f : v6 (r + 6) → v6 (c + 6) → ℚ)
    (hR : ∀ C, v119 r (fun R => f R C))
    (hC : ∀ R, v119 c (f R)) :
    (∑ R, ∑ C, f R C * (v96 (r + 6) R.card).eval (n : ℚ) * (v96 (c + 6) C.card).eval (n : ℚ)) =
      ∑ R, ∑ C, f R C * (v12 n (r + 6) R.card : ℚ) * (v12 n (c + 6) C.card : ℚ) := by
  let br (R : v6 (r + 6)) := (v96 (r + 6) R.card).eval (n : ℚ)
  let bc (C : v6 (c + 6)) := (v96 (c + 6) C.card).eval (n : ℚ)
  let wr (R : v6 (r + 6)) := (v12 n (r + 6) R.card : ℚ)
  let wc (C : v6 (c + 6)) := (v12 n (c + 6) C.card : ℚ)
  change (∑ R, ∑ C, f R C * br R * bc C) = ∑ R, ∑ C, f R C * wr R * wc C
  calc
    _ = ∑ C, (∑ R, f R C * br R) * bc C := by simp only [sum_mul]; rw [sum_comm]
    _ = ∑ C, (∑ R, f R C * wr R) * bc C := by
      apply sum_congr rfl
      intro C _
      rw [show (∑ R, f R C * br R) = ∑ R, f R C * wr R from v126 n r _ hn (hR C)]
    _ = ∑ R, (∑ C, f R C * bc C) * wr R := by
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_right_comm]
    _ = ∑ R, (∑ C, f R C * wc C) * wr R := by
      apply sum_congr rfl
      intro R _
      rw [show (∑ C, f R C * bc C) = ∑ C, f R C * wc C from v126 n c _ hn (hC R)]
    _ = _ := by simp only [sum_mul, mul_right_comm]

private theorem v135 (n : ℕ) (hn : 12 ≤ n) :
    v99.eval (n : ℚ) = v77 n := by
  simp only [v99, v77, eval_finsetSum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_mul, Nat.cast_zero]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  split <;> rename_i h
  · simp only [eval_finsetSum]
    apply sum_congr rfl; intro S hs
    have hrow : ∀ C, v119 r.val (fun R => v132 S R C) :=
      fun C => v120 (by omega) S hs C
    have hcol : ∀ R, v119 c.val (v132 S R) := by
      intro R
      have h' := v120 (by omega : c.val ≤ 8) (v127 S) (v129 hs) R
      have hfun : (fun G => v114 (v127 S) G R) = v132 S R := by
        funext G
        simp [v132, v114, v131, and_left_comm]
      rwa [hfun] at h'
    have both := v134 hn (v132 S) hrow hcol
    simpa only [v132, ite_mul, one_mul, zero_mul, apply_ite (Polynomial.eval (n : ℚ)),
      eval_mul, eval_zero] using both
  · simp

private theorem v136 (P : ℚ[X]) (hd : P.natDegree ≤ 4) : ∀ x : ℚ,
    P.eval x = P.coeff 4 * x ^ 4 + P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 +
      P.coeff 1 * x + P.coeff 0 := by
  intro x
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  ring

end A146123H1

open A146123H1 in
theorem OMA.solution : OMA.R_oeis_a146123_R1.H1 := by
  let P := v99
  refine ⟨P.coeff 4, P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_⟩
  intro n hn
  have ha := v136 P v105 (n : ℚ)
  change v99.eval (n : ℚ) = _ at ha
  rw [v135 n hn, ← v95 n (by omega),
    SquareWindows.source_admissible_count hn] at ha
  exact ha
