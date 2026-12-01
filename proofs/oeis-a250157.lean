import OMAStatements.S_oeis_a250157

/-!
# Proof of OEIS A250157

We prove both the rational generating function and the 9th-order linear recurrence
for `OMA.S_oeis_a250157.a`.

1. **Window characterization**: A 7-element window satisfies the max-of-2 equals
   min-of-remaining-5 condition if and only if there is a threshold `v` with at most
   1 element strictly below `v` and at least 3 elements at most `v`. In particular,
   the condition is permutation-invariant and preserved by strictly increasing maps.
2. **Order-type decomposition**: Partitioning `Fin 9 → Fin (n + 1)` by the image set
   `V` of size `k` expresses `a n = ∑ k ∈ Icc 1 8, c k * (n + 1).choose k`, where
   `c k` counts good surjective maps `Fin 9 → Fin k` (and `c 9 = 0` since injective
   maps cannot repeat a value inside a window).
3. **Fast evaluation for `n = 0..7`**: Factoring each 9-tuple by its middle 5
   entries (which belong to all three 7-element windows) and tracking only the 3
   smallest of those 5 entries via memoized dynamic programming computes `a 0`
   through `a 7` rapidly, uniquely determining `c 1` through `c 8`.
4. **Polynomial, recurrence, and generating function**: Expanding the binomial
   combination into an explicit degree-8 polynomial in `n` immediately yields both
   the 9th-order difference recurrence and the rational generating function.
-/

namespace OMA.A250157Proof

open OMA.S_oeis_a250157 PowerSeries

/-! ### Section 1: Window condition characterization -/

/-- The window condition on a 7-tuple of natural numbers. -/
private def q12 (w : Fin 7 → ℕ) : Prop :=
  ∃ S ∈ (Finset.univ : Finset (Fin 7)).powersetCard 2,
    ∃ v : ℕ, (∀ t ∈ S, w t ≤ v) ∧ (∃ t ∈ S, w t = v) ∧
      (∀ t ∉ S, v ≤ w t) ∧ (∃ t ∉ S, w t = v)

private lemma q20 {n : ℕ} (x : Fin 9 → Fin (n + 1)) :
    good x = true ↔
      ∀ i (hi : i < (3 : ℕ)), q12 (fun t : Fin 7 => (x ⟨i + t.val, by omega⟩ : ℕ)) := by
  unfold good q12
  rw [decide_eq_true_iff]
  constructor
  · intro h i hi
    rcases h i hi with ⟨S, hS, v, _, h1, h2, h3, h4⟩
    refine ⟨S, hS, v, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using h1 t ht
    · rcases h2 with ⟨t, ht, htv⟩
      exact ⟨t, ht, by simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using htv⟩
    · intro t ht
      simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using h3 t ht
    · rcases h4 with ⟨t, ht, htv⟩
      exact ⟨t, ht, by simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using htv⟩
  · intro h i hi
    rcases h i hi with ⟨S, hS, v, h1, ⟨t₁, ht₁, htv₁⟩, h3, h4⟩
    have hv : v < n + 1 := by
      rw [← htv₁]
      exact (x ⟨i + t₁.val, by omega⟩).isLt
    refine ⟨S, hS, v, hv, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using h1 t ht
    · exact ⟨t₁, ht₁, by simpa [OMA.S_oeis_a250157.get, show i + t₁.val < 9 by omega] using htv₁⟩
    · intro t ht
      simpa [OMA.S_oeis_a250157.get, show i + t.val < 9 by omega] using h3 t ht
    · rcases h4 with ⟨t₂, ht₂, htv₂⟩
      exact ⟨t₂, ht₂, by simpa [OMA.S_oeis_a250157.get, show i + t₂.val < 9 by omega] using htv₂⟩

/-- Count-based characterization of `q12` on a list of 7 natural numbers. -/
private def q6 (L : List ℕ) : Prop :=
  ∃ v : ℕ, L.countP (fun x => decide (x < v)) ≤ 1 ∧ 3 ≤ L.countP (fun x => decide (x ≤ v))

private lemma q8 {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    q6 L₁ ↔ q6 L₂ := by
  unfold q6
  constructor <;> rintro ⟨v, h1, h2⟩ <;> refine ⟨v, ?_, ?_⟩
  · rwa [← h.countP_eq]
  · rwa [← h.countP_eq]
  · rwa [h.countP_eq]
  · rwa [h.countP_eq]

private lemma q25 {k : ℕ} (w : Fin k → ℕ) (p : ℕ → Bool) :
    ((List.finRange k).map w).countP p =
      ((Finset.univ : Finset (Fin k)).filter (fun t => p (w t) = true)).card := by
  rw [List.countP_map]
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  rw [List.countP_eq_length_filter]
  have hndf : ((List.finRange k).filter (fun t => (p ∘ w) t)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hndf]
  congr 1
  ext t
  simp

private lemma q19 (w : Fin 7 → ℕ) :
    q12 w ↔ q6 ((List.finRange 7).map w) := by
  unfold q12 q6
  simp only [q25, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hS, v, h1, ⟨t₁, ht₁, htv₁⟩, h3, ⟨t₂, ht₂, htv₂⟩⟩
    rw [Finset.mem_powersetCard] at hS
    refine ⟨v, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun t : Fin 7 => w t < v)) ⊆ S.erase t₁ := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq; omega
        · by_contra hnt
          have := h3 t hnt
          omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ht₁, hS.2] at hc
      exact hc
    · have hsub : insert t₂ S ⊆ Finset.univ.filter (fun t : Fin 7 => w t ≤ v) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp ht with rfl | htS
        · omega
        · exact h1 t htS
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ht₂, hS.2] at hc
      exact hc
  · rintro ⟨v, hlt, hle⟩
    set A := (Finset.univ : Finset (Fin 7)).filter (fun t => w t < v)
    set E := (Finset.univ : Finset (Fin 7)).filter (fun t => w t = v)
    set B := (Finset.univ : Finset (Fin 7)).filter (fun t => w t ≤ v)
    have hdisj : Disjoint A E := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2; omega
    have hunion : A ∪ E = B := by
      ext t
      simp only [A, E, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcardB : B.card = A.card + E.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hEcard : 2 - A.card ≤ E.card := by omega
    obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hEcard
    have hdisj1 : Disjoint A E₁ := Disjoint.mono_right hE₁sub hdisj
    refine ⟨A ∪ E₁, ?_, v, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj1, hE₁card]
      omega
    · intro t ht
      rcases Finset.mem_union.mp ht with htA | htE₁
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at htA; omega
      · have htE := hE₁sub htE₁
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at htE; omega
    · have hE₁ne : E₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t₁, ht₁⟩ := hE₁ne
      have ht₁E := hE₁sub ht₁
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁E
      exact ⟨t₁, Finset.mem_union_right _ ht₁, ht₁E⟩
    · intro t ht
      by_contra hltv
      push Not at hltv
      apply ht
      exact Finset.mem_union_left _ (by simp [A, hltv])
    · have hdiffcard : 1 ≤ (E \ E₁).card := by
        rw [Finset.card_sdiff_of_subset hE₁sub]
        omega
      obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp (by omega : 0 < (E \ E₁).card)
      rw [Finset.mem_sdiff] at ht₂
      have ht₂E := ht₂.1
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht₂E
      refine ⟨t₂, ?_, ht₂E⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with ht₂A | ht₂E₁
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ht₂A; omega
      · exact ht₂.2 ht₂E₁

/-- `q12` is preserved by strictly monotone maps. -/
private lemma q9 {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f)
    (w : Fin 7 → Fin k) :
    q12 (fun t => (f (w t) : ℕ)) ↔ q12 (fun t => (w t : ℕ)) := by
  unfold q12
  constructor
  · rintro ⟨S, hS, v, h1, ⟨t₁, ht₁, htv₁⟩, h3, ⟨t₂, ht₂, htv₂⟩⟩
    dsimp only at h1 htv₁ h3 htv₂
    refine ⟨S, hS, (w t₁ : ℕ), ?_, ⟨t₁, ht₁, rfl⟩, ?_, ⟨t₂, ht₂, ?_⟩⟩
    · intro t ht
      have hle : f (w t) ≤ f (w t₁) := by
        change (f (w t) : ℕ) ≤ (f (w t₁) : ℕ)
        rw [htv₁]; exact h1 t ht
      exact hf.le_iff_le.mp hle
    · intro t ht
      have hle : f (w t₁) ≤ f (w t) := by
        change (f (w t₁) : ℕ) ≤ (f (w t) : ℕ)
        rw [htv₁]; exact h3 t ht
      exact hf.le_iff_le.mp hle
    · have heq : f (w t₂) = f (w t₁) := Fin.ext (by rw [htv₂, htv₁])
      exact congrArg Fin.val (hf.injective heq)
  · rintro ⟨S, hS, v, h1, ⟨t₁, ht₁, htv₁⟩, h3, ⟨t₂, ht₂, htv₂⟩⟩
    dsimp only at h1 htv₁ h3 htv₂
    refine ⟨S, hS, (f (w t₁) : ℕ), ?_, ⟨t₁, ht₁, rfl⟩, ?_, ⟨t₂, ht₂, ?_⟩⟩
    · intro t ht
      have hle : w t ≤ w t₁ := by
        change (w t : ℕ) ≤ (w t₁ : ℕ)
        rw [htv₁]; exact h1 t ht
      exact hf.monotone hle
    · intro t ht
      have hle : w t₁ ≤ w t := by
        change (w t₁ : ℕ) ≤ (w t : ℕ)
        rw [htv₁]; exact h3 t ht
      exact hf.monotone hle
    · dsimp only
      have heq : w t₂ = w t₁ := Fin.ext (by rw [htv₂, htv₁])
      rw [heq]

/-! ### Section 2: Order-type decomposition -/

section OrderType

open Classical

private def q7 {m : ℕ} (x : Fin 9 → Fin m) : Prop :=
  ∀ i (hi : i < (3 : ℕ)), q12 (fun t : Fin 7 => (x ⟨i + t.val, by omega⟩ : ℕ))

private noncomputable def q1 (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 9 → Fin k)).filter (fun r => Function.Surjective r ∧ q7 r)).card

private lemma q34 : q1 9 = 0 := by
  unfold q1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ ⟨hsurj, hgood⟩
  have hinj : Function.Injective r := Finite.injective_iff_surjective.mpr hsurj
  rcases hgood 0 (by omega) with ⟨S, _, v, _, ⟨t₁, ht₁, htv₁⟩, _, ⟨t₂, ht₂, htv₂⟩⟩
  dsimp only at htv₁ htv₂
  have heq : r ⟨0 + t₁.val, by omega⟩ = r ⟨0 + t₂.val, by omega⟩ := Fin.ext (by omega)
  have hidx := hinj heq
  have ht : t₁ = t₂ := Fin.ext (by simpa using congrArg Fin.val hidx)
  exact ht₂ (ht ▸ ht₁)

private lemma q15 {n k : ℕ} (V : Finset (Fin (n + 1))) (hV : V.card = k) :
    ((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter
      (fun x => Finset.univ.image x = V ∧ q7 x)).card = q1 k := by
  unfold q1
  let e : Fin k ≃o V := V.orderIsoOfFin hV
  let f : Fin k → Fin (n + 1) := fun j => (e j).val
  have hf : StrictMono f := fun a b hab => e.strictMono hab
  symm
  refine Finset.card_bij (fun r _ => fun i => f (r i)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with ⟨hsurj, hgood⟩
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e (r i)).property
      · intro hv
        obtain ⟨i, hi⟩ := hsurj (e.symm ⟨v, hv⟩)
        refine ⟨i, ?_⟩
        simp [f, hi]
    · intro i hi
      exact (q9 hf _).mpr (hgood i hi)
  · intro r₁ _ r₂ _ heq
    funext i
    have hval := congrFun heq i
    exact hf.injective hval
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨himg, hgood⟩
    have hmem : ∀ i : Fin 9, x i ∈ V := fun i => by
      rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    let r : Fin 9 → Fin k := fun i => e.symm ⟨x i, hmem i⟩
    have hfr : (fun i => f (r i)) = x := by
      funext i
      simp [f, r]
    refine ⟨r, ?_, hfr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro j
      have hvej : (e j).val ∈ Finset.univ.image x := by
        rw [himg]; exact (e j).property
      rcases Finset.mem_image.mp hvej with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      apply e.injective
      apply Subtype.ext
      simpa [r] using hi
    · intro i hi
      have := hgood i hi
      rw [← hfr] at this
      exact (q9 hf _).mp this

private lemma q4 (n : ℕ) :
    a n = ∑ k ∈ Finset.Icc 1 8, (q1 k : ℤ) * ((n + 1).choose k : ℤ) := by
  have ha_nat :
      ((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => good x)).card =
      ((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x)).card := by
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, q20, q7]
  have hpart :
      ((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x)).card =
      ∑ k ∈ Finset.Icc 1 9, q1 k * (n + 1).choose k := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin 9 → Fin (n + 1) => (Finset.univ.image x).card)
      (s := (Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x))
      (t := Finset.Icc 1 9)
      (fun x _ => by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · exact Finset.card_pos.mpr ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
        · exact le_trans Finset.card_image_le (by simp))
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin 9 → Fin (n + 1) => Finset.univ.image x)
      (s := ((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x)).filter
        (fun x => (Finset.univ.image x).card = k))
      (t := (Finset.univ : Finset (Fin (n + 1))).powersetCard k)
      (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hx.2⟩)
    rw [h2]
    have hterm : ∀ V ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k,
        (((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x)).filter
          (fun x => (Finset.univ.image x).card = k)).filter (fun x => Finset.univ.image x = V) =
        (Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter
          (fun x => Finset.univ.image x = V ∧ q7 x) := by
      intro V hV
      rw [Finset.mem_powersetCard] at hV
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hg, _⟩, himg⟩; exact ⟨himg, hg⟩
      · rintro ⟨himg, hg⟩; exact ⟨⟨hg, by rw [himg, hV.2]⟩, himg⟩
    have hsum :
        ∑ V ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k,
          ((((Finset.univ : Finset (Fin 9 → Fin (n + 1))).filter (fun x => q7 x)).filter
            (fun x => (Finset.univ.image x).card = k)).filter (fun x => Finset.univ.image x = V)).card =
        ∑ _V ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, q1 k := by
      refine Finset.sum_congr rfl fun V hV => ?_
      rw [hterm V hV]
      exact q15 V (Finset.mem_powersetCard.mp hV).2
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul, mul_comm]
  have hsplit :
      (∑ k ∈ Finset.Icc 1 9, q1 k * (n + 1).choose k) =
      ∑ k ∈ Finset.Icc 1 8, q1 k * (n + 1).choose k := by
    have h9 : Finset.Icc 1 9 = insert 9 (Finset.Icc 1 8) := by decide
    rw [h9, Finset.sum_insert (by decide), q34, zero_mul, zero_add]
  unfold a
  rw [ha_nat, hpart, hsplit]
  push_cast
  rfl

end OrderType

/-! ### Section 3: Fast DP evaluation of `a 0` through `a 7` -/

/-- Constant-time window check for `[b0, b1, b2, b3, b4, u, v]` with `b0 ≤ b1 ≤ b2 ≤ b3 ≤ b4`. -/
private def q3 (b0 b1 b2 u v : ℕ) : Bool :=
  let c := min u v
  let d := max u v
  if d ≤ b0 then decide (d = b0)
  else if c ≤ b0 then
    if d ≤ b1 then decide (b0 = d) else decide (b0 = b1)
  else if c ≤ b1 then decide (c = min b1 d)
  else decide (b1 = min b2 c)

private lemma q38 (a0 a1 a2 a3 a4 a5 a6 z : ℕ) :
    [a0, a1, a2, a3, a4, a5, a6].countP (fun x => decide (x < z)) =
      (if a0 < z then 1 else 0) + (if a1 < z then 1 else 0) +
      (if a2 < z then 1 else 0) + (if a3 < z then 1 else 0) +
      (if a4 < z then 1 else 0) + (if a5 < z then 1 else 0) +
      (if a6 < z then 1 else 0) := by
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

private lemma q39 (a0 a1 a2 a3 a4 a5 a6 z : ℕ) :
    [a0, a1, a2, a3, a4, a5, a6].countP (fun x => decide (x ≤ z)) =
      (if a0 ≤ z then 1 else 0) + (if a1 ≤ z then 1 else 0) +
      (if a2 ≤ z then 1 else 0) + (if a3 ≤ z then 1 else 0) +
      (if a4 ≤ z then 1 else 0) + (if a5 ≤ z then 1 else 0) +
      (if a6 ≤ z then 1 else 0) := by
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  omega

private lemma q22 (b0 b1 b2 u v : ℕ) :
    q3 b0 b1 b2 u v = q3 b0 b1 b2 v u := by
  unfold q3
  rw [min_comm u v, max_comm u v]

private lemma q13 (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> omega

private lemma q16 (b0 b1 b2 b3 b4 u v : ℕ)
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2) (h23 : b2 ≤ b3) (h34 : b3 ≤ b4) :
    q3 b0 b1 b2 u v = true ↔ q6 [b0, b1, b2, b3, b4, u, v] := by
  have hperm : ∀ c d : ℕ, q6 [b0, b1, b2, b3, b4, c, d] ↔
      q6 [b0, b1, b2, b3, b4, d, c] := fun c d =>
    q8 (by
      apply List.Perm.cons; apply List.Perm.cons; apply List.Perm.cons
      apply List.Perm.cons; apply List.Perm.cons; exact List.Perm.swap d c [])
  wlog huv : u ≤ v generalizing u v
  · rw [q22, hperm u v]
    exact this v u (by omega)
  have hmin : min u v = u := min_eq_left huv
  have hmax : max u v = v := max_eq_right huv
  unfold q3 q6
  simp only [hmin, hmax, q38, q39]
  constructor
  · intro h
    by_cases h1 : v ≤ b0
    · simp only [h1, ↓reduceIte, decide_eq_true_eq] at h
      refine ⟨b0, ?_, ?_⟩
      · simp only [show ¬ b0 < b0 by omega, show ¬ b1 < b0 by omega, show ¬ b2 < b0 by omega,
          show ¬ b3 < b0 by omega, show ¬ b4 < b0 by omega, show ¬ v < b0 by omega, ↓reduceIte]
        have := q13 (u < b0); omega
      · simp only [show b0 ≤ b0 by omega, show u ≤ b0 by omega, show v ≤ b0 by omega, ↓reduceIte]
        omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : u ≤ b0
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : v ≤ b1
        · simp only [h3, ↓reduceIte, decide_eq_true_eq] at h; omega
        · simp only [h3, ↓reduceIte, decide_eq_true_eq] at h
          refine ⟨b0, ?_, ?_⟩
          · simp only [show ¬ b0 < b0 by omega, show ¬ b1 < b0 by omega, show ¬ b2 < b0 by omega,
              show ¬ b3 < b0 by omega, show ¬ b4 < b0 by omega, show ¬ v < b0 by omega, ↓reduceIte]
            have := q13 (u < b0); omega
          · simp only [show b0 ≤ b0 by omega, show b1 ≤ b0 by omega, show u ≤ b0 by omega, ↓reduceIte]
            omega
      · simp only [h2, ↓reduceIte] at h
        by_cases h4 : u ≤ b1
        · simp only [h4, ↓reduceIte, decide_eq_true_eq] at h
          refine ⟨u, ?_, ?_⟩
          · simp only [show ¬ b1 < u by omega, show ¬ b2 < u by omega, show ¬ b3 < u by omega,
              show ¬ b4 < u by omega, show ¬ u < u by omega, show ¬ v < u by omega, ↓reduceIte]
            have := q13 (b0 < u); omega
          · by_cases hbv : b1 ≤ v
            · have hub : u = b1 := by omega
              simp only [show b0 ≤ u by omega, show b1 ≤ u by omega, show u ≤ u by omega, ↓reduceIte]
              omega
            · have huv' : u = v := by omega
              simp only [show b0 ≤ u by omega, show u ≤ u by omega, show v ≤ u by omega, ↓reduceIte]
              omega
        · simp only [h4, ↓reduceIte, decide_eq_true_eq] at h
          refine ⟨b1, ?_, ?_⟩
          · simp only [show ¬ b1 < b1 by omega, show ¬ b2 < b1 by omega, show ¬ b3 < b1 by omega,
              show ¬ b4 < b1 by omega, show ¬ u < b1 by omega, show ¬ v < b1 by omega, ↓reduceIte]
            have := q13 (b0 < b1); omega
          · by_cases hbu : b2 ≤ u
            · have hb12 : b1 = b2 := by omega
              simp only [show b0 ≤ b1 by omega, show b1 ≤ b1 by omega, show b2 ≤ b1 by omega, ↓reduceIte]
              omega
            · omega
  · rintro ⟨z, hlt, hle⟩
    have hlt_b0 := q13 (b0 ≤ z); have hlt_b1 := q13 (b1 ≤ z)
    have hlt_u := q13 (u ≤ z); have hlt_v := q13 (v ≤ z)
    by_cases h1 : v ≤ b0
    · simp only [h1, ↓reduceIte, decide_eq_true_eq]
      have hz1 : z ≤ v := by
        by_contra hgv; push Not at hgv
        simp only [show u < z by omega, show v < z by omega, ↓reduceIte] at hlt; omega
      have hz2 : b0 ≤ z := by
        by_contra hlb; push Not at hlb
        simp only [show ¬ b0 ≤ z by omega, show ¬ b1 ≤ z by omega, show ¬ b2 ≤ z by omega,
          show ¬ b3 ≤ z by omega, show ¬ b4 ≤ z by omega, ↓reduceIte] at hle; omega
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : u ≤ b0
      · simp only [h2, ↓reduceIte]
        have hz1 : z ≤ b0 := by
          by_contra hgb; push Not at hgb
          simp only [show b0 < z by omega, show u < z by omega, ↓reduceIte] at hlt; omega
        have hz2 : min b1 v ≤ z := by
          by_contra hlm; push Not at hlm
          simp only [show ¬ b1 ≤ z by omega, show ¬ b2 ≤ z by omega, show ¬ b3 ≤ z by omega,
            show ¬ b4 ≤ z by omega, show ¬ v ≤ z by omega, ↓reduceIte] at hle; omega
        by_cases h3 : v ≤ b1
        · simp only [h3, ↓reduceIte, decide_eq_true_eq]; omega
        · simp only [h3, ↓reduceIte, decide_eq_true_eq]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h4 : u ≤ b1
        · simp only [h4, ↓reduceIte, decide_eq_true_eq]
          have hz1 : z ≤ u := by
            by_contra hgu; push Not at hgu
            simp only [show b0 < z by omega, show u < z by omega, ↓reduceIte] at hlt; omega
          have hz2 : min b1 v ≤ z := by
            by_contra hlm; push Not at hlm
            simp only [show ¬ b1 ≤ z by omega, show ¬ b2 ≤ z by omega, show ¬ b3 ≤ z by omega,
              show ¬ b4 ≤ z by omega, show ¬ v ≤ z by omega, ↓reduceIte] at hle; omega
          omega
        · simp only [h4, ↓reduceIte, decide_eq_true_eq]
          have hz1 : z ≤ b1 := by
            by_contra hgb; push Not at hgb
            simp only [show b0 < z by omega, show b1 < z by omega, ↓reduceIte] at hlt; omega
          have hz2 : min b2 u ≤ z := by
            by_contra hlm; push Not at hlm
            simp only [show ¬ b2 ≤ z by omega, show ¬ b3 ≤ z by omega, show ¬ b4 ≤ z by omega,
              show ¬ u ≤ z by omega, show ¬ v ≤ z by omega, ↓reduceIte] at hle; omega
          omega

private lemma q2 {m : ℕ} (f : ℕ → ℕ) :
    (∑ x : Fin m, f x.val) = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [ih]

private def q21 (m b0 b1 b2 u : ℕ) : ℕ :=
  ((List.range m).map (fun v => if q3 b0 b1 b2 u v then 1 else 0)).sum

private def q23 (m b0 b1 b2 : ℕ) : ℕ :=
  let degs := (List.range m).map (q21 m b0 b1 b2)
  ((List.range m).map fun x1 =>
    let d1 := degs.getD x1 0
    ((List.range m).map fun x7 =>
      if q3 b0 b1 b2 x1 x7 then d1 * degs.getD x7 0 else 0).sum).sum

private lemma q24 (m : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private lemma q37 (m b0 b1 b2 : ℕ) :
    q23 m b0 b1 b2 =
      ∑ x0 : Fin m, ∑ x1 : Fin m, ∑ x7 : Fin m, ∑ x8 : Fin m,
        if q3 b0 b1 b2 x0.val x1.val ∧
           q3 b0 b1 b2 x1.val x7.val ∧
           q3 b0 b1 b2 x7.val x8.val then 1 else 0 := by
  have h1 : q23 m b0 b1 b2 =
      ∑ x1 : Fin m, ∑ x7 : Fin m,
        if q3 b0 b1 b2 x1.val x7.val then
          q21 m b0 b1 b2 x1.val * q21 m b0 b1 b2 x7.val else 0 := by
    unfold q23
    dsimp only
    rw [← q2]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [← q2]
    refine Finset.sum_congr rfl fun x7 _ => ?_
    rw [q24 m (q21 m b0 b1 b2) x1.isLt,
        q24 m (q21 m b0 b1 b2) x7.isLt]
  rw [h1]
  have hdeg : ∀ u : Fin m, q21 m b0 b1 b2 u.val =
      ∑ v : Fin m, if q3 b0 b1 b2 u.val v.val then 1 else 0 := fun u => by
    unfold q21
    rw [← q2]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext x1
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  refine Finset.sum_congr rfl fun x7 _ => ?_
  rw [hdeg x1, hdeg x7]
  by_cases h17 : q3 b0 b1 b2 x1.val x7.val = true
  · simp only [h17, ↓reduceIte, true_and]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    refine Finset.sum_congr rfl fun x8 _ => ?_
    rw [q22 b0 b1 b2 x1.val x0.val]
    by_cases h01 : q3 b0 b1 b2 x0.val x1.val = true <;>
    by_cases h78 : q3 b0 b1 b2 x7.val x8.val = true <;>
    simp [h01, h78]
  · simp only [h17, Bool.false_eq_true, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]

private def q10 (x a : ℕ) : ℕ × ℕ :=
  if x ≤ a then (x, a) else (a, x)

private def q18 (x a b : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ a then (x, a, b) else if x ≤ b then (a, x, b) else (a, b, x)

private def q11 (x a b c : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ a then (x, a, b)
  else if x ≤ b then (a, x, b)
  else if x ≤ c then (a, b, x)
  else (a, b, c)

private lemma q45 (x a : ℕ) :
    (q10 x a).1 ≤ (q10 x a).2 ∧ [(q10 x a).1, (q10 x a).2].Perm [x, a] := by
  unfold q10
  split_ifs <;> dsimp only
  · exact ⟨by omega, List.Perm.refl _⟩
  · exact ⟨by omega, List.Perm.swap x a []⟩

private lemma q44 (x a b : ℕ) (hab : a ≤ b) :
    (q18 x a b).1 ≤ (q18 x a b).2.1 ∧ (q18 x a b).2.1 ≤ (q18 x a b).2.2 ∧
      [(q18 x a b).1, (q18 x a b).2.1, (q18 x a b).2.2].Perm [x, a, b] := by
  unfold q18
  split_ifs <;> dsimp only
  · exact ⟨by omega, by omega, List.Perm.refl _⟩
  · exact ⟨by omega, by omega, List.Perm.swap x a [b]⟩
  · refine ⟨by omega, by omega, ?_⟩
    exact (List.Perm.cons a (List.Perm.swap x b [])).trans (List.Perm.swap x a [b])

private lemma q35 (x a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (q11 x a b c).1 ≤ (q11 x a b c).2.1 ∧ (q11 x a b c).2.1 ≤ (q11 x a b c).2.2 ∧
      ∃ d, (q11 x a b c).2.2 ≤ d ∧
        [(q11 x a b c).1, (q11 x a b c).2.1, (q11 x a b c).2.2, d].Perm [x, a, b, c] := by
  unfold q11
  split_ifs <;> dsimp only
  · exact ⟨by omega, by omega, c, by omega, List.Perm.refl _⟩
  · exact ⟨by omega, by omega, c, by omega, List.Perm.swap x a [b, c]⟩
  · refine ⟨by omega, by omega, c, by omega, ?_⟩
    exact (List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c])
  · refine ⟨by omega, by omega, x, by omega, ?_⟩
    exact (List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c []))).trans
      ((List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c]))

private lemma q48 (x a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (q11 x a b c).1 ≤ (q11 x a b c).2.1 ∧ (q11 x a b c).2.1 ≤ (q11 x a b c).2.2 ∧
      ∃ d' e', (q11 x a b c).2.2 ≤ d' ∧ d' ≤ e' ∧
        [(q11 x a b c).1, (q11 x a b c).2.1, (q11 x a b c).2.2, d', e'].Perm [x, a, b, c, d] := by
  unfold q11
  split_ifs <;> dsimp only
  · exact ⟨by omega, by omega, c, d, by omega, by omega, List.Perm.refl _⟩
  · exact ⟨by omega, by omega, c, d, by omega, by omega, List.Perm.swap x a [b, c, d]⟩
  · refine ⟨by omega, by omega, c, d, by omega, by omega, ?_⟩
    exact (List.Perm.cons a (List.Perm.swap x b [c, d])).trans (List.Perm.swap x a [b, c, d])
  · by_cases hxd : x ≤ d
    · refine ⟨by omega, by omega, x, d, by omega, by omega, ?_⟩
      exact (List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c [d]))).trans
        ((List.Perm.cons a (List.Perm.swap x b [c, d])).trans (List.Perm.swap x a [b, c, d]))
    · refine ⟨by omega, by omega, d, x, by omega, by omega, ?_⟩
      exact (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.swap x d [])))).trans
        ((List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c [d]))).trans
          ((List.Perm.cons a (List.Perm.swap x b [c, d])).trans (List.Perm.swap x a [b, c, d])))

private lemma q54 {m x a : ℕ} (hx : x < m) (ha : a < m) :
    (q10 x a).1 < m ∧ (q10 x a).2 < m := by
  unfold q10; split_ifs <;> dsimp only <;> omega

private lemma q53 {m x a b : ℕ} (hx : x < m) (ha : a < m) (hb : b < m) :
    (q18 x a b).1 < m ∧ (q18 x a b).2.1 < m ∧ (q18 x a b).2.2 < m := by
  unfold q18; split_ifs <;> dsimp only <;> omega

private lemma q51 {m x a b c : ℕ} (hx : x < m) (ha : a < m) (hb : b < m) (hc : c < m) :
    (q11 x a b c).1 < m ∧ (q11 x a b c).2.1 < m ∧ (q11 x a b c).2.2 < m := by
  unfold q11; split_ifs <;> dsimp only <;> omega

private def q47 (t : List (List ℕ)) (a b : ℕ) : ℕ :=
  (t.getD a []).getD b 0

private def q50 (m : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range m).map fun a =>
    (List.range m).map fun b =>
      if a ≤ b then f a b else 0

private lemma q41 (m : ℕ) (f : ℕ → ℕ → ℕ) {a b : ℕ}
    (ha : a < m) (hb : b < m) (hab : a ≤ b) :
    q47 (q50 m f) a b = f a b := by
  unfold q47 q50
  have h1 : ((List.range m).map (fun a => (List.range m).map fun b => if a ≤ b then f a b else 0)).getD a [] =
      (List.range m).map (fun b => if a ≤ b then f a b else 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  simp [hab]

private def q36 (t : List (List (List ℕ))) (a b c : ℕ) : ℕ :=
  ((t.getD a []).getD b []).getD c 0

private def q42 (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : List (List (List ℕ)) :=
  (List.range m).map fun a =>
    (List.range m).map fun b =>
      (List.range m).map fun c =>
        if a ≤ b ∧ b ≤ c then f a b c else 0

private lemma q17 (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ) {a b c : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (hab : a ≤ b) (hbc : b ≤ c) :
    q36 (q42 m f) a b c = f a b c := by
  unfold q36 q42
  have h1 : ((List.range m).map (fun a => (List.range m).map fun b =>
      (List.range m).map fun c => if a ≤ b ∧ b ≤ c then f a b c else 0)).getD a [] =
      (List.range m).map (fun b => (List.range m).map fun c => if a ≤ b ∧ b ≤ c then f a b c else 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
    rfl
  rw [h1]
  have h2 : ((List.range m).map (fun b => (List.range m).map fun c =>
      if a ≤ b ∧ b ≤ c then f a b c else 0)).getD b [] =
      (List.range m).map (fun c => if a ≤ b ∧ b ≤ c then f a b c else 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  simp [hab, hbc]

private def q40 (y0 y1 y2 y3 y4 : ℕ) : ℕ × ℕ × ℕ :=
  let p1 := q10 y1 y0
  let p2 := q18 y2 p1.1 p1.2
  let p3 := q11 y3 p2.1 p2.2.1 p2.2.2
  q11 y4 p3.1 p3.2.1 p3.2.2

private lemma q46 (y0 y1 y2 y3 y4 : ℕ) :
    let t := q40 y0 y1 y2 y3 y4
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      ∃ d e, t.2.2 ≤ d ∧ d ≤ e ∧
        [t.1, t.2.1, t.2.2, d, e].Perm [y0, y1, y2, y3, y4] := by
  unfold q40
  obtain ⟨h1, hp1⟩ := q45 y1 y0
  obtain ⟨h2a, h2b, hp2⟩ := q44 y2 (q10 y1 y0).1 (q10 y1 y0).2 h1
  obtain ⟨h3a, h3b, d3, h3c, hp3⟩ := q35 y3 _ _ _ h2a h2b
  obtain ⟨h4a, h4b, d4, e4, h4c, h4d, hp4⟩ := q48 y4 _ _ _ d3 h3a h3b h3c
  refine ⟨h4a, h4b, d4, e4, h4c, h4d, ?_⟩
  have hperm1 : [y4, (q11 y3 (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.2).1,
      (q11 y3 (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.2).2.1,
      (q11 y3 (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.1
      (q18 y2 (q10 y1 y0).1 (q10 y1 y0).2).2.2).2.2, d3].Perm
      [y4, y3, y2, y1, y0] := by
    refine List.Perm.cons y4 ?_
    refine hp3.trans ?_
    refine List.Perm.cons y3 ?_
    refine hp2.trans ?_
    exact List.Perm.cons y2 hp1
  have hrev : [y4, y3, y2, y1, y0].Perm [y0, y1, y2, y3, y4] :=
    List.reverse_perm [y0, y1, y2, y3, y4]
  exact hp4.trans (hperm1.trans hrev)

private def dp0 (m : ℕ) : ℕ :=
  let t5 := q42 m (q23 m)
  let t4 := q42 m fun a b c =>
    ((List.range m).map fun x =>
      let p := q11 x a b c
      q36 t5 p.1 p.2.1 p.2.2).sum
  let t3 := q42 m fun a b c =>
    ((List.range m).map fun x =>
      let p := q11 x a b c
      q36 t4 p.1 p.2.1 p.2.2).sum
  let t2 := q50 m fun a b =>
    ((List.range m).map fun x =>
      let p := q18 x a b
      q36 t3 p.1 p.2.1 p.2.2).sum
  ((List.range m).map fun y0 =>
    ((List.range m).map fun y1 =>
      let p := q10 y1 y0
      q47 t2 p.1 p.2).sum).sum

private lemma q49 (m : ℕ) :
    dp0 m = ∑ y0 : Fin m, ∑ y1 : Fin m, ∑ y2 : Fin m, ∑ y3 : Fin m, ∑ y4 : Fin m,
      let t := q40 y0.val y1.val y2.val y3.val y4.val
      q23 m t.1 t.2.1 t.2.2 := by
  unfold dp0
  dsimp only
  rw [← q2]
  refine Finset.sum_congr rfl fun y0 _ => ?_
  rw [← q2]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  have hp1lt := q54 y1.isLt y0.isLt
  have hp1le := (q45 y1.val y0.val).1
  rw [q41 m _ hp1lt.1 hp1lt.2 hp1le]
  rw [← q2]
  refine Finset.sum_congr rfl fun y2 _ => ?_
  have hp2lt := q53 y2.isLt hp1lt.1 hp1lt.2
  have hp2le := q44 y2.val _ _ hp1le
  rw [q17 m _ hp2lt.1 hp2lt.2.1 hp2lt.2.2 hp2le.1 hp2le.2.1]
  rw [← q2]
  refine Finset.sum_congr rfl fun y3 _ => ?_
  have hp3lt := q51 y3.isLt hp2lt.1 hp2lt.2.1 hp2lt.2.2
  have hp3le := q35 y3.val _ _ _ hp2le.1 hp2le.2.1
  rw [q17 m _ hp3lt.1 hp3lt.2.1 hp3lt.2.2 hp3le.1 hp3le.2.1]
  rw [← q2]
  refine Finset.sum_congr rfl fun y4 _ => ?_
  have hp4lt := q51 y4.isLt hp3lt.1 hp3lt.2.1 hp3lt.2.2
  have hp4le := q35 y4.val _ _ _ hp3le.1 hp3le.2.1
  rw [q17 m _ hp4lt.1 hp4lt.2.1 hp4lt.2.2 hp4le.1 hp4le.2.1]
  rfl

private lemma q14 (n : ℕ) : a n = (dp0 (n + 1) : ℤ) := by
  classical
  unfold a
  norm_cast
  let m := n + 1
  have hcard :
      ((Finset.univ : Finset (Fin 9 → Fin m)).filter (fun x => good x)).card =
      ∑ x : Fin 9 → Fin m, if q7 x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, q20, q7]
  rw [hcard, q49 m]
  let e : (Fin 9 → Fin m) ≃
      (Fin m × Fin m × Fin m × Fin m × Fin m) × (Fin m × Fin m × Fin m × Fin m) :=
    { toFun := fun x => ((x 2, x 3, x 4, x 5, x 6), (x 0, x 1, x 7, x 8))
      invFun := fun ⟨(y0, y1, y2, y3, y4), (x0, x1, x7, x8)⟩ i =>
        match i with
        | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => y0 | ⟨3, _⟩ => y1
        | ⟨4, _⟩ => y2 | ⟨5, _⟩ => y3 | ⟨6, _⟩ => y4 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8
      left_inv := fun x => by
        funext i; fin_cases i <;> rfl
      right_inv := fun ⟨(y0, y1, y2, y3, y4), (x0, x1, x7, x8)⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y0 _ => ?_
  refine Finset.sum_congr rfl fun y1 _ => ?_
  refine Finset.sum_congr rfl fun y2 _ => ?_
  refine Finset.sum_congr rfl fun y3 _ => ?_
  refine Finset.sum_congr rfl fun y4 _ => ?_
  rw [q37]
  obtain ⟨hb01, hb12, d, e', hb23, hb34, hperm5⟩ :=
    q46 y0.val y1.val y2.val y3.val y4.val
  set t := q40 y0.val y1.val y2.val y3.val y4.val
  refine Finset.sum_congr rfl fun x0 _ => ?_
  refine Finset.sum_congr rfl fun x1 _ => ?_
  refine Finset.sum_congr rfl fun x7 _ => ?_
  refine Finset.sum_congr rfl fun x8 _ => ?_
  have hiff : q7 (e.symm ((y0, y1, y2, y3, y4), (x0, x1, x7, x8))) ↔
      (q3 t.1 t.2.1 t.2.2 x0.val x1.val = true ∧
       q3 t.1 t.2.1 t.2.2 x1.val x7.val = true ∧
       q3 t.1 t.2.1 t.2.2 x7.val x8.val = true) := by
    have h3 : ∀ P : (i : ℕ) → i < 3 → Prop,
        (∀ i (hi : i < 3), P i hi) ↔ P 0 (by omega) ∧ P 1 (by omega) ∧ P 2 (by omega) := fun P => by
      constructor
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩
      · rintro ⟨h0, h1, h2⟩ i hi; interval_cases i <;> assumption
    unfold q7
    rw [h3]
    simp only [q19]
    have hl0 : (List.finRange 7).map
        (fun j : Fin 7 => (e.symm ((y0, y1, y2, y3, y4), (x0, x1, x7, x8)) ⟨0 + j.val, by omega⟩ : ℕ)) =
        [x0.val, x1.val, y0.val, y1.val, y2.val, y3.val, y4.val] := rfl
    have hl1 : (List.finRange 7).map
        (fun j : Fin 7 => (e.symm ((y0, y1, y2, y3, y4), (x0, x1, x7, x8)) ⟨1 + j.val, by omega⟩ : ℕ)) =
        [x1.val, y0.val, y1.val, y2.val, y3.val, y4.val, x7.val] := rfl
    have hl2 : (List.finRange 7).map
        (fun j : Fin 7 => (e.symm ((y0, y1, y2, y3, y4), (x0, x1, x7, x8)) ⟨2 + j.val, by omega⟩ : ℕ)) =
        [y0.val, y1.val, y2.val, y3.val, y4.val, x7.val, x8.val] := rfl
    rw [hl0, hl1, hl2]
    have hp0 : [x0.val, x1.val, y0.val, y1.val, y2.val, y3.val, y4.val].Perm
        [t.1, t.2.1, t.2.2, d, e', x0.val, x1.val] := by
      have ha : ([x0.val, x1.val] ++ [y0.val, y1.val, y2.val, y3.val, y4.val]).Perm
          ([y0.val, y1.val, y2.val, y3.val, y4.val] ++ [x0.val, x1.val]) := List.perm_append_comm
      exact ha.trans (hperm5.symm.append_right [x0.val, x1.val])
    have hp1 : [x1.val, y0.val, y1.val, y2.val, y3.val, y4.val, x7.val].Perm
        [t.1, t.2.1, t.2.2, d, e', x1.val, x7.val] := by
      have ha : ([x1.val] ++ ([y0.val, y1.val, y2.val, y3.val, y4.val] ++ [x7.val])).Perm
          (([y0.val, y1.val, y2.val, y3.val, y4.val] ++ [x1.val]) ++ [x7.val]) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := [x1.val]) (l₂ := [y0.val, y1.val, y2.val, y3.val, y4.val])).append_right [x7.val]
      exact ha.trans (by simpa [List.append_assoc] using hperm5.symm.append_right [x1.val, x7.val])
    have hp2 : [y0.val, y1.val, y2.val, y3.val, y4.val, x7.val, x8.val].Perm
        [t.1, t.2.1, t.2.2, d, e', x7.val, x8.val] :=
      hperm5.symm.append_right [x7.val, x8.val]
    rw [q8 hp0, q8 hp1, q8 hp2]
    rw [← q16 t.1 t.2.1 t.2.2 d e' x0.val x1.val hb01 hb12 hb23 hb34,
        ← q16 t.1 t.2.1 t.2.2 d e' x1.val x7.val hb01 hb12 hb23 hb34,
        ← q16 t.1 t.2.1 t.2.2 d e' x7.val x8.val hb01 hb12 hb23 hb34]
  simp only [hiff]

private lemma q62 : dp0 1 = 1 := by decide
private lemma q61 : dp0 2 = 354 := by decide
private lemma q60 : dp0 3 = 8377 := by decide
private lemma q59 : dp0 4 = 79740 := by decide
private lemma q58 : dp0 5 = 455055 := by decide
private lemma q57 : dp0 6 = 1879526 := by decide
private lemma q56 : dp0 7 = 6219899 := by decide
private lemma q55 : dp0 8 = 17519352 := by decide

private lemma q5 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 8, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma q33 :
    q1 1 = 1 ∧ q1 2 = 352 ∧ q1 3 = 7318 ∧
    q1 4 = 48352 ∧ q1 5 = 136590 ∧ q1 6 = 183060 ∧
    q1 7 = 114240 ∧ q1 8 = 26400 := by
  have h0 := q4 0; rw [q14, q62, q5] at h0
  have h1 := q4 1; rw [q14, q61, q5] at h1
  have h2 := q4 2; rw [q14, q60, q5] at h2
  have h3 := q4 3; rw [q14, q59, q5] at h3
  have h4 := q4 4; rw [q14, q58, q5] at h4
  have h5 := q4 5; rw [q14, q57, q5] at h5
  have h6 := q4 6; rw [q14, q56, q5] at h6
  have h7 := q4 7; rw [q14, q55, q5] at h7
  change (1 : ℤ) = (q1 1 : ℤ) * (1 : ℕ) + (q1 2 : ℤ) * (0 : ℕ) +
    (q1 3 : ℤ) * (0 : ℕ) + (q1 4 : ℤ) * (0 : ℕ) +
    (q1 5 : ℤ) * (0 : ℕ) + (q1 6 : ℤ) * (0 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h0
  change (354 : ℤ) = (q1 1 : ℤ) * (2 : ℕ) + (q1 2 : ℤ) * (1 : ℕ) +
    (q1 3 : ℤ) * (0 : ℕ) + (q1 4 : ℤ) * (0 : ℕ) +
    (q1 5 : ℤ) * (0 : ℕ) + (q1 6 : ℤ) * (0 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h1
  change (8377 : ℤ) = (q1 1 : ℤ) * (3 : ℕ) + (q1 2 : ℤ) * (3 : ℕ) +
    (q1 3 : ℤ) * (1 : ℕ) + (q1 4 : ℤ) * (0 : ℕ) +
    (q1 5 : ℤ) * (0 : ℕ) + (q1 6 : ℤ) * (0 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h2
  change (79740 : ℤ) = (q1 1 : ℤ) * (4 : ℕ) + (q1 2 : ℤ) * (6 : ℕ) +
    (q1 3 : ℤ) * (4 : ℕ) + (q1 4 : ℤ) * (1 : ℕ) +
    (q1 5 : ℤ) * (0 : ℕ) + (q1 6 : ℤ) * (0 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h3
  change (455055 : ℤ) = (q1 1 : ℤ) * (5 : ℕ) + (q1 2 : ℤ) * (10 : ℕ) +
    (q1 3 : ℤ) * (10 : ℕ) + (q1 4 : ℤ) * (5 : ℕ) +
    (q1 5 : ℤ) * (1 : ℕ) + (q1 6 : ℤ) * (0 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h4
  change (1879526 : ℤ) = (q1 1 : ℤ) * (6 : ℕ) + (q1 2 : ℤ) * (15 : ℕ) +
    (q1 3 : ℤ) * (20 : ℕ) + (q1 4 : ℤ) * (15 : ℕ) +
    (q1 5 : ℤ) * (6 : ℕ) + (q1 6 : ℤ) * (1 : ℕ) +
    (q1 7 : ℤ) * (0 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h5
  change (6219899 : ℤ) = (q1 1 : ℤ) * (7 : ℕ) + (q1 2 : ℤ) * (21 : ℕ) +
    (q1 3 : ℤ) * (35 : ℕ) + (q1 4 : ℤ) * (35 : ℕ) +
    (q1 5 : ℤ) * (21 : ℕ) + (q1 6 : ℤ) * (7 : ℕ) +
    (q1 7 : ℤ) * (1 : ℕ) + (q1 8 : ℤ) * (0 : ℕ) at h6
  change (17519352 : ℤ) = (q1 1 : ℤ) * (8 : ℕ) + (q1 2 : ℤ) * (28 : ℕ) +
    (q1 3 : ℤ) * (56 : ℕ) + (q1 4 : ℤ) * (70 : ℕ) +
    (q1 5 : ℤ) * (56 : ℕ) + (q1 6 : ℤ) * (28 : ℕ) +
    (q1 7 : ℤ) * (8 : ℕ) + (q1 8 : ℤ) * (1 : ℕ) at h7
  omega

/-! ### Section 4: Explicit polynomial, recurrence, and generating function -/

private lemma q32 (n : ℕ) : ((n + 1).choose 1 : ℚ) = (n : ℚ) + 1 := by
  simp

private lemma q31 (n : ℕ) :
    ((n + 1).choose 2 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) / 2 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q32]
    ring

private lemma q30 (n : ℕ) :
    ((n + 1).choose 3 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q31]
    ring

private lemma q29 (n : ℕ) :
    ((n + 1).choose 4 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 24 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q30]
    ring

private lemma q28 (n : ℕ) :
    ((n + 1).choose 5 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 120 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q29]
    ring

private lemma q27 (n : ℕ) :
    ((n + 1).choose 6 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) * ((n : ℚ) - 4) / 720 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q28]
    ring

private lemma q26 (n : ℕ) :
    ((n + 1).choose 7 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 5040 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q27]
    ring

private lemma q43 (n : ℕ) :
    ((n + 1).choose 8 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) / 40320 := by
  induction n with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, q26]
    ring

private lemma q52 (n : ℕ) :
    (a n : ℚ) =
      1 * ((n : ℚ) + 1) +
      352 * (((n : ℚ) + 1) * (n : ℚ) / 2) +
      7318 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) +
      48352 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 24) +
      136590 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 120) +
      183060 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
        ((n : ℚ) - 3) * ((n : ℚ) - 4) / 720) +
      114240 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
        ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 5040) +
      26400 * (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
        ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) / 40320) := by
  have h := congrArg (Int.cast (R := ℚ)) (q4 n)
  rw [q5] at h
  push_cast at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := q33
  rw [c1, c2, c3, c4, c5, c6, c7, c8] at h
  rw [h, q32, q31, q30, q29,
      q28, q27, q26, q43]
  norm_num

private lemma a_rec (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℚ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) +
      126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
      show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
      show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega,
      show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega,
      show k + 9 - 9 = k by omega]
  simp only [q52]
  push_cast
  ring

private lemma a_gf :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 9 : PowerSeries ℚ) =
      X * (354 + 5191 * X + 17091 * X ^ 2 + 9231 * X ^ 3 - 4393 * X ^ 4 -
        1117 * X ^ 5 + 51 * X ^ 6 - 9 * X ^ 7 + X ^ 8) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ))
  have hL : F * ((1 - X) ^ 9 : PowerSeries ℚ) =
      F - C 9 * (X ^ 1 * F) + C 36 * (X ^ 2 * F) - C 84 * (X ^ 3 * F) +
      C 126 * (X ^ 4 * F) - C 126 * (X ^ 5 * F) + C 84 * (X ^ 6 * F) -
      C 36 * (X ^ 7 * F) + C 9 * (X ^ 8 * F) - X ^ 9 * F := by
    simp only [map_ofNat]
    ring
  have hR : (X * (354 + 5191 * X + 17091 * X ^ 2 + 9231 * X ^ 3 - 4393 * X ^ 4 -
      1117 * X ^ 5 + 51 * X ^ 6 - 9 * X ^ 7 + X ^ 8) : PowerSeries ℚ) =
      C 354 * X ^ 1 + C 5191 * X ^ 2 + C 17091 * X ^ 3 + C 9231 * X ^ 4 -
      C 4393 * X ^ 5 - C 1117 * X ^ 6 + C 51 * X ^ 7 - C 9 * X ^ 8 + X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext m
  simp only [F, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  by_cases hm : m < 10
  · interval_cases m <;> simp [q52] <;> norm_num
  · have h1 : 1 ≤ m := by omega
    have h2 : 2 ≤ m := by omega
    have h3 : 3 ≤ m := by omega
    have h4 : 4 ≤ m := by omega
    have h5 : 5 ≤ m := by omega
    have h6 : 6 ≤ m := by omega
    have h7 : 7 ≤ m := by omega
    have h8 : 8 ≤ m := by omega
    have h9 : 9 ≤ m := by omega
    have hn0 : ¬ m < 1 := by omega
    have hn1 : ¬ m - 1 < 1 := by omega
    have hn2 : ¬ m - 2 < 1 := by omega
    have hn3 : ¬ m - 3 < 1 := by omega
    have hn4 : ¬ m - 4 < 1 := by omega
    have hn5 : ¬ m - 5 < 1 := by omega
    have hn6 : ¬ m - 6 < 1 := by omega
    have hn7 : ¬ m - 7 < 1 := by omega
    have hn8 : ¬ m - 8 < 1 := by omega
    have hn9 : ¬ m - 9 < 1 := by omega
    have he1 : m ≠ 1 := by omega
    have he2 : m ≠ 2 := by omega
    have he3 : m ≠ 3 := by omega
    have he4 : m ≠ 4 := by omega
    have he5 : m ≠ 5 := by omega
    have he6 : m ≠ 6 := by omega
    have he7 : m ≠ 7 := by omega
    have he8 : m ≠ 8 := by omega
    have he9 : m ≠ 9 := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7,
      hn8, hn9, he1, he2, he3, he4, he5, he6, he7, he8, he9, ↓reduceIte, mul_zero, add_zero,
      sub_zero]
    linarith [a_rec m (by omega)]

end OMA.A250157Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a250157.main :=
  ⟨OMA.A250157Proof.a_gf, OMA.A250157Proof.a_rec⟩
