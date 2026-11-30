import FormalConjectures.Wikipedia.Koethe
import Mathlib

/-! A construction of a nil ideal with a nonnil matrix ideal. -/

namespace KoetheDisproof

open scoped BigOperators
open MvPolynomial

noncomputable section

abbrev K := AlgebraicClosure ℚ

section CommonZero

variable {h : ℕ}

abbrev E (h : ℕ) := (Fin h × Fin 3) →₀ ℕ
abbrev P (h : ℕ) := MvPolynomial (Fin h × Fin 3) K

def degree (d : E h) (b : Fin h) : ℕ := ∑ j, d (b, j)

@[simp] theorem q0 (b : Fin h) : degree 0 b = 0 := by
  simp [degree]

@[simp] theorem q1 (a d : E h) (b : Fin h) :
    degree (a + d) b = degree a b + degree d b := by
  simp [degree, Finsupp.add_apply, Finset.sum_add_distrib]

def q2 (d : E h) : Prop := ∃ t : ℕ, ∀ b, degree d b = t

theorem q3 : q2 (0 : E h) := ⟨0, by simp⟩

theorem q4 {a d : E h} (ha : q2 a) (hd : q2 d) :
    q2 (a + d) := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨u, hu⟩ := hd
  exact ⟨t + u, fun b => by rw [q1, ht, hu]⟩

theorem q5 {a d : E h} (ha : q2 a) (had : q2 (a + d)) :
    q2 d := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨u, hu⟩ := had
  refine ⟨u - t, fun b => ?_⟩
  specialize ht b
  specialize hu b
  rw [q1] at hu
  omega

def q6 (T : E h → Prop) (p : P h) : Prop :=
  ∀ d, coeff d p ≠ 0 → T d

theorem q7 {T : E h → Prop} {d : E h} (hd : T d) (c : K) :
    q6 T (monomial d c) := by
  intro e he
  by_cases hde : d = e
  · exact hde ▸ hd
  · classical
    exact (he (by simp [coeff_monomial, hde])).elim

theorem q8 {T : E h → Prop} (hT : T 0) (c : K) :
    q6 T (C c) := q7 hT c

theorem q9 {T : E h → Prop} {a b : P h}
    (ha : q6 T a) (hb : q6 T b) : q6 T (a + b) := by
  intro d hd
  classical
  by_cases he : coeff d a = 0
  · exact hb d (by simpa [he] using hd)
  · exact ha d he

theorem q10 {ι : Type*} {T : E h → Prop}
    (s : Finset ι) (p : ι → P h) (hp : ∀ i ∈ s, q6 T (p i)) :
    q6 T (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q6]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact q9 (hp a (Finset.mem_insert_self _ _))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem q11 {S T U : E h → Prop} {a b : P h}
    (ha : q6 S a) (hb : q6 T b)
    (hU : ∀ d e, S d → T e → U (d + e)) : q6 U (a * b) := by
  classical
  intro d hd
  by_contra hn
  apply hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro (e, f) hef
  have hdf : e + f = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hef
  by_cases he : coeff e a = 0
  · simp [he]
  by_cases hf : coeff f b = 0
  · simp [hf]
  exact (hn (hdf ▸ hU e f (ha e he) (hb f hf))).elim

def q12 (w : Fin h → Fin 3) : E h :=
  Finsupp.equivFunOnFinite.symm (fun x => if x.2 = w x.1 then 1 else 0)

@[simp] theorem q13 (w : Fin h → Fin 3) (b : Fin h) (j : Fin 3) :
    q12 w (b,j) = if j = w b then 1 else 0 := by
  exact congrFun ((Finsupp.equivFunOnFinite (α := Fin h × Fin 3) (M := ℕ)).apply_symm_apply
    (fun x => if x.2 = w x.1 then 1 else 0)) (b,j)

@[simp] theorem q14 (w : Fin h → Fin 3) (b : Fin h) :
    degree (q12 w) b = 1 := by
  simp [degree]

def segre (w : Fin h → Fin 3) : P h := monomial (q12 w) 1

def diagonal (h : ℕ) : Subalgebra K (P h) := Algebra.adjoin K (Set.range segre)

theorem q15 (w : Fin h → Fin 3) : segre w ∈ diagonal h :=
  Algebra.subset_adjoin ⟨w, rfl⟩

theorem q16 {p : P h} (hp : p ∈ diagonal h) :
    q6 q2 p := by
  refine Algebra.adjoin_induction (p := fun a _ => q6 q2 a) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨w, rfl⟩
    exact q7 ⟨1, q14 w⟩ _
  · exact q8 q3
  · exact fun _ _ _ _ hx hy => q9 hx hy
  · exact fun _ _ _ _ hx hy => q11 hx hy fun _ _ => q4

theorem q17 {d : E h} {t : ℕ} (ht : 0 < t)
    (hd : ∀ b, degree d b = t) :
    ∃ w : Fin h → Fin 3, q12 w ≤ d := by
  classical
  have hw (b : Fin h) : ∃ j, 0 < d (b,j) := by
    by_contra! hz
    have : degree d b = 0 := Finset.sum_eq_zero fun j _ => by have := hz j; omega
    rw [hd b] at this
    omega
  choose w hw using hw
  refine ⟨w, Finsupp.le_def.mpr ?_⟩
  rintro ⟨b,j⟩
  rw [q13]
  split
  · subst j
    exact hw b
  · exact Nat.zero_le _

theorem q18 (a d : E h) (had : a ≤ d) (b : Fin h) :
    degree (d - a) b + degree a b = degree d b := by
  rw [← q1, tsub_add_cancel_of_le had]

theorem q19 {d : E h} (hd : q2 d) (c : K) :
    monomial d c ∈ diagonal h := by
  obtain ⟨t, hd⟩ := hd
  induction t generalizing d with
  | zero =>
    have he : d = 0 := by
      ext ⟨b,j⟩
      have hj := Finset.single_le_sum (f := fun j => d (b,j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      exact Nat.eq_zero_of_le_zero (hd b ▸ hj)
    subst d
    exact (diagonal h).algebraMap_mem c
  | succ t ih =>
    obtain ⟨w, hw⟩ := q17 (Nat.succ_pos _) hd
    have hh (b) : degree (d - q12 w) b = t := by
      have := q18 _ _ hw b
      rw [q14, hd] at this
      omega
    have he : segre w * monomial (d - q12 w) c = monomial d c := by
      rw [segre, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le hw]
    rw [← he]
    exact mul_mem (q15 w) (ih hh)

theorem q20 {p : P h} (hp : q6 q2 p) : p ∈ diagonal h := by
  have hs : (∑ d ∈ p.support, monomial d (coeff d p)) ∈ diagonal h :=
    sum_mem fun d hd => q19 (hp d (mem_support_iff.mp hd)) _
  exact p.as_sum.symm ▸ hs

def q21 (p : P h) : P h := by
  classical
  exact AddMonoidAlgebra.ofCoeff (Finsupp.filter q2 (AddMonoidAlgebra.coeff p))

@[simp] theorem q22 (p : P h) (d : E h) :
    coeff d (q21 p) = @ite K (q2 d) (Classical.propDecidable _) (coeff d p) 0 := by
  exact @Finsupp.filter_apply _ _ _ _ (Classical.decPred _) _ _

theorem q23 (p : P h) : q21 p ∈ diagonal h := by
  apply q20
  intro d hd
  classical
  by_contra hn
  simp [hn] at hd

theorem q24 {p : P h} (hp : p ∈ diagonal h) : q21 p = p := by
  ext d
  classical
  by_cases hd : q2 d
  · simp [hd]
  · have he : coeff d p = 0 := by by_contra he; exact hd (q16 hp d he)
    simp [hd, he]

theorem q25 (a b : P h) : q21 (a + b) = q21 a + q21 b := by
  ext d
  classical
  by_cases hd : q2 d <;> simp [hd, coeff_add]

theorem q26 {a : P h} (ha : a ∈ diagonal h) (b : P h) :
    q21 (a * b) = a * q21 b := by
  classical
  ext d
  rw [q22, coeff_mul, coeff_mul]
  by_cases hd : q2 d
  · rw [if_pos hd]
    refine Finset.sum_congr rfl ?_
    intro (e,f) hef
    have he : e + f = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hef
    by_cases hz : coeff e a = 0
    · simp [hz]
    have hf := q5 (q16 ha e hz) (he.symm ▸ hd)
    simp [hf]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro (e,f) hef
    have he : e + f = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hef
    by_cases hz : coeff e a = 0
    · simp [hz]
    have hf : ¬ q2 f := fun hf =>
      hd (he ▸ q4 (q16 ha e hz) hf)
    simp [hf]

theorem q27 (J : Ideal (diagonal h)) (x : diagonal h)
    (hx : x.1 ∈ J.map (diagonal h).val.toRingHom) : x ∈ J := by
  let pr : P h →ₗ[diagonal h] diagonal h :=
    { toFun := fun p => ⟨q21 p, q23 p⟩
      map_add' := fun a b => Subtype.ext (q25 a b)
      map_smul' := fun a b => Subtype.ext (q26 a.property b) }
  have hp (p : P h) (hp : p ∈ J.map (diagonal h).val.toRingHom) :
      ∀ a : P h, pr (a * p) ∈ J := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨y, hy, rfl⟩ := hp
      intro a
      rw [show a * (diagonal h).val.toRingHom y = y • a from mul_comm _ _,
        map_smul, smul_eq_mul]
      exact J.mul_mem_right _ hy
    | zero => simp
    | add p q _ _ hp hq =>
      intro a
      rw [mul_add, map_add]
      exact J.add_mem (hp a) (hq a)
    | smul a p _ hp =>
      intro b
      exact (mul_assoc b a p) ▸ hp (b * a)
  have hy := hp _ hx 1
  rw [one_mul, show pr x.1 = x from Subtype.ext (q24 x.property)] at hy
  exact hy

theorem q28 (w : Fin h → Fin 3) :
    segre w = ∏ b, (X (b, w b) : P h) := by
  rw [segre, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [q13]

def q29 (x : Fin h × Fin 3) : ℕ :=
  if x.2 = 0 then 2 * h else 2 * x.1.val + (x.2.val - 1)

theorem q30 (x : Fin h × Fin 3) : q29 x ≤ 2 * h := by
  unfold q29
  have hb := x.1.isLt
  have hj := x.2.isLt
  split <;> omega

def mask (i : ℕ) (x : Fin h × Fin 3) : P h :=
  if q29 x < i then 0 else X x

def cutoff (h i : ℕ) : Ideal (diagonal h) :=
  RingHom.ker ((bind₁ (mask i : Fin h × Fin 3 → P h)).toRingHom.comp (diagonal h).val.toRingHom)

instance cutoff_prime (i : ℕ) : (cutoff h i).IsPrime := RingHom.ker_isPrime _

theorem q31 {i j : ℕ} (hij : i ≤ j) : cutoff h i ≤ cutoff h j := by
  have hc : (bind₁ (mask j : Fin h × Fin 3 → P h)).comp (bind₁ (mask i)) = bind₁ (mask j) := by
    apply MvPolynomial.algHom_ext
    intro x
    by_cases hi : q29 x < i
    · simp [mask, hi, lt_of_lt_of_le hi hij]
    · simp [mask, hi]
  intro p hp
  change bind₁ (mask i) p.1 = 0 at hp
  change bind₁ (mask j) p.1 = 0
  rw [← hc]
  change bind₁ (mask j) (bind₁ (mask i) p.1) = 0
  rw [hp, map_zero]

theorem q32 (hh : 0 < h) {i : ℕ} (hi : i ≤ 2 * h) :
    cutoff h i < cutoff h (i + 1) := by
  classical
  have hw : ∃ w : Fin h → Fin 3,
      (∀ b, i ≤ q29 (b,w b)) ∧ (∃ b, q29 (b,w b) = i) := by
    rcases eq_or_lt_of_le hi with he | he
    · subst i
      exact ⟨fun _ => 0, fun _ => by simp [q29], ⟨⟨0, hh⟩, by simp [q29]⟩⟩
    · let b : Fin h := ⟨i / 2, by omega⟩
      let j : Fin 3 := ⟨i % 2 + 1, by omega⟩
      have hj : j ≠ 0 := by
        intro hj
        have := congrArg Fin.val hj
        change i % 2 + 1 = 0 at this
        omega
      have hij : q29 (b,j) = i := by
        simp [q29, hj, b, j]
        omega
      refine ⟨fun x => if x = b then j else 0, ?_, ⟨b, by simp [hij]⟩⟩
      intro x
      by_cases hx : x = b
      · simp [hx, hij]
      · simpa [hx, q29] using hi
  obtain ⟨w, hw, b, hb⟩ := hw
  refine lt_of_le_of_ne (q31 (Nat.le_succ i)) ?_
  intro he
  let z : diagonal h := ⟨segre w, q15 w⟩
  have hz : z ∈ cutoff h (i+1) := by
    change bind₁ (mask (i+1)) (segre w) = 0
    rw [q28, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [mask, hb]
  have hn : z ∉ cutoff h i := by
    change bind₁ (mask i) (segre w) ≠ 0
    rw [q28, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    simp [mask, not_lt.mpr (hw b), X_ne_zero]
  exact hn (he.symm ▸ hz)

def q33 (h : ℕ) : Ideal (diagonal h) := cutoff h (2*h+1)

instance irrelevant_prime : (q33 h).IsPrime := cutoff_prime _

theorem q34 (hh : 0 < h) : (↑(2*h+1) : ℕ∞) ≤ (q33 h).height := by
  have hl (i : ℕ) (hi : i ≤ 2*h+1) : (i : ℕ∞) ≤ (cutoff h i).height := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hm := Ideal.height_add_one_le_of_lt_of_isPrime (q32 hh (i := i) (by omega))
      rw [ENat.natCast_add]
      exact (add_le_add_left (ih (by omega)) 1).trans hm
  exact hl _ le_rfl

theorem q35 (p : diagonal h) :
    p ∈ q33 h ↔ coeff 0 p.1 = 0 := by
  have hm : (mask (2*h+1) : Fin h × Fin 3 → P h) = 0 := by
    funext x
    exact if_pos (Nat.lt_succ_of_le (q30 x))
  change bind₁ (mask _) p.1 = 0 ↔ _
  rw [hm]
  have hc : (bind₁ (0 : Fin h × Fin 3 → P h)) =
      (Algebra.ofId K (P h)).comp
      (show P h →ₐ[K] K from aeval (0 : Fin h × Fin 3 → K)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp
  rw [hc]
  change C (eval (0 : Fin h × Fin 3 → K) p.1) = 0 ↔ _
  rw [eval_zero, constantCoeff_eq]
  exact ⟨fun hz => C_injective (Fin h × Fin 3) K (hz.trans C_0.symm), fun hz => hz.symm ▸ C_0⟩

def segreIn (w : Fin h → Fin 3) : diagonal h := ⟨segre w, q15 w⟩

theorem q36 (hh : 0 < h) : q33 h = Ideal.span (Set.range (segreIn (h := h))) := by
  apply le_antisymm
  · intro p hp
    let J : Ideal (diagonal h) := Ideal.span (Set.range (segreIn (h := h)))
    have hm (d : E h) (hd : d ∈ p.1.support) :
        ∃ x : diagonal h, x ∈ J ∧ x.1 = monomial d (coeff d p.1) := by
      obtain ⟨t, ht⟩ := q16 p.property d (mem_support_iff.mp hd)
      have h0 : d ≠ 0 := by
        rintro rfl
        exact (mem_support_iff.mp hd) ((q35 p).mp hp)
      have ht0 : 0 < t := by
        by_contra! hz
        apply h0
        ext ⟨b,j⟩
        have hj := Finset.single_le_sum (f := fun j => d (b,j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
        have hzb := ht b
        unfold degree at hzb
        change d (b,j) = 0
        omega
      obtain ⟨w, hw⟩ := q17 ht0 ht
      have hbal : q2 (d - q12 w) := ⟨t-1, fun b => by
        have := q18 _ _ hw b
        rw [ht, q14] at this
        omega⟩
      let y : diagonal h := ⟨monomial (d - q12 w) (coeff d p.1), q19 hbal _⟩
      refine ⟨segreIn w * y, J.mul_mem_right y (Ideal.subset_span ⟨w, rfl⟩), ?_⟩
      change segre w * monomial (d - q12 w) _ = _
      rw [segre, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le hw]
    classical
    let g (d : E h) : diagonal h := if hd : d ∈ p.1.support then (hm d hd).choose else 0
    have hg : (∑ d ∈ p.1.support, g d) = p := by
      apply Subtype.ext
      change (diagonal h).val (∑ d ∈ p.1.support, g d) = p.1
      rw [map_sum]
      exact (Finset.sum_congr rfl fun d hd => by
        change (g d).1 = _
        simpa only [g, dif_pos hd] using (hm d hd).choose_spec.2).trans p.1.as_sum.symm
    rw [← hg]
    exact sum_mem fun d hd => by simpa only [g, dif_pos hd] using (hm d hd).choose_spec.1
  · apply Ideal.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change _ ∈ q33 h
    rw [q35]
    have he : q12 w ≠ 0 := by
      intro he
      have := q14 w ⟨0, hh⟩
      simp [he] at this
    simp [segreIn, segre, coeff_monomial, he]

theorem q37 {q r : ℕ} (hh : 0 < h) (hr : 0 < r) (hq : q ≤ 2*h)
    (f : Fin q → P h)
    (hf : ∀ i, q6 (fun d => ∀ b, degree d b = r) (f i)) :
    ∃ ξ : Fin h × Fin 3 → K,
      (∀ i, aeval ξ (f i) = 0) ∧ ∀ b, ∃ j, ξ (b,j) ≠ 0 := by
  classical
  let A := diagonal h
  have hfin : (Set.range (segre (h := h))).Finite := Set.finite_range _
  let _ : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite hfin
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let g (i : Fin q) : A := ⟨f i, q20 fun d hd => ⟨r, hf i d hd⟩⟩
  let s : Finset A := Finset.univ.image g
  let J : Ideal A := Ideal.span (s : Set A)
  have hs : s.card ≤ q := by simpa [s] using (Finset.card_image_le (s := Finset.univ) (f := g))
  have hgi (i : Fin q) : g i ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hJ : J ≤ q33 h := by
    apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    change g i ∈ q33 h
    rw [q35]
    by_contra h0
    have := hf i 0 h0 ⟨0, hh⟩
    simp at this
    omega
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hJ
  have hpJ : J ≤ p := hp.1.2
  have hpP : p.IsPrime := hp.1.1
  have hht : p.height ≤ (q : ℕ∞) :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans (by exact_mod_cast hs)
  have hn : ¬ q33 h ≤ p := by
    intro hn
    have hh0 := (q34 hh).trans ((Ideal.height_mono hn).trans hht)
    exact (Nat.not_succ_le_self (2*h)) ((by exact_mod_cast hh0 : 2*h+1 ≤ q).trans hq)
  have hw : ∃ w, segreIn (h := h) w ∉ p := by
    by_contra! hw
    apply hn
    rw [q36 hh, Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    exact hw w
  obtain ⟨w, hw⟩ := hw
  let L := J.map A.val.toRingHom
  have hm : segre w ∉ L.radical := by
    rintro ⟨n, hn⟩
    apply hw
    apply hpP.mem_of_pow_mem n
    exact hpJ (q27 J (segreIn w ^ n) hn)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)] at hm
  simp only [MvPolynomial.mem_vanishingIdeal_iff, not_forall] at hm
  obtain ⟨ξ, hξ, hwξ⟩ := hm
  refine ⟨ξ, fun i => ?_, fun b => ⟨w b, ?_⟩⟩
  · exact (MvPolynomial.mem_zeroLocus_iff.mp hξ) _ (Ideal.mem_map_of_mem A.val.toRingHom (hgi i))
  · intro hz
    apply hwξ
    rw [q28, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simpa using hz)

end CommonZero

section Pencils

open Matrix Polynomial

structure Pencil (s : ℕ) where
  constant : Fin 3 → Matrix (Fin s) (Fin s) ℚ
  linear : Fin 3 → Fin s → ℚ

instance (s : ℕ) : Countable (Pencil s) := by
  refine Function.Injective.countable (f := fun p : Pencil s => ((fun (t : Fin 3) (i j : Fin s) => p.constant t i j), p.linear)) ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ hp
  have he : a = c := funext fun t => Matrix.ext fun i j =>
    congrFun (congrFun (congrFun (congrArg Prod.fst hp) t) i) j
  have hf : b = d := congrArg Prod.snd hp
  subst c
  subst d
  rfl

def pencil {s : ℕ} (p : Pencil s) {R : Type*} [CommRing R] [Algebra K R]
    (z : Fin 3 → R) : Matrix (Fin s) (Fin s) (Polynomial R) :=
  Matrix.of fun i j => ∑ t, Polynomial.C (z t) *
    (Polynomial.C (algebraMap K R (algebraMap ℚ K (p.constant t i j))) +
      if i.val = 0 then Polynomial.X *
        Polynomial.C (algebraMap K R (algebraMap ℚ K (p.linear t j))) else 0)

def segment {M : Type*} [Monoid M] (a : ℕ → M) (i : ℕ) : ℕ → M
  | 0 => 1
  | n+1 => segment a i n * a (i+n)

@[simp] theorem q38 {M : Type*} [Monoid M] (a : ℕ → M) (i : ℕ) :
    segment a i 0 = 1 := rfl

theorem q39 {M : Type*} [Monoid M] (a : ℕ → M) (i n : ℕ) :
    segment a i (n+1) = segment a i n * a (i+n) := rfl

theorem q40 {M : Type*} [Monoid M] (a : ℕ → M) (i n m : ℕ) :
    segment a i (n+m) = segment a i n * segment a (i+n) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, q39, ih, q39, mul_assoc, Nat.add_assoc]

theorem q41 {M : Type*} [Monoid M] (a : ℕ → M) (i n : ℕ) :
    segment a i (n+1) = a i * segment a (i+1) n := by
  rw [Nat.add_comm, q40, q39, q38, one_mul, Nat.add_zero]

theorem q42 {M : Type*} [Monoid M] {a b : ℕ → M} {i n : ℕ}
    (h : ∀ j, j < n → a (i+j) = b (i+j)) : segment a i n = segment b i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q39, q39, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem q43 {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (a : ℕ → M) (i n : ℕ) : f (segment a i n) = segment (fun j => f (a j)) i n := by
  induction n with
  | zero => simp
  | succ n ih => rw [q39, map_mul, ih, q39]

theorem q44 {R : Type*} [CommRing R] {s r : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (I J : Fin r → Fin s)
    (hI : ¬ Function.Injective I) : (A.submatrix I J).det = 0 := by
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hI
  exact Matrix.det_zero_of_row_eq hne (funext fun j => congrArg (fun i => A i (J j)) hxy)

theorem q45 {R : Type*} [CommRing R] {s r : ℕ}
    (A B : Matrix (Fin s) (Fin s) R) (I J : Fin r → Fin s) :
    ((A * B).submatrix I J).det =
      ∑ f : Fin r → Fin s, (∏ i, A (I i) (f i)) * (B.submatrix f J).det := by
  classical
  let F := (Matrix.detRowAlternating (R := R) (n := Fin r)).toMultilinearMap
  change F ((A * B).submatrix I J) = _
  have hh : (A * B).submatrix I J =
      fun i => ∑ j : Fin s, A (I i) j • (fun k => B j (J k)) := by
    ext i k
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_apply]
  rw [hh, F.map_sum_finset]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [F.map_smul_univ]
  rfl

theorem q46 {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (a : ι → Polynomial R) (d : ℕ) (ha : ∀ i ∈ s, (a i).natDegree ≤ d) :
    (∑ i ∈ s, a i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (ha i (Finset.mem_insert_self _ _)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj)))

theorem q47 {R : Type*} [CommRing R] [Algebra K R] {s : ℕ}
    (p : Pencil s) (z : Fin 3 → R) (i j : Fin s) :
    (pencil p z i j).natDegree ≤ if i.val = 0 then 1 else 0 := by
  simp only [pencil, Matrix.of_apply]
  apply q46
  intro t _
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  split_ifs with hi
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])
  · simp

theorem q48 {R : Type*} [CommRing R] [Algebra K R] {s r : ℕ}
    (p : Pencil s) (z : ℕ → Fin 3 → R) (start n : ℕ) (I J : Fin r → Fin s) :
    ((segment (fun i => pencil p (z i)) start n).submatrix I J).det.natDegree ≤ n := by
  classical
  induction n generalizing start I J with
  | zero =>
    simp only [q38]
    rw [Matrix.det_apply']
    apply q46
    intro σ _
    refine Polynomial.natDegree_mul_le.trans ?_
    have h (i : Fin r) :
        ((1 : Matrix (Fin s) (Fin s) (Polynomial R)).submatrix I J (σ i) i).natDegree = 0 := by
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      split <;> simp
    have hprod := Polynomial.natDegree_prod_le Finset.univ
      (fun i => (1 : Matrix (Fin s) (Fin s) (Polynomial R)).submatrix I J (σ i) i)
    simp only [h, Finset.sum_const_zero] at hprod
    norm_cast
    simpa using hprod
  | succ n ih =>
    by_cases hi : Function.Injective I
    · rw [q41, q45]
      apply q46
      intro f _
      have hf : (∏ i, pencil p (z start) (I i) (f i)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine (Finset.sum_le_sum (fun i _ => q47 p (z start) (I i) (f i))).trans ?_
        by_cases hs : ∃ i, (I i).val = 0
        · obtain ⟨i,hi0⟩ := hs
          have hh (j : Fin r) : (I j).val = 0 ↔ j = i := by
            constructor
            · intro hj
              exact hi (Fin.ext (hj.trans hi0.symm))
            · rintro rfl
              exact hi0
          simp [hh]
        · have hn (i : Fin r) : (I i).val ≠ 0 := fun hi => hs ⟨i,hi⟩
          simp [hn]
      exact Polynomial.natDegree_mul_le.trans (by
        have := ih (start+1) f J
        omega)
    · rw [q44 _ I J hi]
      simp

section Minors

variable {F : Type*} [Field F] {s r : ℕ}

theorem q49 (A : Matrix (Fin s) (Fin s) F) (I J : Fin r → Fin s)
    (hB : (A.submatrix I J).det ≠ 0)
    (hA : ∀ i j : Fin (r+1) → Fin s, (A.submatrix i j).det = 0) :
    A = A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id := by
  classical
  let B := A.submatrix I J
  ext i j
  let C : Matrix (Fin r) (Fin 1) F := A.submatrix I (fun _ => j)
  let D : Matrix (Fin 1) (Fin r) F := A.submatrix (fun _ => i) J
  let E : Matrix (Fin 1) (Fin 1) F := A.submatrix (fun _ => i) (fun _ => j)
  have hb : (Matrix.fromBlocks B C D E).det = 0 := by
    have he : Matrix.fromBlocks B C D E = A.submatrix
        (Sum.elim I (fun _ => i)) (Sum.elim J (fun _ => j)) := by
      ext (x | x) (y | y) <;> rfl
    rw [he, ← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm]
    exact hA _ _
  let _ : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hB)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hb
  have hn := (mul_eq_zero.mp hb).resolve_left hB
  rw [Matrix.det_unique, Matrix.sub_apply, sub_eq_zero] at hn
  simpa [E, D, C, B, Matrix.mul_apply] using hn

theorem q50 (A T : Matrix (Fin s) (Fin s) F) (I J : Fin r → Fin s)
    (hB : (A.submatrix I J).det ≠ 0)
    (hA : ∀ i j : Fin (r+1) → Fin s, (A.submatrix i j).det = 0)
    (h : ((A * T * A).submatrix I J).det = 0) :
    ∀ i j : Fin r → Fin s, ((A * T * A).submatrix i j).det = 0 := by
  classical
  let B := A.submatrix I J
  let X := A.submatrix id J
  let Y := A.submatrix I id
  have hA' : A = X * B⁻¹ * Y := q49 A I J hB hA
  have hT (i j : Fin r → Fin s) :
      (A * T * A).submatrix i j = A.submatrix i id * T * A.submatrix id j := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  have hmid : (Y * T * X).det = 0 := (hT I J) ▸ h
  intro i j
  have hleft : A.submatrix i id = (X.submatrix i id * B⁻¹) * Y := by
    conv_lhs => rw [hA']
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  have hright : A.submatrix id j = X * (B⁻¹ * Y.submatrix id j) := by
    conv_lhs => rw [hA']
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp [Matrix.mul_assoc]
  rw [hT, hleft, hright]
  have he : (X.submatrix i id * B⁻¹ * Y) * T * (X * (B⁻¹ * Y.submatrix id j)) =
      (X.submatrix i id * B⁻¹) * (Y * T * X) * (B⁻¹ * Y.submatrix id j) := by
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.det_mul, Matrix.det_mul, hmid, mul_zero, zero_mul]

end Minors

section Homogeneous

variable {h : ℕ}

def Hom (b : Fin h) (n : ℕ) (p : P h) : Prop :=
  q6 (fun d => degree d b = n) p

def PolyHom (b : Fin h) (n : ℕ) (p : Polynomial (P h)) : Prop :=
  ∀ a, Hom b n (p.coeff a)

theorem q51 (b : Fin h) (n : ℕ) : Hom b n 0 := by simp [Hom, q6]

theorem hom_mul {b : Fin h} {n m : ℕ} {a c : P h}
    (ha : Hom b n a) (hc : Hom b m c) : Hom b (n+m) (a*c) :=
  q11 ha hc fun d e hd he => by
    rw [q1, hd, he]

theorem q52 (b : Fin h) (c : K) : Hom b 0 (algebraMap K (P h) c) :=
  q8 (q0 b) c

theorem q53 (b c : Fin h) (j : Fin 3) :
    Hom b (if c = b then 1 else 0) (MvPolynomial.X (c,j) : P h) := by
  classical
  apply q7
  by_cases hb : c = b
  · subst c
    have he (i : Fin 3) : Finsupp.single (b,j) 1 (b,i) = (if i = j then 1 else 0 : ℕ) := by
      simp [Finsupp.single_apply, eq_comm]
    simp [degree, he]
  · have he (i : Fin 3) : Finsupp.single (c,j) 1 (b,i) = (0 : ℕ) := by
      simp [Ne.symm hb]
    simp [degree, he, hb]

theorem q54 (b : Fin h) (n : ℕ) : PolyHom b n 0 := by
  intro a
  simpa using q51 b n

theorem q55 {b : Fin h} {n : ℕ} {p : P h}
    (hp : Hom b n p) (a : ℕ) : PolyHom b n (Polynomial.monomial a p) := by
  intro c
  rw [Polynomial.coeff_monomial]
  split
  · exact hp
  · exact q51 _ _

theorem q56 {b : Fin h} {n : ℕ} {p : P h}
    (hp : Hom b n p) : PolyHom b n (Polynomial.C p) := q55 hp 0

theorem q57 (b : Fin h) : PolyHom b 0 Polynomial.X :=
  q55 (q52 b 1) 1

theorem q58 (b : Fin h) : PolyHom b 0 1 :=
  q56 (q52 b 1)

theorem q59 {b : Fin h} {n m : ℕ} {a c : Polynomial (P h)}
    (ha : PolyHom b n a) (hc : PolyHom b m c) : PolyHom b (n+m) (a*c) := by
  intro t
  rw [Polynomial.coeff_mul]
  exact q10 _ _ fun i _ => hom_mul (ha i.1) (hc i.2)

theorem q60 {b : Fin h} {n : ℕ} {a c : Polynomial (P h)}
    (ha : PolyHom b n a) (hc : PolyHom b n c) : PolyHom b n (a+c) := by
  intro t
  rw [Polynomial.coeff_add]
  exact q9 (ha t) (hc t)

theorem q61 {ι : Type*} {b : Fin h} {n : ℕ} (s : Finset ι)
    (a : ι → Polynomial (P h)) (ha : ∀ i ∈ s, PolyHom b n (a i)) :
    PolyHom b n (∑ i ∈ s, a i) := by
  intro t
  rw [Polynomial.finsetSum_coeff]
  exact q10 _ _ fun i hi => ha i hi t

theorem q62 {ι : Type*} {b : Fin h} {n : ℕ} (s : Finset ι)
    (a : ι → Polynomial (P h)) (ha : ∀ i ∈ s, PolyHom b n (a i)) :
    PolyHom b (s.card*n) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q58 b
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    exact q59 (ha i (Finset.mem_insert_self _ _))
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem q63 {b : Fin h} {n r : ℕ}
    (A : Matrix (Fin r) (Fin r) (Polynomial (P h)))
    (ha : ∀ i j, PolyHom b n (A i j)) : PolyHom b (r*n) A.det := by
  classical
  rw [Matrix.det_apply']
  apply q61
  intro σ _
  have hs : PolyHom b 0 (↑↑(Equiv.Perm.sign σ)) := by
    rw [← map_intCast (Polynomial.C : P h →+* Polynomial (P h)), ← map_intCast (algebraMap K (P h))]
    exact q56 (q52 b _)
  simpa using q59 hs (q62 Finset.univ _ fun i _ => ha (σ i) i)

theorem q64 {b : Fin h} {n s : ℕ}
    (p : Pencil s) (z : Fin 3 → P h) (hz : ∀ t, Hom b n (z t)) (i j : Fin s) :
    PolyHom b n (pencil p z i j) := by
  simp only [pencil, Matrix.of_apply]
  apply q61
  intro t _
  have hc := q56 (q52 b (algebraMap ℚ K (p.constant t i j)))
  have hd := q56 (q52 b (algebraMap ℚ K (p.linear t j)))
  have hlin : PolyHom b 0 (if i.val = 0 then Polynomial.X *
      Polynomial.C (algebraMap K (P h) (algebraMap ℚ K (p.linear t j))) else 0) := by
    split
    · exact q59 (q57 b) hd
    · exact q54 _ _
  simpa using q59 (q56 (hz t)) (q60 hc hlin)

theorem q65 {b : Fin h} {n m s : ℕ}
    {A B : Matrix (Fin s) (Fin s) (Polynomial (P h))}
    (ha : ∀ i j, PolyHom b n (A i j)) (hb : ∀ i j, PolyHom b m (B i j)) (i j : Fin s) :
    PolyHom b (n+m) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact q61 _ _ fun t _ => q59 (ha i t) (hb t j)

theorem q66 {b : Fin h} {s : ℕ} (p : Pencil s) (z : ℕ → Fin 3 → P h)
    (start n : ℕ) (hz : ∀ i < n, ∀ t, Hom b 0 (z (start+i) t)) (i j : Fin s) :
    PolyHom b 0 (segment (fun k => pencil p (z k)) start n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [q38, Matrix.one_apply]
    split
    · exact q58 _
    · exact q54 _ _
  | succ n ih =>
    rw [q39]
    exact q65 (n := 0) (m := 0)
      (A := segment (fun k => pencil p (z k)) start n) (B := pencil p (z (start+n)))
      (fun i j => ih (fun k hk => hz k (by omega)) i j)
      (q64 p _ (hz n (by omega))) i j

theorem q67 {b : Fin h} {s : ℕ} (p : Pencil s) (z : ℕ → Fin 3 → P h)
    (n a : ℕ) (ha : a < n) (hz : ∀ i < n, ∀ t, Hom b (if i = a then 1 else 0) (z i t))
    (i j : Fin s) : PolyHom b 1 (segment (fun k => pencil p (z k)) 0 n i j) := by
  have he : n = a+1+(n-a-1) := by omega
  have hs : segment (fun k => pencil p (z k)) 0 n =
      (segment (fun k => pencil p (z k)) 0 a * pencil p (z a)) *
        segment (fun k => pencil p (z k)) (a+1) (n-a-1) := by
    conv_lhs => rw [he, q40, q39]
    simp
  rw [hs]
  apply q65 (n := 1) (m := 0)
  · apply q65 (n := 0) (m := 1)
    · intro i j
      apply q66
      intro k hk t
      simpa [show k ≠ a by omega] using hz k (by omega) t
    · intro i j
      apply q64
      intro t
      simpa using hz a ha t
  · intro i j
    apply q66
    intro k hk t
    simpa [show a+1+k ≠ a by omega] using hz (0+a+1+k) (by omega) t

theorem q68 {s : ℕ} (p : Pencil s) (ξ : Fin h × Fin 3 → K) (z : Fin 3 → P h) :
    (pencil p z).map (Polynomial.map (MvPolynomial.aeval ξ).toRingHom) =
      pencil p (fun t => MvPolynomial.aeval ξ (z t)) := by
  ext i j : 1
  change (Polynomial.mapRingHom (MvPolynomial.aeval ξ).toRingHom) (pencil p z i j) = _
  simp only [pencil, Matrix.of_apply, map_sum, map_mul, map_add]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hi : i.val = 0 <;> simp [hi, Polynomial.mapRingHom]

end Homogeneous

section Prescriptions

abbrev Letter := {z : Fin 3 → K // z ≠ 0}

def q69 : Letter := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩

structure Prescription where
  period : ℕ
  positive : 0 < period
  slots : Fin period → Option Letter
  sparse : period < 2 * Fintype.card {i : Fin period // slots i = none}

def Prescription.atPos (D : Prescription) (i : ℕ) : Option Letter :=
  D.slots ⟨i % D.period, Nat.mod_lt _ D.positive⟩

theorem q70 (D : Prescription) {n : ℕ} (hn : D.period ∣ n) (i : ℕ) :
    D.atPos (n+i) = D.atPos i := by
  unfold Prescription.atPos
  congr 1
  apply Fin.ext
  change (n+i)%D.period = i%D.period
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hn, zero_add, Nat.mod_mod]

def q71 (D : Prescription) (w : ℕ → Letter) (n : ℕ) : Prop :=
  ∀ i < n, ∀ z, D.atPos i = some z → w i = z

def q72 {α : Type*} (u : ℕ → α) (n : ℕ) (v : ℕ → α) (i : ℕ) : α :=
  if i < n then u i else v (i-n)

theorem q73 {M : Type*} [Monoid M] (a : ℕ → M) (i n : ℕ) :
    segment a i n = segment (fun j => a (i+j)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [q39, q39, ← ih, Nat.zero_add]

theorem q74 {α M : Type*} [Monoid M] (f : α → M)
    (u v : ℕ → α) (n m : ℕ) :
    segment (fun i => f (q72 u n v i)) 0 (n+m) =
      segment (fun i => f (u i)) 0 n * segment (fun i => f (v i)) 0 m := by
  rw [q40, q73 (fun i => f (q72 u n v i)) (0+n), Nat.zero_add]
  congr 1
  · apply q42
    intro i hi
    simp [q72, hi]
  · apply q42
    intro i _
    simp [q72, show ¬ n+i < n by omega]

theorem q75 {D : Prescription} {w u : ℕ → Letter} {n m : ℕ}
    (hn : D.period ∣ n) (hw : q71 D w n) (hu : q71 D u m) :
    q71 D (q72 w n u) (n+m) := by
  intro i hi z hz
  by_cases hin : i < n
  · simpa [q72, hin] using hw i hin z hz
  · rw [q72, if_neg hin]
    apply hu _ (by omega)
    rw [← q70 D hn (i-n), show n+(i-n) = i by omega]
    exact hz

abbrev Free (D : Prescription) := {i : Fin D.period // D.slots i = none}

abbrev q76 (D : Prescription) (m : ℕ) :=
  {i : Fin (m * D.period) // D.atPos i.val = none}

theorem q77 (D : Prescription) (m : ℕ) :
    Fintype.card (q76 D m) = m * Fintype.card (Free D) := by
  classical
  let e : Fin (m*D.period) ≃ Fin m × Fin D.period := finProdFinEquiv.symm
  have he (i : Fin (m*D.period)) : D.atPos i.val = D.slots (e i).2 := by
    rw [show e i = (i.divNat, i.modNat) from finProdFinEquiv_symm_apply i]
    rfl
  let f : q76 D m ≃ Fin m × Free D :=
    { toFun := fun i => ((e i.1).1, ⟨(e i.1).2, (he i.1).symm.trans i.2⟩)
      invFun := fun j => ⟨e.symm (j.1,j.2.1), by rw [he, e.apply_symm_apply]; exact j.2.2⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun j => by
        have h := e.apply_symm_apply (j.1,j.2.1)
        have h₁ : (e (e.symm (j.1,j.2.1))).1 = j.1 := congrArg Prod.fst h
        have h₂ : (e (e.symm (j.1,j.2.1))).2 = j.2.1 := congrArg Prod.snd h
        exact Prod.ext h₁ (Subtype.ext h₂) }
  rw [Fintype.card_congr f, Fintype.card_prod, Fintype.card_fin]

def value {s : ℕ} (p : Pencil s) (w : ℕ → Letter) (n : ℕ) :
    Matrix (Fin s) (Fin s) (Polynomial K) :=
  segment (fun i => pencil p (w i).1) 0 n

theorem q78 {s : ℕ} (p : Pencil s) (w u : ℕ → Letter) (n m : ℕ) :
    value p (q72 w n u) (n+m) = value p w n * value p u m :=
  q74 (fun a : Letter => pencil p a.1) w u n m

theorem q79 {s r : ℕ} (D : Prescription) (p : Pencil s)
    (w : ℕ → Letter) (n : ℕ) (hr : 0 < r) (I J : Fin r → Fin s) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : ℕ → Letter, q71 D u (m*D.period) ∧
      ((value p w n * value p u (m*D.period) * value p w n).submatrix I J).det = 0 := by
  classical
  let m := 2*n+1
  let L := m*D.period
  let H := Fintype.card (q76 D m)
  have hH : H = m * Fintype.card (Free D) := q77 D m
  have hcount : n+(L+n)+1 ≤ 2*H := by
    have hd := Nat.mul_le_mul_left m (Nat.succ_le_of_lt D.sparse)
    dsimp [L, m] at *
    rw [hH]
    nlinarith
  have hh : 0 < H := by omega
  let e : Fin H ≃ q76 D m := (Fintype.equivFin _).symm
  let c (i : ℕ) (j : Fin 3) : P H := algebraMap K (P H) ((w i).1 j)
  let z (i : ℕ) (j : Fin 3) : P H :=
    if hi : i < L then
      if hf : D.atPos i = none then
        MvPolynomial.X (e.symm ⟨⟨i,hi⟩,hf⟩,j)
      else algebraMap K (P H) (((D.atPos i).getD q69).1 j)
    else 0
  let Z := q72 c n (q72 z L c)
  let Δ := ((segment (fun t => pencil p (Z t)) 0 (n+(L+n))).submatrix I J).det
  have hdeg := q48 p Z 0 (n+(L+n)) I J
  have hhom (b : Fin H) : PolyHom b r Δ := by
    have hb : (e b).1.val < L := (e b).1.isLt
    have hpos : n+(e b).1.val < n+(L+n) := by omega
    have he (i : ℕ) (_hi : i < n+(L+n)) (t : Fin 3) :
        Hom b (if i = n+(e b).1.val then 1 else 0) (Z i t) := by
      by_cases hn : i < n
      · simp only [Z, q72, if_pos hn, if_neg (show i ≠ n+(e b).1.val by omega)]
        exact q52 b _
      have hn' : i = n+(i-n) := by omega
      by_cases hL : i-n < L
      · simp only [Z, q72, if_neg hn, if_pos hL, z, dif_pos hL]
        by_cases hF : D.atPos (i-n) = none
        · rw [dif_pos hF]
          have hbe : e.symm ⟨⟨i-n,hL⟩,hF⟩ = b ↔ i = n+(e b).1.val := by
            rw [Equiv.symm_apply_eq]
            constructor
            · intro he
              have := congrArg (fun x : q76 D m => x.1.val) he
              dsimp at this
              omega
            · intro he
              exact Subtype.ext (Fin.ext (by dsimp; omega))
          simpa only [hbe] using q53 b (e.symm ⟨⟨i-n,hL⟩,hF⟩) t
        · rw [dif_neg hF]
          have hne : i ≠ n+(e b).1.val := by
            intro he
            apply hF
            rw [show i-n = (e b).1.val by omega]
            exact (e b).2
          rw [if_neg hne]
          exact q52 b _
      · simp only [Z, q72, if_neg hn, if_neg hL,
          if_neg (show i ≠ n+(e b).1.val by omega)]
        exact q52 b _
    have hdet := q63 (b := b) (n := 1)
      ((segment (fun t => pencil p (Z t)) 0 (n+(L+n))).submatrix I J)
      (fun i j => q67 p Z _ _ hpos he (I i) (J j))
    simpa only [Nat.mul_one] using hdet
  obtain ⟨ξ,hξ,hξne⟩ := q37 hh hr hcount
    (fun i => Δ.coeff i.val) (fun i d hd b => hhom b i.val d hd)
  let f : P H →+* K := (MvPolynomial.aeval ξ).toRingHom
  have hΔ : Polynomial.map f Δ = 0 := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < n+(L+n)+1
    · exact hξ ⟨i,hi⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), map_zero]
  have hnonzero (i : ℕ) (hi : i < L) : (fun j => f (z i j)) ≠ 0 := by
    by_cases hF : D.atPos i = none
    · obtain ⟨j,hj⟩ := hξne (e.symm ⟨⟨i,hi⟩,hF⟩)
      intro hz
      apply hj
      simpa [z, hi, hF, f] using congrFun hz j
    · intro hz
      apply ((D.atPos i).getD q69).2
      funext j
      simpa [z, hi, hF, f] using congrFun hz j
  let u (i : ℕ) : Letter := if hi : i < L then ⟨fun j => f (z i j), hnonzero i hi⟩
    else q69
  have hu : q71 D u L := by
    intro i hi a ha
    apply Subtype.ext
    funext j
    simp [u, z, hi, ha, f]
  refine ⟨m, by dsimp [m]; omega, u, hu, ?_⟩
  have hm (v : ℕ → Fin 3 → P H) (N : ℕ) :
      (Polynomial.mapRingHom f).mapMatrix (segment (fun i => pencil p (v i)) 0 N) =
        segment (fun i => pencil p (fun j => f (v i j))) 0 N := by
    change ((Polynomial.mapRingHom f).mapMatrix (m := Fin s)).toMonoidHom
      (segment (fun i => pencil p (v i)) 0 N) = _
    rw [q43]
    apply q42
    intro i _
    exact q68 p ξ (v (0+i))
  have hc : segment (fun i => pencil p (fun j => f (c i j))) 0 n = value p w n := by
    apply q42
    intro i _
    congr 1
    funext j
    simp [c, f]
  have hz : segment (fun i => pencil p (fun j => f (z i j))) 0 L = value p u L := by
    apply q42
    intro i hi
    simp [u, hi]
  change Polynomial.mapRingHom f Δ = 0 at hΔ
  unfold Δ Z at hΔ
  rw [q74, q74, ← Matrix.mul_assoc, RingHom.map_det] at hΔ
  change (((Polynomial.mapRingHom f).mapMatrix
    ((segment (fun i => pencil p (c i)) 0 n *
      segment (fun i => pencil p (z i)) 0 L *
      segment (fun i => pencil p (c i)) 0 n).submatrix I J))).det = 0 at hΔ
  change ((((Polynomial.mapRingHom f).mapMatrix
    (segment (fun i => pencil p (c i)) 0 n *
      segment (fun i => pencil p (z i)) 0 L *
      segment (fun i => pencil p (c i)) 0 n)).submatrix I J)).det = 0 at hΔ
  rw [map_mul, map_mul, hm, hm, hc, hz] at hΔ
  exact hΔ

end Prescriptions

section UniformWords

def q80 {s : ℕ} (M : Matrix (Fin s) (Fin s) (Polynomial K)) (r : ℕ) : Prop :=
  ∀ I J : Fin r → Fin s, (M.submatrix I J).det = 0

theorem q81 {s : ℕ} (D : Prescription) (p : Pencil s) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : ℕ → Letter, q71 D w (k*D.period) ∧
      value p w (k*D.period) = 0 := by
  classical
  let good (r : ℕ) := ∃ k : ℕ, 0 < k ∧ ∃ w : ℕ → Letter,
    q71 D w (k*D.period) ∧ q80 (value p w (k*D.period)) (r+1)
  have hex : ∃ r, good r := by
    refine ⟨s, 1, by omega, fun i => (D.atPos i).getD q69, ?_, ?_⟩
    · intro i _ z hz
      simp [hz]
    · intro I J
      apply q44
      intro hI
      have := Fintype.card_le_of_injective I hI
      simp at this
  let r := Nat.find hex
  obtain ⟨k,hk,w,hw,hvan⟩ : good r := Nat.find_spec hex
  by_cases hr : r = 0
  · refine ⟨k,hk,w,hw,?_⟩
    ext i j : 1
    have hvan' : q80 (value p w (k*D.period)) 1 := by simpa [hr] using hvan
    have hz := hvan' (fun _ => i) (fun _ => j)
    rw [Matrix.det_unique] at hz
    exact hz
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr
  have hn : ¬ q80 (value p w (k*D.period)) r := by
    intro h
    have hg : good (r-1) := ⟨k,hk,w,hw,by simpa only [Nat.sub_add_cancel hr0] using h⟩
    have : r ≤ r-1 := Nat.find_min' hex hg
    omega
  unfold q80 at hn
  simp only [not_forall] at hn
  obtain ⟨I,J,hIJ⟩ := hn
  let n := k*D.period
  obtain ⟨m,hm,u,hu,hmiddle⟩ := q79 D p w n hr0 I J
  let F := FractionRing (Polynomial K)
  let f := algebraMap (Polynomial K) F
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have lift {A : Matrix (Fin s) (Fin s) (Polynomial K)} {l : ℕ} (i j : Fin l → Fin s) :
      ((f.mapMatrix A).submatrix i j).det = f (A.submatrix i j).det :=
    (f.map_det _).symm
  have hv : q80 (value p w n * value p u (m*D.period) * value p w n) r := by
    intro i j
    apply hf
    rw [map_zero, ← lift, map_mul, map_mul]
    apply q50 _ _ I J
    · rw [lift]
      exact fun h => hIJ (hf (h.trans (map_zero f).symm))
    · intro i j
      rw [lift, hvan i j, map_zero]
    · rw [← map_mul, ← map_mul, lift, hmiddle, map_zero]
  let v := q72 w n (q72 u (m*D.period) w)
  have he : (k+(m+k))*D.period = n+(m*D.period+n) := by simp [n, Nat.add_mul]
  have hg : good (r-1) := by
    refine ⟨k+(m+k), by omega, v, ?_, ?_⟩
    · rw [he]
      exact q75 (dvd_mul_left _ _) hw
        (q75 (dvd_mul_left _ _) hu hw)
    · rw [he, show r-1+1 = r by omega, q78, q78, ← Matrix.mul_assoc]
      exact hv
  have : r ≤ r-1 := Nat.find_min' hex hg
  omega

def q82 (D : Prescription) (w : ℕ → Letter) (n : ℕ) : Prescription := by
  classical
  let m := 2*n+1
  let Q := m*D.period
  let slots (i : Fin Q) := if i.val < n then some (w i.val) else D.atPos i.val
  refine ⟨Q, Nat.mul_pos (by dsimp [m]; omega) D.positive, slots, ?_⟩
  have hcard : m * Fintype.card (Free D) ≤ n + Fintype.card {i : Fin Q // slots i = none} := by
    rw [← q77]
    let inj (i : q76 D m) : Fin n ⊕ {i : Fin Q // slots i = none} :=
      if hi : i.1.val < n then Sum.inl ⟨i.1.val,hi⟩
      else Sum.inr ⟨i.1, by simp [slots, hi, i.2]⟩
    have hi : Function.Injective inj := by
      intro i j hij
      by_cases hi : i.1.val < n <;> by_cases hj : j.1.val < n
      · simp only [inj, dif_pos hi, dif_pos hj, Sum.inl.injEq] at hij
        have h : i.1.val = j.1.val := congrArg (fun a : Fin n => a.val) hij
        exact Subtype.ext (Fin.ext h)
      · simp [inj, hi, hj] at hij
      · simp [inj, hi, hj] at hij
      · simp only [inj, dif_neg hi, dif_neg hj, Sum.inr.injEq] at hij
        have h : i.1 = j.1 := congrArg (fun a : {i : Fin Q // slots i = none} => a.val) hij
        exact Subtype.ext h
    simpa using Fintype.card_le_of_injective inj hi
  have hm := Nat.mul_le_mul_left m (Nat.succ_le_of_lt D.sparse)
  change Q < 2 * Fintype.card {i : Fin Q // slots i = none}
  dsimp [Q, m] at *
  nlinarith

theorem q83 (D : Prescription) (w : ℕ → Letter) (n : ℕ) :
    (q82 D w n).period = (2*n+1)*D.period := rfl

theorem q84 (D : Prescription) (w : ℕ → Letter) (n : ℕ) (hw : q71 D w n)
    (i : ℕ) (z : Letter) (hz : D.atPos i = some z) :
    (q82 D w n).atPos i = some z := by
  let Q := (2*n+1)*D.period
  have hd : D.period ∣ Q := dvd_mul_left _ _
  have hmod : D.atPos (i%Q) = D.atPos i := by
    unfold Prescription.atPos
    congr 1
    exact Fin.ext (Nat.mod_mod_of_dvd i hd)
  change (if i%Q < n then some (w (i%Q)) else D.atPos (i%Q)) = some z
  rw [hmod]
  split
  · rename_i hi
    rw [hw _ hi z (hmod.trans hz)]
  · exact hz

theorem q85 (D : Prescription) (w : ℕ → Letter) {n a i : ℕ}
    (hi : i < n) :
    (q82 D w n).atPos (a*(q82 D w n).period+i) = some (w i) := by
  let Q := (q82 D w n).period
  have hQ : n < Q := by
    dsimp [Q]
    rw [q83]
    have := Nat.le_mul_of_pos_right (2*n+1) D.positive
    omega
  rw [q70 _ (dvd_mul_left _ _)]
  change (if i%Q < n then some (w (i%Q)) else D.atPos (i%Q)) = some (w i)
  rw [Nat.mod_eq_of_lt (hi.trans hQ), if_pos hi]

def q86 : Prescription where
  period := 1
  positive := by decide
  slots := fun _ => none
  sparse := by
    have h : Fintype.card {i : Fin 1 // (none : Option Letter) = none} = 1 := by
      simp
    omega

abbrev q87 := Σ s : ℕ, Pencil s

instance : Nonempty q87 := ⟨⟨0, ⟨fun _ => 0, fun _ _ => 0⟩⟩⟩

theorem q88 :
    ∃ v : ℕ → Letter, ∀ (s : ℕ) (p : Pencil s), ∃ N : ℕ, 0 < N ∧
      ∀ i, segment (fun a => pencil p (v a).1) i N = 0 := by
  classical
  obtain ⟨enumerate,hsurj⟩ := exists_surjective_nat q87
  let witness (D : Prescription) (j : ℕ) :=
    q81 D (enumerate j).2
  let k (D : Prescription) (j : ℕ) := (witness D j).choose
  let w (D : Prescription) (j : ℕ) := (witness D j).choose_spec.2.choose
  let D : ℕ → Prescription := fun j =>
    Nat.rec q86 (fun a T => q82 T (w T a) (k T a*T.period)) j
  let n (j : ℕ) := k (D j) j * (D j).period
  have hD (j : ℕ) : D (j+1) = q82 (D j) (w (D j) j) (n j) := rfl
  have hk (j : ℕ) : 0 < k (D j) j := (witness (D j) j).choose_spec.1
  have hw (j : ℕ) : q71 (D j) (w (D j) j) (n j) :=
    (witness (D j) j).choose_spec.2.choose_spec.1
  have hw0 (j : ℕ) : value (enumerate j).2 (w (D j) j) (n j) = 0 :=
    (witness (D j) j).choose_spec.2.choose_spec.2
  have hlen (j : ℕ) : (D j).period ≤ n j := Nat.le_mul_of_pos_left _ (hk j)
  have hnext (j : ℕ) : n j < (D (j+1)).period := by
    rw [hD, q83]
    have := Nat.le_mul_of_pos_right (2*n j+1) (D j).positive
    omega
  have hsize (j : ℕ) : j+1 ≤ (D j).period := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => have := hnext j; have := hlen j; omega
  have hkeep {a b : ℕ} (hab : a ≤ b) {i : ℕ} {z : Letter}
      (hz : (D a).atPos i = some z) : (D b).atPos i = some z := by
    induction b, hab using Nat.le_induction with
    | base => exact hz
    | succ b _ ih =>
      rw [hD]
      exact q84 _ _ _ (hw b) _ _ ih
  have hi (i : ℕ) : i < n i := by have := hsize i; have := hlen i; omega
  let v (i : ℕ) : Letter := w (D i) i i
  have hvi (i : ℕ) : (D (i+1)).atPos i = some (v i) := by
    rw [hD]
    simpa using q85 (D i) (w (D i) i) (a := 0) (hi i)
  have hv (a i : ℕ) (z : Letter) (hz : (D a).atPos i = some z) : v i = z := by
    rcases le_total a (i+1) with h | h
    · exact Option.some.inj ((hvi i).symm.trans (hkeep h hz))
    · exact Option.some.inj ((hkeep h (hvi i)).symm.trans hz)
  refine ⟨v, ?_⟩
  intro s p
  obtain ⟨j,hj⟩ := hsurj (⟨s,p⟩ : q87)
  have hP : ∃ N : ℕ, 0 < N ∧ ∀ i, segment (fun a => pencil (enumerate j).2 (v a).1) i N = 0 := by
    let Q := (D (j+1)).period
    have hQ : 0 < Q := (D (j+1)).positive
    let L := n j
    have hL : L < Q := hnext j
    refine ⟨2*Q, by omega, ?_⟩
    intro i
    let a := i/Q+1
    let d := a*Q-i
    have he : a*Q = i+(Q-i%Q) := by
      have hmod := Nat.mod_add_div i Q
      have hlt := Nat.mod_lt i hQ
      dsimp [a]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i/Q) Q]
      omega
    have hd : d ≤ Q := by dsimp [d]; omega
    have ha : i+d = a*Q := by dsimp [d]; omega
    have hz : segment (fun t => pencil (enumerate j).2 (v t).1) (a*Q) L = 0 := by
      rw [q73, ← hw0 j]
      apply q42
      intro t ht
      simp only [Nat.zero_add]
      have hpres := q85 (D j) (w (D j) j) (a := a) ht
      rw [← hD] at hpres
      rw [hv (j+1) _ _ hpres]
    have hsplit : 2*Q = d+L+(2*Q-d-L) := by omega
    rw [hsplit, q40, q40, ha, hz, mul_zero, zero_mul]
  rw [show enumerate j = ⟨s,p⟩ from hj] at hP
  exact hP

end UniformWords

end Pencils

section BandMatrices

open IncidenceAlgebra Matrix Polynomial

def banded (R : Type*) [CommRing R] : Subalgebra R (IncidenceAlgebra R ℕ) where
  carrier := {a | ∃ d : ℕ, ∀ i j, d < j-i → a i j = 0}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨max d e, fun i j h => by
      rw [IncidenceAlgebra.add_apply, hd i j ((le_max_left _ _).trans_lt h),
        he i j ((le_max_right _ _).trans_lt h), add_zero]⟩
  one_mem' := ⟨0, fun i j h => by rw [IncidenceAlgebra.one_apply, if_neg (by omega)]⟩
  mul_mem' := by
    rintro a b ⟨d,hd⟩ ⟨e,he⟩
    refine ⟨d+e, fun i j h => ?_⟩
    rw [IncidenceAlgebra.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have h₁ := (Finset.mem_Icc.mp hk).1
    have h₂ := (Finset.mem_Icc.mp hk).2
    by_cases hh : d < k-i
    · simp [hd i k hh]
    · simp [he k j (by omega)]
  algebraMap_mem' := fun c => ⟨0, fun i j hij => by
    change (c • (1 : IncidenceAlgebra R ℕ)) i j = 0
    simp [IncidenceAlgebra.one_apply, show i ≠ j by omega]⟩

def B (R : Type*) [CommRing R] := ↥(banded R)

instance bandRing (R : Type*) [CommRing R] : Ring (B R) := (banded R).toRing

instance bandAlgebra (R : Type*) [CommRing R] : Algebra R (B R) := (banded R).algebra

def entry {R : Type*} [CommRing R] (a : B R) (i j : ℕ) : R := a.1 i j

theorem q89 {R : Type*} [CommRing R] {a b : B R}
    (h : ∀ i j, entry a i j = entry b i j) : a = b :=
  Subtype.ext (IncidenceAlgebra.ext (fun i j _ => h i j))

@[simp] theorem q90 {R : Type*} [CommRing R] (i j : ℕ) :
    entry (0 : B R) i j = 0 := rfl

@[simp] theorem q91 {R : Type*} [CommRing R] (a b : B R) (i j : ℕ) :
    entry (a+b) i j = entry a i j + entry b i j := rfl

@[simp] theorem q92 {R : Type*} [CommRing R] (a b : B R) (i j : ℕ) :
    entry (a-b) i j = entry a i j - entry b i j := rfl

@[simp] theorem q93 {R : Type*} [CommRing R] (i j : ℕ) :
    entry (1 : B R) i j = if i = j then 1 else 0 := rfl

theorem q94 {R : Type*} [CommRing R] (a b : B R) (i j : ℕ) :
    entry (a*b) i j = ∑ t ∈ Finset.Icc i j, entry a i t * entry b t j := rfl

theorem q95 {R : Type*} [CommRing R] (a : B R) :
    ∃ d : ℕ, ∀ i j, d < j-i → entry a i j = 0 := a.property

theorem q96 {R : Type*} [CommRing R] (a : B R) {i j : ℕ} (h : j < i) :
    entry a i j = 0 := IncidenceAlgebra.apply_eq_zero_of_not_le (by omega) _

def q97 {R : Type*} [CommRing R] (i j : ℕ) : B R →+ R where
  toFun a := entry a i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem q98 {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (a : ι → B R) (i j : ℕ) :
    entry (∑ t ∈ s, a t) i j = ∑ t ∈ s, entry (a t) i j := map_sum (q97 i j) _ _

theorem q99 {R : Type*} [CommRing R] (c : R) (a : B R) (i j : ℕ) :
    entry (c • a) i j = c * entry a i j := rfl

def bandMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : B R →+* B S where
  toFun a :=
    ⟨⟨fun i j => f (entry a i j), fun i j h => by rw [q96 a (by omega), map_zero]⟩,
      by
        obtain ⟨d,hd⟩ := q95 a
        exact ⟨d, fun i j h => by change f (entry a i j) = 0; rw [hd i j h, map_zero]⟩⟩
  map_one' := by
    apply q89
    intro i j
    change f (if i = j then 1 else 0) = _
    rw [q93]
    split <;> simp
  map_zero' := by
    apply q89
    intro i j
    exact map_zero f
  map_add' a b := by
    apply q89
    intro i j
    exact map_add f _ _
  map_mul' a b := by
    apply q89
    intro i j
    change f (∑ t ∈ Finset.Icc i j, entry a i t * entry b t j) =
      ∑ t ∈ Finset.Icc i j, f (entry a i t) * f (entry b t j)
    simp only [map_sum, map_mul]

@[simp] theorem q100 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : B R) (i j : ℕ) : entry (bandMap f a) i j = f (entry a i j) := rfl

def shift {R : Type*} [CommRing R] (a : ℕ → R) : B R :=
  ⟨⟨fun i j => if j = i+1 then a i else 0, fun i j hij => if_neg (by omega)⟩,
    ⟨1, fun i j h => if_neg (by omega)⟩⟩

@[simp] theorem q101 {R : Type*} [CommRing R] (a : ℕ → R) (i j : ℕ) :
    entry (shift a) i j = if j = i+1 then a i else 0 := rfl

theorem q102 {R : Type*} [CommRing R] (a : ℕ → R) (b : B R) (i j : ℕ) :
    entry (shift a * b) i j = a i * entry b (i+1) j := by
  rw [q94]
  by_cases h : i+1 ≤ j
  · rw [Finset.sum_eq_single_of_mem (i+1) (Finset.mem_Icc.mpr ⟨by omega,h⟩)]
    · simp
    · intro t _ ht
      simp [ht]
  · rw [q96 b (by omega), mul_zero]
    apply Finset.sum_eq_zero
    intro t ht
    have := (Finset.mem_Icc.mp ht).2
    simp [show t ≠ i+1 by omega]

def q103 {R : Type*} [CommRing R] {s : ℕ}
    (a : ℕ → Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin s) (B R) :=
  Matrix.of fun i j => shift (fun n => a n i j)

theorem q104 {R : Type*} [CommRing R] {s : ℕ}
    (a : ℕ → Matrix (Fin s) (Fin s) R) (n i j : ℕ) (c d : Fin s) :
    entry ((q103 a ^ n) c d) i j =
      if j = i+n then segment a i n c d else 0 := by
  induction n generalizing i c with
  | zero =>
    simp only [pow_zero, q38, Matrix.one_apply, Nat.add_zero]
    by_cases h : i = j
    · subst j
      split <;> simp
    · split <;> simp [h, Ne.symm h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, q98]
    simp only [show ∀ t, q103 a c t = shift (fun n => a n c t) from fun _ => rfl,
      q102, ih]
    rw [q41, Matrix.mul_apply]
    by_cases h : j = i+(n+1)
    · simp [h, show i + (n+1) = i+1+n by omega]
    · have h' : j ≠ i+1+n := by omega
      simp [h,h']

theorem q105 {R : Type*} [CommRing R] {s : ℕ}
    (a : ℕ → Matrix (Fin s) (Fin s) R) {n : ℕ}
    (hz : ∀ i, segment a i n = 0) :
    q103 a ^ n = 0 := by
  ext c d : 1
  apply q89
  intro i j
  simp [q104, hz]

def Xband : B (Polynomial K) := algebraMap (Polynomial K) _ Polynomial.X

def q106 : Polynomial (B K) →+* B (Polynomial K) :=
  Polynomial.eval₂RingHom' (bandMap Polynomial.C) Xband
    (fun a => (Algebra.commutes _ (bandMap Polynomial.C a)).symm)

@[simp] theorem q107 (a : B K) :
    q106 (Polynomial.C a) = bandMap Polynomial.C a := Polynomial.eval₂_C _ _

@[simp] theorem q108 : q106 Polynomial.X = Xband :=
  Polynomial.eval₂_X _ _

theorem q109 (p : Polynomial (B K)) (i j n : ℕ) :
    (entry (q106 p) i j).coeff n = entry (p.coeff n) i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [q106.map_add, q91, Polynomial.coeff_add, hp, hq,
      Polynomial.coeff_add, q91]
  | monomial m a =>
    have h :
        q106 (Polynomial.monomial m a) =
          (Polynomial.X : Polynomial K) ^ m • bandMap Polynomial.C a := by
      change Polynomial.eval₂ _ _ _ = _
      rw [Polynomial.eval₂_monomial, Algebra.smul_def, Xband,
        ← map_pow (algebraMap (Polynomial K) (B (Polynomial K)))]
      exact (Algebra.commutes _ _).symm
    rw [h, q99, q100, mul_comm, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases hn : n = m <;> simp [hn, eq_comm]

theorem q110 : Function.Injective q106 := by
  intro p q hpq
  apply Polynomial.ext
  intro n
  apply q89
  intro i j
  rw [← q109, ← q109, hpq]

end BandMatrices

section NilAlgebra

open Matrix Polynomial

instance bandRatAlgebra : Algebra ℚ (B K) :=
  Algebra.compHom (B K) (algebraMap ℚ K)

theorem q111 (q : ℚ) (a : B K) (i j : ℕ) :
    entry (q • a) i j = algebraMap ℚ K q * entry a i j := by
  rw [Algebra.smul_def]
  change entry ((algebraMap K (B K) (algebraMap ℚ K q))*a) i j = _
  rw [← Algebra.smul_def, q99]

def q112 (v : ℕ → Letter) (t : Fin 3) : B K := shift (fun n => (v n).1 t)

abbrev Word := Fin 3 × List (Fin 3)
abbrev Term := ℚ × Word

def q113 (v : ℕ → Letter) (w : Word) : B K :=
  q112 v w.1 * (w.2.map (q112 v)).prod

def q114 (v : ℕ → Letter) (w : Term) : B K := w.1 • q113 v w.2

theorem q115 (v : ℕ → Letter) (a b : Word) :
    q113 v a * q113 v b = q113 v (a.1,a.2 ++ b.1 :: b.2) := by
  simp [q113, List.prod_append, mul_assoc]

theorem q116 (v : ℕ → Letter) (a b : Term) :
    q114 v a * q114 v b =
      q114 v (a.1*b.1,a.2.1,a.2.2 ++ b.2.1 :: b.2.2) := by
  simp [q114, smul_smul, q115, mul_comm a.1 b.1]

def q117 (v : ℕ → Letter) (x : B K) : Prop :=
  ∃ l : List Term, x = (l.map (q114 v)).sum

theorem q118 {v : ℕ → Letter} {x y : B K}
    (hx : q117 v x) (hy : q117 v y) : q117 v (x+y) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨l++m, by rw [hl, hm, List.map_append, List.sum_append]⟩

theorem q119 {v : ℕ → Letter} {x y : B K}
    (hx : q117 v x) (hy : q117 v y) : q117 v (x*y) := by
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := ih
    let l' := m.map fun b => (a.1*b.1,a.2.1,a.2.2 ++ b.2.1 :: b.2.2)
    refine ⟨l'++n,?_⟩
    rw [List.map_cons, List.sum_cons, add_mul, hn, List.map_append, List.sum_append]
    congr 1
    unfold l'
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun b _ => q116 v a b

theorem q120 {v : ℕ → Letter} {x : B K}
    (q : ℚ) (hx : q117 v x) : q117 v (q • x) := by
  obtain ⟨l,rfl⟩ := hx
  refine ⟨l.map fun w => (q*w.1,w.2),?_⟩
  simp [List.map_map, Function.comp_def, q114, smul_smul, List.smul_sum]

theorem q121 {v : ℕ → Letter} {x : B K} (hx : q117 v x) :
    q117 v (-x) := by
  have he : (-1 : ℚ) • x = -x := by
    rw [Algebra.smul_def, map_neg, map_one, neg_mul, one_mul]
  exact he ▸ q120 (-1) hx

def q122 (v : ℕ → Letter) : NonUnitalSubring (B K) where
  carrier := {x | q117 v x}
  zero_mem' := ⟨[],rfl⟩
  add_mem' := q118
  mul_mem' := q119
  neg_mem' := q121

theorem q123 (v : ℕ → Letter) (t : Fin 3) : q112 v t ∈ q122 v :=
  ⟨[(1,t,[])], by simp [q114, q113]⟩

def q124 {ι : Type*} (v : ℕ → Letter) (root : ι)
    (c : Fin 3 → ι → ι → ℚ) (d : Fin 3 → ι → ℚ) [DecidableEq ι] :
    Matrix ι ι (Polynomial (B K)) :=
  Matrix.of fun i j => ∑ t, (Polynomial.C (c t i j • q112 v t) +
    if i = root then Polynomial.X * Polynomial.C (d t j • q112 v t) else 0)

def Uniform (v : ℕ → Letter) : Prop :=
  ∀ (s : ℕ) (p : Pencil s), ∃ N : ℕ, 0 < N ∧
      ∀ i, segment (fun a => pencil p (v a).1) i N = 0

theorem q125 {s : ℕ} (v : ℕ → Letter) (hv : Uniform v) (p : Pencil s)
    (root : Fin s) (hr : root.val = 0) :
    IsNilpotent (q124 v root (fun t => p.constant t) p.linear) := by
  classical
  obtain ⟨N,_,hN⟩ := hv s p
  let T := q124 v root (fun t => p.constant t) p.linear
  let f : Matrix (Fin s) (Fin s) (Polynomial (B K)) →+* _ := q106.mapMatrix
  have hf : Function.Injective f := by
    intro A B h
    ext i j : 1
    apply q110
    exact congrArg (fun M => M i j) h
  have hm : f T = q103 (fun i => pencil p (v i).1) := by
    ext c d : 1
    apply q89
    intro i j
    have hc : c = root ↔ c.val = 0 := by
      rw [← hr, Fin.val_inj]
    have hmC (q : ℚ) (t : Fin 3) :
        entry (q106 (Polynomial.C (q • q112 v t))) i j =
          if j = i+1 then Polynomial.C ((algebraMap ℚ K q) * (v i).1 t) else 0 := by
      rw [q107, q100, q111, q112, q101]
      split <;> simp
    have hmX (q : ℚ) (t : Fin 3) :
        entry (q106 (Polynomial.X * Polynomial.C (q • q112 v t))) i j =
          Polynomial.X * entry (q106 (Polynomial.C (q • q112 v t))) i j := by
      rw [q106.map_mul, q108, Xband, ← Algebra.smul_def, q99]
    change entry (q106 (T c d)) i j =
      entry (shift (fun i => pencil p (v i).1 c d)) i j
    simp only [T, q124, Matrix.of_apply, map_sum q106, q106.map_add,
      q98, q91, hc, q101]
    by_cases h : j = i+1 <;> by_cases h0 : c.val = 0
    · simp only [if_pos h, if_pos h0, hmX, hmC, pencil, Matrix.of_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro t _
      simp only [map_mul]
      ring
    · simp only [if_pos h, if_neg h0, hmC, map_zero, q90, add_zero, pencil,
        Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_mul, mul_comm]
    · simp only [if_neg h, if_pos h0, hmX, hmC, mul_zero, add_zero, Finset.sum_const_zero]
    · simp only [if_neg h, if_neg h0, hmC, map_zero, q90, add_zero, Finset.sum_const_zero]
  refine ⟨N, hf ?_⟩
  rw [map_pow, hm, map_zero]
  exact q105 _ hN

theorem q126 {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℕ → Letter)
    (hv : Uniform v) (root : ι) (c : Fin 3 → ι → ι → ℚ) (d : Fin 3 → ι → ℚ) :
    IsNilpotent (q124 v root c d) := by
  classical
  let s := Fintype.card ι
  have hs : 0 < s := Fintype.card_pos_iff.mpr ⟨root⟩
  let e : ι ≃ Fin s := (Fintype.equivFin ι).trans (Equiv.swap (Fintype.equivFin ι root) ⟨0,hs⟩)
  have he : (e root).val = 0 := by simp [e]
  let p : Pencil s := ⟨fun t => Matrix.of fun i j => c t (e.symm i) (e.symm j),
    fun t j => d t (e.symm j)⟩
  have hT : Matrix.reindexRingEquiv (Polynomial (B K)) e (q124 v root c d) =
      q124 v (e root) (fun t => p.constant t) p.linear := by
    ext i j : 1
    change q124 v root c d (e.symm i) (e.symm j) = _
    simp [q124, p, Equiv.symm_apply_eq]
  have hnil := q125 v hv p (e root) he
  rw [← hT] at hnil
  simpa using hnil.map (Matrix.reindexRingEquiv (Polynomial (B K)) e).symm

theorem q127 {R : Type*} [Ring R] (x : R) (u : Polynomial R)
    (hu : (1 - Polynomial.X * Polynomial.C x)*u = 1) : IsNilpotent x := by
  have h : u = 1 + Polynomial.X * (Polynomial.C x*u) := by
    rwa [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add] at hu
  have hc (n : ℕ) : u.coeff n = x^n := by
    induction n with
    | zero =>
      have hh := congrArg (fun p : Polynomial R => p.coeff 0) h
      simpa using hh
    | succ n ih =>
      have hh := congrArg (fun p : Polynomial R => p.coeff (n+1)) h
      simpa [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, ih, pow_succ'] using hh
  refine ⟨u.natDegree+1, ?_⟩
  rw [← hc, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

abbrev Node (l : List Term) := Σ i : Fin l.length, Fin (l.get i).2.2.length

def target (l : List Term) (i : Fin l.length) (j : ℕ) : Option (Node l) :=
  if h : j < (l.get i).2.2.length then some ⟨i,⟨j,h⟩⟩ else none

def q128 (l : List Term) (t : Fin 3) (a b : Option (Node l)) : ℚ :=
  match a with
  | none => 0
  | some ⟨i,j⟩ =>
    if t = (l.get i).2.2.get j ∧ b = target l i (j.val+1) then 1 else 0

def q129 (l : List Term) (t : Fin 3) (a : Option (Node l)) : ℚ :=
  ∑ i : Fin l.length, if t = (l.get i).2.1 ∧ a = target l i 0 then (l.get i).1 else 0

theorem q130 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℕ → Letter) (q : ι → Polynomial (B K)) (a : ι) (t : Fin 3) (c : ℚ) :
    (∑ j, (∑ u, Polynomial.C ((if u = t ∧ j = a then c else 0) • q112 v u)) * q j) =
      Polynomial.C (c • q112 v t) * q a := by
  classical
  have he (j : ι) :
      (∑ u, Polynomial.C ((if u = t ∧ j = a then c else 0) • q112 v u)) =
        if j = a then Polynomial.C (c • q112 v t) else 0 := by
    by_cases h : j = a
    · rw [if_pos h]
      have hf (u : Fin 3) :
          Polynomial.C ((if u = t ∧ j = a then c else 0) • q112 v u) =
            if u = t then Polynomial.C (c • q112 v u) else 0 := by
        by_cases hu : u = t <;>
          simp only [hu, h, and_self, false_and, if_true, if_false, zero_smul, map_zero]
      simp_rw [hf]
      simp
    · simp only [h, and_false, if_false, zero_smul, map_zero, Finset.sum_const_zero]
  simp_rw [he]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg hb, zero_mul]

theorem q131 (v : ℕ → Letter) (l : List Term)
    (q : Option (Node l) → Polynomial (B K)) (i : Fin l.length) (j : Fin (l.get i).2.2.length) :
    (∑ a, q124 v none (q128 l) (q129 l) (some ⟨i,j⟩) a * q a) =
      Polynomial.C (q112 v ((l.get i).2.2.get j)) * q (target l i (j.val+1)) := by
  classical
  simpa [q124, q128] using
    (q130 v q (target l i (j.val+1)) ((l.get i).2.2.get j) 1)

theorem q132 (v : ℕ → Letter) (l : List Term)
    (q : Option (Node l) → Polynomial (B K)) :
    (∑ a, q124 v none (q128 l) (q129 l) none a * q a) =
      Polynomial.X * ∑ i : Fin l.length,
        Polynomial.C ((l.get i).1 • q112 v (l.get i).2.1) * q (target l i 0) := by
  classical
  let F (a : Option (Node l)) (t : Fin 3) (i : Fin l.length) :=
    Polynomial.C ((if t = (l.get i).2.1 ∧ a = target l i 0 then (l.get i).1 else 0) •
      q112 v t)
  have hrow (a : Option (Node l)) :
      q124 v none (q128 l) (q129 l) none a =
        Polynomial.X * ∑ t, ∑ i, F a t i := by
    simp only [q124, Matrix.of_apply, q128, zero_smul, map_zero,
      if_pos, zero_add, q129, F, Finset.sum_smul, map_sum, Finset.mul_sum]
  simp_rw [hrow, mul_assoc]
  rw [← Finset.mul_sum]
  apply congrArg (fun y => Polynomial.X * y)
  simp_rw [Finset.sum_mul]
  calc
    (∑ a, ∑ t, ∑ i, F a t i * q a) = ∑ a, ∑ i, ∑ t, F a t i * q a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ t, F a t i * q a := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [← Finset.sum_mul]
      exact q130 v q (target l i 0) (l.get i).2.1 (l.get i).1

def q133 {R : Type*} [Ring R] (x : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, x^i

theorem q134 {R : Type*} [Ring R] {x : R} {n : ℕ} (h : x^n = 0) :
    (1-x)*q133 x n = 1 := by
  rw [q133, mul_neg_geom_sum, h, sub_zero]

theorem q135 (v : ℕ → Letter) (hv : Uniform v) (l : List Term) :
    IsNilpotent (l.map (q114 v)).sum := by
  classical
  let T := q124 v (none : Option (Node l)) (q128 l) (q129 l)
  obtain ⟨n,hn⟩ := q126 v hv none (q128 l) (q129 l)
  let G := q133 T n
  let q (a : Option (Node l)) := G a none
  have hg : (1-T)*G = 1 := q134 hn
  have he (a : Option (Node l)) :
      q a - (∑ j, T a j * q j) = if a = none then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Option (Node l)) (Option (Node l)) (Polynomial (B K)) =>
      M a none) hg
    rw [Matrix.sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hstep (i : Fin l.length) (j : Fin (l.get i).2.2.length) :
      q (some ⟨i,j⟩) =
        Polynomial.C (q112 v ((l.get i).2.2.get j)) * q (target l i (j.val+1)) := by
    have h := he (some ⟨i,j⟩)
    rw [if_neg (Option.some_ne_none _), show (∑ a, T (some ⟨i,j⟩) a * q a) =
      Polynomial.C (q112 v ((l.get i).2.2.get j)) * q (target l i (j.val+1)) from
      q131 v l q i j] at h
    exact sub_eq_zero.mp h
  have htail (i : Fin l.length) (j : ℕ) :
      q (target l i j) =
        Polynomial.C ((((l.get i).2.2.drop j).map (q112 v)).prod) * q none := by
    let L := (l.get i).2.2
    have step (d j : ℕ) (hd : L.length-j = d) :
        q (target l i j) = Polynomial.C (((L.drop j).map (q112 v)).prod) * q none := by
      induction d using Nat.strong_induction_on generalizing j with
      | h d ih =>
        by_cases hj : j < L.length
        · have hs := hstep i ⟨j,hj⟩
          rw [show target l i j = some ⟨i,⟨j,hj⟩⟩ by rw [target, dif_pos hj], hs]
          rw [ih (L.length-(j+1)) (by omega) (j+1) rfl]
          rw [List.drop_eq_getElem_cons hj, List.map_cons, List.prod_cons, map_mul, mul_assoc]
          rfl
        · have hnil : L.drop j = [] := List.drop_eq_nil_of_le (by omega)
          rw [target, dif_neg hj, hnil, List.map_nil, List.prod_nil, map_one, one_mul]
    exact step _ j rfl
  have hsum :
      (∑ i : Fin l.length,
        Polynomial.C ((l.get i).1 • q112 v (l.get i).2.1) * q (target l i 0)) =
        Polynomial.C ((l.map (q114 v)).sum) * q none := by
    have hvalue (i : Fin l.length) :
        Polynomial.C ((l.get i).1 • q112 v (l.get i).2.1) * q (target l i 0) =
          Polynomial.C (q114 v (l.get i)) * q none := by
      rw [htail, List.drop_zero, ← mul_assoc, ← map_mul, smul_mul_assoc, q114, q113]
    simp_rw [hvalue]
    rw [← Finset.sum_mul, ← map_sum, ← List.sum_ofFn]
    exact congrArg (fun w : List (B K) => Polynomial.C w.sum * q none)
      (List.ofFn_getElem_eq_map l (q114 v))
  have hroot := he none
  rw [if_pos rfl, show (∑ a, T none a * q a) =
    Polynomial.X * ∑ i : Fin l.length,
      Polynomial.C ((l.get i).1 • q112 v (l.get i).2.1) * q (target l i 0) from
    q132 v l q, hsum, ← mul_assoc] at hroot
  apply q127 _ (q none)
  rw [sub_mul, one_mul]
  exact hroot

theorem q136 (v : ℕ → Letter) (hv : Uniform v) :
    ∀ x : B K, x ∈ q122 v → IsNilpotent x := by
  intro x hx
  obtain ⟨l,rfl⟩ := (show q117 v x from hx)
  exact q135 v hv l

end NilAlgebra

section Counterexample

open Matrix Polynomial

def q137 (v : ℕ → Letter) : Polynomial (B K) :=
  Polynomial.C (q112 v 0) + Polynomial.X * Polynomial.C (q112 v 1) +
     Polynomial.X^2 * Polynomial.C (q112 v 2)

def weight (v : ℕ → Letter) (i : ℕ) : Polynomial K :=
  Polynomial.C ((v i).1 0) + Polynomial.X * Polynomial.C ((v i).1 1) +
     Polynomial.X^2 * Polynomial.C ((v i).1 2)

theorem q138 (v : ℕ → Letter) (i : ℕ) : weight v i ≠ 0 := by
  intro h
  apply (v i).2
  funext t
  have ht := congrArg (fun p : Polynomial K => p.coeff t.val) h
  fin_cases t <;>
    simpa [weight, Polynomial.X_mul_C, (Polynomial.commute_X_pow _ 2).eq,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_add] using ht

theorem q139 (v : ℕ → Letter) :
    q106 (q137 v) = shift (weight v) := by
  apply q89
  intro i j
  have hsm (x : Polynomial K) (a : B (Polynomial K)) :
      entry (algebraMap (Polynomial K) _ x * a) i j = x * entry a i j := by
    rw [← Algebra.smul_def, q99]
  rw [q137, q106.map_add, q106.map_add,
    q106.map_mul, q106.map_mul, q106.map_pow,
    q108, q107, q107, q107]
  change entry (bandMap Polynomial.C (q112 v 0) +
    algebraMap (Polynomial K) _ Polynomial.X * bandMap Polynomial.C (q112 v 1) +
    (algebraMap (Polynomial K) _ Polynomial.X)^2 * bandMap Polynomial.C (q112 v 2)) i j = _
  rw [← map_pow (algebraMap (Polynomial K) (B (Polynomial K)))]
  rw [q91, q91, hsm, hsm]
  by_cases h : j = i+1
  · simp [q112, h, weight]
  · simp [q112, h]

theorem q140 (v : ℕ → Letter) (Y : Polynomial (B K)) :
    ((1 : Polynomial (B K))-q137 v)*Y ≠ 1 := by
  intro he
  let U := q106 Y
  have h : (1-shift (weight v))*U = 1 := by
    calc
      _ = q106 (((1 : Polynomial (B K))-q137 v)*Y) := by
        rw [q106.map_mul]
        have hsub : q106 ((1 : Polynomial (B K))-q137 v) =
            1-shift (weight v) := by
          exact (q106.map_sub _ _).trans
            (congrArg₂ (fun a b : B (Polynomial K) => a-b)
              q106.map_one (q139 v))
        exact (congrArg (fun a : B (Polynomial K) => a*U) hsub).symm
      _ = 1 := by rw [he, q106.map_one]
  have hentry (i j : ℕ) :
      entry U i j - weight v i * entry U (i+1) j = if i = j then 1 else 0 := by
    have hm := congrArg (fun a => entry a i j) h
    rwa [sub_mul, one_mul, q92, q102, q93] at hm
  have hne (n i : ℕ) : entry U i (i+n) ≠ 0 := by
    induction n generalizing i with
    | zero =>
      have hm := hentry i i
      rw [q96 U (i := i+1) (j := i) (by omega), mul_zero, sub_zero, if_pos rfl] at hm
      simp [hm]
    | succ n ih =>
      have hm := hentry i (i+n+1)
      rw [if_neg (by omega), sub_eq_zero] at hm
      rw [show i+(n+1) = i+n+1 by omega, hm, show i+n+1 = (i+1)+n by omega]
      exact mul_ne_zero (q138 v i) (ih (i+1))
  obtain ⟨d,hd⟩ := q95 U
  exact hne (d+1) 0 (hd 0 (0+(d+1)) (by omega))

def q141 {R : Type*} [Ring R] (b c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![b,c;1,0]

theorem q142 {R : Type*} [Ring R] (b c : R)
    (h : IsNilpotent (q141 b c)) :
    ∃ u : Polynomial R,
      (1-Polynomial.X*Polynomial.C b-Polynomial.X^2*Polynomial.C c)*u = 1 := by
  classical
  let f : Matrix (Fin 2) (Fin 2) R →+* _ := Polynomial.C.mapMatrix
  let M := f (q141 b c)
  let D : Matrix (Fin 2) (Fin 2) (Polynomial R) := Matrix.diagonal (fun _ => Polynomial.X)
  have hDM : Commute D M := by
    show D*M = M*D
    ext i j : 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (Polynomial.commute_X _).eq
  obtain ⟨n,hn⟩ := h
  have hnil : (D*M)^n = 0 := by
    rw [hDM.mul_pow]
    have hM := congrArg f hn
    rw [map_pow, map_zero] at hM
    exact hM ▸ mul_zero (D^n)
  let G := q133 (D*M) n
  have hG : (1-D*M)*G = 1 := q134 hnil
  let u := G 0 0
  let v := G 1 0
  have h0 : u - (Polynomial.X*Polynomial.C b*u + Polynomial.X*Polynomial.C c*v) = 1 := by
    have hp := congrArg (fun A => A 0 0) hG
    rw [Matrix.sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hp
    simpa [u,v,D,M,f,q141, Matrix.diagonal_mul] using hp
  have h1 : v - Polynomial.X*u = 0 := by
    have hp := congrArg (fun A => A 1 0) hG
    rw [Matrix.sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hp
    simpa [u,v,D,M,f,q141, Matrix.diagonal_mul] using hp
  have hc : Polynomial.X * Polynomial.C c * (Polynomial.X*u) =
      Polynomial.X^2 * Polynomial.C c * u := by
    calc
      _ = Polynomial.X*(Polynomial.C c*Polynomial.X)*u := by simp only [mul_assoc]
      _ = _ := by rw [← Polynomial.X_mul_C, ← mul_assoc, pow_two]
  refine ⟨u,?_⟩
  rw [sub_eq_zero.mp h1, hc] at h0
  rw [sub_mul, sub_mul, one_mul, sub_sub]
  exact h0

theorem q143 (v : ℕ → Letter) {g : B K}
    (hg : (1-q112 v 0)*g = 1) :
    ¬ IsNilpotent (q141 (g*q112 v 1) (g*q112 v 2)) := by
  intro hn
  obtain ⟨u,hu⟩ := q142 _ _ hn
  have hC : ((1 : Polynomial (B K))-Polynomial.C (q112 v 0))*Polynomial.C g = 1 := by
    have hm := congrArg (Polynomial.C : B K →+* Polynomial (B K)) hg
    simpa only [map_mul, map_sub, map_one] using hm
  have hfac : (1 : Polynomial (B K))-q137 v =
      ((1 : Polynomial (B K))-Polynomial.C (q112 v 0)) *
        (1-Polynomial.X*Polynomial.C (g*q112 v 1)-
          Polynomial.X^2*Polynomial.C (g*q112 v 2)) := by
    let f : Polynomial (B K) := 1-Polynomial.C (q112 v 0)
    have hgb : f * (Polynomial.X * Polynomial.C (g*q112 v 1)) =
        Polynomial.X * Polynomial.C (q112 v 1) := by
      rw [← mul_assoc, (Polynomial.commute_X f).symm.eq, mul_assoc, map_mul,
        ← mul_assoc f, show f * Polynomial.C g = 1 from hC, one_mul]
    have hgc : f * (Polynomial.X^2 * Polynomial.C (g*q112 v 2)) =
        Polynomial.X^2 * Polynomial.C (q112 v 2) := by
      rw [← mul_assoc, (Polynomial.commute_X_pow f 2).symm.eq, mul_assoc, map_mul,
        ← mul_assoc f, show f * Polynomial.C g = 1 from hC, one_mul]
    change (1 : Polynomial (B K))-q137 v = f*(1-Polynomial.X*Polynomial.C (g*q112 v 1)-
      Polynomial.X^2*Polynomial.C (g*q112 v 2))
    rw [mul_sub, mul_sub, mul_one, hgb, hgc]
    unfold f q137
    abel
  apply q140 v (u * Polynomial.C g)
  rw [hfac, mul_assoc, ← mul_assoc _ u, hu, one_mul, hC]

def q144 : ℚ →+* B K := algebraMap ℚ (B K)

theorem q145 {v : ℕ → Letter} {x : B K} (q : ℚ) (hx : x ∈ q122 v) :
    q144 q * x ∈ q122 v := by
  change q117 v (algebraMap ℚ (B K) q * x)
  rw [← Algebra.smul_def]
  exact q120 q hx

theorem q146 {v : ℕ → Letter} {x : B K} (q : ℚ) (hx : x ∈ q122 v) :
    x * q144 q ∈ q122 v :=
  (Algebra.commutes q x) ▸ q145 q hx

def q147 (v : ℕ → Letter) : Subring (B K) where
  carrier := {x | ∃ q : ℚ, ∃ y ∈ q122 v, x = q144 q + y}
  zero_mem' := ⟨0,0,zero_mem _,by simp⟩
  one_mem' := ⟨1,0,zero_mem _,by simp⟩
  add_mem' := by
    rintro a b ⟨q,x,hx,rfl⟩ ⟨r,y,hy,rfl⟩
    exact ⟨q+r,x+y,add_mem hx hy,by rw [map_add]; abel⟩
  neg_mem' := by
    rintro a ⟨q,x,hx,rfl⟩
    exact ⟨-q,-x,neg_mem hx,by rw [map_neg, neg_add]⟩
  mul_mem' := by
    rintro a b ⟨q,x,hx,rfl⟩ ⟨r,y,hy,rfl⟩
    refine ⟨q*r,q144 q * y + x * q144 r + x*y,
      add_mem (add_mem (q145 q hy) (q146 r hx)) (mul_mem hx hy),?_⟩
    rw [map_mul, add_mul, mul_add, mul_add]
    abel

def q148 (v : ℕ → Letter) : TwoSidedIdeal (q147 v) :=
  TwoSidedIdeal.mk' {x | x.val ∈ q122 v}
    (show (0 : B K) ∈ q122 v from zero_mem _)
    (fun {a b} ha hb => show a.val + b.val ∈ q122 v from add_mem ha hb)
    (fun {a} ha => show -a.val ∈ q122 v from neg_mem ha)
    (by
      intro a b hb
      obtain ⟨q,y,hy,ha⟩ := a.property
      change a.val*b.val ∈ q122 v
      rw [ha, add_mul]
      exact add_mem (q145 q hb) (mul_mem hy hb))
    (by
      intro a b ha
      obtain ⟨q,y,hy,hb⟩ := b.property
      change a.val*b.val ∈ q122 v
      rw [hb, mul_add]
      exact add_mem (q146 q ha) (mul_mem ha hy))

@[simp] theorem q149 (v : ℕ → Letter) (x : q147 v) :
    x ∈ q148 v ↔ x.val ∈ q122 v := by
  simp [q148]

private theorem q150 {A : Type*} [Ring A] (b c : A) (Q : Polynomial A)
    (hq0 : Q.coeff 0 = 1) (hq1 : Q.coeff 1 = b)
    (hqrec : ∀ k, Q.coeff (k + 2) = b * Q.coeff (k + 1) + c * Q.coeff k) (k : ℕ) :
    q141 b c ^ (k + 1) =
      !![Q.coeff (k + 1), Q.coeff k * c; Q.coeff k, if k = 0 then 0 else Q.coeff (k - 1) * c] := by
  induction k with
  | zero =>
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [q141, hq0, hq1]
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j : 1
    fin_cases i <;> fin_cases j
    · simp [q141, Matrix.mul_apply, Fin.sum_univ_two, hqrec k]
    · cases k with
      | zero => simp [q141, Matrix.mul_apply, Fin.sum_univ_two, hq0, hq1]
      | succ k' =>
        simp [q141, Matrix.mul_apply, Fin.sum_univ_two, hqrec k', add_mul, mul_assoc]
    · simp [q141, Matrix.mul_apply, Fin.sum_univ_two]
    · cases k with
      | zero => simp [q141, Matrix.mul_apply, Fin.sum_univ_two, hq0]
      | succ k' => simp [q141, Matrix.mul_apply, Fin.sum_univ_two]

private theorem q151 {A : Type*} [Ring A] (p : A) (M : ℕ) :
    (1 - p) * (∑ m ∈ Finset.range M, p ^ m) = 1 - p ^ M := by
  rw [Finset.mul_sum]
  have hterm : ∀ m, (1 - p) * p ^ m = p ^ m - p ^ (m + 1) := by
    intro m
    rw [sub_mul, one_mul, pow_succ']
  simp_rw [hterm]
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

theorem concrete_amitsur :
    ∃ (R : Type) (_inst : Ring R) (I : TwoSidedIdeal R),
      Koethe.IsNil I ∧ ¬ Koethe.IsNil (TwoSidedIdeal.map (Polynomial.C (R := R)) I) := by
  classical
  obtain ⟨v, hv⟩ := q88
  let R := q147 v
  let φ : R →+* B K := R.subtype
  let I := q148 v
  have hI : Koethe.IsNil I := by
    intro x hx
    obtain ⟨m, hm⟩ := q136 v hv x.val ((q149 v x).mp hx)
    exact ⟨m, Subtype.ext hm⟩
  let a (t : Fin 3) : R :=
    ⟨q112 v t, ⟨0, q112 v t, q123 v t, by simp⟩⟩
  have ha (t : Fin 3) : a t ∈ I := (q149 v (a t)).mpr (q123 v t)
  have hφa (t : Fin 3) : φ (a t) = q112 v t := rfl
  obtain ⟨n, hn⟩ := hI (a 0) (ha 0)
  let g : R := q133 (a 0) n
  have hg : (1 - a 0) * g = 1 := q134 hn
  let b := g * a 1
  let c := g * a 2
  have hb : b ∈ I := I.mul_mem_left _ _ (ha 1)
  have hc : c ∈ I := I.mul_mem_left _ _ (ha 2)
  refine ⟨R, inferInstance, I, hI, ?_⟩
  intro hPoly
  let Jp := TwoSidedIdeal.map (Polynomial.C (R := R)) I
  let p : Polynomial R := Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hp : p ∈ Jp := by
    have hCb : Polynomial.C b ∈ Jp := TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩
    have hCc : Polynomial.C c ∈ Jp := TwoSidedIdeal.subset_span ⟨c, hc, rfl⟩
    exact Jp.add_mem (Jp.mul_mem_right _ _ hCb) (Jp.mul_mem_right _ _ hCc)
  obtain ⟨M, hM⟩ := hPoly p hp
  let Q : Polynomial R := ∑ m ∈ Finset.range M, p ^ m
  have hQ : (1 - p) * Q = 1 := by
    rw [q151 p M, hM, sub_zero]
  have hcoeff : ∀ k, Q.coeff k - (if 1 ≤ k then b * Q.coeff (k - 1) else 0) -
      (if 2 ≤ k then c * Q.coeff (k - 2) else 0) = if k = 0 then 1 else 0 := by
    intro k
    have hk := congrArg (fun f : Polynomial R => f.coeff k) hQ
    have h1 : ((1 - p) * Q).coeff k = Q.coeff k - (p * Q).coeff k := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub]
    have h2 : (p * Q).coeff k = (if 1 ≤ k then b * Q.coeff (k - 1) else 0) +
        (if 2 ≤ k then c * Q.coeff (k - 2) else 0) := by
      dsimp only [p]
      rw [add_mul, Polynomial.coeff_add, mul_assoc, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hx1 : (Polynomial.X * Q).coeff k = if 1 ≤ k then Q.coeff (k - 1) else 0 := by
        cases k with
        | zero => simp
        | succ k' => simp [Polynomial.coeff_X_mul]
      have hx2 : (Polynomial.X ^ 2 * Q).coeff k = if 2 ≤ k then Q.coeff (k - 2) else 0 := by
        rw [pow_two, mul_assoc]
        cases k with
        | zero => simp
        | succ k1 =>
          rw [Polynomial.coeff_X_mul]
          cases k1 with
          | zero => simp
          | succ k2 => simp [Polynomial.coeff_X_mul]
      rw [hx1, hx2]
      split_ifs <;> simp
    rw [h1, h2, Polynomial.coeff_one] at hk
    rw [sub_sub]
    exact hk
  have hq0 : Q.coeff 0 = 1 := by
    simpa using hcoeff 0
  have hq1 : Q.coeff 1 = b := by
    have h := hcoeff 1
    simp only [Nat.one_le_iff_ne_zero, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
      Nat.sub_self, hq0, mul_one, Nat.not_ofNat_le_one, sub_zero, sub_eq_zero] at h
    exact h
  have hqrec : ∀ k, Q.coeff (k + 2) = b * Q.coeff (k + 1) + c * Q.coeff k := by
    intro k
    have h := hcoeff (k + 2)
    have h1 : 1 ≤ k + 2 := by omega
    have h2 : 2 ≤ k + 2 := by omega
    have h0 : k + 2 ≠ 0 := by omega
    simp only [h1, h2, h0, ↓reduceIte, Nat.add_sub_cancel] at h
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1] at h
    calc
      Q.coeff (k + 2) = (Q.coeff (k + 2) - b * Q.coeff (k + 1) - c * Q.coeff k) +
          (b * Q.coeff (k + 1) + c * Q.coeff k) := by abel
      _ = 0 + (b * Q.coeff (k + 1) + c * Q.coeff k) := by rw [h]
      _ = b * Q.coeff (k + 1) + c * Q.coeff k := zero_add _
  have hHnil : IsNilpotent (q141 b c) := by
    refine ⟨Q.natDegree + 3, ?_⟩
    rw [q150 b c Q hq0 hq1 hqrec (Q.natDegree + 2)]
    have hd1 : Q.coeff (Q.natDegree + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hd2 : Q.coeff (Q.natDegree + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hd3 : Q.coeff (Q.natDegree + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [hd1, hd2, hd3]
  have hMapped := hHnil.map φ.mapMatrix
  have hφg : (1 - q112 v 0) * φ g = 1 := by
    have hp' := congrArg φ hg
    simpa only [map_mul, map_sub, map_one, hφa] using hp'
  apply q143 v hφg
  have hcomp : φ.mapMatrix (q141 b c) = q141 (φ g * q112 v 1) (φ g * q112 v 2) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [q141, b, c, hφa, RingHom.mapMatrix_apply]
  exact hcomp ▸ hMapped
end Counterexample
end
end KoetheDisproof

theorem OMA.solution : type_of% @Koethe.amitsur_conjecture := by
  intro h
  obtain ⟨R, inst, I, hI, hnot⟩ := KoetheDisproof.concrete_amitsur
  exact hnot (@h R inst I hI)
