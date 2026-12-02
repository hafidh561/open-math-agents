import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R2_H1_R1
import Mathlib

/-!
# Step H2: the box counting lemma for an abstract test family

`T N s r` is a family of test functions on `ZMod N` (q24 `s`, parameter `r`) that contains the constant `1`,
grows with `r`, and has the one-step law: if `f` is at most `g` against q24 `s` (parameter `(p + 2)^C`), then
for all shifts `h` outside a set of density `exp (-p)` the function `(f - (1 + ε) g) J (. + h)` is at most
`exp (-p)` against q24 `s - 1`. If `F` and `1` are at most `1 + ε` against q24 `k - 2`, every q3 count of
`F` in `j ≤ k - 1` dimensions with at most `B p` points per q17 is at most `((1 + ε)^k)^(number of vertices)`
plus `exp (-L)`.

Proof.
* `q17`: `d` functions that are at most `g` against q24 `s` for most indices, shifted by `d` independent
  shifts, have a product at most `((1 + ε) g)^d` against q24 `s - 1` for most indices and shifts. The factors
  are peeled one at a time with the one-step law; the exceptional sets add up (`q15` keeps their density).
* `q24`: induction over the dimension. An `i`-dimensional q3 is the product along its first q17 of
  `(i - 1)`-dimensional grids (`q5`), so `q17` gives the bound `(1 + ε)^(q1 i d)` at q24 `k - 2 - i`.
  The parameter at dimension `i` is `(2 + p)^m`; the hypothesis is needed at `(2 + p)^D` for a larger `D`.
* `box_count`: the last q17 needs no test function: the mean over independent shifts of a product is the
  product of the means (`q18`), each mean is at most `(1 + ε)^a + exp (-(2 + p)^m₀)` off the
  exceptional set, and `q1` is at most `(i + 1)` times the number of vertices.

This proof was written by this fleet (lane e142-fresh-c) from the statement. The same statement was proved
earlier by another team at step
`Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
(merged upstream); this file does not use that proof.
-/

namespace E142Box


open Real Set Finset
open scoped BigOperators


section Grid

variable {N : ℕ}


/-- The exponent of `1 + ε` reached on a `j`-dimensional q3. -/
def q1 : (j : ℕ) → (Fin j → ℕ) → ℕ
  | 0, _ => 1
  | j + 1, d => (1 + q1 j (fun l => d l.succ)) * d 0

lemma q2 : ∀ (j : ℕ) (d : Fin j → ℕ), (∀ l, 1 ≤ d l) → q1 j d ≤ (j + 1) * ∏ l, d l
  | 0, _, _ => by simp [q1]
  | j + 1, d, hd => by
    have ih := q2 j (fun l => d l.succ) (fun l => hd l.succ)
    have hpos : 1 ≤ ∏ l : Fin j, d l.succ := Nat.succ_le_of_lt (prod_pos (fun (l : Fin j) _ => hd l.succ))
    rw [q1, Fin.prod_univ_succ]
    calc (1 + q1 j (fun l => d l.succ)) * d 0
        ≤ ((j + 1 + 1) * ∏ l : Fin j, d l.succ) * d 0 := by
          apply Nat.mul_le_mul_right; nlinarith
      _ = (j + 1 + 1) * (d 0 * ∏ l : Fin j, d l.succ) := by ring

/-- The product over a `j`-dimensional q3 of shifted copies of `F`, on the vertices selected by `e`. -/
def q3 (F : ZMod N → ℝ) (j : ℕ) (d : Fin j → ℕ) (e : ((l : Fin j) → Fin (d l)) → Bool)
    (z : (l : Fin j) → Fin (d l) → ZMod N) (x : ZMod N) : ℝ :=
  ∏ b : (l : Fin j) → Fin (d l), (if e b then F (x + ∑ l, z l (b l)) else 1)

lemma q4 (F : ZMod N → ℝ) (d : Fin 0 → ℕ) (e : ((l : Fin 0) → Fin (d l)) → Bool)
    (z : (l : Fin 0) → Fin (d l) → ZMod N) (x : ZMod N) :
    q3 F 0 d e z x = if e (fun l => l.elim0) then F x else 1 := by
  have hb : ∀ b : (l : Fin 0) → Fin (d l), b = fun l => l.elim0 := fun b => funext (fun l => l.elim0)
  unfold q3
  rw [Fintype.prod_unique, hb default]
  simp

lemma q5 (F : ZMod N → ℝ) (j : ℕ) (d : Fin (j + 1) → ℕ) (e : ((l : Fin (j + 1)) → Fin (d l)) → Bool)
    (y : Fin (d 0) → ZMod N) (ω : (l : Fin j) → Fin (d l.succ) → ZMod N) (x : ZMod N) :
    q3 F (j + 1) d e (Fin.cons (α := fun l => Fin (d l) → ZMod N) y ω) x
      = ∏ b0 : Fin (d 0), q3 F j (fun l => d l.succ)
          (fun b' => e (Fin.cons (α := fun l => Fin (d l)) b0 b')) ω (x + y b0) := by
  unfold q3
  rw [← (Fin.consEquiv (fun l => Fin (d l))).prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl (fun b0 _ => prod_congr rfl (fun b' _ => ?_))
  have h1 : (Fin.consEquiv (fun l => Fin (d l))) (b0, b') = Fin.cons (α := fun l => Fin (d l)) b0 b' := rfl
  rw [h1, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]

lemma q6 (F : ZMod N → ℝ) (hF : ∀ x, 0 ≤ F x) (j : ℕ) (d : Fin j → ℕ)
    (e : ((l : Fin j) → Fin (d l)) → Bool) (z : (l : Fin j) → Fin (d l) → ZMod N) (x : ZMod N) :
    0 ≤ q3 F j d e z x := by
  unfold q3
  refine prod_nonneg (fun b _ => ?_)
  split_ifs
  · exact hF _
  · norm_num

lemma q7 (F : ZMod N → ℝ) (p : ℝ) (hp : 0 ≤ p) (hF : ∀ x, F x ∈ Icc 0 (exp p)) (j : ℕ) (d : Fin j → ℕ)
    (e : ((l : Fin j) → Fin (d l)) → Bool) (z : (l : Fin j) → Fin (d l) → ZMod N) (x : ZMod N) :
    q3 F j d e z x ≤ exp (p * ((∏ l, d l : ℕ) : ℝ)) := by
  unfold q3
  have h1 : (1 : ℝ) ≤ exp p := one_le_exp hp
  calc ∏ b : (l : Fin j) → Fin (d l), (if e b then F (x + ∑ l, z l (b l)) else 1)
      ≤ ∏ _b : (l : Fin j) → Fin (d l), exp p := by
        refine prod_le_prod (fun b _ => ?_) (fun b _ => ?_)
        · split_ifs
          · exact (hF _).1
          · norm_num
        · split_ifs
          · exact (hF _).2
          · exact h1
    _ = exp (p * ((∏ l, d l : ℕ) : ℝ)) := by
        rw [prod_const, card_univ, Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [mul_comm, exp_nat_mul]

end Grid

section Fixed

variable {N : ℕ} [NeZero N]

/-- Indicator of a proposition, as a real number. -/
noncomputable def q8 (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma q9 {P : Prop} (h : P) : q8 P = 1 := by simp [q8, h]
lemma q10 {P : Prop} (h : ¬ P) : q8 P = 0 := by simp [q8, h]
lemma q11 (P : Prop) : 0 ≤ q8 P := by
  by_cases h : P
  · rw [q9 h]; norm_num
  · rw [q10 h]
lemma q12 (P Q R : Prop) : q8 (P ∨ Q ∨ R) ≤ q8 P + q8 Q + q8 R := by
  by_cases hP : P
  · rw [q9 (Or.inl hP), q9 hP]; linarith [q11 Q, q11 R]
  · by_cases hQ : Q
    · rw [q9 (Or.inr (Or.inl hQ)), q9 hQ]; linarith [q11 P, q11 R]
    · by_cases hR : R
      · rw [q9 (Or.inr (Or.inr hR)), q9 hR]; linarith [q11 P, q11 Q]
      · rw [q10 (by tauto)]; linarith [q11 P, q11 Q, q11 R]

lemma q13 (E : Finset (ZMod N)) : (𝔼 y : ZMod N, q8 (y ∈ E)) = (E.card : ℝ) / N := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have h : ∀ y : ZMod N, q8 (y ∈ E) = if y ∈ E then (1 : ℝ) else 0 := by
    intro y
    by_cases hy : y ∈ E
    · rw [q9 hy, if_pos hy]
    · rw [q10 hy, if_neg hy]
  simp only [h]
  rw [sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- Averaging over `(Fin (d + 1) → ZMod N) × Ω`: split off the first coordinate. -/
lemma q14 {Ω : Type*} [Fintype Ω] (d : ℕ) (ψ : (Fin (d + 1) → ZMod N) × Ω → ℝ) :
    (𝔼 q, ψ q) = 𝔼 q' : (Fin d → ZMod N) × Ω, 𝔼 y0 : ZMod N, ψ (Fin.cons y0 q'.1, q'.2) := by
  let e : ((Fin (d + 1) → ZMod N) × Ω) ≃ ((Fin d → ZMod N) × Ω) × ZMod N :=
    { toFun := fun q => ((Fin.tail q.1, q.2), q.1 0)
      invFun := fun r => (Fin.cons r.2 r.1.1, r.1.2)
      left_inv := fun q => by simp
      right_inv := fun r => by simp }
  rw [Fintype.expect_equiv e ψ (fun r => ψ (Fin.cons r.2 r.1.1, r.1.2)) (fun q => by simp [e]),
    ← univ_product_univ, expect_product]

/-- Outside a set of indices of density at most `η`, every `Φ ω` is at most `g` against the test class `V`,
up to `δ`. -/
def q15 {Ω : Type*} [Fintype Ω] (V : (ZMod N → ℝ) → Prop) (g δ η : ℝ) (Φ : Ω → ZMod N → ℝ) : Prop :=
  ∃ bad : Ω → Prop, (𝔼 ω, q8 (bad ω)) ≤ η ∧
    ∀ ω, ¬ bad ω → ∀ v, V v → (𝔼 x, (Φ ω x - g) * v x) ≤ δ

lemma q15.mono {Ω : Type*} [Fintype Ω] {V V' : (ZMod N → ℝ) → Prop} {g δ δ' η η' : ℝ}
    {Φ : Ω → ZMod N → ℝ} (h : q15 V g δ η Φ) (hV : ∀ v, V' v → V v) (hδ : δ ≤ δ') (hη : η ≤ η') :
    q15 V' g δ' η' Φ := by
  obtain ⟨bad, hb, hg⟩ := h
  exact ⟨bad, hb.trans hη, fun ω hω v hv => (hg ω hω v (hV v hv)).trans hδ⟩

lemma q15.equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {V : (ZMod N → ℝ) → Prop} {g δ η : ℝ}
    {Φ : Ω → ZMod N → ℝ} (h : q15 V g δ η Φ) (e : Ω' ≃ Ω) : q15 V g δ η (fun ω' => Φ (e ω')) := by
  obtain ⟨bad, hb, hg⟩ := h
  refine ⟨fun ω' => bad (e ω'), ?_, fun ω' hω v hv => hg (e ω') hω v hv⟩
  rw [Fintype.expect_equiv e (fun ω' => q8 (bad (e ω'))) (fun ω => q8 (bad ω)) (fun _ => rfl)]
  exact hb

/-- The one-step hypothesis after the change of variables `x ↦ x + y`. -/
lemma q16 (Vlo : (ZMod N → ℝ) → Prop) (f J : ZMod N → ℝ) (c a : ℝ) (E : Finset (ZMod N))
    (hE : ∀ h ∉ E, ∀ v, Vlo v → (𝔼 x, (f x - c) * J (x + h) * v (h + x)) ≤ a) :
    ∀ y ∉ E.image (fun h => -h), ∀ v, Vlo v → (𝔼 x, (f (x + y) - c) * J x * v x) ≤ a := by
  intro y hy v hv
  have hmem : -y ∉ E := fun h => hy (mem_image.mpr ⟨-y, h, neg_neg y⟩)
  have h1 := hE (-y) hmem v hv
  rwa [← Fintype.expect_equiv (Equiv.addRight y) (fun u => (f (u + y) - c) * J u * v u)
    (fun x => (f x - c) * J (x + -y) * v (-y + x)) (fun u => by simp)] at h1

/-- Product along one q17: `d` functions, each at most `g` against `Vhi` for most indices, shifted by `d`
independent uniform shifts, have a product at most `((1 + ε) g)^d` against `Vlo` for most indices and
shifts. -/
theorem q17 (Vhi Vlo : (ZMod N → ℝ) → Prop) (ε g a δhi Mb : ℝ) (hε : 0 ≤ ε) (hg : 1 ≤ g) (ha : 0 ≤ a)
    (z1 : ∀ f J : ZMod N → ℝ, (∀ x, f x ∈ Icc 0 Mb) → (∀ x, J x ∈ Icc 0 Mb) →
      (∀ v, Vhi v → (𝔼 x, (f x - g) * v x) ≤ δhi) →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ a * N ∧ ∀ y ∉ E, ∀ v, Vlo v →
        (𝔼 x, (f (x + y) - (1 + ε) * g) * J x * v x) ≤ a)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (η M : ℝ) (hM1 : 1 ≤ M) :
    ∀ (d : ℕ) (Φ : Fin d → Ω → ZMod N → ℝ), M ^ d ≤ Mb → (∀ b ω x, Φ b ω x ∈ Icc 0 M) →
      (∀ b, q15 Vhi g δhi η (Φ b)) →
      q15 Vlo (((1 + ε) * g) ^ d) (d * ((1 + ε) * g) ^ d * a) (d * (η + a))
        (fun (q : (Fin d → ZMod N) × Ω) x => ∏ b, Φ b q.2 (x + q.1 b)) := by
  intro d
  induction d with
  | zero =>
    intro Φ _ _ _
    refine ⟨fun _ => False, ?_, ?_⟩
    · simp [q10]
    · intro ω _ v _; simp
  | succ d ih =>
    intro Φ hMb hΦ hC
    have hG1 : 1 ≤ (1 + ε) * g := by nlinarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hMd : M ^ d ≤ Mb := le_trans (pow_le_pow_right₀ hM1 (Nat.le_succ d)) hMb
    obtain ⟨badT, hbadT, hT⟩ := ih (fun b => Φ b.succ) hMd (fun b => hΦ b.succ) (fun b => hC b.succ)
    obtain ⟨bad0, hbad0, h0⟩ := hC 0
    have hE : ∀ q : (Fin d → ZMod N) × Ω, ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ a * N ∧
        (¬ bad0 q.2 → ∀ y ∉ E, ∀ v, Vlo v →
          (𝔼 x, (Φ 0 q.2 (x + y) - (1 + ε) * g) * (∏ b : Fin d, Φ b.succ q.2 (x + q.1 b)) * v x) ≤ a) := by
      intro q
      by_cases hb : bad0 q.2
      · exact ⟨∅, by simpa using mul_nonneg ha hNpos.le, fun h => absurd hb h⟩
      · obtain ⟨E, hEc, hE⟩ := z1 (Φ 0 q.2) (fun x => ∏ b : Fin d, Φ b.succ q.2 (x + q.1 b))
          (fun x => ⟨(hΦ 0 q.2 x).1, ((hΦ 0 q.2 x).2.trans (le_self_pow₀ hM1 (Nat.succ_ne_zero d))).trans hMb⟩)
          (fun x => ⟨prod_nonneg (fun b _ => (hΦ b.succ q.2 _).1), by
            calc ∏ b : Fin d, Φ b.succ q.2 (x + q.1 b) ≤ ∏ _b : Fin d, M :=
                  prod_le_prod (fun b _ => (hΦ b.succ q.2 _).1) (fun b _ => (hΦ b.succ q.2 _).2)
              _ = M ^ d := by simp
              _ ≤ Mb := hMd⟩)
          (h0 q.2 hb)
        exact ⟨E, hEc, fun _ => hE⟩
    choose E hEc hE using hE
    refine ⟨fun q => badT (Fin.tail q.1, q.2) ∨ bad0 q.2 ∨ q.1 0 ∈ E (Fin.tail q.1, q.2), ?_, ?_⟩
    · calc (𝔼 q : (Fin (d + 1) → ZMod N) × Ω,
            q8 (badT (Fin.tail q.1, q.2) ∨ bad0 q.2 ∨ q.1 0 ∈ E (Fin.tail q.1, q.2)))
          ≤ 𝔼 q : (Fin (d + 1) → ZMod N) × Ω,
            (q8 (badT (Fin.tail q.1, q.2)) + q8 (bad0 q.2) + q8 (q.1 0 ∈ E (Fin.tail q.1, q.2))) :=
            expect_le_expect (fun q _ => q12 _ _ _)
        _ = (𝔼 q' : (Fin d → ZMod N) × Ω, q8 (badT q')) + (𝔼 ω : Ω, q8 (bad0 ω))
            + 𝔼 q' : (Fin d → ZMod N) × Ω, 𝔼 y0 : ZMod N, q8 (y0 ∈ E q') := by
            rw [expect_add_distrib, expect_add_distrib, q14, q14 d
              (fun q => q8 (bad0 q.2)), q14 d (fun q => q8 (q.1 0 ∈ E (Fin.tail q.1, q.2)))]
            simp only [Fin.tail_cons, Fin.cons_zero, Fintype.expect_const]
            congr 2
            rw [← univ_product_univ, expect_product]
            simp only [Fintype.expect_const]
        _ ≤ (d * (η + a)) + η + 𝔼 _q' : (Fin d → ZMod N) × Ω, a := by
            gcongr with q' _
            rw [q13, div_le_iff₀ hNpos]
            exact hEc q'
        _ = ((d + 1 : ℕ) : ℝ) * (η + a) := by
            rw [Fintype.expect_const]; push_cast; ring
    · intro q hq v hv
      rw [not_or, not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      have hGp : 1 ≤ ((1 + ε) * g) ^ (d + 1) := one_le_pow₀ hG1
      have key : ∀ x, ((∏ b : Fin (d + 1), Φ b q.2 (x + q.1 b)) - ((1 + ε) * g) ^ (d + 1)) * v x
          = (Φ 0 q.2 (x + q.1 0) - (1 + ε) * g) * (∏ b : Fin d, Φ b.succ q.2 (x + Fin.tail q.1 b)) * v x
            + ((1 + ε) * g) * (((∏ b : Fin d, Φ b.succ q.2 (x + Fin.tail q.1 b)) - ((1 + ε) * g) ^ d) * v x) := by
        intro x
        rw [Fin.prod_univ_succ]
        simp only [Fin.tail]
        ring
      simp only [key]
      rw [expect_add_distrib, ← mul_expect]
      have t1 := hE (Fin.tail q.1, q.2) h2 (q.1 0) h3 v hv
      have t2 := hT (Fin.tail q.1, q.2) h1 v hv
      have t3 : ((1 + ε) * g) * (𝔼 x, ((∏ b : Fin d, Φ b.succ q.2 (x + Fin.tail q.1 b)) - ((1 + ε) * g) ^ d) * v x)
          ≤ ((1 + ε) * g) * ((d : ℝ) * ((1 + ε) * g) ^ d * a) :=
        mul_le_mul_of_nonneg_left t2 (by linarith)
      have e1 : ((1 + ε) * g) * ((d : ℝ) * ((1 + ε) * g) ^ d * a) = (d : ℝ) * (((1 + ε) * g) ^ (d + 1) * a) := by
        ring
      have e2 : a ≤ ((1 + ε) * g) ^ (d + 1) * a := by nlinarith [mul_le_mul_of_nonneg_right hGp ha]
      have e3 : (((d + 1 : ℕ) : ℝ)) * ((1 + ε) * g) ^ (d + 1) * a
          = ((1 + ε) * g) ^ (d + 1) * a + (d : ℝ) * (((1 + ε) * g) ^ (d + 1) * a) := by push_cast; ring
      rw [e3]
      linarith

/-- Independent coordinates: the mean of a product is the product of the means. -/
lemma q18 (n : ℕ) (h : Fin n → ZMod N → ℝ) :
    (𝔼 y : Fin n → ZMod N, ∏ b, h b (y b)) = ∏ b, 𝔼 x, h b x := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  simp [Fintype.card_pi]

lemma q19 (x δ : ℝ) (hx : 1 ≤ x) (hδ : 0 ≤ δ) : ∀ n : ℕ, (x + δ) ^ n ≤ x ^ n + δ * n * (x + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := q19 x δ hx hδ n
    have h1 : 0 ≤ x + δ := by linarith
    have h2 : x ^ n ≤ (x + δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h3 : (x + δ) ^ n ≤ (x + δ) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
    have h4 : 0 ≤ (x + δ) ^ n := pow_nonneg h1 n
    calc (x + δ) ^ (n + 1) = (x + δ) ^ n * (x + δ) := pow_succ _ _
      _ ≤ (x ^ n + δ * n * (x + δ) ^ n) * (x + δ) := mul_le_mul_of_nonneg_right ih h1
      _ = x ^ (n + 1) + δ * x ^ n + δ * n * (x + δ) ^ (n + 1) := by ring
      _ ≤ x ^ (n + 1) + δ * (x + δ) ^ (n + 1) + δ * n * (x + δ) ^ (n + 1) := by
          have := mul_le_mul_of_nonneg_left (h2.trans h3) hδ
          linarith
      _ = x ^ (n + 1) + δ * ((n + 1 : ℕ) : ℝ) * (x + δ) ^ (n + 1) := by push_cast; ring

lemma q20 (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (n : ℕ) : (1 + ε) ^ n ≤ exp n := by
  have h1 : 1 + ε ≤ exp 1 := by
    have := add_one_le_exp ε
    have h2 : exp ε ≤ exp 1 := exp_le_exp.mpr hε.2.le
    linarith
  calc (1 + ε) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by linarith [hε.1]) h1 n
    _ = exp n := by rw [← exp_nat_mul, mul_one]

lemma q21 {u w s t r q : ℝ} (hu' : u ≤ exp s) (hw : 0 ≤ w) (hw' : w ≤ exp t)
    (h : s + t - r ≤ -q) : u * w * exp (-r) ≤ exp (-q) := by
  calc u * w * exp (-r) ≤ exp s * exp t * exp (-r) := by
        have := mul_le_mul hu' hw' hw (exp_pos s).le
        exact mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = exp (s + t - r) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-q) := exp_le_exp.mpr h

/-- One exponent `m₀` that dominates every polynomial quantity of the argument. -/
lemma q22 (k : ℕ) (B : ℝ) (hB : 1 ≤ B) (L : ℕ) :
    ∃ m₀ : ℕ, ∀ p : ℝ, 2 ≤ p → (k + 1) * (B * (2 + p)) ^ k * (2 + p) + L + 2 ≤ (2 + p) ^ m₀ := by
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt ((k + 1) * B ^ k + L + 2) (by norm_num : (1 : ℝ) < 4)
  refine ⟨k + 1 + n₀, fun p hp => ?_⟩
  have hX : (4 : ℝ) ≤ 2 + p := by linarith
  have h1 : (4 : ℝ) ^ n₀ ≤ (2 + p) ^ n₀ := pow_le_pow_left₀ (by norm_num) hX n₀
  have h2 : (1 : ℝ) ≤ (2 + p) ^ (k + 1) := one_le_pow₀ (by linarith)
  have h3 : (0 : ℝ) ≤ (k + 1) * B ^ k := by positivity
  have h4 : (k + 1) * (B * (2 + p)) ^ k * (2 + p) = ((k + 1) * B ^ k) * (2 + p) ^ (k + 1) := by
    rw [mul_pow, pow_succ]; ring
  have h7 : (2 + p) ^ (k + 1 + n₀) = (2 + p) ^ (k + 1) * (2 + p) ^ n₀ := pow_add _ _ _
  rw [h4, h7]
  have h5 : (2 + p) ^ (k + 1) * ((k + 1) * B ^ k + L + 2) ≤ (2 + p) ^ (k + 1) * (2 + p) ^ n₀ :=
    mul_le_mul_of_nonneg_left (hn₀.le.trans h1) (by linarith)
  have h6 : (L : ℝ) + 2 ≤ (2 + p) ^ (k + 1) * (L + 2) := by
    have : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
    nlinarith
  linarith

/-- The size facts used for a q3 whose first q17 has `d 0` points. -/
lemma q23 (k : ℕ) (B : ℝ) (hB : 1 ≤ B) (L m₀ : ℕ)
    (hm₀ : ∀ p : ℝ, 2 ≤ p → (k + 1) * (B * (2 + p)) ^ k * (2 + p) + L + 2 ≤ (2 + p) ^ m₀)
    (p : ℝ) (hp : 2 ≤ p) (i : ℕ) (hi : i + 2 ≤ k) (d : Fin (i + 1) → ℕ)
    (hd : ∀ l, 1 ≤ d l ∧ (d l : ℝ) ≤ B * p) :
    ∃ R : ℝ, R + L + 2 ≤ (2 + p) ^ m₀ ∧ (1 : ℝ) ≤ d 0 ∧
      (q1 i (fun l => d l.succ) : ℝ) ≤ R ∧
      (q1 i (fun l => d l.succ) : ℝ) * d 0 + 2 * d 0 ≤ R ∧
      (d 0 : ℝ) + p * (((∏ l : Fin i, d l.succ : ℕ) : ℝ) * d 0) ≤ R := by
  have hd0 : (1 : ℝ) ≤ d 0 := by exact_mod_cast (hd 0).1
  have hQ1 : (1 : ℝ) ≤ ((∏ l : Fin i, d l.succ : ℕ) : ℝ) := by
    have : 1 ≤ ∏ l : Fin i, d l.succ := Nat.succ_le_of_lt (prod_pos (fun (l : Fin i) _ => (hd l.succ).1))
    exact_mod_cast this
  have ha0 : (0 : ℝ) ≤ ((q1 i (fun l => d l.succ) : ℕ) : ℝ) := Nat.cast_nonneg _
  have haQ : ((q1 i (fun l => d l.succ) : ℕ) : ℝ) ≤ (i + 1) * ((∏ l : Fin i, d l.succ : ℕ) : ℝ) := by
    have := q2 i (fun l => d l.succ) (fun l => (hd l.succ).1)
    exact_mod_cast this
  have hX : (4 : ℝ) ≤ 2 + p := by linarith
  have hBX : (1 : ℝ) ≤ B * (2 + p) := by nlinarith
  have hQle : (d 0 : ℝ) * ((∏ l : Fin i, d l.succ : ℕ) : ℝ) ≤ (B * (2 + p)) ^ k := by
    have h1 : (d 0 : ℝ) * ((∏ l : Fin i, d l.succ : ℕ) : ℝ) = ∏ l : Fin (i + 1), (d l : ℝ) := by
      rw [Fin.prod_univ_succ]; push_cast; rfl
    have h2 : ∏ l : Fin (i + 1), (d l : ℝ) ≤ ∏ _l : Fin (i + 1), (B * (2 + p)) :=
      prod_le_prod (fun l _ => Nat.cast_nonneg _) (fun l _ => (hd l).2.trans (by nlinarith))
    rw [h1]
    refine h2.trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_right₀ hBX (by omega)
  have hk : ((i : ℝ) + 2) ≤ k := by exact_mod_cast hi
  have hm := hm₀ p hp
  generalize ((∏ l : Fin i, d l.succ : ℕ) : ℝ) = Q at *
  generalize ((q1 i (fun l => d l.succ) : ℕ) : ℝ) = a at *
  generalize (d 0 : ℝ) = d0 at *
  have hQ0 : (0 : ℝ) ≤ d0 * Q := by nlinarith
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hmain : (k + 1) * (d0 * Q) * (2 + p) ≤ (k + 1) * (B * (2 + p)) ^ k * (2 + p) := by
    have := mul_le_mul_of_nonneg_left hQle hk1
    nlinarith
  have h1 : a * d0 ≤ (i + 1) * (d0 * Q) := by nlinarith
  have h2 : d0 ≤ d0 * Q := by nlinarith
  have h3 : Q ≤ d0 * Q := by nlinarith
  have h4 : (k + 1) * (d0 * Q) ≤ (k + 1) * (d0 * Q) * (2 + p) := by nlinarith [mul_nonneg hk1 hQ0]
  have h5 : (i + 3) * (d0 * Q) ≤ (k + 1) * (d0 * Q) := by nlinarith
  have h6 : p * (d0 * Q) + d0 * Q ≤ (k + 1) * (d0 * Q) * (2 + p) := by
    nlinarith [mul_nonneg hk1 hQ0, mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (mul_nonneg hQ0 (by linarith : (0 : ℝ) ≤ 2 + p))]
  refine ⟨(k + 1) * (d0 * Q) * (2 + p), by linarith, hd0, ?_, ?_, ?_⟩
  · have : a ≤ (i + 1) * (d0 * Q) := by nlinarith
    nlinarith
  · nlinarith
  · nlinarith

end Fixed

/-- Induction over the dimension of the q3: an `i`-dimensional q3 of shifted copies of `F` is, for most
shifts, at most `(1 + ε)^(q1 i d)` against the test functions of q24 `k - 2 - i`. -/
theorem q24 (T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop)
    (z2 : ∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v)
    (z1 : ∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N →
      exp ((p+2)^C) ≤ N → ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) →
      (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
      (∀ v, T N s ((p+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-(p+2)^C)) →
      ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
        T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))
    (k : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0:ℝ) 1) (B : ℝ) (hB : 1 ≤ B) (L m₀ : ℕ)
    (hm₀ : ∀ p : ℝ, 2 ≤ p → (k + 1) * (B * (2 + p)) ^ k * (2 + p) + L + 2 ≤ (2 + p) ^ m₀) :
    ∀ i m : ℕ, ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → i ≤ k - 2 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℕ) [NeZero N], Odd N →
      exp ((2+p)^D) ≤ N → ∀ F : ZMod N → ℝ, (∀ x, F x ∈ Icc 0 (exp p)) →
      (∀ b : Bool, ∀ v, T N (k-2) ((2+p)^D) v →
        (𝔼 x, ((if b then F x else 1) - (1+ε)) * v x) ≤ exp (-(2+p)^D)) →
      ∀ d : Fin i → ℕ, (∀ l, 1 ≤ d l ∧ (d l : ℝ) ≤ B*p) → ∀ e : ((l : Fin i) → Fin (d l)) → Bool,
        q15 (T N (k-2-i) ((2+p)^m)) ((1+ε)^(q1 i d)) (exp (-(2+p)^m)) (exp (-(2+p)^m))
          (q3 F i d e) := by
  intro i
  induction i with
  | zero =>
    intro m
    refine ⟨m, fun D hD _ p hp N _ z4 hN F hF z5 d hd e => ?_⟩
    have hX : (1 : ℝ) ≤ 2 + p := by linarith
    have z8 : (2 + p) ^ m ≤ (2 + p) ^ D := pow_le_pow_right₀ hX hD
    refine ⟨fun _ => False, ?_, fun z _ v hv => ?_⟩
    · refine le_trans (le_of_eq ?_) (exp_pos _).le
      simp [q10]
    · have h := z5 (e (fun l => l.elim0)) v (z2 N (k-2) _ _ v z8 hv)
      simp only [q4, q1, pow_one]
      exact h.trans (exp_le_exp.mpr (neg_le_neg z8))
  | succ i ih =>
    intro m
    by_cases hi : i + 1 ≤ k - 2
    swap
    · exact ⟨0, fun _ _ h => absurd h hi⟩
    obtain ⟨C, hC2, hc⟩ := z1 (k - 2 - i) (by omega) ε hε
    obtain ⟨D₀, hD₀⟩ := ih ((max m m₀ + 1 + 1) * C)
    refine ⟨max D₀ ((max m m₀ + 1 + 1) * C), fun D hD _ p hp N _ z4 hN F hF z5 d hd e => ?_⟩
    have hDD₀ : D₀ ≤ D := le_trans (le_max_left _ _) hD
    have hDm : (max m m₀ + 1 + 1) * C ≤ D := le_trans (le_max_right _ _) hD
    have hX1 : (1 : ℝ) ≤ 2 + p := by linarith
    obtain ⟨R, hR, hd0, hRa, hRad, hRp⟩ := q23 k B hB L m₀ hm₀ p hp i (by omega) d hd
    have ha0 : (0 : ℝ) ≤ ((q1 i (fun l => d l.succ) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hXm0 : (0 : ℝ) ≤ (2 + p) ^ m := by positivity
    have hXm₀0 : (0 : ℝ) ≤ (2 + p) ^ m₀ := by positivity
    have hPge : (2 + p) ^ m + (2 + p) ^ m₀ ≤ (2 + p) ^ (max m m₀ + 1) := by
      have h1 : (2 + p) ^ m ≤ (2 + p) ^ (max m m₀) := pow_le_pow_right₀ hX1 (le_max_left _ _)
      have h2 : (2 + p) ^ m₀ ≤ (2 + p) ^ (max m m₀) := pow_le_pow_right₀ hX1 (le_max_right _ _)
      have h3 : (2 + p) ^ (max m m₀ + 1) = (2 + p) ^ (max m m₀) * (2 + p) := pow_succ _ _
      have h4 : (0 : ℝ) ≤ (2 + p) ^ (max m m₀) := by positivity
      rw [h3]; nlinarith
    have hPC : ((2 + p) ^ (max m m₀ + 1) + 2) ^ C ≤ (2 + p) ^ ((max m m₀ + 1 + 1) * C) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ C
      have h3 : (2 + p) ^ (max m m₀ + 1 + 1) = (2 + p) ^ (max m m₀ + 1) * (2 + p) := pow_succ _ _
      have h4 : (1 : ℝ) ≤ (2 + p) ^ (max m m₀ + 1) := one_le_pow₀ hX1
      rw [h3]; nlinarith
    have hPD : (2 + p) ^ ((max m m₀ + 1 + 1) * C) ≤ (2 + p) ^ D := pow_le_pow_right₀ hX1 hDm
    have hP2 : (2 : ℝ) ≤ (2 + p) ^ (max m m₀ + 1) := by
      have : (2 + p) ^ 1 ≤ (2 + p) ^ (max m m₀ + 1) := pow_le_pow_right₀ hX1 (by omega)
      rw [pow_one] at this; linarith
    have hPleC : (2 + p) ^ (max m m₀ + 1) ≤ ((2 + p) ^ (max m m₀ + 1) + 2) ^ C := by
      have h1 : (1 : ℝ) ≤ (2 + p) ^ (max m m₀ + 1) + 2 := by linarith
      have := le_self_pow₀ h1 (by omega : C ≠ 0)
      linarith
    have hNP : exp (((2 + p) ^ (max m m₀ + 1) + 2) ^ C) ≤ N :=
      le_trans (exp_le_exp.mpr (hPC.trans hPD)) hN
    have z3 : ∀ b0 : Fin (d 0), q15 (T N (k - 2 - i) (((2 + p) ^ (max m m₀ + 1) + 2) ^ C))
        ((1 + ε) ^ q1 i (fun l => d l.succ))
        (exp (-((2 + p) ^ (max m m₀ + 1) + 2) ^ C)) (exp (-(2 + p) ^ (max m m₀ + 1)))
        (q3 F i (fun l => d l.succ) (fun b' => e (Fin.cons (α := fun l => Fin (d l)) b0 b'))) := by
      intro b0
      refine (hD₀ D hDD₀ (by omega) p hp N z4 hN F hF z5 (fun l => d l.succ) (fun l => hd l.succ) _).mono
        ?_ ?_ ?_
      · intro v hv; exact z2 N _ _ _ v hPC hv
      · exact exp_le_exp.mpr (neg_le_neg hPC)
      · exact exp_le_exp.mpr (neg_le_neg (hPleC.trans hPC))
    have hg1 : 1 ≤ (1 + ε) ^ q1 i (fun l => d l.succ) := one_le_pow₀ (by linarith [hε.1])
    have hgle : (1 + ε) ^ q1 i (fun l => d l.succ) ≤ exp ((2 + p) ^ (max m m₀ + 1)) := by
      refine (q20 ε hε _).trans (exp_le_exp.mpr ?_)
      linarith
    have hM1 : 1 ≤ exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)) := one_le_exp (by positivity)
    have hMb : exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)) ^ (d 0) ≤ exp ((2 + p) ^ (max m m₀ + 1)) := by
      rw [← exp_nat_mul]
      refine exp_le_exp.mpr ?_
      linarith
    have hax_step : ∀ f J : ZMod N → ℝ, (∀ x, f x ∈ Icc 0 (exp ((2 + p) ^ (max m m₀ + 1)))) →
        (∀ x, J x ∈ Icc 0 (exp ((2 + p) ^ (max m m₀ + 1)))) →
        (∀ v, T N (k - 2 - i) (((2 + p) ^ (max m m₀ + 1) + 2) ^ C) v →
          (𝔼 x, (f x - (1 + ε) ^ q1 i (fun l => d l.succ)) * v x)
            ≤ exp (-((2 + p) ^ (max m m₀ + 1) + 2) ^ C)) →
        ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ exp (-(2 + p) ^ (max m m₀ + 1)) * N ∧ ∀ y ∉ E, ∀ v,
          T N (k - 2 - i - 1) ((2 + p) ^ (max m m₀ + 1)) v →
          (𝔼 x, (f (x + y) - (1 + ε) * (1 + ε) ^ q1 i (fun l => d l.succ)) * J x * v x)
            ≤ exp (-(2 + p) ^ (max m m₀ + 1)) := by
      intro f J hf hJ hcm
      obtain ⟨E, hEc, hE⟩ := hc N ((2 + p) ^ (max m m₀ + 1)) hP2 z4 hNP f J _ hf hJ ⟨hg1, hgle⟩ hcm
      refine ⟨E.image (fun h => -h), ?_, q16 _ f J _ _ E hE⟩
      exact le_trans (by exact_mod_cast card_image_le) hEc
    have hax := q17 (T N (k - 2 - i) (((2 + p) ^ (max m m₀ + 1) + 2) ^ C))
      (T N (k - 2 - i - 1) ((2 + p) ^ (max m m₀ + 1))) ε ((1 + ε) ^ q1 i (fun l => d l.succ))
      (exp (-(2 + p) ^ (max m m₀ + 1))) (exp (-((2 + p) ^ (max m m₀ + 1) + 2) ^ C))
      (exp ((2 + p) ^ (max m m₀ + 1))) hε.1.le hg1 (exp_pos _).le hax_step
      (exp (-(2 + p) ^ (max m m₀ + 1))) (exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ))) hM1 (d 0)
      (fun b0 => q3 F i (fun l => d l.succ) (fun b' => e (Fin.cons (α := fun l => Fin (d l)) b0 b')))
      hMb (fun b0 ω x => ⟨q6 F (fun x => (hF x).1) _ _ _ _ _, q7 F p (by linarith) hF _ _ _ _ _⟩)
      z3
    have hgrid : q3 F (i + 1) d e = fun z =>
        (fun (q : (Fin (d 0) → ZMod N) × ((l : Fin i) → Fin (d l.succ) → ZMod N)) x =>
          ∏ b0, q3 F i (fun l => d l.succ) (fun b' => e (Fin.cons (α := fun l => Fin (d l)) b0 b')) q.2
            (x + q.1 b0)) ((Fin.consEquiv (fun l => Fin (d l) → ZMod N)).symm z) := by
      funext z x
      conv_lhs => rw [← Fin.cons_self_tail z]
      rw [q5]
      rfl
    have z9 := hax.equiv (Fin.consEquiv (fun l => Fin (d l) → ZMod N)).symm
    rw [← hgrid] at z9
    have hs : k - 2 - (i + 1) = k - 2 - i - 1 := by omega
    have z6 : ((1 + ε) * (1 + ε) ^ q1 i (fun l => d l.succ)) ^ (d 0) = (1 + ε) ^ q1 (i + 1) d := by
      rw [← pow_succ', ← pow_mul, q1]
      congr 1
      ring
    have hexpo : ((q1 (i + 1) d : ℕ) : ℝ)
        = (1 + ((q1 i (fun l => d l.succ) : ℕ) : ℝ)) * (d 0 : ℝ) := by
      rw [q1]; push_cast; ring
    rw [hs, ← z6]
    refine z9.mono ?_ ?_ ?_
    · intro v hv
      exact z2 N _ _ _ v (by linarith) hv
    · refine q21 (s := (d 0 : ℝ)) (t := ((q1 (i + 1) d : ℕ) : ℝ)) ?_
        (pow_nonneg (mul_nonneg (by linarith [hε.1]) (by linarith)) _) ?_ ?_
      · linarith [add_one_le_exp (d 0 : ℝ)]
      · rw [z6]; exact q20 ε hε _
      · rw [hexpo]; linarith
    · have h := q21 (u := 2 * (d 0 : ℝ)) (w := 1) (s := 2 * (d 0 : ℝ)) (t := 0)
        (r := (2 + p) ^ (max m m₀ + 1)) (q := (2 + p) ^ m)
        (by linarith [add_one_le_exp (2 * (d 0 : ℝ))]) (by norm_num) (by simp)
        (by linarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d 0 : ℝ))])
      linarith

lemma q25 (ε : ℝ) (hε : ε ∈ Ioo (0:ℝ) 1) (k a n P : ℕ) (z7 : a * n ≤ k * P) (L : ℕ) (p Q R X : ℝ)
    (hR : R + L + 2 ≤ X) (hn : (1:ℝ) ≤ n) (hRad : (a:ℝ) * n + 2 * n ≤ R) (hRp : (n:ℝ) + p * (Q * n) ≤ R) :
    ((1+ε)^a + exp (-X))^n + (n:ℝ) * exp (-X) * (exp (p * Q))^n ≤ ((1+ε)^k)^P + exp (-(L:ℝ)) := by
  have hε1 : (1:ℝ) ≤ 1 + ε := by linarith [hε.1]
  have hg1 : (1:ℝ) ≤ (1+ε)^a := one_le_pow₀ hε1
  have hδ0 : 0 ≤ exp (-X) := (exp_pos _).le
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have han : (0:ℝ) ≤ (a:ℝ) * n := mul_nonneg ha0 (by linarith)
  have hX0 : 0 ≤ X := by linarith
  have h1 := q19 ((1+ε)^a) (exp (-X)) hg1 hδ0 n
  have hgk : ((1+ε)^a)^n ≤ ((1+ε)^k)^P := by
    rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ hε1 z7
  have he2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hδ1 : exp (-X) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hgd : (1+ε)^a + exp (-X) ≤ exp ((a:ℝ) + 1) := by
    have h2 := q20 ε hε a
    have h3 : (1:ℝ) ≤ exp a := one_le_exp ha0
    rw [exp_add]; nlinarith
  have hgdn : ((1+ε)^a + exp (-X))^n ≤ exp ((n:ℝ) * ((a:ℝ) + 1)) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) hgd n
  have hA : (n:ℝ) * ((1+ε)^a + exp (-X))^n * exp (-X) ≤ exp (-((L:ℝ) + 1)) :=
    q21 (s := (n:ℝ)) (by linarith [add_one_le_exp (n:ℝ)])
      (pow_nonneg (by linarith) n) hgdn (by linarith)
  have hB : (n:ℝ) * (exp (p * Q))^n * exp (-X) ≤ exp (-((L:ℝ) + 1)) :=
    q21 (s := (n:ℝ)) (t := (n:ℝ) * (p * Q)) (by linarith [add_one_le_exp (n:ℝ)])
      (by positivity) (le_of_eq (exp_nat_mul _ _).symm) (by linarith)
  have hLL : 2 * exp (-((L:ℝ) + 1)) ≤ exp (-(L:ℝ)) := by
    have h5 : exp (-((L:ℝ) + 1)) = exp (-(L:ℝ)) * exp (-1) := by rw [← exp_add]; ring_nf
    have h6 : exp (-1 : ℝ) * exp 1 = 1 := by rw [← exp_add]; simp
    have h7 : 0 < exp (-1 : ℝ) := exp_pos _
    have h8 : exp (-1 : ℝ) ≤ 1 / 2 := by nlinarith
    rw [h5]; nlinarith [exp_pos (-(L:ℝ))]
  linarith

theorem box_count :
 ∀ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
  ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
  cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
  T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) →
 ∀ k : ℕ, 4 ≤ k → ∀ ε ∈ Ioo (0:ℝ) 1, ∀ B ≥ (1:ℝ), ∀ L : ℕ, 2 ≤ L → ∃ D : ℕ,
 ∀ p ≥ (2:ℝ), ∀ (N : ℕ) [NeZero N], Odd N → exp ((2+p)^D) ≤ N → ∀ F : ZMod N → ℝ,
 (∀ x, F x ∈ Icc 0 (exp p)) → (∀ b : Bool, cmp N (k-2) ((2+p)^D) (fun x => if b then F x else 1) (1+ε)) →
 ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
          ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
           ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ))
    := by
  intro T
  dsimp only
  rintro ⟨hone, z2, z1⟩ k hk ε hε B hB L hL
  obtain ⟨m₀, hm₀⟩ := q22 k B hB L
  have hlev := q24 T z2 z1 k ε hε B hB L m₀ hm₀
  choose D₀ hD₀ using hlev
  refine ⟨(range k).sup (fun i => D₀ i m₀), ?_⟩
  intro p hp N _ z4 hN F hF z5 j hj1 hjk d hd e
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hik : i ≤ k - 2 := by omega
  have hDi : D₀ i m₀ ≤ (range k).sup (fun i => D₀ i m₀) :=
    le_sup (f := fun i => D₀ i m₀) (mem_range.mpr (by omega))
  obtain ⟨R, hR, hd0, hRa, hRad, hRp⟩ := q23 k B hB L m₀ hm₀ p hp i (by omega) d hd
  have ha0 : (0:ℝ) ≤ ((q1 i (fun l => d l.succ) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL0 : (0:ℝ) ≤ (L:ℝ) := Nat.cast_nonneg _
  have hX2 : (2:ℝ) ≤ (2+p)^m₀ := by linarith
  have hone' : T N (k-2-i) ((2+p)^m₀) (fun _ => 1) := hone N (k-2-i) ((2+p)^m₀) hX2
  obtain ⟨H, hHdef⟩ : ∃ H : Fin (d 0) → ((l : Fin i) → Fin (d l.succ) → ZMod N) → ZMod N → ℝ,
      H = fun b0 => q3 F i (fun l => d l.succ) (fun b' => e (Fin.cons (α := fun l => Fin (d l)) b0 b')) :=
    ⟨_, rfl⟩
  have z3 : ∀ b0 : Fin (d 0), q15 (T N (k-2-i) ((2+p)^m₀)) ((1+ε)^q1 i (fun l => d l.succ))
      (exp (-(2+p)^m₀)) (exp (-(2+p)^m₀)) (H b0) := by
    intro b0; rw [hHdef]
    exact hD₀ i m₀ _ hDi hik p hp N z4 hN F hF z5 (fun l => d l.succ) (fun l => hd l.succ) _
  have hH0 : ∀ b0 ω x, 0 ≤ H b0 ω x := by
    intro b0 ω x; rw [hHdef]; exact q6 F (fun x => (hF x).1) _ _ _ _ _
  have hHM : ∀ b0 ω x, H b0 ω x ≤ exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)) := by
    intro b0 ω x; rw [hHdef]; exact q7 F p (by linarith) hF _ _ _ _ _
  have hcount : (𝔼 z : (l : Fin (i+1)) → Fin (d l) → ZMod N,
        ∏ b : (l : Fin (i+1)) → Fin (d l), if e b then F (∑ l, z l (b l)) else 1)
      = 𝔼 ω : (l : Fin i) → Fin (d l.succ) → ZMod N, ∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x := by
    have h1 : ∀ z : (l : Fin (i+1)) → Fin (d l) → ZMod N,
        (∏ b : (l : Fin (i+1)) → Fin (d l), if e b then F (∑ l, z l (b l)) else 1)
          = q3 F (i+1) d e z 0 := by
      intro z; simp [q3]
    simp only [h1]
    rw [← Fintype.expect_equiv (Fin.consEquiv (fun l => Fin (d l) → ZMod N))
      (fun q => ∏ b0 : Fin (d 0), H b0 q.2 (q.1 b0)) (fun z => q3 F (i+1) d e z 0) (fun q => by
        have hq : (Fin.consEquiv (fun l => Fin (d l) → ZMod N)) q
            = Fin.cons (α := fun l => Fin (d l) → ZMod N) q.1 q.2 := rfl
        rw [hq, q5, hHdef]; simp)]
    rw [← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl (fun ω _ => ?_)
    exact q18 (d 0) (fun b0 x => H b0 ω x)
  rw [hcount]
  choose bad hbad hgood using z3
  have hE0 : ∀ b0 ω, 0 ≤ 𝔼 x, H b0 ω x := fun b0 ω => expect_nonneg (fun x _ => hH0 b0 ω x)
  have hEM : ∀ b0 ω, (𝔼 x, H b0 ω x) ≤ exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)) :=
    fun b0 ω => expect_le univ_nonempty (fun x _ => hHM b0 ω x)
  have hgoodE : ∀ b0 ω, ¬ bad b0 ω →
      (𝔼 x, H b0 ω x) ≤ (1+ε)^q1 i (fun l => d l.succ) + exp (-(2+p)^m₀) := by
    intro b0 ω hb
    have h := hgood b0 ω hb (fun _ => 1) hone'
    simp only [mul_one] at h
    rw [expect_sub_distrib, Fintype.expect_const] at h
    linarith
  have hg1 : (1:ℝ) ≤ (1+ε)^q1 i (fun l => d l.succ) := one_le_pow₀ (by linarith [hε.1])
  have hMp : 0 ≤ (exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)))^(d 0) := by positivity
  have hpt : ∀ ω, (∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x)
      ≤ ((1+ε)^q1 i (fun l => d l.succ) + exp (-(2+p)^m₀))^(d 0)
        + (∑ b0 : Fin (d 0), q8 (bad b0 ω)) * (exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)))^(d 0) := by
    intro ω
    have hsum0 : 0 ≤ ∑ b0 : Fin (d 0), q8 (bad b0 ω) := sum_nonneg (fun _ _ => q11 _)
    have hgδ : 0 ≤ ((1+ε)^q1 i (fun l => d l.succ) + exp (-(2+p)^m₀))^(d 0) :=
      pow_nonneg (by linarith [exp_pos (-(2+p)^m₀)]) _
    by_cases hex : ∃ b1, bad b1 ω
    · obtain ⟨b1, hb1⟩ := hex
      have h1 : (1:ℝ) ≤ ∑ b0 : Fin (d 0), q8 (bad b0 ω) := by
        have := single_le_sum (f := fun b0 => q8 (bad b0 ω)) (fun b0 _ => q11 _)
          (mem_univ b1)
        rwa [q9 hb1] at this
      have h2 : (∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x)
          ≤ (exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)))^(d 0) := by
        calc (∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x)
            ≤ ∏ _b0 : Fin (d 0), exp (p * ((∏ l : Fin i, d l.succ : ℕ) : ℝ)) :=
              prod_le_prod (fun b0 _ => hE0 b0 ω) (fun b0 _ => hEM b0 ω)
          _ = _ := by simp
      nlinarith
    · have h2 : (∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x)
          ≤ ((1+ε)^q1 i (fun l => d l.succ) + exp (-(2+p)^m₀))^(d 0) := by
        calc (∏ b0 : Fin (d 0), 𝔼 x, H b0 ω x)
            ≤ ∏ _b0 : Fin (d 0), ((1+ε)^q1 i (fun l => d l.succ) + exp (-(2+p)^m₀)) :=
              prod_le_prod (fun b0 _ => hE0 b0 ω)
                (fun b0 _ => hgoodE b0 ω (fun hb => hex ⟨b0, hb⟩))
          _ = _ := by simp
      nlinarith [mul_nonneg hsum0 hMp]
  refine le_trans (expect_le_expect (fun ω _ => hpt ω)) ?_
  rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, expect_sum_comm]
  have hsum : (∑ b0 : Fin (d 0), 𝔼 ω, q8 (bad b0 ω)) ≤ (d 0 : ℝ) * exp (-(2+p)^m₀) := by
    calc (∑ b0 : Fin (d 0), 𝔼 ω, q8 (bad b0 ω))
        ≤ ∑ _b0 : Fin (d 0), exp (-(2+p)^m₀) := sum_le_sum (fun b0 _ => hbad b0)
      _ = _ := by simp
  have z7 : q1 i (fun l => d l.succ) * d 0 ≤ k * ∏ l, d l := by
    have h := q2 i (fun l => d l.succ) (fun l => (hd l.succ).1)
    rw [Fin.prod_univ_succ]
    calc q1 i (fun l => d l.succ) * d 0 ≤ ((i+1) * ∏ l : Fin i, d l.succ) * d 0 :=
          Nat.mul_le_mul_right _ h
      _ = (i+1) * (d 0 * ∏ l : Fin i, d l.succ) := by ring
      _ ≤ k * (d 0 * ∏ l : Fin i, d l.succ) := Nat.mul_le_mul_right _ (by omega)
  have hfin := q25 ε hε k (q1 i (fun l => d l.succ)) (d 0) (∏ l, d l) z7 L p
    ((∏ l : Fin i, d l.succ : ℕ) : ℝ) R ((2+p)^m₀) hR hd0 hRad hRp
  linarith [mul_le_mul_of_nonneg_right hsum hMp]

end E142Box

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R2_H1_R1.H2 :=
  E142Box.box_count
