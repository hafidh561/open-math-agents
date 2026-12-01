import OMAStatements.S_oeis_a283271
import Mathlib

-- Adapted from the merged A023873 proof, PR #43819.
namespace OMA.S_oeis_a023873

open Polynomial

/-- The base for the k-th factor, up to degree n. For positive m the
geometric sum agrees with the inverse of 1-X^k through that degree.
For negative m the base is 1-X^k itself. -/
noncomputable def factorBase (m : ℤ) (n k : ℕ) : Polynomial ℤ :=
  if 0 ≤ m then ∑ j ∈ Finset.range (n + 1), X ^ (k * j)
  else 1 - X ^ k

/-- Factors with k > n have no effect on the requested coefficient.
The absolute exponent is |m| * n * k^4, including when m is zero. -/
noncomputable def u (m : ℤ) (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 n, (factorBase m n k) ^ (m.natAbs * n * k ^ 4)).coeff n


end OMA.S_oeis_a023873


-- Problem: Peter Bala's supercongruence for OEIS A023873
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a023873.main)
-- Source: merged A023873 proof, PR #43819.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A023873

open Finset PowerSeries
noncomputable section

abbrev Series := PowerSeries ℚ

def euler (S : Series) : Series := X * derivative ℚ S

theorem q19 (S : Series) (k : ℕ) :
    coeff k (euler S) = k * coeff k S := by
  cases k with
  | zero => simp [euler, coeff_zero_eq_constantCoeff]
  | succ k => simp [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]

theorem q29 (B U : Series) :
    euler (B*U) = euler B * U + B * euler U := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

theorem q33 (B V U : Series) (t : ℚ) (n : ℕ)
    (hd : euler B = C t * V * B) :
    coeff n (B * euler U) =
      n * coeff n (B*U) - t * coeff n (B*V*U) := by
  have h := congrArg (coeff n) (q29 B U)
  rw [q19, hd, show C t * V * B * U = C t * (B*V*U) by ring,
    map_add, coeff_C_mul] at h
  linarith

def good (p d : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ)⁻¹ ^ d

def q5 (p d : ℕ) (S : Series) : Prop := ∀ k, good p d (coeff k S)

variable {p : ℕ} [hp : Fact p.Prime]

theorem q76 {d : ℕ} {x y : ℚ} (hx : good p d x) (hy : good p d y) :
    good p d (x+y) := padicNorm.nonarchimedean.trans (max_le hx hy)

theorem q95 {d : ℕ} {x y : ℚ} (hx : good p d x) (hy : good p d y) :
    good p d (x-y) := padicNorm.sub.trans (max_le hx hy)

theorem q17 {a b : ℕ} {x y : ℚ} (hx : good p a x) (hy : good p b y) :
    good p (a+b) (x*y) := by
  unfold good at *
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)

theorem q46 {d : ℕ} {z : ℤ} :
    good p d z ↔ (p : ℤ)^d ∣ z := by
  simpa [good, zpow_neg, inv_pow] using
    (padicNorm.dvd_iff_norm_le (p := p) (n := d) (z := z)).symm

theorem q55 {a b : ℕ} {A B : Series} (ha : q5 p a A) (hb : q5 p b B) :
    q5 p (a+b) (A*B) := by
  intro k
  rw [coeff_mul]
  exact padicNorm.sum_le' (fun i _ => q17 (ha i.1) (hb i.2)) (by positivity)

theorem q23 {A B : Series} (ha : q5 p 0 A) (hb : q5 p 0 B) :
    q5 p 0 (A*B) := q55 ha hb

theorem q71 {A : Series} (ha : q5 p 0 A) (k : ℕ) :
    q5 p 0 (A^k) := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, coeff_one, good]
    split <;> simp
  | succ k ih => simpa [pow_succ] using q23 ih ha

theorem q25 {B V U : Series} {t : ℚ} {n r : ℕ}
    (hb : q5 p 0 B) (hv : q5 p 0 V) (hu : q5 p 0 U)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B) :
    good p r (coeff n (B * euler U)) := by
  rw [q33 B V U t n hd]
  apply q95
  · simpa using q17 hn (q23 hb hu n)
  · simpa using q17 ht (q23 (q23 hb hv) hu n)

theorem q36 {B V H G J K : Series} {t : ℚ} {n r : ℕ}
    (hb : q5 p 0 B) (hv : q5 p 0 V) (hj : q5 p 0 J) (hk : q5 p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B)
    (hH : euler G = H) (hG : euler J = G)
    (hK : euler K = C (1/2 : ℚ) * H^2 - V*G) :
    good p (3*r) (t * coeff n (B*H) + t^2 / 2 * coeff n (B*H^2)) := by
  have h1 := q33 B V G t n hd
  rw [hH] at h1
  have h2 := q25 hb hv hj hn ht hd
  rw [hG] at h2
  have h3 := q25 hb hv hk hn ht hd
  have hid : B * euler K = C (1/2 : ℚ) * (B*H^2) - B*V*G := by rw [hK]; ring
  rw [hid, map_sub, coeff_C_mul] at h3
  have h4 := q76 (q17 (q17 ht hn) h2) (q17 (q17 ht ht) h3)
  rw [show r+r+r = 3*r by omega] at h4
  convert h4 using 1
  rw [h1]
  ring

theorem q56 {p j r : ℕ} [Fact p.Prime]
    (hp7 : 7 ≤ p) (hj : 3 ≤ j) (hr : 0 < r) :
    3*r + padicValNat p j.factorial ≤ j*r := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := j) (by omega)
  have h6 : 6 * padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have hsmall : padicValNat p j.factorial ≤ j-3 := by omega
  have hh := Nat.mul_le_mul_left (j-3) (show 1 ≤ r by omega)
  have heq : j*r = 3*r + (j-3)*r := by rw [← Nat.add_mul]; congr 1; omega
  omega


theorem q96 {r : ℕ} {t : ℚ} (ht : good p r t) (j : ℕ) :
    good p (j*r) (t^j) := by
  induction j with
  | zero => simp [good]
  | succ j ih => simpa [Nat.succ_mul, pow_succ] using q17 ih ht

theorem q61 {j r : ℕ} {t : ℚ} (hp7 : 7 ≤ p) (hr : 0 < r)
    (hj : 3 ≤ j) (ht : good p r t) : good p (3*r) (t^j / j.factorial) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_le
  have hle := q56 hp7 hj hr
  have hf : padicNorm p (j.factorial : ℚ) = (p : ℚ)⁻¹ ^ (padicValNat p j.factorial) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast Nat.factorial_ne_zero j),
      padicValRat.of_nat, zpow_neg, zpow_natCast, inv_pow]
  unfold good
  rw [padicNorm.div, hf, div_le_iff₀ (by positivity), ← pow_add]
  exact (q96 ht j).trans (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hp1) hle)

theorem q62 {d : ℕ} {F H : Series} (hF : q5 p d F)
    (hH : q5 p 0 H) (hs : HasSubst H) : q5 p d (F.subst H) := by
  intro k
  rw [coeff_subst' hs]
  classical
  let f := fun j : ℕ => coeff j F • coeff k (H^j)
  have hfin : f.HasFiniteSupport := coeff_subst_finite' hs F k
  change good p d (∑ᶠ j, f j)
  rw [finsum_eq_sum_of_support_subset f (s := hfin.toFinset) (fun _ h => hfin.mem_toFinset.mpr h)]
  apply padicNorm.sum_le' _ (by positivity)
  intro j _
  simpa only [f, good, smul_eq_mul, add_zero] using (q17 (hF j) (q71 hH j k))

def q16 (t : ℚ) : Series := mk fun j => t^j / j.factorial

def q21 (t : ℚ) (H : Series) : Series := 1 + C t * H + C (t^2/2) * H^2

theorem q63 {r : ℕ} {t : ℚ} (hp7 : 7 ≤ p) (hr : 0 < r) (ht : good p r t) :
    q5 p (3*r) (q16 t - q21 t X) := by
  intro j
  simp only [q16, q21, map_sub, map_add, coeff_mk, coeff_C_mul, coeff_one]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · norm_num [good, coeff_X_pow, coeff_X, Nat.factorial, pow_succ]
  · simpa [coeff_X, coeff_X_pow, Nat.succ_eq_add_one] using
      q61 (t := t) hp7 hr (j := j+3) (by omega) ht

theorem q51 (H : Series) (hs : HasSubst H) (t : ℚ) :
    (q21 t X).subst H = q21 t H := by
  simp only [q21, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C]
  have h1 : subst H (1 : Series) = (1 : Series) := by rw [← coe_substAlgHom hs, map_one]
  rw [h1]
  rfl

theorem q35 {B V H G J K : Series} {t : ℚ} {n r : ℕ}
    (hp7 : 7 ≤ p) (hr : 0 < r) (hs : HasSubst H)
    (hb : q5 p 0 B) (hv : q5 p 0 V) (hh : q5 p 0 H)
    (hj : q5 p 0 J) (hk : q5 p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : euler B = C t * V * B)
    (hH : euler G = H) (hG : euler J = G)
    (hK : euler K = C (1/2 : ℚ) * H^2 - V*G) :
    good p (3*r) (coeff n (B * ((q16 t).subst H)) - coeff n B) := by
  have hrem := q62 (q63 hp7 hr ht) hh hs
  rw [subst_sub hs, q51 H hs] at hrem
  have h := q55 hb hrem n
  rw [zero_add, mul_sub, map_sub] at h
  have hq := q36 hb hv hj hk hn ht hd hH hG hK
  have heq : B * q21 t H = B + C t * (B*H) + C (t^2/2) * (B*H^2) := by
    unfold q21
    ring
  rw [heq, map_add, map_add, coeff_C_mul, coeff_C_mul] at h
  convert q76 h hq using 1
  ring


def q4 (f : ℕ → ℕ → ℚ) : Series :=
  mk fun k => ∑ x ∈ k.divisorsAntidiagonal, f x.1 x.2

theorem q7 (f : ℕ → ℕ → ℚ) : constantCoeff (q4 f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [q4]

theorem q24 (f : ℕ → ℕ → ℚ) :
    euler (q4 f) = q4 (fun a b => (a:ℚ)*b*f a b) := by
  ext k
  rw [q19]
  simp only [q4, coeff_mk, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1, Nat.cast_mul]

def q10 (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^4 / b
def q15 (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^3 / (b:ℚ)^2
def q38 (p a b : ℕ) : ℚ := if p ∣ b then 0 else (a:ℚ)^2 / (b:ℚ)^3
def q11 (p a b : ℕ) : ℚ := if p ∣ b then (a:ℚ)^5 else 0

theorem q100 (p : ℕ) : euler (q4 (q15 p)) = q4 (q10 p) := by
  rw [q24]
  congr 1
  funext a b
  by_cases h : p ∣ b
  · simp [q10,q15,h]
  · have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (fun h0 : b=0 => h (h0 ▸ dvd_zero p))
    simp only [q15,q10,if_neg h]
    field_simp

theorem q101 (p : ℕ) : euler (q4 (q38 p)) = q4 (q15 p) := by
  rw [q24]
  congr 1
  funext a b
  by_cases h : p ∣ b
  · simp [q38,q15,h]
  · have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (fun h0 : b=0 => h (h0 ▸ dvd_zero p))
    simp only [q38,q15,if_neg h]
    field_simp

theorem q27 {f : ℕ → ℕ → ℚ} (hf : ∀ a b, good p 0 (f a b)) :
    q5 p 0 (q4 f) := by
  intro k
  rw [q4, coeff_mk]
  exact padicNorm.sum_le' (fun i _ => hf i.1 i.2) (by positivity)

theorem q42 (a b i j : ℕ) (hb : ¬p ∣ b) :
    good p 0 ((a:ℚ)^i / (b:ℚ)^j) := by
  have hpb : ¬p ∣ b^j := fun h => hb (hp.out.dvd_of_dvd_pow h)
  have h := (padicNorm.nat_eq_one_iff (p := p) _).mpr hpb
  simpa only [good, pow_zero, ← Nat.cast_pow, padicNorm.div, h, div_one] using
    (show padicNorm p ((a:ℚ)^i / (b:ℚ)^j) ≤ 1 by
      rw [← Nat.cast_pow, ← Nat.cast_pow, padicNorm.div, h, div_one]
      exact padicNorm.of_nat _)

theorem q90 : q5 p 0 (q4 (q10 p)) := by
  apply q27
  intro a b
  by_cases hb : p ∣ b
  · simp [q10, hb, good]
  · simpa [q10, hb] using q42 (p := p) a b 4 1 hb

theorem q91 : q5 p 0 (q4 (q38 p)) := by
  apply q27
  intro a b
  by_cases hb : p ∣ b
  · simp [q38, hb, good]
  · simpa [q38, hb] using q42 (p := p) a b 2 3 hb

theorem q92 : q5 p 0 (q4 (q11 p)) := by
  apply q27
  intro a b
  by_cases hb : p ∣ b
  · simp only [q11, if_pos hb, good, pow_zero, ← Nat.cast_pow]
    exact padicNorm.of_nat _
  · simp [q11, hb, good]


def q3 (t : ℚ) (F : Series) : Series := (q16 t).subst F

theorem q52 (t : ℚ) :
    derivative ℚ (q16 t) = C t * q16 t := by
  ext k
  rw [coeff_derivative, coeff_C_mul]
  simp only [q16, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  field_simp

theorem q13 (t : ℚ) {F : Series} (hs : HasSubst F) :
    euler (q3 t F) = C t * euler F * q3 t F := by
  unfold euler q3
  rw [derivative_subst hs, q52, subst_mul hs, subst_C]
  change X * (C t * _ * _) = _
  ring

theorem q12 (t : ℚ) {F : Series} (hf : constantCoeff F = 0) :
    constantCoeff (q3 t F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,q3,coeff_subst' (.of_constantCoeff_zero' hf),
    finsum_eq_single _ 0]
  · simp [q16,coeff_mk,coeff_one]
  · intro j hj
    simp [coeff_zero_eq_constantCoeff, hf, zero_pow hj]

def agrees (l : ℕ) (A B : Series) : Prop := ∀ k ≤ l, coeff k A = coeff k B

theorem q44 {l : ℕ} {A B U V : Series} (h1 : agrees l A B) (h2 : agrees l U V) :
    agrees l (A*U) (B*V) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro i hi
  have he := mem_antidiagonal.mp hi
  rw [h1 i.1 (by omega), h2 i.2 (by omega)]

theorem q22 {l : ℕ} {A B U V : Series}
    (ha : euler A = U*A) (hb : euler B = V*B)
    (h0 : constantCoeff A = constantCoeff B) (hu : constantCoeff U = 0)
    (hUV : agrees l U V) : agrees l A B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases eq_or_ne k 0 with rfl | hpos
    · simpa only [coeff_zero_eq_constantCoeff] using h0
    have h1 := congrArg (coeff k) ha
    have h2 := congrArg (coeff k) hb
    rw [q19,coeff_mul] at h1 h2
    have he : (∑ i ∈ antidiagonal k, coeff i.1 U * coeff i.2 A) =
        ∑ i ∈ antidiagonal k, coeff i.1 V * coeff i.2 B := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_antidiagonal.mp hi
      rw [← hUV i.1 (by omega)]
      by_cases hz : i.1 = 0
      · simp [hz, coeff_zero_eq_constantCoeff, hu]
      · rw [ih i.2 (by omega) (by omega)]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos) (h1.trans (he.trans h2.symm))

theorem q57 (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ → ℚ) :
    (q4 f).subst (X^p : Series) =
      q4 (fun a b => if p ∣ b then f a (b/p) else 0) := by
  ext k
  rw [coeff_subst_X_pow hp.ne']
  simp only [q4, coeff_mk, Algebra.algebraMap_self_apply, ← sum_filter]
  by_cases hpk : p ∣ k
  · obtain ⟨w, rfl⟩ := hpk
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp]
    apply sum_nbij' (fun i => (i.1,p*i.2)) (fun i => (i.1,i.2/p))
    · intro i hi
      obtain ⟨h, hw⟩ := Nat.mem_divisorsAntidiagonal.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp; rw [← h]; ring,
        Nat.mul_ne_zero hp.ne' hw⟩, dvd_mul_right ..⟩
    · intro i hi
      obtain ⟨h,hd⟩ := mem_filter.mp hi
      obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
      obtain ⟨v, hv⟩ := hd
      rw [hv] at he ⊢
      rw [Nat.mul_div_cancel_left _ hp]
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by aesop⟩
      apply Nat.eq_of_mul_eq_mul_left hp
      simpa [mul_left_comm] using he
    · intro i _
      simp [hp]
    · intro i hi
      exact Prod.ext rfl (Nat.mul_div_cancel' (mem_filter.mp hi).2)
    · intro i _
      simp [hp]
  · rw [if_neg hpk, sum_eq_zero]
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact (hpk ((Nat.mem_divisorsAntidiagonal.mp ha).1 ▸ dvd_mul_of_dvd_right hb i.1)).elim


def q2 : Series := q4 (fun a b => (a:ℚ)^4 / b)

theorem q18 : euler q2 = q4 (fun a _ => (a:ℚ)^5) := by
  rw [q2,q24]
  ext k
  simp only [q4, coeff_mk]
  apply sum_congr rfl
  intro i hi
  have hh := Nat.mem_divisorsAntidiagonal.mp hi
  have hb : (i.2:ℚ) ≠ 0 := by exact_mod_cast (fun h => hh.2 (by simp [← hh.1,h]))
  field_simp

def q6 (a : ℕ) : Series := (mk (1 : ℕ → ℚ)).subst (X^a : Series)

theorem q26 {a : ℕ} (ha : 0 < a) : q6 a * (1-X^a) = 1 := by
  let h := HasSubst.X_pow (R := ℚ) ha.ne'
  have hg := congrArg (substAlgHom (R := ℚ) (S := ℚ) h)
    (mk_one_mul_one_sub_eq_one (S := ℚ))
  simpa only [map_mul, map_sub, map_one, coe_substAlgHom, subst_X h, q6] using hg

theorem q32 {a : ℕ} (ha : 0 < a) (k : ℕ) :
    coeff k (q6 a) = if a ∣ k then 1 else 0 := by
  simp [q6,coeff_subst_X_pow ha.ne',coeff_mk]

theorem q58 (a : ℕ) : euler (X^a) = C (a:ℚ) * X^a := by
  ext k
  rw [q19,coeff_C_mul,coeff_X_pow]
  split_ifs with h
  · simp [h]
  · simp

theorem q34 (a : ℕ) : euler (1-X^a) = -(C (a:ℚ) * X^a) := by
  rw [← q58]
  simp [euler,mul_neg]

theorem q83 {a : ℕ} (ha : 0 < a) :
    q6 a * X^a = q6 a - 1 := by
  linear_combination -q26 ha

theorem q84 {a : ℕ} (ha : 0 < a) :
    euler (q6 a) = C (a:ℚ) * (q6 a-1) * q6 a := by
  have h := congrArg euler (q26 ha)
  rw [q29,q34] at h
  have hz : euler (1 : Series) = 0 := by simp [euler]
  rw [hz] at h
  have h' : euler (q6 a) * (1-X^a) = C (a:ℚ)*q6 a*X^a := by
    linear_combination h
  calc euler (q6 a) = euler (q6 a) * (1-X^a) * q6 a := by
         rw [mul_assoc, mul_comm (1-X^a), q26 ha, mul_one]
       _ = _ := by rw [h', mul_assoc (C (a:ℚ)), q83 ha]

def q8 (m : ℤ) (a : ℕ) : Series := if 0 ≤ m then q6 a else 1-X^a

def q9 (m : ℤ) (n : ℕ) (s : Finset ℕ) : Series :=
  ∏ a ∈ s, (q8 m a)^(m.natAbs*n*a^4)

def q14 (a : ℕ) : Series := C ((a:ℚ)^5) * (q6 a-1)

theorem q43 {S W : Series} (h : euler S = W*S) (e : ℕ) :
    euler (S^e) = C (e:ℚ) * W * S^e := by
  induction e with
  | zero => simp [euler]
  | succ e ih =>
    rw [pow_succ,q29,ih,h,Nat.cast_succ,map_add,map_one]
    ring

theorem q72 (m : ℤ) (n a : ℕ) (ha : 0 < a) :
    euler ((q8 m a)^(m.natAbs*n*a^4)) =
      C ((m:ℚ)*n) * q14 a * (q8 m a)^(m.natAbs*n*a^4) := by
  let A := C (a:ℚ) * (q6 a-1)
  have hsign : euler (q8 m a) =
      (if 0 ≤ m then A else -A) * q8 m a := by
    by_cases hm : 0 ≤ m
    · simpa [A,q8,hm] using q84 ha
    · simp only [q8,if_neg hm,q34,A]
      linear_combination (C (a:ℚ)) * (q26 ha)
  rw [q43 hsign]
  unfold q14
  push_cast
  by_cases hm : 0 ≤ m
  · have hma : (m.natAbs:ℚ) = m := by cases m <;> simp_all
    simp only [if_pos hm,A,hma,map_mul,map_pow]
    ring
  · have hma : (m.natAbs:ℚ) = -m := by cases m <;> simp_all
    simp only [if_neg hm,A,hma,map_mul,map_pow,map_neg]
    ring

theorem q64 (m : ℤ) (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    euler (q9 m n s) = (C ((m:ℚ)*n) * ∑ a ∈ s, q14 a) * q9 m n s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q9,euler]
  | @insert a s ha ih =>
    simp only [q9, prod_insert ha, sum_insert ha]
    rw [q29,q72 m n a (hs a (mem_insert_self ..))]
    change _ + _ * euler (q9 m n s) = _
    rw [ih (fun i hi => hs i (mem_insert_of_mem hi))]
    unfold q9
    ring

theorem q45 (l : ℕ) :
    agrees l (∑ a ∈ Icc 1 l, q14 a) (euler q2) := by
  intro k hk
  rw [q18,map_sum,q4,coeff_mk,Nat.sum_divisorsAntidiagonal (fun (i _ : ℕ) => (i:ℚ)^5)]
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.divisors_zero, sum_empty]
    apply sum_eq_zero
    intro a ha
    rw [q14, coeff_C_mul,map_sub,q32 (mem_Icc.mp ha).1,coeff_one]
    simp
  · have sub : k.divisors ⊆ Icc 1 l := by
      intro a ha
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_divisors ha)).trans hk⟩
    symm
    apply sum_subset_zero_on_sdiff sub
    · intro a ha
      have hna : ¬a ∣ k := fun h => (mem_sdiff.mp ha).2 (Nat.mem_divisors.mpr ⟨h,h0⟩)
      rw [q14,coeff_C_mul,map_sub,q32 (mem_Icc.mp (mem_sdiff.mp ha).1).1, coeff_one]
      simp [h0,hna]
    · intro a ha
      rw [q14,coeff_C_mul,map_sub,q32 (Nat.pos_of_mem_divisors ha),coeff_one]
      simp [h0,Nat.dvd_of_mem_divisors ha]


def q30 : Polynomial ℤ →+* Series :=
  (PowerSeries.map (Int.castRingHom ℚ)).comp Polynomial.coeToPowerSeries.ringHom

theorem q89 : q30 Polynomial.X = X := by simp [q30]

theorem q77 (P : Polynomial ℤ) (k : ℕ) : coeff k (q30 P) = (P.coeff k : ℚ) := by
  simp [q30,Polynomial.coeff_coe]

theorem q85 (l a : ℕ) (ha : 0 < a) :
    agrees l (∑ j ∈ range (l+1), (X : Series)^(a*j)) (q6 a) := by
  let S : Series := ∑ j ∈ range (l+1), X^(a*j)
  have h1 : S * (1-X^a) = 1-X^(a*(l+1)) := by
    simpa only [S,pow_mul] using geom_sum_mul_neg ((X:Series)^a) (l+1)
  have h2 : agrees l (S*(1-X^a)) 1 := by
    intro k hk
    rw [h1,map_sub,coeff_X_pow,if_neg,sub_zero]
    have := Nat.le_mul_of_pos_left (l+1) ha
    omega
  have h := q44 h2 (show agrees l (q6 a) (q6 a) from fun _ _ => rfl)
  simpa only [mul_assoc, mul_comm (1-X^a) (q6 a), q26 ha, mul_one,one_mul,S] using h

theorem q65 (m : ℤ) (l a : ℕ) (ha : 0<a) :
    agrees l (q30 (OMA.S_oeis_a023873.factorBase m l a)) (q8 m a) := by
  by_cases hm : 0 ≤ m
  · simpa only [OMA.S_oeis_a023873.factorBase,q8,if_pos hm,map_sum,map_pow,q89] using
      q85 l a ha
  · simp only [OMA.S_oeis_a023873.factorBase,q8,if_neg hm,map_sub,map_one,map_pow,q89]
    exact fun _ _ => rfl

theorem q86 {l : ℕ} {A B : Series} (h : agrees l A B) (e : ℕ) :
    agrees l (A^e) (B^e) := by
  induction e with
  | zero => exact fun _ _ => rfl
  | succ e ih => simpa only [pow_succ] using q44 ih h

def q31 (m : ℤ) (n l : ℕ) (s : Finset ℕ) : Polynomial ℤ :=
  ∏ a ∈ s, (OMA.S_oeis_a023873.factorBase m l a)^(m.natAbs*n*a^4)

theorem q59 (m : ℤ) (n l : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    agrees l (q30 (q31 m n l s)) (q9 m n s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [q31,q9,prod_empty,map_one]; exact fun _ _ => rfl
  | @insert a s ha ih =>
    simp only [q31,q9,prod_insert ha,map_mul,map_pow]
    exact q44 (q86 (q65 m l a (hs a (mem_insert_self ..))) _)
      (ih (fun i hi => hs i (mem_insert_of_mem hi)))

theorem q66 {a : ℕ} (ha : 0<a) : constantCoeff (q6 a) = 1 := by
  simpa only [coeff_zero_eq_constantCoeff, dvd_zero, if_true] using q32 ha 0

theorem q67 (m : ℤ) (n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, 0<a) :
    constantCoeff (q9 m n s) = 1 := by
  rw [q9,map_prod]
  apply prod_eq_one
  intro a ha
  have h := hs a ha
  simp [q8,apply_ite,q66 h,zero_pow h.ne']

theorem q78 (m : ℤ) (n l k : ℕ) (hk : k ≤ l) :
    coeff k (q3 ((m:ℚ)*n) q2) =
      ((q31 m n l (Icc 1 l)).coeff k : ℚ) := by
  let t := (m:ℚ)*n
  let s := Icc 1 l
  have hs (a) (ha : a ∈ s) : 0<a := (mem_Icc.mp ha).1
  have hf : constantCoeff q2 = 0 := q7 _
  have he := q13 t (.of_constantCoeff_zero' hf)
  have hlog : constantCoeff (C t * euler q2) = 0 := by simp [euler]
  have hcon : agrees l (C t * euler q2) (C t * ∑ a ∈ s, q14 a) := by
    intro i hi
    rw [coeff_C_mul,coeff_C_mul,(q45 l i hi).symm]
  have h := q22 he (q64 m n s hs)
    ((q12 t hf).trans (q67 m n s hs).symm) hlog hcon k hk
  exact h.trans (((q59 m n l s hs k hk).symm).trans (q77 _ k))

theorem exp_u (m : ℤ) (n : ℕ) : coeff n (q3 ((m:ℚ)*n) q2) =
    (OMA.S_oeis_a023873.u m n : ℚ) := q78 m n n n le_rfl

theorem q79 (m : ℤ) (n : ℕ) : q5 p 0 (q3 ((m:ℚ)*n) q2) := by
  intro k
  rw [q78 m n k k le_rfl]
  exact q46.mpr (by simp)

theorem q73 (S : Series) {p : ℕ} (hp : 0<p) :
    euler (S.subst (X^p : Series)) = C (p:ℚ)*(euler S).subst (X^p : Series) := by
  ext k
  simp only [q19,coeff_C_mul,coeff_subst_X_pow hp.ne', Algebra.algebraMap_self_apply]
  by_cases h : p ∣ k
  · obtain ⟨w,rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp]
    ring
  · simp [h]

theorem q97 {p : ℕ} (hp : 0<p) :
    (euler q2).subst (X^p : Series) = q4 (q11 p) := by
  rw [q18, q57 p hp]
  rfl

theorem q68 (p : ℕ) :
    euler q2 = euler (q4 (q10 p)) + q4 (q11 p) := by
  rw [q18,q24]
  ext k
  simp only [q4,map_add,coeff_mk,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hb : p ∣ i.2
  · simp [q10,q11,hb]
  · have hb0 : (i.2:ℚ) ≠ 0 := by exact_mod_cast (fun h : i.2=0 => hb (h ▸ dvd_zero p))
    simp only [q10,q11,if_neg hb,add_zero]
    field_simp

theorem q50 (m : ℤ) (M : ℕ) {p : ℕ} (hp : 0 < p) :
    euler ((q3 ((m:ℚ)*M) q2).subst (X^p : Series)) =
      C ((m:ℚ)*(M*p)) * q4 (q11 p) *
        (q3 ((m:ℚ)*M) q2).subst (X^p : Series) := by
  have hs := HasSubst.X_pow (R := ℚ) hp.ne'
  have hf : constantCoeff q2 = 0 := q7 _
  rw [q73 _ hp,q13 _ (.of_constantCoeff_zero' hf),subst_mul hs,
    subst_mul hs,subst_C,q97 hp]
  change C (p:ℚ) * (C ((m:ℚ)*M) * _ * _) = _
  simp only [map_mul]
  ring

theorem q93 (m : ℤ) (M : ℕ) {p : ℕ} (hp : 0<p) :
    q3 ((m:ℚ)*(M*p)) q2 =
      (q3 ((m:ℚ)*M) q2).subst (X^p : Series) *
        q3 ((m:ℚ)*(M*p)) (q4 (q10 p)) := by
  let B := (q3 ((m:ℚ)*M) q2).subst (X^p : Series)
  let t := (m:ℚ)*((M:ℚ)*p)
  let H := q4 (q10 p)
  have hH : constantCoeff H = 0 := q7 _
  have hF : constantCoeff q2 = 0 := q7 _
  have hB : euler B = C t * q4 (q11 p) * B := q50 m M hp
  have hbc : constantCoeff B = 1 := by simp [B,constantCoeff_subst_X_pow hp.ne',q12 _ hF]
  have he : euler (B*q3 t H) = C t * euler q2 * (B*q3 t H) := by
    rw [q29,hB,q13 _ (.of_constantCoeff_zero' hH),q68 p]
    change _ = C t * (euler H + _) * _
    ring
  ext k
  apply q22 (q13 t (.of_constantCoeff_zero' hF)) he _ _ (fun _ _ => rfl) k le_rfl
  · rw [q12 t hF,map_mul,hbc,q12 t hH,one_mul]
  · simp [euler]


theorem level_congruence {M p r : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hr : 0<r)
    (hN : p^r ∣ M*p) (m : ℤ)
    (hprim : ∃ K : Series, q5 p 0 K ∧
      euler K = C (1/2:ℚ)*(q4 (q10 p))^2 -
        q4 (q11 p)*q4 (q15 p)) :
    Int.ModEq ((p:ℤ)^(3*r))
      (OMA.S_oeis_a023873.u m (M*p)) (OMA.S_oeis_a023873.u m M) := by
  obtain ⟨K,hK,heK⟩ := hprim
  have hp : 0<p := by omega
  let N := M*p
  let t := (m:ℚ)*(N:ℚ)
  let B := (q3 ((m:ℚ)*M) q2).subst (X^p : Series)
  have hn : good p r (N:ℚ) := by
    convert (q46 (p := p) (z := (N:ℤ)) (d := r)).mpr (by exact_mod_cast hN) using 1; norm_cast
  have ht : good p r t := by
    have hm : good p 0 (m:ℚ) := q46.mpr (by simp)
    simpa only [zero_add,t] using q17 hm hn
  have hb : q5 p 0 B := by
    intro k
    simp only [B,coeff_subst_X_pow hp.ne', Algebra.algebraMap_self_apply]
    split_ifs
    · exact q79 m M _
    · simp [good]
  have hd : euler B = C t * q4 (q11 p) * B := by
    simpa [t,N] using q50 m M hp
  have h := q35 (n := N) (t := t) hp7 hr
    (.of_constantCoeff_zero' (q7 _)) hb q92 q90 q91 hK
    hn ht hd (q100 p) (q101 p) heK
  have he : B * (q16 t).subst (q4 (q10 p)) = q3 t q2 := by
    simpa [B,t,N,q3] using (q93 m M hp).symm
  have hlow : coeff N B = (OMA.S_oeis_a023873.u m M:ℚ) := by
    simp only [B,N,coeff_subst_X_pow hp.ne',dvd_mul_left,if_true,
      Nat.mul_div_cancel _ hp,Algebra.algebraMap_self_apply,exp_u]
  rw [he,hlow] at h
  change good p (3*r) (coeff N (q3 ((m:ℚ)*N) q2) - _) at h
  rw [exp_u] at h
  rw [Int.modEq_iff_dvd, dvd_sub_comm]
  apply q46.mp
  simpa only [Int.cast_sub] using h

end
end A023873

namespace A023873

structure q1 (k : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  degree : a * b + c * d = k

namespace q1

variable {k : ℕ}

theorem q39 {x y : q1 k} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : Fintype (q1 k) := by
  classical
  let bound (x : q1 k) :
      x.a < k+1 ∧ x.b < k+1 ∧ x.c < k+1 ∧ x.d < k+1 := by
    have := x.degree
    have := Nat.le_mul_of_pos_right x.a x.hb
    have := Nat.le_mul_of_pos_left x.b x.ha
    have := Nat.le_mul_of_pos_right x.c x.hd
    have := Nat.le_mul_of_pos_left x.d x.hc
    omega
  let f (x : q1 k) : Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1) :=
    (⟨x.a,(bound x).1⟩, ⟨x.b,(bound x).2.1⟩,
     ⟨x.c,(bound x).2.2.1⟩, ⟨x.d,(bound x).2.2.2⟩)
  exact Fintype.ofInjective f (by
    intro x y h
    exact q39 (congrArg (fun t => t.1.val) h)
      (congrArg (fun t => t.2.1.val) h) (congrArg (fun t => t.2.2.1.val) h)
      (congrArg (fun t => t.2.2.2.val) h))

def rightStep (x : q1 k) (h : x.d < x.b) : q1 k :=
  ⟨x.a,x.b-x.d,x.c+x.a,x.d,x.ha,Nat.sub_pos_of_lt h,by have := x.hc; omega,x.hd,by
    have e := x.degree
    have t := Nat.sub_add_cancel h.le
    nlinarith only [e, congrArg (x.a * ·) t]⟩

def leftStep (x : q1 k) (h : x.b < x.d) : q1 k :=
  ⟨x.a+x.c,x.b,x.c,x.d-x.b,by have := x.ha; omega,x.hb,x.hc,Nat.sub_pos_of_lt h,by
    have e := x.degree
    have t := Nat.sub_add_cancel h.le
    nlinarith only [e, congrArg (x.c * ·) t]⟩

def transposePoint (x : q1 k) : q1 k :=
  ⟨x.b,x.a,x.d,x.c,x.hb,x.ha,x.hd,x.hc,by simpa [Nat.mul_comm] using x.degree⟩

def q28 (x : q1 k) : q1 k :=
  if h : x.d < x.b then x.rightStep h else
  if h : x.b < x.d then x.leftStep h else x.transposePoint

def q37 (x : q1 k) : q1 k :=
  (q28 x.transposePoint).transposePoint

private theorem q80 (x : q1 k) : q37 (q28 x) = x := by
  have ha := x.ha
  have hb := x.hb
  have hc := x.hc
  have hd := x.hd
  by_cases r : x.d < x.b
  · simp [q28,q37,r,rightStep,transposePoint,leftStep,
      show ¬x.c+x.a < x.a by omega, show x.a < x.c+x.a by omega]
    apply q39 <;> dsimp; omega
  · by_cases l : x.b < x.d
    · simp [q28,q37,r,l,rightStep,transposePoint,leftStep,
        show x.c < x.a+x.c by omega]
      apply q39 <;> dsimp; omega
    · have e : x.b = x.d := by omega
      simp [q28,q37,transposePoint,e]
      apply q39 <;> dsimp; omega

def q94 (k : ℕ) : q1 k ≃ q1 k where
  toFun := q28
  invFun := q37
  left_inv := q80
  right_inv := by
    intro x
    have h := congrArg transposePoint (q80 x.transposePoint)
    exact h

variable {p q : ℕ}

def q40 (p : ℕ) (x : q1 k) : Prop := ¬ (p ∣ x.b ∧ p ∣ x.d)

def q54 (z : ZMod q) (x : q1 k) : Prop :=
  (x.a : ZMod q) = z*x.d ∧ (x.c : ZMod q) = -(z*x.b)

def valid (p : ℕ) (z : ZMod q) (x : q1 k) := q40 p x ∧ q54 z x

private theorem q81 (x : q1 k) (h : x.d < x.b) (z : ZMod q) :
    valid p z (x.rightStep h) ↔ valid p z x := by
  have he := Nat.sub_add_cancel h.le
  simp only [valid,q40,q54,rightStep,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨Nat.dvd_sub b d,d⟩,ha,?_⟩
    linear_combination hc - ha
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨he ▸ dvd_add b d,d⟩,ha,?_⟩
    linear_combination hc + ha

private theorem q87 (x : q1 k) (h : x.b < x.d) (z : ZMod q) :
    valid p z (x.leftStep h) ↔ valid p z x := by
  have he := Nat.sub_add_cancel h.le
  simp only [valid,q40,q54,leftStep,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,Nat.dvd_sub d b⟩,?_,hc⟩
    linear_combination ha - hc
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,he ▸ dvd_add d b⟩,?_,hc⟩
    linear_combination ha + hc

noncomputable def height (p : ℕ) (z : ZMod q) (x : q1 k) : ZMod q := by
  classical
  exact if valid p z x then z^8*x.b^2*x.d^2*((x.b : ZMod q)+x.d)^2 else 0

noncomputable def q20 (p : ℕ) (z : ZMod q) (x : q1 k) : ZMod q := by
  classical
  exact if valid p z x then z^8*x.b^3*x.d^3 else 0

theorem q82 (p : ℕ) (z : ZMod q) (x : q1 k) :
    height p z x - height p z (q28 x) = 4 * q20 p z x := by
  classical
  by_cases r : x.d < x.b
  · rw [q28,dif_pos r]
    simp only [height,q20,q81 x r z]
    split_ifs <;> simp [rightStep,Nat.cast_sub r.le]; ring
  · rw [q28,dif_neg r]
    by_cases l : x.b < x.d
    · rw [dif_pos l]
      simp only [height,q20,q87 x l z]
      split_ifs <;> simp [leftStep,Nat.cast_sub l.le]; ring
    · rw [dif_neg l]
      have e : x.b = x.d := by omega
      have hzero : height p z x.transposePoint = 0 := by
        unfold height
        split_ifs with h
        · obtain ⟨_,u,v⟩ := h
          change (x.b : ZMod q) = z*x.c at u
          change (x.d : ZMod q) = -(z*x.a) at v
          have hsum : z*((x.a : ZMod q)+x.c) = 0 := by
            rw [e] at u
            linear_combination -u + v
          change z^8*(x.a : ZMod q)^2*x.c^2*((x.a : ZMod q)+x.c)^2 = 0
          calc
            _ = (z*((x.a : ZMod q)+x.c))^2 * z^6*x.a^2*x.c^2 := by ring
            _ = _ := by simp [hsum]
        · rfl
      rw [hzero,sub_zero]
      simp only [height,q20]
      split_ifs <;> simp [e]; ring

theorem q47 (p : ℕ) (z : ZMod q) (k : ℕ) :
    4 * ∑ x : q1 k, q20 p z x = 0 := by
  rw [Finset.mul_sum]
  simp_rw [← q82,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((q94 k).sum_comp (height p z)).symm

variable {s : ℕ}

theorem q49 (hp : p.Prime) (hs : 0 < s) (hk : p^s ∣ k)
    (x : q1 k) (v : q40 p x) :
    ∃! z : ZMod (p^s), q54 z x := by
  have hzero : (k : ZMod (p^s)) = 0 := by
    obtain ⟨t,ht⟩ := hk
    rw [ht,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  have e : (x.a : ZMod (p^s))*x.b + x.c*x.d = 0 := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,x.degree,hzero]
  by_cases hb : p ∣ x.b
  · have hd : ¬ p ∣ x.d := fun h => v ⟨hb,h⟩
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hd)
    refine ⟨x.a*(x.d : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination -(x.a : ZMod (p^s)) * u
    · linear_combination (x.d : ZMod (p^s))⁻¹ * e - (x.c : ZMod (p^s))*u
    · intro z hz
      linear_combination -(x.d : ZMod (p^s))⁻¹ * hz.1 - z*u
  · have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hb)
    refine ⟨-(x.c : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination (x.b : ZMod (p^s))⁻¹ * e - (x.a : ZMod (p^s))*u
    · linear_combination -(x.c : ZMod (p^s)) * u
    · intro z hz
      linear_combination (x.b : ZMod (p^s))⁻¹ * hz.2 - z*u

noncomputable def rawWeight (p s : ℕ) (x : q1 k) : ZMod (p^s) :=
  if p ∣ x.b then
    if p ∣ x.d then 0 else
      -(x.a : ZMod (p^s))^5*x.c^3*((x.d : ZMod (p^s))⁻¹)^2
  else if p ∣ x.d then
    -(x.c : ZMod (p^s))^5*x.a^3*((x.b : ZMod (p^s))⁻¹)^2
  else (x.a : ZMod (p^s))^4*x.c^4*(x.b : ZMod (p^s))⁻¹*(x.d : ZMod (p^s))⁻¹

theorem q41 (hp : p.Prime) (hs : 0 < s) (x : q1 k)
    (z : ZMod (p^s)) (hv : valid p z x) : rawWeight p s x = q20 p z x := by
  classical
  rw [q20,if_pos hv]
  obtain ⟨v,ha,hc⟩ := hv
  unfold rawWeight
  by_cases b : p ∣ x.b
  · have d : ¬ p ∣ x.d := fun h => v ⟨b,h⟩
    rw [if_pos b,if_neg d,ha,hc]
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
    calc
      _ = z^8*x.b^3*x.d^3*((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)^2 := by ring
      _ = _ := by rw [u]; ring
  · rw [if_neg b]
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 b)
    by_cases d : p ∣ x.d
    · rw [if_pos d,ha,hc]
      calc
        _ = z^8*x.b^3*x.d^3*((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)^2 := by ring
        _ = _ := by rw [u]; ring
    · rw [if_neg d,ha,hc]
      have w := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
      calc
        _ = z^8*x.b^3*x.d^3*((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)*
          ((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹) := by ring
        _ = _ := by rw [u,w]; ring

theorem sum_rawWeight (hp : p.Prime) (h7 : 7 ≤ p) (hs : 0 < s) (hk : p^s ∣ k) :
    ∑ x : q1 k, rawWeight p s x = 0 := by
  classical
  have : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have onePoint (x : q1 k) :
      rawWeight p s x = ∑ z : ZMod (p^s), q20 p z x := by
    by_cases h : q40 p x
    · obtain ⟨z,hz,hu⟩ := q49 hp hs hk x h
      rw [Finset.sum_eq_single z]
      · exact q41 hp hs x z ⟨h,hz⟩
      · intro y _ hy
        exact if_neg (fun hv : valid p y x => hy (hu y hv.2))
      · simp
    · have hh : p ∣ x.b ∧ p ∣ x.d := by simpa [q40] using h
      simp [rawWeight,hh.1,hh.2,q20,valid,h]
  simp_rw [onePoint]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=4) hp hs).2
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have e := q47 p z k
  exact hu.mul_left_cancel (by simpa using e)

end q1
end A023873

namespace A023873
namespace QuadBridge

open Finset PowerSeries
noncomputable section

abbrev Index (k : ℕ) :=
  (i : (antidiagonal k : Finset (ℕ × ℕ))) ×
    (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _)

private theorem coords {a b n : ℕ} (h : (a,b) ∈ n.divisorsAntidiagonal) :
    0 < a ∧ 0 < b ∧ a*b=n := by
  obtain ⟨e,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*b=n at e
  have hne : a*b ≠ 0 := by rwa [e]
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hne),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hne),e⟩

def unpack {k : ℕ} (i : Index k) : q1 k := by
  have l := coords (Finset.mem_product.mp i.2.property).1
  have r := coords (Finset.mem_product.mp i.2.property).2
  exact ⟨i.2.val.1.1,i.2.val.1.2,i.2.val.2.1,i.2.val.2.2,l.1,l.2.1,r.1,r.2.1,by
    rw [l.2.2,r.2.2]
    have add {a b : ℕ} (h : (a,b) ∈ antidiagonal k) : a+b=k := by simpa using h
    exact add i.1.property⟩

def pack {k : ℕ} (x : q1 k) : Index k :=
  ⟨⟨(x.a*x.b,x.c*x.d),by simpa using x.degree⟩,
    ⟨((x.a,x.b),(x.c,x.d)),Finset.mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.ha.ne' x.hb.ne'⟩,Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.hc.ne' x.hd.ne'⟩⟩⟩⟩

def q74 (k : ℕ) : Index k ≃ q1 k where
  toFun := unpack
  invFun := pack
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,hi⟩,⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    obtain ⟨_,_,rfl⟩ := coords h₁
    obtain ⟨_,_,rfl⟩ := coords h₂
    rfl

theorem q88 (f g : ℕ → ℕ → ℚ) (k : ℕ) :
    coeff k (q4 f * q4 g) = ∑ x : q1 k, f x.a x.b * g x.c x.d := by
  rw [← (q74 k).sum_comp (fun x => f x.a x.b*g x.c x.d)]
  rw [coeff_mul,Fintype.sum_sigma]
  simp only [q4,coeff_mk]
  change _ = ∑ i : (antidiagonal k : Finset (ℕ × ℕ)), ∑ v :
    (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _),
    f v.val.1.1 v.val.1.2 * g v.val.2.1 v.val.2.2
  have csum {α : Type} (S : Finset α) (g : α → ℚ) :
      (∑ x : S, g x.val) = ∑ x ∈ S, g x := Finset.sum_attach _ _
  rw [← csum (antidiagonal k : Finset (ℕ × ℕ))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [csum _ (fun v : (ℕ × ℕ) × ℕ × ℕ => f v.1.1 v.1.2 * g v.2.1 v.2.2),
    Finset.sum_product,Finset.sum_mul]
  simp only [Finset.mul_sum]

variable (p : ℕ) {k : ℕ}

def numer (x : q1 k) : ℤ :=
  if p ∣ x.b then
    if p ∣ x.d then 0 else -(x.a : ℤ)^5*x.c^3
  else if p ∣ x.d then -(x.c : ℤ)^5*x.a^3
  else (x.a : ℤ)^4*x.c^4

def denom (x : q1 k) : ℕ :=
  if p ∣ x.b then
    if p ∣ x.d then 1 else x.d^2
  else if p ∣ x.d then x.b^2 else x.b*x.d

theorem q60 (hp : p.Prime) (x : q1 k) : ¬p ∣ denom p x := by
  unfold denom
  split_ifs with b d d
  · exact hp.not_dvd_one
  · exact fun h => d (hp.dvd_of_dvd_pow h)
  · exact fun h => b (hp.dvd_of_dvd_pow h)
  · exact fun h => (hp.dvd_mul.mp h).elim b d

theorem num_eq (x : q1 k) :
    q10 p x.a x.b * q10 p x.c x.d -
      q11 p x.a x.b*q15 p x.c x.d - q15 p x.a x.b*q11 p x.c x.d =
      (numer p x : ℚ) / (denom p x : ℚ) := by
  have hb : (x.b : ℚ) ≠ 0 := by exact_mod_cast x.hb.ne'
  have hd : (x.d : ℚ) ≠ 0 := by exact_mod_cast x.hd.ne'
  unfold numer denom q10 q11 q15
  split_ifs <;> push_cast <;> ring_nf

theorem q102 (hp : p.Prime) {s : ℕ} (hs : 0 < s) (x : q1 k) :
    (numer p x : ZMod (p^s)) = (denom p x : ZMod (p^s))*x.rawWeight p s := by
  unfold numer denom q1.rawWeight
  have unit (a : ℕ) (h : ¬ p ∣ a) := ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 h)
  split_ifs with b d d
  · simp
  · push_cast
    linear_combination (norm := ring) ((x.a : ZMod (p^s))^5*x.c^3) *
      (((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)+1) * unit x.d d
  · push_cast
    linear_combination (norm := ring) ((x.c : ZMod (p^s))^5*x.a^3) *
      (((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)+1) * unit x.b b
  · push_cast
    linear_combination (norm := ring) -((x.a : ZMod (p^s))^4*x.c^4) *
      ((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹*(unit x.b b) + (unit x.d d))

def form : Series := C (1/2 : ℚ) * (q4 (q10 p))^2 - q4 (q11 p)*q4 (q15 p)

theorem q75 (k : ℕ) : 2*coeff k (form p) =
    ∑ x : q1 k, (numer p x : ℚ) / (denom p x : ℚ) := by
  simp_rw [← num_eq]
  simp only [Finset.sum_sub_distrib,← q88,form,map_sub,coeff_C_mul,pow_two]
  rw [show q4 (q15 p)*q4 (q11 p) = q4 (q11 p)*q4 (q15 p) by ring]
  ring

end
end QuadBridge
end A023873


namespace A023873.QuadBridge

open Finset PowerSeries
noncomputable section

variable {p k : ℕ} [hp : Fact p.Prime]

theorem q53 (h7 : 7 ≤ p) (hk : k ≠ 0) :
    padicNorm p (coeff k (form p) / (k:ℚ)) ≤ 1 := by
  classical
  let D : ℕ := ∏ x : q1 k, denom p x
  have unitD : ¬p ∣ D := by
    have h (S : Finset (q1 k)) : ¬p ∣ ∏ x ∈ S, denom p x := by
      induction S using Finset.induction_on with
      | empty => simpa using hp.out.not_dvd_one
      | @insert x S hx ih =>
        rw [Finset.prod_insert hx, hp.out.dvd_mul]
        exact not_or_intro (q60 p hp.out x) ih
    exact h _
  have divides (x : q1 k) : denom p x ∣ D :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  let Z : ℤ := ∑ x : q1 k, ((D / denom p x : ℕ) : ℤ)*numer p x
  have castD (x : q1 k) {R : Type} [CommRing R] :
      ((D / denom p x : ℕ) : R) * (denom p x : R) = (D : R) := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel (divides x)]
  have ratZ : (Z : ℚ) = (D : ℚ) * (2 * coeff k (form p)) := by
    rw [q75,Finset.mul_sum]
    simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro x hx
    have hden : (denom p x : ℚ) ≠ 0 := by
      exact_mod_cast (fun hzero : denom p x = 0 => q60 p hp.out x (hzero ▸ dvd_zero p))
    rw [← castD x (R := ℚ)]
    field_simp
  let s := padicValNat p k
  have divZ : (p:ℤ)^s ∣ Z := by
    by_cases hs : s = 0
    · simp [hs]
    have hs' : 0 < s := Nat.pos_of_ne_zero hs
    have hpow : p^s ∣ k := (padicValNat_dvd_iff_le hk).mpr le_rfl
    have e : (Z : ZMod (p^s)) = 0 := by
      calc
        (Z : ZMod (p^s)) = ∑ x : q1 k, ((D : ℕ) : ZMod (p^s))*x.rawWeight p s := by
          simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
          apply Finset.sum_congr rfl
          intro x hx
          rw [q102 p hp.out hs',← mul_assoc,castD]
        _ = _ := by rw [← Finset.mul_sum,q1.sum_rawWeight hp.out h7 hs' hpow,mul_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have hz := (padicNorm.dvd_iff_norm_le (p := p) (n := s) (z := Z)).mp divZ
  have nk : padicNorm p (k:ℚ) = (p:ℚ)^(-(s:ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hk),padicValRat.of_nat]
  have hD := (padicNorm.nat_eq_one_iff (p:=p) D).mpr unitD
  have ht := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he := congrArg (padicNorm p) ratZ
  simp only [padicNorm.mul,hD,one_mul,Nat.cast_ofNat] at he ht
  rw [ht,one_mul] at he
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.out.pos
  rw [padicNorm.div,nk,div_le_one (by positivity),← he]
  exact hz

theorem integral_primitive (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) :
    ∃ K : Series, q5 p 0 K ∧
      euler K = C (1/2:ℚ)*(q4 (q10 p))^2 - q4 (q11 p)*q4 (q15 p) := by
  let K : Series := mk fun k => coeff k (form p) / (k:ℚ)
  refine ⟨K,?_,?_⟩
  · intro k
    rw [good,pow_zero]
    simp only [K,coeff_mk]
    by_cases h : k = 0
    · simp [h]
    · exact q53 h7 h
  · ext k
    change coeff k (euler K) = coeff k (form p)
    rw [q19]
    simp only [K,coeff_mk]
    by_cases h : k = 0
    · subst k
      have z (f : ℕ → ℕ → ℚ) : constantCoeff (q4 f) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simp [q4]
      simp [form,coeff_zero_eq_constantCoeff,z]
    · field_simp

end
end A023873.QuadBridge

theorem A023873.source_solution :
    ∀ (m : ℤ) (p n r : ℕ), p.Prime → 7 ≤ p → 0 < n → 0 < r →
      Int.ModEq ((p : ℤ) ^ (3 * r)) (OMA.S_oeis_a023873.u m (n * p ^ r))
        (OMA.S_oeis_a023873.u m (n * p ^ (r - 1))) := by
  intro m p n r hp hp7 _ hr
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hdiv : p^(s+1) ∣ (n*p^s)*p := by
    rw [pow_succ,mul_assoc]
    exact dvd_mul_left _ _
  simpa only [pow_succ,Nat.succ_sub_one,mul_assoc] using
    A023873.level_congruence (M := n*p^s) hp7 (Nat.succ_pos s) hdiv m
      (A023873.QuadBridge.integral_primitive p hp7)

open PowerSeries Finset
open A023873
open OMA.S_oeis_a283271
noncomputable section

lemma q69 : (PowerSeries.mk fun k => (sigma5 k : ℚ)) = euler q2 := by
  rw [q18]
  symm
  ext k
  simp only [q4, coeff_mk, sigma5, Nat.cast_sum, Nat.cast_pow]
  exact Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℚ)^5)

lemma q98 (A : Series) (hc : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ))) :
    A = q3 (-1) q2 := by
  have hf : constantCoeff q2 = 0 := q7 _
  have ha : euler A = (-euler q2) * A := by
    rw [← q69]
    change X * derivative ℚ A = _
    have hh : (PowerSeries.mk fun k => -(sigma5 k : ℚ)) =
        -(PowerSeries.mk fun k => (sigma5 k : ℚ)) := by ext k; simp
    rw [hh] at hd
    simpa only [mul_neg, neg_mul, mul_comm] using hd
  have hb : euler (q3 (-1) q2) = (-euler q2) * q3 (-1) q2 := by
    simpa using q13 (-1) (.of_constantCoeff_zero' hf)
  ext n
  apply q22 ha hb _ _ (fun _ _ => rfl) n le_rfl
  · simpa [q12, hf] using hc
  · simp [euler]

lemma q103 (S W : Series) (h0 : constantCoeff S = 1)
    (h : euler S = W * S) : euler S⁻¹ = (-W) * S⁻¹ := by
  have hm : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel S (by rw [h0]; norm_num)
  unfold euler at h ⊢
  rw [PowerSeries.derivative_inv']
  calc
    X * (-(S⁻¹)^2 * derivative ℚ S) = -(S⁻¹)^2 * (X * derivative ℚ S) := by ring
    _ = -(S⁻¹)^2 * (W * S) := by rw [h]
    _ = (-W) * S⁻¹ := by
      calc
        -(S⁻¹)^2 * (W * S) = (-W) * S⁻¹ * (S * S⁻¹) := by ring
        _ = (-W) * S⁻¹ := by rw [hm, mul_one]

lemma q70 (B : Series) (w : ℚ) (h0 : constantCoeff B = 1)
    (hB : euler B = (C w * euler q2) * B) (k : ℕ) :
    B ^ k = q3 ((k : ℚ) * w) q2 := by
  have hf : constantCoeff q2 = 0 := q7 _
  have hp : euler (B^k) = (C ((k:ℚ)*w) * euler q2) * B^k := by
    rw [q43 hB]
    simp only [map_mul]
    ring
  have he := q13 ((k:ℚ)*w) (.of_constantCoeff_zero' hf)
  ext n
  apply q22 hp he _ _ (fun _ _ => rfl) n le_rfl
  · simp [h0, q12, hf]
  · simp [euler]

lemma q99 (A : Series) (h0 : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ))) (e : ℤ) :
    zpow A e = q3 (-(e : ℚ)) q2 := by
  have hf : constantCoeff q2 = 0 := q7 _
  have hA : A = q3 (-1) q2 := q98 A h0 hd
  have he : euler A = (C (-1 : ℚ) * euler q2) * A := by
    rw [hA]
    exact q13 (-1) (.of_constantCoeff_zero' hf)
  unfold zpow
  split_ifs with h
  · have heq : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [q70 A (-1) h0 he]
    rw [heq]
    congr 1 <;> ring
  · have hneg : 0 ≤ -e := by omega
    have heq : (((-e).toNat : ℕ) : ℚ) = (-(e : ℚ)) := by
      exact_mod_cast Int.toNat_of_nonneg hneg
    have hi0 : constantCoeff A⁻¹ = 1 := by simp [constantCoeff_inv, h0]
    have hie : euler A⁻¹ = (C (1 : ℚ) * euler q2) * A⁻¹ := by
      have hi := q103 A (C (-1 : ℚ) * euler q2) h0 he
      simpa using hi
    rw [q70 A⁻¹ 1 hi0 hie]
    rw [heq]
    simp

lemma q48 (A : Series) (h0 : constantCoeff A = 1)
    (hd : X * derivative ℚ A = A * (PowerSeries.mk fun k => -(sigma5 k : ℚ)))
    (m : ℤ) (n : ℕ) :
    OMA.S_oeis_a283271.u A m n = (OMA.S_oeis_a023873.u (-m) n : ℚ) := by
  unfold OMA.S_oeis_a283271.u
  rw [q99 A h0 hd]
  have he : (-((m * (n : ℤ) : ℤ) : ℚ)) = ((-m : ℤ) : ℚ) * (n : ℚ) := by push_cast; ring
  rw [he, exp_u]

theorem OMA.solution : type_of% @OMA.S_oeis_a283271.main := by
  intro A h0 hd m p hp hp7 n hn r hr
  have h := A023873.source_solution (-m) p n r hp hp7 hn hr
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [q48 A h0 hd, q48 A h0 hd]
  have hc : ((OMA.S_oeis_a023873.u (-m) (n * p ^ (r - 1)) -
      OMA.S_oeis_a023873.u (-m) (n * p ^ r) : ℤ) : ℚ) =
      (((p : ℤ) ^ (3 * r) * z : ℤ) : ℚ) := by exact_mod_cast hz
  push_cast at hc ⊢
  linarith

