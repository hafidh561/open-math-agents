import OMAStatements.S_oeis_a277410

/-!
Complete proof of Hanna's A277410 conjecture for every column.
Credit: 7fff-zip with Codex (gpt-6-astra).

Taylor expansion gives a triangular differential recurrence for the q5
of the integral G. Each column is an exponential polynomial; its exponential
and polynomial degrees give the stated common denominator. The polynomial
part of the derivative is -1, forcing the exact numerator degree. Vanishing
initial coefficients supply the required factor X^(k+1).

The final part proves the recurrence satisfies the source functional equation,
uses formal reversion to obtain the source's iteration, and proves coefficient
stabilization. Thus the result applies to the exact sequence in the imported
statement, for all k, without assuming the equivalence of its definitions.
-/

/-!
# A277410: rational generating functions for every column

Source: https://oeis.org/A277410
Credit: @7fff-zip

The source's program and examples use
`A(x,y) = sum T(n,k) x^n/n! y^k`, with `A(0,y)=0`, and `G'=A`, `G(0,y)=0`.
Its defining identity is `A(x-yG,y)=x+(1-y)G`.

The definitions extract its q5 by Taylor expansion in y. If
`G=sum G_k(x)y^k`, then `(D-1)G_0=x`; for k>0,
`(D-1)G_k=-G_(k-1)+sum_(r=1..k) (-1)^(r+1)/r! [y^(k-r)] G^r D^(r+1)G`.
Every column on the right has index less than k. The zero constant coefficient
and this first-order equation uniquely determine G_k, coefficient by coefficient.
`q5` stores these successive q5; `ode` solves the equation in formal
power series. No conjectured rational expression is used to define the sequence.

`columnGF` is the ordinary generating function of T(n,k), with zero row0.
The claim is Hanna's full formula, for every k, including exact degree k(k+1).
Multiplication by a denominator with constant coefficient1 states the rational
identity without introducing division. The initially cited A277411 sequence
uses a shifted row index; the full formula here follows the displayed P(k,x).
-/

namespace OMA.P_oeis_a277410.Source

noncomputable section

def q14 (f : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (q14 f n + PowerSeries.coeff n f) / (n+1)

def ode (f : PowerSeries ℚ) : PowerSeries ℚ := PowerSeries.mk (q14 f)

def family (L : List (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => L.getD k 0

def q6 (L : List (PowerSeries ℚ)) (r : ℕ) :
    PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => (PowerSeries.derivative ℚ)^[r] (L.getD k 0)

def forcing (L : List (PowerSeries ℚ)) : PowerSeries ℚ :=
  if L.length = 0 then PowerSeries.X else
    -L.getLastD 0 + ∑ r ∈ Finset.range L.length,
      PowerSeries.C (((-1 : ℚ)^r) / (r+1).factorial) *
        PowerSeries.coeff (L.length-(r+1))
          (family L ^ (r+1) * q6 L (r+2))

def q5 : ℕ → List (PowerSeries ℚ)
  | 0 => []
  | k+1 => q5 k ++ [ode (forcing (q5 k))]

def G (k : ℕ) : PowerSeries ℚ := (q5 (k+1)).getD k 0

def T (n k : ℕ) : ℚ :=
  n.factorial * PowerSeries.coeff n (PowerSeries.derivative ℚ (G k))

def columnGF (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => T n k

def denominator (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (k+1),
    (1 - Polynomial.C (j+1 : ℚ) * Polynomial.X) ^ (2*(k-j)+1)

end
end OMA.P_oeis_a277410.Source

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def q8 (c : ℚ) : ℕ → Polynomial ℚ
  | 0 => C c⁻¹
  | n+1 => C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * q8 c n

lemma q71 (c : ℚ) (hc : c ≠ 0) (n : ℕ) :
    (q8 c n).derivative + C c * q8 c n = X^n := by
  induction n with
  | zero => simp [q8, ← C_mul, hc]
  | succ n ih =>
    change (C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * q8 c n).derivative +
      C c * (C c⁻¹ * X^(n+1) - C ((n+1 : ℚ)/c) * q8 c n) = _
    calc
      _ = C (c*c⁻¹) * X^(n+1) + C ((n+1 : ℚ)/c) *
          (X^n - ((q8 c n).derivative + C c * q8 c n)) := by
        simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, map_mul]
        ring
      _ = X^(n+1) := by rw [ih]; simp [hc]

lemma q81 (c : ℚ) (n : ℕ) : (q8 c n).natDegree ≤ n := by
  induction n with
  | zero => simp [q8]
  | succ n ih =>
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ n))

lemma q76 (c : ℚ) (hc : c ≠ 0) (p : Polynomial ℚ) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ d ∧ q.derivative + C c*q = p := by
  let q := ∑ i ∈ range (d+1), C (p.coeff i)*q8 c i
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans
      ((q81 c i).trans (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · change (∑ i ∈ range (d+1), C (p.coeff i)*q8 c i).derivative +
        C c*(∑ i ∈ range (d+1), C (p.coeff i)*q8 c i) = p
    rw [derivative_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ range (d+1), C (p.coeff i)*X^i := by
        apply sum_congr rfl
        intro i hi
        rw [derivative_C_mul]
        calc
          _ = C (p.coeff i)*((q8 c i).derivative + C c*q8 c i) := by ring
          _ = _ := by rw [q71 c hc]
      _ = p := (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

lemma q43 (p : Polynomial ℚ) (d : ℕ) (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ d+1 ∧ q.derivative = p := by
  let q := ∑ i ∈ range (d+1), C (p.coeff i/(i+1 : ℚ))*X^(i+1)
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans
      (by simpa using Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · change (∑ i ∈ range (d+1), C (p.coeff i/(i+1 : ℚ))*X^(i+1)).derivative = p
    rw [derivative_sum]
    calc
      _ = ∑ i ∈ range (d+1), C (p.coeff i)*X^i := by
        apply sum_congr rfl
        intro i hi
        have h : (i+1 : ℚ) ≠ 0 := by positivity
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc,
          ← C_mul]
        congr 2
        push_cast
        exact div_mul_cancel₀ _ h
      _ = p := (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open OMA.P_oeis_a277410.Source

@[simp] lemma coeff_ode (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (ode f) = q14 f n := by simp [ode]

@[simp] lemma constant_ode (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (ode f) = 0 := by simp [ode, q14]

lemma q99 (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (ode f) - ode f = f := by
  ext n
  simp only [map_sub, PowerSeries.coeff_derivative, coeff_ode, q14]
  have h : (n+1 : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ h]
  ring

lemma q88 (f g : PowerSeries ℚ) (h0 : PowerSeries.constantCoeff g = 0)
    (hg : PowerSeries.derivative ℚ g - g = f) : g = ode f := by
  ext n
  induction n with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff, constant_ode] using h0
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff n) hg
    simp only [map_sub, PowerSeries.coeff_derivative] at h
    rw [ih, coeff_ode] at h
    rw [coeff_ode, q14]
    have hn : (n+1 : ℚ) ≠ 0 := by positivity
    apply (eq_div_iff hn).mpr
    linarith

lemma ode_vanish (f : PowerSeries ℚ) (d : ℕ)
    (hf : ∀ n < d, PowerSeries.coeff n f = 0) :
    ∀ n < d+1, PowerSeries.coeff n (ode f) = 0 := by
  intro n hn
  induction n with
  | zero => simp [q14]
  | succ n ih =>
    rw [coeff_ode, q14, ← coeff_ode, ih (by omega), hf n (by omega)]
    simp

@[simp] lemma columns_length (k : ℕ) : (q5 k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [q5, ih]

lemma q53 (k : ℕ) : G k = ode (forcing (q5 k)) := by
  rw [G, q5, List.getD_append_right _ _ _ _ (by simp)]
  simp

lemma q28 (m k : ℕ) (h : k < m) : (q5 m).getD k 0 = G k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hk : k = m
    · subst k; rfl
    · rw [q5, List.getD_append _ _ _ _ (by simp; omega)]
      exact ih (by omega)

@[simp] lemma constant_G (k : ℕ) : PowerSeries.constantCoeff (G k) = 0 := by
  rw [q53, constant_ode]

lemma q89 (k : ℕ) :
    PowerSeries.derivative ℚ (G k) - G k = forcing (q5 k) := by
  rw [q53, q99]

lemma q118 : G 0 = PowerSeries.exp ℚ - PowerSeries.X - 1 := by
  rw [q53]
  symm
  apply q88
  · simp
  · simp [forcing, q5, map_sub, PowerSeries.derivative_exp,
      PowerSeries.derivative_X]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

abbrev q0 := Polynomial (Polynomial ℚ)

def q3 : Derivation ℚ q0 q0 :=
  PolynomialModule.equivPolynomialSelf.compDer
      (Polynomial.derivative' (R := ℚ)).mapCoeffs +
    (Polynomial.X : q0) • (Polynomial.derivative' (R := Polynomial ℚ)).restrictScalars ℚ

def q2 : q0 →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.algHom ℚ).toRingHom
    (PowerSeries.exp ℚ)

@[simp] lemma coeff_epDeriv (p : q0) (j : ℕ) :
    (q3 p).coeff j = (p.coeff j).derivative + C (j : ℚ)*p.coeff j := by
  change (p.coeff j).derivative + (X*p.derivative).coeff j = _
  cases j with
  | zero => simp
  | succ j => simp [coeff_X_mul, coeff_derivative, mul_comm]

@[simp] lemma epDeriv_C (p : Polynomial ℚ) : q3 (C p) = C p.derivative := by
  ext j
  cases j <;> simp

@[simp] lemma epDeriv_X : q3 X = (X : q0) := by
  ext j
  by_cases h : j = 1
  · subst j; simp
  · simp [coeff_X, Ne.symm h]

@[simp] lemma epEval_C (p : Polynomial ℚ) : q2 (C p) = (p : PowerSeries ℚ) := by
  simp [q2]

@[simp] lemma epEval_X : q2 (X : q0) = PowerSeries.exp ℚ := by simp [q2]

lemma q17 (p : q0) :
    PowerSeries.derivative ℚ (q2 p) = q2 (q3 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, epEval_C, epEval_X,
      PowerSeries.derivative_coe, PowerSeries.derivative_exp,
      Derivation.leibniz, epDeriv_C, Derivation.leibniz_pow,
      epDeriv_X, smul_eq_mul, nsmul_eq_mul, map_add, map_natCast]

lemma q85 (r : ℕ) (p : q0) :
    (PowerSeries.derivative ℚ)^[r] (q2 p) = q2 (q3^[r] p) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, q17]

@[simp] lemma epEval_monomial (j : ℕ) (p : Polynomial ℚ) :
    q2 (monomial j p) = (p : PowerSeries ℚ) * PowerSeries.exp ℚ^j := by
  rw [← C_mul_X_pow_eq_monomial]
  simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

/-- Weight two on the exponential variable and weight one on the polynomial variable. -/
def Bounded (w : ℕ) (p : q0) : Prop :=
  ∀ j d : ℕ, w < 2*j+d → (p.coeff j).coeff d = 0

lemma q63 (w : ℕ) : Bounded w 0 := by simp [Bounded]

lemma Bounded.mono {u v : ℕ} {p : q0} (hp : Bounded u p) (h : u ≤ v) :
    Bounded v p := fun j d hd => hp j d (h.trans_lt hd)

lemma Bounded.add {w : ℕ} {p q : q0} (hp : Bounded w p) (hq : Bounded w q) :
    Bounded w (p+q) := by
  intro j d h
  simp [hp j d h, hq j d h]

lemma Bounded.neg {w : ℕ} {p : q0} (hp : Bounded w p) : Bounded w (-p) := by
  intro j d h
  simp [hp j d h]

lemma Bounded.sub {w : ℕ} {p q : q0} (hp : Bounded w p) (hq : Bounded w q) :
    Bounded w (p-q) := by simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma q52 {ι : Type*} (s : Finset ι) (f : ι → q0) (w : ℕ)
    (h : ∀ i ∈ s, Bounded w (f i)) : Bounded w (∑ i ∈ s, f i) := by
  intro j d hd
  simp only [finsetSum_coeff]
  exact sum_eq_zero (fun i hi => h i hi j d hd)

lemma Bounded.mul {u v : ℕ} {p q : q0} (hp : Bounded u p) (hq : Bounded v q) :
    Bounded (u+v) (p*q) := by
  intro j d h
  rw [coeff_mul, finsetSum_coeff]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hab
  have hab' : a+b = j := by simpa using hab
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨c,e⟩ hce
  have hce' : c+e = d := by simpa using hce
  by_cases ha : u < 2*a+c
  · simp [hp a c ha]
  · have hb : v < 2*b+e := by omega
    simp [hq b e hb]

lemma q7 (j d w : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ d) (hw : 2*j+d ≤ w) : Bounded w (monomial j p) := by
  intro a b h
  by_cases ha : j = a
  · subst a
    simp only [coeff_monomial, if_true]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · simp [coeff_monomial, ha]

lemma q23 (c : ℚ) : Bounded 0 (C (C c)) := by
  simpa only [monomial_zero_left] using q7 0 0 0 (C c) (by simp) (by omega)

lemma Bounded.const_mul {w : ℕ} {p : q0} (hp : Bounded w p) (c : ℚ) :
    Bounded w (C (C c)*p) := by
  simpa only [zero_add] using (q23 c).mul hp

lemma Bounded.deriv {w : ℕ} {p : q0} (hp : Bounded w p) : Bounded w (q3 p) := by
  intro j d h
  simp only [coeff_epDeriv, coeff_add, coeff_derivative, coeff_C_mul]
  rw [hp j (d+1) (by omega), hp j d h]
  simp

lemma Bounded.iterate {w : ℕ} {p : q0} (hp : Bounded w p) (r : ℕ) :
    Bounded w (q3^[r] p) := by
  induction r with
  | zero => exact hp
  | succ r ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

lemma Bounded.coeff_degree {w : ℕ} {p : q0} (hp : Bounded w p) (j : ℕ) :
    (p.coeff j).natDegree ≤ w-2*j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  exact hp j d (by omega)

lemma Bounded.coeff_zero {w : ℕ} {p : q0} (hp : Bounded w p) (j : ℕ)
    (hj : w < 2*j) : p.coeff j = 0 := by
  ext d
  exact hp j d (by omega)

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma q61 (c : ℚ) (hc : c ≠ 0) (p q : Polynomial ℚ)
    (h : p.derivative+C c*p = q.derivative+C c*q) : p = q := by
  let r := p-q
  have hr : r.derivative+C c*r = 0 := by
    dsimp [r]
    rw [derivative_sub]
    linear_combination h
  have htop := congrArg (fun s : Polynomial ℚ => s.coeff r.natDegree) hr
  simp only [coeff_add, coeff_derivative, coeff_C_mul, coeff_zero] at htop
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add] at htop
  have hz : r.coeff r.natDegree = 0 := (mul_eq_zero.mp htop).resolve_left hc
  have : r = 0 := leadingCoeff_eq_zero.mp (by simpa using hz)
  exact sub_eq_zero.mp this

lemma q67 (j : ℕ) (q : Polynomial ℚ) :
    q3 (monomial j q) = monomial j (q.derivative+C (j : ℚ)*q) := by
  ext i
  by_cases h : j = i
  · subst i; simp
  · simp [coeff_monomial, h]

lemma q86 (j : ℕ) (q : Polynomial ℚ) :
    q3 (monomial j q) - monomial j q =
      monomial j (q.derivative+C ((j : ℚ)-1)*q) := by
  rw [q67, ← map_sub]
  congr 1
  simp only [map_sub, map_one]
  ring

lemma q44 (k : ℕ) (hk : 0 < k) (f : q0)
    (hf : Bounded (2*(k+1)) f) (hres : (f.coeff 1).natDegree ≤ 2*k-1) :
    ∃ q : q0, Bounded (2*(k+1)) q ∧ q3 q - q = f := by
  have hex : ∀ j : ℕ, ∃ p : Polynomial ℚ,
      p.natDegree ≤ 2*(k+1)-2*j ∧
      p.derivative+C ((j : ℚ)-1)*p = f.coeff j := by
    intro j
    by_cases hj : j = 1
    · subst j
      obtain ⟨p,hp,heq⟩ := q43 (f.coeff 1) (2*k-1) hres
      refine ⟨p, hp.trans (by omega), ?_⟩
      simpa using heq
    · exact q76 ((j : ℚ)-1) (by
        intro h
        have h' : (j : ℚ) = 1 := sub_eq_zero.mp h
        exact hj (by exact_mod_cast h'))
        (f.coeff j) _ (hf.coeff_degree j)
  choose p hp heq using hex
  let q := ∑ j ∈ range (k+2), monomial j (p j)
  refine ⟨q, ?_, ?_⟩
  · apply q52
    intro j hj
    apply q7 j (2*(k+1)-2*j) _ (p j) (hp j)
    have := mem_range.mp hj
    omega
  · change q3 (∑ j ∈ range (k+2), monomial j (p j)) -
        (∑ j ∈ range (k+2), monomial j (p j)) = f
    rw [map_sum, ← sum_sub_distrib]
    simp only [q86, heq]
    symm
    apply as_sum_range'
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact hf.coeff_zero j (by omega)

lemma q33 (k : ℕ) (hk : 0 < k) (f : q0)
    (hf : Bounded (2*(k+1)) f) (hres : (f.coeff 1).natDegree ≤ 2*k-1)
    (hzero : f.coeff 0 = X+C (k : ℚ)) :
    ∃ q : q0, Bounded (2*(k+1)) q ∧
      q.coeff 0 = -X-C (k+1 : ℚ) ∧ q3 q-q = f ∧
      PowerSeries.constantCoeff (q2 q) = 0 := by
  obtain ⟨p,hp,hpeq⟩ := q44 k hk f hf hres
  let c := PowerSeries.constantCoeff (q2 p)
  let q := p-C (C c)*X
  have heigen : q3 (C (C c)*X) = C (C c)*X := by
    simp [Derivation.leibniz]
  have hqe : q3 q-q = f := by
    dsimp [q]
    rw [map_sub, heigen]
    linear_combination hpeq
  refine ⟨q, ?_, ?_, hqe, ?_⟩
  · apply hp.sub
    apply Bounded.const_mul
    simpa only [monomial_one_one_eq_X] using
      q7 1 0 (2*(k+1)) (1 : Polynomial ℚ) (by simp) (by omega)
  · have h := congrArg (fun r : q0 => r.coeff 0) hqe
    simp only [coeff_sub, coeff_epDeriv, Nat.cast_zero, map_zero, zero_mul, add_zero] at h
    rw [hzero] at h
    apply q61 (-1) (by norm_num)
    simp only [map_neg, map_one, neg_one_mul]
    rw [← sub_eq_add_neg, h]
    simp
    ring
  · simp [q, c]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def SeriesBound (r : ℕ) (f : PowerSeries q0) : Prop :=
  ∀ n, Bounded (2*(n+r)) (PowerSeries.coeff n f)

lemma SeriesBound.mul {r s : ℕ} {f g : PowerSeries q0}
    (hf : SeriesBound r f) (hg : SeriesBound s g) : SeriesBound (r+s) (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply q52
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  convert (hf i).mul (hg j) using 1
  omega

lemma q75 : SeriesBound 0 (1 : PowerSeries q0) := by
  intro n
  cases n with
  | zero => simpa using q23 1
  | succ n => simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]; exact q63 _

lemma SeriesBound.pow {r : ℕ} {f : PowerSeries q0}
    (hf : SeriesBound r f) (s : ℕ) : SeriesBound (r*s) (f^s) := by
  induction s with
  | zero => simpa using q75
  | succ s ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hf

def ZeroDegree (d : ℕ) (f : PowerSeries q0) : Prop :=
  ∀ n, ((PowerSeries.coeff n f).coeff 0).natDegree ≤ d

lemma ZeroDegree.mul {a b : ℕ} {f g : PowerSeries q0}
    (hf : ZeroDegree a f) (hg : ZeroDegree b g) : ZeroDegree (a+b) (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  rw [mul_coeff_zero]
  exact natDegree_mul_le.trans (Nat.add_le_add (hf i) (hg j))

lemma q83 : ZeroDegree 0 (1 : PowerSeries q0) := by
  intro n
  cases n <;> simp

lemma ZeroDegree.pow {d : ℕ} {f : PowerSeries q0} (hf : ZeroDegree d f) (r : ℕ) :
    ZeroDegree (d*r) (f^r) := by
  induction r with
  | zero => simpa using q83
  | succ r ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hf

lemma q46 (f g : PowerSeries q0) (d n : ℕ)
    (hf : ZeroDegree d f) (hz : ∀ i, (PowerSeries.coeff i g).coeff 0 = 0)
    (hg : ∀ i, ((PowerSeries.coeff i g).coeff 1).natDegree ≤ 2*i) :
    ((PowerSeries.coeff n (f*g)).coeff 1).natDegree ≤ d+2*n := by
  rw [PowerSeries.coeff_mul, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  simp only [mul_coeff_one, hz, mul_zero, add_zero]
  exact natDegree_mul_le.trans ((Nat.add_le_add (hf i) (hg j)).trans (by omega))

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset
open OMA.P_oeis_a277410.Source

def q117 (i : ℕ) (p : q0) : Prop :=
  Bounded (2*(i+1)) p ∧ p.coeff 0 = -X-C (i+1 : ℚ)

def PrefixGood (L : List q0) : Prop := ∀ i < L.length, q117 i (L.getD i 0)

def q25 (L : List q0) : PowerSeries q0 := PowerSeries.mk fun i => L.getD i 0

def q9 (L : List q0) (r : ℕ) : PowerSeries q0 :=
  PowerSeries.mk fun i => q3^[r] (L.getD i 0)

def q19 (L : List q0) : q0 :=
  if L.length = 0 then C X else
    -L.getLastD 0 + ∑ r ∈ range L.length,
      C (C (((-1 : ℚ)^r)/(r+1).factorial)) *
        PowerSeries.coeff (L.length-(r+1)) (q25 L^(r+1)*q9 L (r+2))

lemma q62 (p : q0) (r : ℕ) :
    (q3^[r] p).coeff 0 = derivative^[r] (p.coeff 0) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih]

lemma q58 (p : q0) (j : ℕ) :
    ((q3 p).coeff j).natDegree ≤ (p.coeff j).natDegree := by
  rw [coeff_epDeriv]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
  · exact natDegree_C_mul_le _ _

lemma q50 (p : q0) (j r : ℕ) :
    ((q3^[r] p).coeff j).natDegree ≤ (p.coeff j).natDegree := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (q58 _ _).trans ih

lemma PrefixGood.bound {L : List q0} (hL : PrefixGood L) (i : ℕ) :
    Bounded (2*(i+1)) (L.getD i 0) := by
  by_cases hi : i < L.length
  · exact (hL i hi).1
  · rw [List.getD_eq_default _ _ (by omega)]
    exact q63 _

lemma PrefixGood.family_bound {L : List q0} (hL : PrefixGood L) :
    SeriesBound 1 (q25 L) := by
  intro n
  simpa only [q25, PowerSeries.coeff_mk] using hL.bound n

lemma PrefixGood.derived_bound {L : List q0} (hL : PrefixGood L) (r : ℕ) :
    SeriesBound 1 (q9 L r) := by
  intro n
  simpa only [q9, PowerSeries.coeff_mk] using (hL.bound n).iterate r

lemma PrefixGood.family_zero_degree {L : List q0} (hL : PrefixGood L) :
    ZeroDegree 1 (q25 L) := by
  intro n
  simp only [q25, PowerSeries.coeff_mk]
  by_cases hn : n < L.length
  · rw [(hL n hn).2]
    exact (natDegree_sub_le _ _).trans (by
      rw [natDegree_neg, natDegree_X, natDegree_C]; decide)
  · rw [List.getD_eq_default L 0 (by omega)]
    simp

lemma PrefixGood.derived_zero {L : List q0} (hL : PrefixGood L) (r : ℕ) (hr : 2 ≤ r)
    (n : ℕ) : (PowerSeries.coeff n (q9 L r)).coeff 0 = 0 := by
  simp only [q9, PowerSeries.coeff_mk, q62]
  by_cases hn : n < L.length
  · rw [(hL n hn).2]
    apply iterate_derivative_eq_zero
    have h : (-X-C (n+1 : ℚ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by
        rw [natDegree_neg, natDegree_X, natDegree_C]; decide)
    omega
  · rw [List.getD_eq_default L 0 (by omega)]
    simp

lemma PrefixGood.derived_first_degree {L : List q0} (hL : PrefixGood L) (r n : ℕ) :
    ((PowerSeries.coeff n (q9 L r)).coeff 1).natDegree ≤ 2*n := by
  simp only [q9, PowerSeries.coeff_mk]
  apply (q50 _ _ _).trans
  have h := (hL.bound n).coeff_degree 1
  simpa [Nat.mul_add] using h

lemma q105 (L : List q0) :
    PowerSeries.map q2 (q25 L) = family (L.map q2) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, q25, family, PowerSeries.coeff_mk]
  simpa only [map_zero] using (List.getD_map L 0 q2).symm

lemma q101 (L : List q0) (r : ℕ) :
    PowerSeries.map q2 (q9 L r) = q6 (L.map q2) r := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, q9, q6, PowerSeries.coeff_mk]
  rw [← q85]
  apply congrArg ((PowerSeries.derivative ℚ)^[r])
  simpa only [map_zero] using (List.getD_map L 0 q2).symm

lemma q10 {α : Type*} (L : List α) (a : α) :
    L.getLastD a = L.getD (L.length-1) a := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L b ih =>
    rw [List.getLastD_concat, List.getD_append_right _ _ _ _ (by simp)]
    simp

lemma q114 (L : List q0) : q2 (L.getLastD 0) = (L.map q2).getLastD 0 := by
  rw [q10, q10, List.length_map]
  simpa only [map_zero] using (List.getD_map L 0 q2).symm

lemma q94 (L : List q0) : q2 (q19 L) = forcing (L.map q2) := by
  unfold q19 forcing
  simp only [List.length_map]
  split_ifs with h
  · simp
  · simp only [map_add, map_neg, q114, map_sum, map_mul, epEval_C,
      Polynomial.coe_C]
    congr 1
    apply sum_congr rfl
    intro r hr
    congr 1
    rw [← PowerSeries.coeff_map, map_mul, map_pow, q105, q101]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma PrefixGood.forcing_bound {L : List q0} (hL : PrefixGood L)
    (hk : 0 < L.length) : Bounded (2*(L.length+1)) (q19 L) := by
  rw [q19, if_neg (by omega)]
  apply Bounded.add
  · rw [q10]
    exact ((hL.bound (L.length-1)).mono (by omega)).neg
  · apply q52
    intro r hr
    apply Bounded.const_mul
    have h := ((hL.family_bound.pow (r+1)).mul (hL.derived_bound (r+2)))
      (L.length-(r+1))
    have hr' := mem_range.mp hr
    convert h using 1
    omega

lemma PrefixGood.forcing_first_degree {L : List q0} (hL : PrefixGood L)
    (hk : 0 < L.length) : ((q19 L).coeff 1).natDegree ≤ 2*L.length-1 := by
  rw [q19, if_neg (by omega), coeff_add, coeff_neg]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · rw [natDegree_neg, q10]
    exact ((hL.bound (L.length-1)).coeff_degree 1).trans (by omega)
  · rw [finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro r hr
    rw [coeff_C_mul]
    apply (natDegree_C_mul_le _ _).trans
    have h := q46 (q25 L^(r+1)) (q9 L (r+2)) (r+1)
      (L.length-(r+1)) (by simpa using hL.family_zero_degree.pow (r+1))
      (hL.derived_zero (r+2) (by omega)) (hL.derived_first_degree (r+2))
    have hr' := mem_range.mp hr
    exact h.trans (by omega)

lemma PrefixGood.forcing_zero {L : List q0} (hL : PrefixGood L)
    (hk : 0 < L.length) : (q19 L).coeff 0 = X+C (L.length : ℚ) := by
  have hlast : (L.getLastD 0).coeff 0 = -X-C (L.length : ℚ) := by
    rw [q10, (hL (L.length-1) (by omega)).2]
    congr 2
    have h : L.length-1+1 = L.length := by omega
    exact_mod_cast h
  rw [q19, if_neg (by omega), coeff_add, coeff_neg, hlast, finsetSum_coeff]
  have hz : (∑ r ∈ range L.length,
      (C (C (((-1 : ℚ)^r)/(r+1).factorial)) *
        PowerSeries.coeff (L.length-(r+1)) (q25 L^(r+1)*q9 L (r+2))).coeff 0) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [coeff_C_mul, PowerSeries.coeff_mul, finsetSum_coeff]
    have hs : (∑ ij ∈ HasAntidiagonal.antidiagonal (L.length-(r+1)),
        ((PowerSeries.coeff ij.1 (q25 L^(r+1))) *
          (PowerSeries.coeff ij.2 (q9 L (r+2)))).coeff 0) = 0 := by
      apply sum_eq_zero
      intro ij hij
      rw [mul_coeff_zero, hL.derived_zero (r+2) (by omega) ij.2, mul_zero]
    rw [hs, mul_zero]
  rw [hz]
  ring

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

lemma PrefixGood.next {L : List q0} (hL : PrefixGood L) :
    ∃ p : q0, q117 L.length p ∧ q2 p = ode (forcing (L.map q2)) := by
  by_cases hnil : L = []
  · subst L
    let p : q0 := X-C X-1
    have hX : Bounded 2 (X : q0) := by
      simpa only [monomial_one_one_eq_X] using
        q7 1 0 2 (1 : Polynomial ℚ) (by simp) (by omega)
    have hx : Bounded 2 (C (X : Polynomial ℚ) : q0) := by
      simpa only [monomial_zero_left] using
        q7 0 1 2 (X : Polynomial ℚ) (by simp) (by omega)
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · exact (hX.sub hx).sub ((q23 1).mono (by omega))
    · simp [p]
    · have h := (q53 0).symm.trans q118
      simpa [p, q5] using h.symm
  · have hk : 0 < L.length := List.length_pos_iff.mpr hnil
    obtain ⟨p,hp,h0,heq,hc⟩ := q33 L.length hk (q19 L)
      (hL.forcing_bound hk) (hL.forcing_first_degree hk) (hL.forcing_zero hk)
    refine ⟨p, ⟨hp,h0⟩, q88 _ _ hc ?_⟩
    rw [q17, ← map_sub, heq, q94]

lemma PrefixGood.append {L : List q0} (hL : PrefixGood L) (p : q0)
    (hp : q117 L.length p) : PrefixGood (L++[p]) := by
  intro i hi
  by_cases h : i < L.length
  · rw [List.getD_append _ _ _ _ h]
    exact hL i h
  · have heq : i = L.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simpa using hp

lemma q49 (k : ℕ) :
    ∃ L : List q0, L.length = k ∧ L.map q2 = q5 k ∧ PrefixGood L := by
  induction k with
  | zero => exact ⟨[], rfl, rfl, fun i hi => by simp at hi⟩
  | succ k ih =>
    obtain ⟨L,hlen,hmap,hgood⟩ := ih
    obtain ⟨p,hp,heq⟩ := hgood.next
    refine ⟨L++[p], by simp [hlen], ?_, hgood.append p hp⟩
    rw [q5, List.map_append, hmap]
    simp only [List.map_cons, List.map_nil, heq, hmap]

theorem q95 (k : ℕ) : ∃ p : q0, q117 k p ∧ q2 p = G k := by
  obtain ⟨L,hlen,hmap,hgood⟩ := q49 (k+1)
  refine ⟨L.getD k 0, hgood k (by omega), ?_⟩
  have h : q2 (L.getD k 0) = (L.map q2).getD k 0 := by
    simpa only [map_zero] using (List.getD_map L 0 q2).symm
  rw [h, hmap]
  rfl

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Finset OMA.P_oeis_a277410.Source

def Van (d : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, (n : ℤ) < d → PowerSeries.coeff n f = 0

lemma q103 (d : ℤ) : Van d 0 := by simp [Van]

lemma Van.mono {d e : ℤ} {f : PowerSeries ℚ} (h : Van d f) (he : e ≤ d) : Van e f :=
  fun n hn => h n (hn.trans_le he)

lemma Van.add {d : ℤ} {f g : PowerSeries ℚ} (hf : Van d f) (hg : Van d g) :
    Van d (f+g) := by intro n hn; simp [hf n hn, hg n hn]

lemma Van.neg {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) : Van d (-f) := by
  intro n hn; simp [hf n hn]

lemma q111 {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) (d : ℤ)
    (h : ∀ i ∈ s, Van d (f i)) : Van d (∑ i ∈ s, f i) := by
  intro n hn
  simp only [map_sum]
  exact sum_eq_zero (fun i hi => h i hi n hn)

lemma Van.mul {a b : ℤ} {f g : PowerSeries ℚ} (hf : Van a f) (hg : Van b g) :
    Van (a+b) (f*g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have h : i+j = n := by simpa using hij
  by_cases hi : (i : ℤ) < a
  · simp [hf i hi]
  · simp [hg j (by omega)]

lemma Van.cmul {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) (c : ℚ) :
    Van d (PowerSeries.C c*f) := by
  intro n hn
  simp [PowerSeries.coeff_C_mul, hf n hn]

lemma Van.deriv {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) :
    Van (d-1) (PowerSeries.derivative ℚ f) := by
  intro n hn
  rw [PowerSeries.coeff_derivative, hf (n+1) (by omega), zero_mul]

lemma Van.iterate {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) (r : ℕ) :
    Van (d-r) ((PowerSeries.derivative ℚ)^[r] f) := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    convert ih.deriv using 1
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.iterate_succ_apply']

lemma Van.ode {d : ℤ} {f : PowerSeries ℚ} (hf : Van d f) : Van (d+1) (ode f) := by
  intro n hn
  induction n with
  | zero => simp [q14]
  | succ n ih =>
    rw [coeff_ode, q14, ← coeff_ode, ih (by omega), hf n (by omega)]
    simp

def BiVan (s : ℤ) (f : PowerSeries (PowerSeries ℚ)) : Prop :=
  ∀ k : ℕ, Van ((k : ℤ)+s) (PowerSeries.coeff k f)

lemma BiVan.mul {a b : ℤ} {f g : PowerSeries (PowerSeries ℚ)}
    (hf : BiVan a f) (hg : BiVan b g) : BiVan (a+b) (f*g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  apply q111
  rintro ⟨i,j⟩ hij
  have h : i+j = k := by simpa using hij
  convert (hf i).mul (hg j) using 1
  omega

lemma q113 : BiVan 0 (1 : PowerSeries (PowerSeries ℚ)) := by
  intro k
  cases k with
  | zero => intro n hn; omega
  | succ k => simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]; exact q103 _

lemma BiVan.pow {d : ℤ} {f : PowerSeries (PowerSeries ℚ)} (hf : BiVan d f) (r : ℕ) :
    BiVan (d*r) (f^r) := by
  induction r with
  | zero => simpa using q113
  | succ r ih => simpa [pow_succ, Nat.cast_add, mul_add] using ih.mul hf

def PrefixVan (L : List (PowerSeries ℚ)) : Prop :=
  ∀ i < L.length, Van ((i : ℤ)+2) (L.getD i 0)

lemma PrefixVan.get {L : List (PowerSeries ℚ)} (hL : PrefixVan L) (i : ℕ) :
    Van ((i : ℤ)+2) (L.getD i 0) := by
  by_cases hi : i < L.length
  · exact hL i hi
  · rw [List.getD_eq_default L 0 (by omega)]
    exact q103 _

lemma PrefixVan.family {L : List (PowerSeries ℚ)} (hL : PrefixVan L) :
    BiVan 2 (family L) := by
  intro i
  simpa only [OMA.P_oeis_a277410.Source.family, PowerSeries.coeff_mk] using hL.get i

lemma PrefixVan.derived {L : List (PowerSeries ℚ)} (hL : PrefixVan L) (r : ℕ) :
    BiVan (2-r) (q6 L r) := by
  intro i
  simp only [q6, PowerSeries.coeff_mk]
  convert (hL.get i).iterate r using 1
  ring

lemma PrefixVan.forcing {L : List (PowerSeries ℚ)} (hL : PrefixVan L) :
    Van ((L.length : ℤ)+1) (forcing L) := by
  unfold OMA.P_oeis_a277410.Source.forcing
  split_ifs with hz
  · rw [hz]
    intro n hn
    have : n = 0 := by omega
    subst n
    simp
  · apply Van.add
    · have hlast : L.getLastD 0 = L.getD (L.length-1) 0 := by
        induction L using List.reverseRecOn with
        | nil => rfl
        | append_singleton L a ih =>
          rw [List.getLastD_concat, List.getD_append_right _ _ _ _ (by simp)]
          simp
      rw [hlast]
      convert (hL.get (L.length-1)).neg using 1
      omega
    · apply q111
      intro r hr
      apply Van.cmul
      have h := ((hL.family.pow (r+1)).mul (hL.derived (r+2))) (L.length-(r+1))
      have hr' := mem_range.mp hr
      convert h using 1
      push_cast
      omega

theorem q87 (k : ℕ) : Van ((k : ℤ)+2) (G k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hL : PrefixVan (q5 k) := by
      intro i hi
      rw [columns_length] at hi
      rw [q28 k i hi]
      exact ih i hi
    rw [q53]
    have h := hL.forcing.ode
    simpa [columns_length, add_assoc] using h

theorem q77 (k : ℕ) : Van ((k : ℤ)+1) (columnGF k) := by
  intro n hn
  simp only [columnGF, PowerSeries.coeff_mk, T]
  have h : PowerSeries.coeff n (PowerSeries.derivative ℚ (G k)) = 0 :=
    (q87 k).deriv n (by omega)
  rw [h, mul_zero]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

def q22 : PowerSeries ℚ →+ PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => n.factorial * PowerSeries.coeff n f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]

@[simp] lemma coeff_borel (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (q22 f) = n.factorial * PowerSeries.coeff n f := by
  simp [q22]

lemma q72 (c : ℚ) (f : PowerSeries ℚ) :
    q22 (PowerSeries.C c*f) = PowerSeries.C c*q22 f := by
  ext n
  simp [PowerSeries.coeff_C_mul, mul_left_comm]

lemma q34 (n : ℕ) (f : PowerSeries ℚ) :
    q22 ((n : PowerSeries ℚ)*f) = (n : PowerSeries ℚ)*q22 f := by
  simpa using q72 (n : ℚ) f

@[simp] lemma borel_C (c : ℚ) : q22 (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp

lemma q73 (f : PowerSeries ℚ) :
    q22 f = PowerSeries.C (PowerSeries.constantCoeff f) +
      PowerSeries.X*q22 (PowerSeries.derivative ℚ f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_borel, map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false,
      zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

def q26 (j d : ℕ) : PowerSeries ℚ := PowerSeries.X^d * PowerSeries.exp ℚ^j

def q16 (j d : ℕ) : PowerSeries ℚ := q22 (q26 j d)

lemma q30 (j : ℕ) :
    PowerSeries.derivative ℚ (PowerSeries.exp ℚ^j) =
      (j : PowerSeries ℚ)*PowerSeries.exp ℚ^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Derivation.leibniz, ih, PowerSeries.derivative_exp]
    push_cast
    ring

@[simp] lemma constant_eBasis (j d : ℕ) :
    PowerSeries.constantCoeff (q26 j d) = if d=0 then 1 else 0 := by
  cases d <;> simp [q26]

lemma q39 (j : ℕ) :
    PowerSeries.derivative ℚ (q26 j 0) = (j : PowerSeries ℚ)*q26 j 0 := by
  simpa only [q26, pow_zero, one_mul] using q30 j

lemma q41 (j d : ℕ) :
    PowerSeries.derivative ℚ (q26 j (d+1)) =
      ((d+1 : ℕ) : PowerSeries ℚ)*q26 j d + (j : PowerSeries ℚ)*q26 j (d+1) := by
  unfold q26
  rw [Derivation.leibniz, q30, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, Nat.add_sub_cancel]
  ring

lemma q102 (j : ℕ) :
    q16 j 0 * (1-(j : PowerSeries ℚ)*PowerSeries.X) = 1 := by
  have h := q73 (q26 j 0)
  rw [q39, q34, constant_eBasis, if_pos rfl, map_one] at h
  change q16 j 0 = 1+PowerSeries.X*((j : PowerSeries ℚ)*q16 j 0) at h
  linear_combination h

lemma q104 (j d : ℕ) :
    q16 j (d+1) * (1-(j : PowerSeries ℚ)*PowerSeries.X) =
      ((d+1 : ℕ) : PowerSeries ℚ)*PowerSeries.X*q16 j d := by
  have h := q73 (q26 j (d+1))
  rw [q41, map_add, q34, q34,
    constant_eBasis, if_neg (by omega), map_zero, zero_add] at h
  change q16 j (d+1) = PowerSeries.X*
    (((d+1 : ℕ) : PowerSeries ℚ)*q16 j d+(j : PowerSeries ℚ)*q16 j (d+1)) at h
  linear_combination h

theorem q79 (j d : ℕ) :
    q16 j d * (1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1) =
      (d.factorial : PowerSeries ℚ)*PowerSeries.X^d := by
  induction d with
  | zero => simpa using q102 j
  | succ d ih =>
    calc
      _ = (q16 j (d+1)*(1-(j : PowerSeries ℚ)*PowerSeries.X)) *
          (1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1) := by ring
      _ = ((d+1 : ℕ) : PowerSeries ℚ)*PowerSeries.X *
          (q16 j d*(1-(j : PowerSeries ℚ)*PowerSeries.X)^(d+1)) := by
            rw [q104]; ring
      _ = _ := by rw [ih, Nat.factorial_succ]; push_cast; ring

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

def q4 (j : ℕ) : Polynomial ℚ := 1-C (j : ℚ)*X

@[simp] lemma poly_coe_nat (n : ℕ) : ((n : Polynomial ℚ) : PowerSeries ℚ) = n :=
  map_natCast Polynomial.coeToPowerSeries.ringHom n

lemma q18 (j : ℕ) : q4 j ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  simp [q4] at this

lemma q36 (j : ℕ) (hj : 0 < j) : (q4 j).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · simp only [q4, coeff_sub, coeff_one, coeff_C_mul, coeff_X]
    norm_num
    exact_mod_cast Nat.ne_of_gt hj

lemma q48 (k : ℕ) : denominator k =
    ∏ j ∈ range (k+1), q4 (j+1)^(2*(k-j)+1) := by
  simp only [denominator, q4, Nat.cast_add, Nat.cast_one]

lemma q97 (j : ℕ) : (q4 j : PowerSeries ℚ) =
    1-(j : PowerSeries ℚ)*PowerSeries.X := by
  simp only [q4, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, map_natCast, poly_coe_nat]

lemma q56 (k : ℕ) : denominator k ≠ 0 := by
  rw [q48]
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact pow_ne_zero _ (q18 (j+1))

lemma q116 (n : ℕ) : (∑ j ∈ range n, (2*j+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma q29 (k : ℕ) : (denominator k).natDegree = (k+1)^2 := by
  rw [q48]
  rw [natDegree_prod _ _ (fun j hj => pow_ne_zero _ (q18 (j+1)))]
  simp only [natDegree_pow]
  have h : ∀ j, (q4 (j+1)).natDegree = 1 := fun j => q36 (j+1) (by omega)
  simp only [h, mul_one]
  calc
    _ = ∑ j ∈ range (k+1), (2*j+1) := by
      simpa using sum_range_reflect (fun j => 2*j+1) (k+1)
    _ = (k+1)^2 := q116 (k+1)

lemma q20 (k : ℕ) : 0 < (denominator k).natDegree := by
  rw [q29]
  positivity

lemma q57 (k i d : ℕ) (hi : i ≤ k) (hd : d ≤ 2*(k-i)) :
    q4 (i+1)^(d+1) ∣ denominator k := by
  apply (pow_dvd_pow _ (by omega : d+1 ≤ 2*(k-i)+1)).trans
  simpa [q4, denominator] using
    (dvd_prod_of_mem (fun j : ℕ => (1-C (j+1 : ℚ)*X : Polynomial ℚ)^(2*(k-j)+1))
      (mem_range.mpr (by omega : i < k+1)))

lemma q74 (j d : ℕ) (D : Polynomial ℚ) (hj : 0 < j) (hD : D ≠ 0)
    (hd : q4 j^(d+1) ∣ D) :
    ∃ N : Polynomial ℚ, N.natDegree < D.natDegree ∧
      q16 j d*(D : PowerSeries ℚ) = (N : PowerSeries ℚ) := by
  obtain ⟨R,hR⟩ := hd
  have hR0 : R ≠ 0 := by intro h; apply hD; rw [hR,h,mul_zero]
  have hdeg : D.natDegree = d+1+R.natDegree := by
    rw [hR, natDegree_mul (pow_ne_zero _ (q18 j)) hR0,
      natDegree_pow, q36 j hj, mul_one]
  refine ⟨C (d.factorial : ℚ)*X^d*R, ?_, ?_⟩
  · apply lt_of_le_of_lt natDegree_mul_le
    have h : (C (d.factorial : ℚ)*X^d : Polynomial ℚ).natDegree ≤ d :=
      (natDegree_C_mul_le _ _).trans (by simp)
    omega
  · rw [hR, Polynomial.coe_mul, Polynomial.coe_pow, ← mul_assoc]
    have h : q16 j d*(q4 j : PowerSeries ℚ)^(d+1) =
        (d.factorial : PowerSeries ℚ)*PowerSeries.X^d := by
      rw [q97]
      exact q79 j d
    rw [h]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, map_natCast, poly_coe_nat]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset

lemma q40 {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

lemma q84 (p : Polynomial ℚ) (j : ℕ) :
    q22 ((p : PowerSeries ℚ)*PowerSeries.exp ℚ^j) =
      ∑ d ∈ range (p.natDegree+1), PowerSeries.C (p.coeff d)*q16 j d := by
  have h : (p : PowerSeries ℚ) =
      ∑ d ∈ range (p.natDegree+1), PowerSeries.C (p.coeff d)*PowerSeries.X^d := by
    have h' := congrArg (fun q : Polynomial ℚ => (q : PowerSeries ℚ)) p.as_sum_range_C_mul_X_pow
    simpa only [q40, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X] using h'
  rw [h, sum_mul, map_sum]
  apply sum_congr rfl
  intro d hd
  rw [mul_assoc, q72]
  rfl

lemma q35 (p D : Polynomial ℚ) (j : ℕ)
    (hj : 0 < j) (hD : D ≠ 0) (hpos : 0 < D.natDegree)
    (hdiv : ∀ d ≤ p.natDegree, q4 j^(d+1) ∣ D) :
    ∃ N : Polynomial ℚ, N.natDegree < D.natDegree ∧
      q22 ((p : PowerSeries ℚ)*PowerSeries.exp ℚ^j)*(D : PowerSeries ℚ) = N := by
  have hex : ∀ d : ℕ, ∃ N : Polynomial ℚ, d ≤ p.natDegree →
      N.natDegree < D.natDegree ∧ q16 j d*(D : PowerSeries ℚ) = N := by
    intro d
    by_cases hd : d ≤ p.natDegree
    · obtain ⟨N,hN,heq⟩ := q74 j d D hj hD (hdiv d hd)
      exact ⟨N, fun _ => ⟨hN,heq⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose N hN using hex
  let S : Polynomial ℚ := ∑ d ∈ range (p.natDegree+1), C (p.coeff d)*N d
  refine ⟨S, ?_, ?_⟩
  · have h : S.natDegree ≤ D.natDegree-1 := by
      apply natDegree_sum_le_of_forall_le
      intro d hd
      have h' := (hN d (by simpa using mem_range.mp hd)).1
      exact (natDegree_C_mul_le _ _).trans (by omega)
    omega
  · rw [q84, sum_mul]
    change _ = ((∑ d ∈ range (p.natDegree+1), C (p.coeff d)*N d : Polynomial ℚ) : PowerSeries ℚ)
    rw [q40]
    apply sum_congr rfl
    intro d hd
    rw [mul_assoc, (hN d (by simpa using mem_range.mp hd)).2]
    simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open Polynomial Finset OMA.P_oeis_a277410.Source

lemma q59 (k : ℕ) (p : q0) (hp : Bounded (2*(k+1)) p)
    (h0 : p.coeff 0 = C (-1 : ℚ)) :
    q22 (q2 p) = -1 + ∑ i ∈ range (k+1),
      q22 ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1)) := by
  have hdeg : p.natDegree < k+2 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact hp.coeff_zero j (by omega)
  conv_lhs => rw [p.as_sum_range' (k+2) hdeg]
  rw [map_sum, map_sum, sum_range_succ']
  simp only [epEval_monomial, h0, pow_zero, mul_one, Polynomial.coe_C, borel_C]
  norm_num only [map_neg, map_one]
  ring

lemma q91 (k : ℕ) (p : q0) (hp : Bounded (2*(k+1)) p)
    (h0 : p.coeff 0 = C (-1 : ℚ)) :
    ∃ S : Polynomial ℚ, S.natDegree < (denominator k).natDegree ∧
      q22 (q2 p)*(denominator k : PowerSeries ℚ) = (S-denominator k : Polynomial ℚ) := by
  have hex : ∀ i : ℕ, ∃ N : Polynomial ℚ, i ≤ k →
      N.natDegree < (denominator k).natDegree ∧
      q22 ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1))*
        (denominator k : PowerSeries ℚ) = N := by
    intro i
    by_cases hi : i ≤ k
    · have hbound : (p.coeff (i+1)).natDegree ≤ 2*(k-i) := by
        have h := hp.coeff_degree (i+1)
        omega
      obtain ⟨N,hN,heq⟩ := q35 (p.coeff (i+1)) (denominator k)
        (i+1) (by omega) (q56 k) (q20 k)
        (fun d hd => q57 k i d hi (hd.trans hbound))
      exact ⟨N, fun _ => ⟨hN,heq⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose N hN using hex
  let S := ∑ i ∈ range (k+1), N i
  refine ⟨S, ?_, ?_⟩
  · have hs : S.natDegree ≤ (denominator k).natDegree-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have h := (hN i (by simpa using mem_range.mp hi)).1
      omega
    have hpos := q20 k
    omega
  · rw [q59 k p hp h0, add_mul, neg_one_mul, sum_mul]
    have hs : (∑ i ∈ range (k+1),
        q22 ((p.coeff (i+1) : PowerSeries ℚ)*PowerSeries.exp ℚ^(i+1))*
          (denominator k : PowerSeries ℚ)) = ∑ i ∈ range (k+1), (N i : PowerSeries ℚ) := by
      apply sum_congr rfl
      intro i hi
      exact (hN i (by simpa using mem_range.mp hi)).2
    rw [hs, Polynomial.coe_sub]
    change _ = ((∑ i ∈ range (k+1), N i : Polynomial ℚ) : PowerSeries ℚ) - _
    rw [q40]
    ring

theorem q55 (k : ℕ) : ∃ P : Polynomial ℚ,
    P.degree = (k*(k+1) : ℕ) ∧
    columnGF k*(denominator k : PowerSeries ℚ) =
      (P : PowerSeries ℚ)*PowerSeries.X^(k+1) := by
  obtain ⟨p,hp,heval⟩ := q95 k
  have hq0 : (q3 p).coeff 0 = C (-1 : ℚ) := by
    simp [coeff_epDeriv, hp.2]
  obtain ⟨S,hS,hN⟩ := q91 k (q3 p) hp.1.deriv hq0
  have hcol : columnGF k = q22 (q2 (q3 p)) := by
    rw [← q17, heval]
    rfl
  rw [← hcol] at hN
  let N := S-denominator k
  have hdeg : N.natDegree = (k+1)^2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt hS, q29]
  have hN0 : N ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    exact (Nat.pow_pos (by omega : 0 < k+1)).ne hdeg
  have hdiv : X^(k+1) ∣ N := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hD : Van 0 (denominator k : PowerSeries ℚ) := fun n hn => by omega
    have hv := (q77 k).mul hD n (by omega : (n : ℤ) < (k : ℤ)+1+0)
    rw [hN] at hv
    simpa only [Polynomial.coeff_coe] using hv
  obtain ⟨P,hP⟩ := hdiv
  have hP0 : P ≠ 0 := by intro hz; apply hN0; rw [hP,hz,mul_zero]
  have hPd : P.natDegree = k*(k+1) := by
    rw [hP, natDegree_mul (pow_ne_zero _ X_ne_zero) hP0, natDegree_pow,
      natDegree_X, mul_one] at hdeg
    nlinarith
  refine ⟨P, ?_, ?_⟩
  · rw [degree_eq_natDegree hP0, hPd]
  · rw [hN]
    change (N : PowerSeries ℚ) = _
    rw [hP, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_comm]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section Congruence
variable {R : Type*} [CommRing R]

def Agree (n : ℕ) (f g : PowerSeries R) : Prop := ∀ i < n, coeff i f = coeff i g

lemma q24 (n : ℕ) (f g : PowerSeries R) :
    Agree n f g ↔ X^n ∣ f-g := by
  simp only [X_pow_dvd_iff, map_sub, sub_eq_zero, Agree]

lemma Agree.mono {n m : ℕ} {f g : PowerSeries R} (h : Agree n f g) (hm : m ≤ n) :
    Agree m f g := fun i hi => h i (hi.trans_le hm)

lemma Agree.refl (n : ℕ) (f : PowerSeries R) : Agree n f f := fun _ _ => rfl

lemma Agree.add {n : ℕ} {f g u v : PowerSeries R} (h : Agree n f g) (h' : Agree n u v) :
    Agree n (f+u) (g+v) := by intro i hi; simp [h i hi, h' i hi]

lemma Agree.mul {n : ℕ} {f g u v : PowerSeries R} (h : Agree n f g) (h' : Agree n u v) :
    Agree n (f*u) (g*v) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=i := by simpa using hab
  rw [h a (by omega), h' b (by omega)]

lemma Agree.pow {n : ℕ} {f g : PowerSeries R} (h : Agree n f g) (r : ℕ) :
    Agree n (f^r) (g^r) :=
  (q24 _ _ _).mpr (((q24 _ _ _).mp h).trans (sub_dvd_pow_sub_pow f g r))

lemma q54 {f : PowerSeries R} (hf : constantCoeff f=0) {n r : ℕ} (h : n<r) :
    coeff n (f^r)=0 :=
  (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) r)) n h

lemma q21 (f g : PowerSeries R) (hg : constantCoeff g=0) (n : ℕ) :
    coeff n (f.subst g) = ∑ i ∈ range (n+1), coeff i f * coeff n (g^i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have hi0 := hi
  simp only [Function.mem_support] at hi0
  simp only [mem_coe, mem_range, not_lt] at hn
  have hni : n < i := by omega
  exact hi0 (by simp [q54 hg hni])

lemma Agree.subst_left {n : ℕ} {f g : PowerSeries R} (h : Agree n f g)
    (u : PowerSeries R) (hu : constantCoeff u=0) : Agree n (f.subst u) (g.subst u) := by
  intro i hi
  rw [q21 _ _ hu, q21 _ _ hu]
  apply sum_congr rfl
  intro j hj
  rw [h j (by have := mem_range.mp hj; omega)]

lemma q107 (f : PowerSeries R) (n : ℕ) : Agree n (trunc n f : PowerSeries R) f := by
  intro i hi
  simp [coeff_trunc, hi]

lemma Agree.deriv {n : ℕ} {f g : PowerSeries R} (h : Agree (n+1) f g) :
    Agree n (derivative R f) (derivative R g) := by
  intro i hi
  simp only [coeff_derivative, h (i+1) (by omega)]

lemma Agree.iterate_deriv {n r : ℕ} {f g : PowerSeries R} (h : Agree (n+r) f g) :
    Agree n ((derivative R)^[r] f) ((derivative R)^[r] g) := by
  intro i hi
  simp only [coeff_iterate_derivative, h (i+r) (by omega)]

end Congruence

abbrev q1 := PowerSeries (PowerSeries ℚ)

def q13 : q1 →+* q1 where
  toFun f := mk fun n => mk fun k => coeff n (coeff k f)
  map_zero' := by ext n k; simp
  map_one' := by ext n k; simp [coeff_one]; split_ifs <;> simp_all
  map_add' f g := by ext n k; simp
  map_mul' f g := by
    ext n k
    simp only [coeff_mk, coeff_mul, map_sum]
    rw [sum_comm]

@[simp] lemma coeff_swap (f : q1) (n k : ℕ) :
    coeff k (coeff n (q13 f)) = coeff n (coeff k f) := by simp [q13]

@[simp] lemma swap_swap (f : q1) : q13 (q13 f)=f := by ext n k; simp

@[simp] lemma swap_C (f : PowerSeries ℚ) : q13 (C f) = map C f := by
  ext n k
  simp only [coeff_swap, coeff_C, coeff_map]
  split_ifs <;> simp_all

@[simp] lemma swap_X : q13 (X : q1)=C X := by
  ext n k
  simp only [coeff_swap, coeff_X, coeff_C]
  split_ifs <;> simp_all [coeff_one, coeff_X]

@[simp] lemma swap_C_X : q13 (C X : q1)=X := by
  rw [← swap_X, swap_swap]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section General
variable {R : Type*} [CommRing R]

def q37 (r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  mk fun n => (n+r).choose r * coeff (n+r) f

@[simp] lemma coeff_hasse (r n : ℕ) (f : PowerSeries R) :
    coeff n (q37 r f) = (n+r).choose r * coeff (n+r) f := by simp [q37]

lemma q112 (r : ℕ) (p : Polynomial R) :
    q37 r (p : PowerSeries R) = (Polynomial.hasseDeriv r p : PowerSeries R) := by
  ext n
  simp [Polynomial.hasseDeriv_coeff]

lemma q115 (r : ℕ) (p : Polynomial R) :
    Polynomial.hasseDeriv r (p.map C) = (Polynomial.hasseDeriv r p).map C := by
  ext n
  simp [Polynomial.hasseDeriv_coeff]

lemma q65 (p : Polynomial R) (N : ℕ) (hp : p.natDegree < N)
    (h : PowerSeries R) :
    p.eval₂ C (X+h) = ∑ r ∈ range N, q37 r (p : PowerSeries R)*h^r := by
  rw [← Polynomial.eval_map, add_comm X h, ← Polynomial.taylor_eval X (p.map C) h]
  have hdeg : ((p.map C).taylor X).natDegree < N := by
    rw [Polynomial.natDegree_taylor]
    exact (Polynomial.natDegree_map_le).trans_lt hp
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply sum_congr rfl
  intro r hr
  rw [Polynomial.taylor_coeff, q115, Polynomial.eval_map,
    Polynomial.eval₂_C_X_eq_coe, q112]

lemma q98 (f h : PowerSeries R) (hh : constantCoeff h=0) (n N : ℕ) (hn : n<N) :
    coeff n (f.subst (X+h)) =
      coeff n (∑ r ∈ range N, q37 r f*h^r) := by
  have hh' : constantCoeff (X+h)=0 := by simp [hh]
  rw [← (q107 f (n+1)).subst_left (X+h) hh' n (by omega)]
  rw [subst_coe (HasSubst.of_constantCoeff_zero' hh')]
  change coeff n ((trunc (n+1) f).eval₂ C (X+h)) = _
  rw [q65 _ N ((natDegree_trunc_lt f n).trans_le (by omega)), map_sum, map_sum]
  apply sum_congr rfl
  intro r hr
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=n := by simpa using hab
  by_cases hbr : b < r
  · simp [q54 hh hbr]
  · simp only [coeff_hasse, Polynomial.coeff_coe, coeff_trunc, if_pos (by omega : a+r<n+1)]

end General

lemma q69 (r : ℕ) (f : PowerSeries ℚ) :
    q37 r f = C ((r.factorial : ℚ)⁻¹)*(derivative ℚ)^[r] f := by
  ext n
  rw [coeff_hasse, coeff_C_mul, coeff_iterate_derivative,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have h : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

@[simp] lemma hasse_swap (r : ℕ) (f : q1) :
    coeff r (q13 f) = mk (fun n => coeff r (coeff n f)) := by ext n; simp

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

def q15 (r : ℕ) (F : q1) : q1 := mk fun k => q37 r (coeff k F)
def q11 (r : ℕ) (F : q1) : q1 := mk fun k => (derivative ℚ)^[r] (coeff k F)

lemma q109 (r : ℕ) (f : q1) : q13 (q37 r f) = q15 r (q13 f) := by
  ext k n
  simp only [coeff_swap, coeff_hasse, q15, coeff_mk]
  rw [← map_natCast C, coeff_C_mul]

lemma q96 (r : ℕ) (F : q1) :
    q15 r F = C (C ((r.factorial : ℚ)⁻¹))*q11 r F := by
  apply PowerSeries.ext
  intro k
  simp only [q15, q11, coeff_mk, coeff_C_mul, q69]

set_option maxRecDepth 1000 in
lemma q68 (r : ℕ) (f g : q1) :
    q13 (q37 r f*(-C X*g)^r) =
      C (C ((-1 : ℚ)^r))*X^r*(q15 r (q13 f)*(q13 g)^r) := by
  rw [map_mul, map_pow, q109, map_mul, map_neg, swap_C_X, mul_pow, neg_pow]
  simp only [map_pow, map_neg, map_one]
  ring

lemma q31 (r k : ℕ) (f g : q1) :
    coeff k (q13 (q37 r f*(-C X*g)^r)) =
      if r ≤ k then C ((-1 : ℚ)^r)*coeff (k-r) (q15 r (q13 f)*(q13 g)^r) else 0 := by
  rw [q68, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

lemma q60 (f g : q1) (hg : constantCoeff g=0) (k : ℕ) :
    coeff k (q13 (f.subst (X-C X*g))) =
      ∑ r ∈ range (k+1), C ((-1 : ℚ)^r)*
        coeff (k-r) (q15 r (q13 f)*(q13 g)^r) := by
  apply PowerSeries.ext
  intro n
  have hh : constantCoeff (-C X*g : q1)=0 := by simp [hg]
  rw [coeff_swap]
  rw [show (X-C X*g : q1)=X+(-C X*g) by ring,
    q98 f (-C X*g) hh n (n+k+1) (by omega), map_sum, map_sum]
  have hc : ∀ r, coeff k (coeff n (q37 r f*(-C X*g)^r)) =
      coeff n (coeff k (q13 (q37 r f*(-C X*g)^r))) := fun r => (coeff_swap _ k n).symm
  simp_rw [hc]
  trans ∑ r ∈ range (k+1), coeff n (coeff k (q13 (q37 r f*(-C X*g)^r)))
  · symm
    apply sum_subset (range_mono (by omega))
    intro r hr hrk
    have hr' : ¬r ≤ k := by have := mem_range.not.mp hrk; omega
    rw [q31, if_neg hr', map_zero]
  · rw [map_sum]
    apply sum_congr rfl
    intro r hr
    rw [q31, if_pos (by have := mem_range.mp hr; omega)]

lemma q100 (f g : q1) (hg : constantCoeff g=0) (k : ℕ) :
    coeff k (q13 (f.subst (X-C X*g))) =
      ∑ r ∈ range (k+1), C (((-1 : ℚ)^r)/(r.factorial : ℚ))*
        coeff (k-r) ((q13 g)^r*q11 r (q13 f)) := by
  rw [q60 f g hg k]
  apply sum_congr rfl
  intro r hr
  rw [q96, mul_assoc, coeff_C_mul, ← mul_assoc, ← map_mul]
  rw [div_eq_mul_inv, mul_comm (q11 r (q13 f))]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset OMA.P_oeis_a277410.Source

def q120 : q1 := mk G
def q119 : q1 := q11 1 q120
def xG : q1 := q13 q120
def xA : q1 := q13 q119

@[simp] lemma coeff_GF (k : ℕ) : coeff k q120=G k := by simp [q120]
@[simp] lemma coeff_AF (k : ℕ) : coeff k q119=derivative ℚ (G k) := by simp [q119, q11]

lemma q110 (r s : ℕ) (F : q1) : q11 r (q11 s F)=q11 (r+s) F := by
  apply PowerSeries.ext
  intro k
  simp only [q11, coeff_mk, Function.iterate_add_apply]

lemma q80 (k : ℕ) (hk : 0<k) :
    forcing (q5 k) = -G (k-1) + ∑ r ∈ range k,
      C (((-1 : ℚ)^r)/(r+1).factorial)*
        coeff (k-(r+1)) (q120^(r+1)*q11 (r+2) q120) := by
  have hf : Agree k (family (q5 k)) q120 := by
    intro i hi
    simp only [family, coeff_mk, coeff_GF, q28 k i hi]
  have hd : ∀ r, Agree k (q6 (q5 k) r) (q11 r q120) := by
    intro r i hi
    simp only [q6, q11, coeff_mk, coeff_GF, q28 k i hi]
  rw [forcing, columns_length, if_neg (by omega), q10, columns_length,
    q28 k (k-1) (by omega)]
  congr 1
  apply sum_congr rfl
  intro r hr
  congr 1
  exact ((hf.pow (r+1)).mul (hd (r+2))) _ (by have := mem_range.mp hr; omega)

lemma q32 : constantCoeff xG=0 := by
  apply PowerSeries.ext
  intro k
  have h := coeff_swap q120 0 k
  simpa only [xG, coeff_GF, coeff_zero_eq_constantCoeff, constant_G, map_zero] using h

lemma q66 : coeff 1 xG=0 := by
  apply PowerSeries.ext
  intro k
  change coeff k (coeff 1 (q13 q120))=0
  rw [coeff_swap, coeff_GF]
  exact q87 k 1 (by omega)

lemma q45 : constantCoeff xA=0 := by
  rw [← coeff_zero_eq_constantCoeff]
  apply PowerSeries.ext
  intro k
  rw [xA, coeff_swap, coeff_AF, coeff_derivative]
  simp [q87 k 1 (by omega)]

lemma q93 : derivative (PowerSeries ℚ) xG=xA := by
  ext n k
  change coeff k (coeff n (derivative (PowerSeries ℚ) (q13 q120))) =
    coeff k (coeff n (q13 q119))
  have hn : (n+1 : PowerSeries ℚ)=C (n+1 : ℚ) := by simp
  rw [coeff_derivative, hn, coeff_mul_C, coeff_swap, coeff_swap,
    coeff_AF, coeff_derivative, coeff_GF]

@[simp] lemma innerD_zero (F : q1) : q11 0 F=F := by
  apply PowerSeries.ext
  intro k
  simp [q11]

lemma q64 : xA.subst (X-C X*xG)=X+(1-C X)*xG := by
  apply (show Function.Injective q13 from fun f g h => by simpa using congrArg q13 h)
  apply PowerSeries.ext
  intro k
  rw [q100 xA xG q32 k]
  simp only [xA, xG, swap_swap, map_add, map_mul, map_sub, map_one, swap_X, swap_C_X]
  cases k with
  | zero =>
    have h := q89 0
    simp only [forcing, q5, List.length_nil, ↓reduceIte] at h
    have he : derivative ℚ (G 0)=X+G 0 := by linear_combination h
    simpa [q120, q119, q11] using he
  | succ k =>
    rw [sum_range_succ']
    have hs : (∑ r ∈ range (k+1), C (((-1 : ℚ)^(r+1))/(r+1).factorial)*
        coeff (k+1-(r+1)) (q120^(r+1)*q11 (r+1) q119)) =
        -(∑ r ∈ range (k+1), C (((-1 : ℚ)^r)/(r+1).factorial)*
        coeff (k+1-(r+1)) (q120^(r+1)*q11 (r+2) q120)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro r hr
      rw [q119, q110]
      simp [pow_succ, neg_div, mul_neg]
    rw [hs]
    have hg := q89 (k+1)
    rw [q80 (k+1) (by omega)] at hg
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      map_one, one_mul, Nat.sub_zero, innerD_zero,
      coeff_AF, coeff_succ_C, zero_add, sub_mul, one_mul,
      map_sub, coeff_succ_X_mul, coeff_GF]
    simp only [Nat.add_sub_cancel] at hg
    linear_combination hg

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

section General
variable {R : Type*} [CommRing R]

lemma q51 (n r : ℕ) (g h : PowerSeries R)
    (he : Agree n g h) (hg : constantCoeff g=0) (hh : constantCoeff h=0) :
    X^(n+r) ∣ g^(r+1)-h^(r+1) := by
  have hd := (q24 n g h).mp he
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    have ha : X^(n+(r+1)) ∣ (g^(r+1)-h^(r+1))*g := by
      convert mul_dvd_mul ih (X_dvd_iff.mpr hg) using 1
      ring
    have hb : X^(n+(r+1)) ∣ (g-h)*h^(r+1) := by
      convert mul_dvd_mul hd (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hh) (r+1)) using 1
      ring
    convert dvd_add ha hb using 1
    ring

lemma Agree.subst_right_gain {n : ℕ} {g h : PowerSeries R} (he : Agree n g h)
    (hg : constantCoeff g=0) (hh : constantCoeff h=0) (f : PowerSeries R)
    (hf : ∀ i<2, coeff i f=0) : Agree (n+1) (f.subst g) (f.subst h) := by
  intro i hi
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hh)]
  apply finsum_congr
  intro r
  rcases r with _ | _ | r
  · simp [hf 0 (by omega)]
  · simp [hf 1 (by omega)]
  · have hp := (q24 _ _ _).mpr (q51 n (r+1) g h he hg hh)
    rw [hp i (by omega)]

end General

lemma Agree.primitive {n : ℕ} {f g : q1}
    (h : Agree n (derivative (PowerSeries ℚ) f) (derivative (PowerSeries ℚ) g))
    (hc : constantCoeff f=constantCoeff g) : Agree (n+1) f g := by
  intro i hi
  cases i with
  | zero => simpa using hc
  | succ i =>
    have he := h i (by omega)
    rw [coeff_derivative, coeff_derivative] at he
    have hn : (i+1 : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hh := congrArg (constantCoeff (R := ℚ)) hz
      have hq : (i : ℚ)+1 ≠ 0 := by positivity
      exact hq (by simpa using hh)
    exact mul_right_cancel₀ hn he

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

def q12 : Polynomial (Polynomial ℚ) →+* q1 :=
  Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)

@[simp] lemma coeff_embed (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    coeff n (q12 p) = (p.coeff n : PowerSeries ℚ) := by simp [q12]

@[simp] lemma embed_X : q12 Polynomial.X=X := by simp [q12]
@[simp] lemma embed_C (p : Polynomial ℚ) : q12 (Polynomial.C p)=C (p : PowerSeries ℚ) := by
  simp [q12]

lemma q90 (n : ℕ) (p : Polynomial ℚ) :
    q12 (Polynomial.monomial n p) = C (p : PowerSeries ℚ)*X^n := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, embed_C, embed_X]

lemma q92 (p q : Polynomial (Polynomial ℚ)) (hq : constantCoeff (q12 q)=0) :
    q12 (p.comp q) = (q12 p).subst (q12 q) := by
  have hq' := HasSubst.of_constantCoeff_zero' hq
  induction p using Polynomial.induction_on' with
  | add p s hp hs => simp only [Polynomial.add_comp, map_add, subst_add hq', hp, hs]
  | monomial n c =>
    simp only [Polynomial.monomial_comp, map_mul, map_pow, embed_C, q90,
      subst_mul hq', subst_C, subst_pow hq', subst_X hq']
    rfl

lemma q38 (p : Polynomial (Polynomial ℚ)) :
    (OMA.S_oeis_a277410.integ p).coeff 0=0 := by
  simp [OMA.S_oeis_a277410.integ, Polynomial.sum_def, Polynomial.coeff_monomial]

lemma q70 (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (OMA.S_oeis_a277410.integ p).coeff (n+1)=
      Polynomial.C ((n+1 : ℚ)⁻¹)*p.coeff n := by
  simp only [OMA.S_oeis_a277410.integ, Polynomial.sum_def, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Nat.add_right_cancel_iff]
  rw [sum_eq_single n]
  · simp
  · intro i hi hin
    simp [hin]
  · intro hn
    simp [Polynomial.notMem_support_iff.mp hn]

lemma q47 (p : Polynomial (Polynomial ℚ)) :
    constantCoeff (q12 (OMA.S_oeis_a277410.integ p))=0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_embed, q38, Polynomial.coe_zero]

lemma q42 (p : Polynomial (Polynomial ℚ)) :
    derivative (PowerSeries ℚ) (q12 (OMA.S_oeis_a277410.integ p))=q12 p := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_embed, q70, Polynomial.coe_mul, Polynomial.coe_C,
    coeff_embed]
  have hn : (n+1 : PowerSeries ℚ)=C (n+1 : ℚ) := by simp
  have hn0 : (n+1 : ℚ) ≠ 0 := by positivity
  rw [hn]
  calc
    _ = C ((n+1 : ℚ)⁻¹)*C (n+1 : ℚ)*(p.coeff n : PowerSeries ℚ) := by ring
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]

lemma q27 (n : ℕ) : constantCoeff (q12 (OMA.S_oeis_a277410.iter n))=0 := by
  induction n with
  | zero => simp [OMA.S_oeis_a277410.iter]
  | succ n ih =>
    rw [OMA.S_oeis_a277410.iter, map_add, embed_X, q92]
    · have hh : constantCoeff
          (q12 (Polynomial.C Polynomial.X * OMA.S_oeis_a277410.iter n +
            Polynomial.C (1-Polynomial.X)*Polynomial.X))=0 := by simp [ih]
      rw [map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff,
        q21 _ _ hh]
      simp [q38]
    · simp [ih]

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries

lemma q82 : xA=X+xG.subst (C X*xA+(1-C X)*X) := by
  let F : q1 := X-C X*xG
  let U : q1 := C X*xA+(1-C X)*X
  have hF0 : constantCoeff F=0 := by simp [F, q32]
  have hU0 : constantCoeff U=0 := by simp [U, q45]
  have hF := HasSubst.of_constantCoeff_zero' hF0
  have hU := HasSubst.of_constantCoeff_zero' hU0
  have hF1 : IsUnit (coeff 1 F) := by
    simp [F, q66, coeff_C_mul]
  let V := F.substInvOfIsUnit hF1
  have hV := HasSubst.substInvOfIsUnit F hF1
  have hFV : F.subst V=X := F.subst_substInvOfIsUnit_right hF0 hF1
  have hUF : U.subst F=X := by
    have hs1 : (1 : q1).subst F=1 := by rw [← coe_substAlgHom hF, map_one]
    simp only [U, subst_add hF, subst_mul hF, subst_sub hF, subst_C, subst_X hF,
      hs1]
    change C X*(xA.subst F)+(1-C X)*F=X
    rw [show F=X-C X*xG from rfl, q64]
    ring
  have hUV : U=V := by
    calc
      U = U.subst X := (X_subst U).symm
      _ = U.subst (F.subst V) := by rw [hFV]
      _ = PowerSeries.subst V (U.subst F) := (subst_comp_subst_apply hF hV U).symm
      _ = V := by rw [hUF, subst_X hV]
  have hFU : F.subst U=X := by rw [hUV]; exact hFV
  simp only [F, subst_sub hU, subst_X hU, subst_mul hU, subst_C] at hFU
  change U-C X*xG.subst U=X at hFU
  have hC : (C X : q1) ≠ 0 := by
    intro h
    have hh := congrArg constantCoeff h
    simp at hh
  have he : C X*xA=C X*(X+xG.subst U) := by
    dsimp [U] at hFU ⊢
    linear_combination hFU
  exact mul_left_cancel₀ hC he

end OMA.P_oeis_a277410
end

noncomputable section
namespace OMA.P_oeis_a277410
open PowerSeries Finset

lemma Agree.trans {R : Type*} [CommRing R] {n : ℕ} {f g h : PowerSeries R}
    (hfg : Agree n f g) (hgh : Agree n g h) : Agree n f h :=
  fun i hi => (hfg i hi).trans (hgh i hi)

theorem q108 (n : ℕ) : Agree (n+1) (q12 (OMA.S_oeis_a277410.iter n)) xA := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp [OMA.S_oeis_a277410.iter, coeff_zero_eq_constantCoeff, q45]
  | succ n ih =>
    let U : q1 := C X*q12 (OMA.S_oeis_a277410.iter n)+(1-C X)*X
    let V : q1 := C X*xA+(1-C X)*X
    have hU : constantCoeff U=0 := by simp [U, q27]
    have hV : constantCoeff V=0 := by simp [V, q45]
    have hi : Agree (n+2) (q12 (OMA.S_oeis_a277410.integ (OMA.S_oeis_a277410.iter n))) xG := by
      apply Agree.primitive
      · rw [q42, q93]
        exact ih
      · rw [q47, q32]
    have hUV : Agree (n+1) U V :=
      ((Agree.refl _ (C X)).mul ih).add (Agree.refl _ _)
    have hG : ∀ i<2, coeff i xG=0 := by
      intro i hi
      rcases (by omega : i=0 ∨ i=1) with rfl | rfl
      · simpa only [coeff_zero_eq_constantCoeff] using q32
      · exact q66
    have hc := (hi.subst_left U hU).trans (hUV.subst_right_gain hU hV xG hG)
    have hn : q12 (OMA.S_oeis_a277410.iter (n+1)) =
        X+(q12 (OMA.S_oeis_a277410.integ (OMA.S_oeis_a277410.iter n))).subst U := by
      rw [OMA.S_oeis_a277410.iter, map_add, embed_X, q92]
      · simp [U]
      · simp [q27]
    rw [hn, q82]
    exact (Agree.refl _ X).add hc

theorem q78 (n k : ℕ) :
    ((OMA.S_oeis_a277410.iter n).coeff n).coeff k =
      coeff n (derivative ℚ (OMA.P_oeis_a277410.Source.G k)) := by
  have h := congrArg (coeff k) (q108 n n (by omega))
  simpa only [coeff_embed, Polynomial.coeff_coe, xA, coeff_swap, coeff_AF] using h

theorem q106 (n k : ℕ) : OMA.S_oeis_a277410.T n k=OMA.P_oeis_a277410.Source.T n k := by
  simp only [OMA.S_oeis_a277410.T, OMA.P_oeis_a277410.Source.T, q78]

theorem full_iteration_formula : type_of% @OMA.S_oeis_a277410.main := by
  intro k
  obtain ⟨P,hP,heq⟩ := q55 k
  refine ⟨P, Polynomial.natDegree_eq_of_degree_eq_some hP, ?_⟩
  have hden : (OMA.P_oeis_a277410.Source.denominator k : PowerSeries ℚ)=
      ∏ j ∈ range (k+1), (1-((j : ℚ)+1) • X)^(2*(k-j)+1) := by
    unfold OMA.P_oeis_a277410.Source.denominator
    rw [show ((∏ j ∈ range (k+1),
      (1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1) : Polynomial ℚ) : PowerSeries ℚ)=
      ∏ j ∈ range (k+1), (((1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1) : Polynomial ℚ) : PowerSeries ℚ)
      from map_prod Polynomial.coeToPowerSeries.ringHom
        (fun j : ℕ => (1-Polynomial.C (j+1 : ℚ)*Polynomial.X)^(2*(k-j)+1)) (range (k+1))]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, smul_eq_C_mul]
  simpa only [q106, ← hden, OMA.P_oeis_a277410.Source.columnGF] using heq

end OMA.P_oeis_a277410
end

theorem OMA.solution : type_of% @OMA.S_oeis_a277410.main :=
  OMA.P_oeis_a277410.full_iteration_formula
