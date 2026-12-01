import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-! The divisor-sum gap for all positive exponents on the supports {3,5,7}, {3,5,11}, and {3,5,13}. Rational interval bounds cover the infinite exponent ranges. The boundary rectangles use exact prime-power divisibility and kernel-checked finite arithmetic. The multiplicativity argument follows the earlier merged A245212 reduction. -/
open Finset
namespace A245212Local

def geom (p e : ℕ) : ℕ := ∑ j ∈ range (e+1), p^j
def moment (p e : ℕ) : ℕ := ∑ j ∈ range (e+1), p^j*(j+1)
def top (p e : ℕ) := p^e*(e+1)

lemma power_id (p e : ℕ) (hp : 1 ≤ p) :
    (p-1)*geom p e+1=p^(e+1) ∧ (p-1)*moment p e+geom p e=p*top p e := by
  rw [show p*top p e = (e+1)*p^(e+1) by unfold top; rw [pow_succ]; ring]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  unfold geom moment
  simp only [Nat.add_one_sub_one]
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨h₁,h₂⟩ := ih
    rw [sum_range_succ (fun j => (p+1)^j) (e+1),
      sum_range_succ (fun j => (p+1)^j*(j+1)) (e+1),pow_succ (p+1) (e+1)]
    constructor <;> nlinarith only [h₁,h₂]

lemma remainder_dvd (p e W S T : ℕ) (hp : 1 ≤ p)
    (balance : W*moment p e+S*geom p e = 2*T*top p e) :
    (p^e : ℤ) ∣ (W : ℤ)-((p:ℤ)-1)*S := by
  obtain ⟨hg,hw⟩ := power_id p e hp
  zify [hp] at hg hw balance
  simp only [top, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hw balance
  rw [pow_succ] at hg
  use -((p:ℤ)*((p:ℤ)-1)*(e+1)*W - (p:ℤ)*(W-((p:ℤ)-1)*S) - 2*T*(e+1)*((p:ℤ)-1)^2)
  linear_combination (norm := ring_nf) -(W : ℤ)*((p:ℤ)-1)*hw -
    (((p:ℤ)-1)*(S:ℤ)-(W:ℤ))*hg + ((p:ℤ)-1)^2*balance

def geomRatio (p e : ℕ) : ℚ := (geom p e : ℚ)/(top p e)
def momentRatio (p e : ℕ) : ℚ := (moment p e : ℚ)/(top p e)

lemma geomRatio_avg (p e : ℕ) (hp : 1 ≤ p) :
    geomRatio p e = (∑ j ∈ range (e+1), ((p:ℚ)⁻¹)^j)/(e+1 : ℕ) := by
  have h : (p:ℚ)≠0 := by positivity
  rw [geomRatio,top,Nat.cast_mul,Nat.cast_pow,div_mul_eq_div_div,geom,Nat.cast_sum]
  congr 1
  rw [Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun j => ((p:ℚ)⁻¹)^j) (e+1)]
  apply sum_congr rfl
  intro j hj
  have hje : j ≤ e := by simpa using Finset.mem_range.mp hj
  push_cast
  rw [inv_pow, div_eq_iff (pow_ne_zero e h)]
  rw [inv_mul_eq_div, eq_div_iff (pow_ne_zero _ h), ← pow_add, Nat.add_sub_of_le hje]

lemma geomRatio_anti (p : ℕ) (hp : 1≤p) : Antitone (geomRatio p) := by
  apply antitone_nat_of_succ_le
  intro e
  rw [geomRatio_avg p _ hp,geomRatio_avg p _ hp,sum_range_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx : (0 : ℚ) ≤ (p:ℚ)⁻¹ := by positivity
  have hx' : (p:ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have H : ∑ _j ∈ range (e+1), ((p:ℚ)⁻¹)^(e+1) ≤ ∑ j ∈ range (e+1), ((p:ℚ)⁻¹)^j :=
    sum_le_sum (fun j hj => pow_le_pow_of_le_one hx hx' (Finset.mem_range.mp hj).le)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  linarith

lemma top_pos {p : ℕ} (hp : 1 ≤ p) (e : ℕ) : 0 < top p e := by unfold top; positivity

lemma affine {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    ((p:ℚ)-1)*momentRatio p e + geomRatio p e = p := by
  have hn : (top p e : ℚ) ≠ 0 := by exact_mod_cast (top_pos hp e).ne'
  have h := (power_id p e hp).2
  qify [hp] at h
  unfold momentRatio geomRatio
  field_simp
  linarith

def low (p e : ℕ) : ℚ :=
  if e=0 then 0 else geomRatio p (min e 8) * ((min e 8:ℕ)+1) / ((e:ℚ)+1)
def high (p e : ℕ) : ℚ :=
  if e≤8 then geomRatio p e else (p:ℚ) / (((p:ℚ)-1)*(e+1))

lemma low_le {p e : ℕ} (hp : 1 ≤ p) : low p e ≤ geomRatio p e := by
  unfold low
  split_ifs with h
  · unfold geomRatio; positivity
  rw [geomRatio_avg p _ hp,geomRatio_avg p _ hp]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]
  gcongr
  exact min_le_left _ _

lemma le_high {p e : ℕ} (hp : 2≤p) : geomRatio p e ≤ high p e := by
  unfold high
  split_ifs with h
  · rfl
  have pos : (0:ℚ) < p-1 := by
    have h2 : (2:ℚ)≤p := by exact_mod_cast hp
    linarith
  have H := (power_id p e (by omega)).1
  qify [show 1≤p by omega] at H
  unfold geomRatio top
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ] at H
  have A : (geom p e:ℚ)*((p:ℚ)-1) ≤ p*p^e := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right A (show 0≤(e:ℚ)+1 by positivity)]

structure Box where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq,Repr

def Fits (B : Box) (e : ℕ) : Prop := B.lo ≤ e ∧ (B.hi=0 ∨ e≤B.hi)

lemma ratio_bounds {p e : ℕ} (hp : 2 ≤ p) {B : Box} (h : Fits B e) :
    low p B.hi ≤ geomRatio p e ∧ geomRatio p e ≤ high p B.lo := by
  constructor
  · rcases h.2 with hz|he
    · simp only [low,hz,if_pos rfl]
      unfold geomRatio
      positivity
    · exact (low_le (by omega)).trans ((geomRatio_anti p (by omega)) he)
  · exact ((geomRatio_anti p (by omega)) h.1).trans (le_high hp)

def weightLo (p : ℕ) (B : Box) := ((p:ℚ)-high p B.lo)/((p:ℚ)-1)
def weightHi (p : ℕ) (B : Box) := ((p:ℚ)-low p B.hi)/((p:ℚ)-1)

lemma weight_bounds {p e : ℕ} (hp : 2 ≤ p) {B : Box} (h : Fits B e) :
    weightLo p B ≤ momentRatio p e ∧ momentRatio p e ≤ weightHi p B := by
  obtain ⟨l,u⟩ := ratio_bounds hp h
  have pos : 0 < (p:ℚ)-1 := by
    have h2 : (2:ℚ)≤p := by exact_mod_cast hp
    linarith
  have eq := affine (show 1≤p by omega) e
  constructor
  · rw [weightLo,div_le_iff₀ pos]; linarith
  · rw [weightHi,le_div_iff₀ pos]; linarith

def Safe (p q r a b c : ℕ) : Prop :=
  moment p a * moment q b * moment r c + geom p a * geom q b * geom r c ≠
    2 * (top p a * top q b * top r c)

def Valid (p q r : ℕ) (A B C : Box) : Prop :=
  ∀ a b c, Fits A a → Fits B b → Fits C c → Safe p q r a b c
def V7 (A B C : Box) : Prop := Valid 3 5 7 A B C
def V11 (A B C : Box) : Prop := Valid 3 5 11 A B C
def V13 (A B C : Box) : Prop := Valid 3 5 13 A B C

def cutLow (A : Box) (k : ℕ) : Box := ⟨A.lo,k⟩
def cutHigh (A : Box) (k : ℕ) : Box := ⟨k+1,A.hi⟩

lemma sA {p q r k : ℕ} {A B C : Box}
    (l : Valid p q r (cutLow A k) B C) (h : Valid p q r (cutHigh A k) B C) : Valid p q r A B C := by
  intro a b c ha hb hc
  by_cases H : a≤k
  · exact l _ _ _ ⟨ha.1,Or.inr H⟩ hb hc
  · exact h _ _ _ ⟨by change k+1≤a; omega,ha.2⟩ hb hc

lemma rotate {p q r a b c : ℕ} : Safe q r p b c a → Safe p q r a b c := by
  unfold Safe
  convert id using 1 <;> ring_nf

lemma cy {p q r : ℕ} {A B C : Box} (h : Valid q r p B C A) : Valid p q r A B C := by
  intro a b c ha hb hc
  exact rotate (h _ _ _ hb hc ha)

lemma normalized {p q r a b c : ℕ} (hp : 1≤p) (hq : 1≤q) (hr : 1≤r)
    (h : ¬ Safe p q r a b c) :
    momentRatio p a * momentRatio q b * momentRatio r c +
      geomRatio p a * geomRatio q b * geomRatio r c = 2 := by
  classical
  obtain eq := not_not.mp h
  have hp' : (top p a : ℚ) ≠ 0 := by exact_mod_cast (top_pos hp a).ne'
  have hq' : (top q b : ℚ) ≠ 0 := by exact_mod_cast (top_pos hq b).ne'
  have hr' : (top r c : ℚ) ≠ 0 := by exact_mod_cast (top_pos hr c).ne'
  unfold momentRatio geomRatio
  field_simp
  qify at eq
  linarith

def upper (p q r : ℕ) (A B C : Box) :=
  weightHi p A * weightHi q B * weightHi r C + high p A.lo * high q B.lo * high r C.lo

def lower (p q r : ℕ) (A B C : Box) :=
  weightLo p A * weightLo q B * weightLo r C + low p A.hi * low q B.hi * low r C.hi

lemma mul3_le {a b c A B C : ℚ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hA : a≤A) (hB : b≤B) (hC : c≤C) : a*b*c ≤ A*B*C :=
  mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
    (mul_nonneg (ha.trans hA) (hb.trans hB))

lemma vU {p q r : ℕ} {A B C : Box} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (test : upper p q r A B C < 2) : Valid p q r A B C := by
  intro a b c ha hb hc
  by_contra h
  have H := normalized (by omega : 1≤p) (by omega : 1≤q) (by omega : 1≤r) h
  have gn (s t : ℕ) : 0 ≤ geomRatio s t := by unfold geomRatio; positivity
  have wn (s t : ℕ) : 0 ≤ momentRatio s t := by unfold momentRatio; positivity
  apply (not_le_of_gt test)
  rw [← H]
  unfold upper
  exact add_le_add
    (mul3_le (wn _ _) (wn _ _) (wn _ _) (weight_bounds hp ha).2 (weight_bounds hq hb).2 (weight_bounds hr hc).2)
    (mul3_le (gn _ _) (gn _ _) (gn _ _) (ratio_bounds hp ha).2 (ratio_bounds hq hb).2 (ratio_bounds hr hc).2)

lemma vL {p q r : ℕ} {A B C : Box} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (hn : 0 ≤ weightLo p A ∧ 0 ≤ weightLo q B ∧ 0 ≤ weightLo r C ∧
      0 ≤ low p A.hi ∧ 0 ≤ low q B.hi ∧ 0 ≤ low r C.hi)
    (test : 2 < lower p q r A B C) : Valid p q r A B C := by
  intro a b c ha hb hc
  by_contra h
  have H := normalized (by omega : 1≤p) (by omega : 1≤q) (by omega : 1≤r) h
  obtain ⟨w1,w2,w3,g1,g2,g3⟩ := hn
  apply (not_le_of_gt test)
  rw [← H]
  unfold lower
  exact add_le_add
    (mul3_le w1 w2 w3 (weight_bounds hp ha).1 (weight_bounds hq hb).1 (weight_bounds hr hc).1)
    (mul3_le g1 g2 g3 (ratio_bounds hp ha).1 (ratio_bounds hq hb).1 (ratio_bounds hr hc).1)

def fastGeom (p e : ℕ) := (p^(e+1)-1)/(p-1)
def fastMoment (p e : ℕ) := (p*top p e-fastGeom p e)/(p-1)

lemma fast_eq (p e : ℕ) (hp : 2 ≤ p) :
    fastGeom p e = geom p e ∧ fastMoment p e = moment p e := by
  obtain ⟨h₁,h₂⟩ := power_id p e (by omega)
  have h : fastGeom p e = geom p e := by
    rw [fastGeom,←h₁,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨h,?_⟩
  rw [fastMoment,h,←h₂,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

def singleCheck (p lo k W S T : ℕ) : Bool :=
  decide (¬ (p^k : ℤ) ∣ (W:ℤ)-((p:ℤ)-1)*S) &&
  (List.range k).all fun e => decide (e < lo ∨ W*fastMoment p e+S*fastGeom p e ≠ 2*T*top p e)

def rectangle (p q r : ℕ) (A B C : Box) (k : ℕ) : Bool :=
  (List.range (B.hi+1-B.lo)).all fun j =>
    (List.range (C.hi+1-C.lo)).all fun i =>
      let b := j+B.lo
      let c := i+C.lo
      singleCheck p A.lo k (fastMoment q b*fastMoment r c) (fastGeom q b*fastGeom r c)
        (top q b*top r c)

lemma vR {p q r k : ℕ} {A B C : Box} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (hbnd : B.hi ≠ 0 ∧ C.hi ≠ 0) (test : rectangle p q r A B C k = true) :
    Valid p q r A B C := by
  intro a b c ha hb hc
  obtain ⟨hB,hC⟩ := hbnd
  obtain ⟨hbl,hbu⟩ := hb
  obtain ⟨hcl,hcu⟩ := hc
  simp only [hB,hC,false_or] at hbu hcu
  simp only [rectangle,List.all_eq_true,List.mem_range] at test
  have H := test (b-B.lo) (by omega) (c-C.lo) (by omega)
  rw [Nat.sub_add_cancel hbl,Nat.sub_add_cancel hcl] at H
  simp only [singleCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    (fast_eq q b hq).1,(fast_eq q b hq).2,(fast_eq r c hr).1,(fast_eq r c hr).2] at H
  intro eq
  let W := moment q b*moment r c
  let S := geom q b*geom r c
  let T := top q b*top r c
  have heq : W*moment p a+S*geom p a=2*T*top p a := by
    dsimp [W,S,T]
    convert eq using 1 <;> ring
  by_cases h : a<k
  · obtain bad := (H.2 a h).resolve_left (Nat.not_lt.mpr ha.1)
    rw [(fast_eq p a hp).1,(fast_eq p a hp).2] at bad
    exact bad heq
  · apply H.1
    exact (pow_dvd_pow (p:ℤ) (by omega : k≤a)).trans (remainder_dvd p a W S T (by omega) heq)

lemma sB {p q r k : ℕ} {A B C : Box}
    (l : Valid p q r A (cutLow B k) C) (h : Valid p q r A (cutHigh B k) C) : Valid p q r A B C := by
  intro a b c ha hb hc
  by_cases H : b≤k
  · exact l _ _ _ ha ⟨hb.1,Or.inr H⟩ hc
  · exact h _ _ _ ha ⟨by change k+1≤b; omega,hb.2⟩ hc

lemma sC {p q r k : ℕ} {A B C : Box}
    (l : Valid p q r A B (cutLow C k)) (h : Valid p q r A B (cutHigh C k)) : Valid p q r A B C := by
  intro a b c ha hb hc
  by_cases H : c≤k
  · exact l _ _ _ ha hb ⟨hc.1,Or.inr H⟩
  · exact h _ _ _ ha hb ⟨by change k+1≤c; omega,hc.2⟩

end A245212Local

namespace A245212Local
lemma b7_0 : V7 ⟨1,1⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_1 : V7 ⟨2,3⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_2 : V7 ⟨2,3⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_3 : V7 ⟨2,3⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_4 : V7 ⟨2,3⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b7_2 b7_3

lemma b7_5 : V7 ⟨2,3⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sB (k := 1) b7_1 b7_4

lemma b7_6 : V7 ⟨4,7⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_7 : V7 ⟨8,0⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_8 : V7 ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  sA (k := 7) b7_6 b7_7

lemma b7_9 : V7 ⟨4,7⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_10 : V7 ⟨4,7⟩ ⟨4,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_11 : V7 ⟨4,7⟩ ⟨4,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_12 : V7 ⟨4,7⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_13 : V7 ⟨4,5⟩ ⟨8,0⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_14 : V7 ⟨4,5⟩ ⟨8,15⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_15 : V7 ⟨4,4⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_16 : V7 ⟨5,5⟩ ⟨16,0⟩ ⟨8,15⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_17 : V7 ⟨5,5⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_18 : V7 ⟨5,5⟩ ⟨32,0⟩ ⟨16,31⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_19 : V7 ⟨5,5⟩ ⟨32,63⟩ ⟨32,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_20 : V7 ⟨5,5⟩ ⟨64,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_21 : V7 ⟨5,5⟩ ⟨64,127⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_22 : V7 ⟨5,5⟩ ⟨128,0⟩ ⟨64,127⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_23 : V7 ⟨5,5⟩ ⟨128,255⟩ ⟨128,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_24 : V7 ⟨5,5⟩ ⟨256,0⟩ ⟨128,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_25 : V7 ⟨5,5⟩ ⟨128,0⟩ ⟨128,0⟩ :=
  sB (k := 255) b7_23 b7_24

lemma b7_26 : V7 ⟨5,5⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sC (k := 127) b7_22 b7_25

lemma b7_27 : V7 ⟨5,5⟩ ⟨64,0⟩ ⟨64,0⟩ :=
  sB (k := 127) b7_21 b7_26

lemma b7_28 : V7 ⟨5,5⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b7_20 b7_27

lemma b7_29 : V7 ⟨5,5⟩ ⟨32,0⟩ ⟨32,0⟩ :=
  sB (k := 63) b7_19 b7_28

lemma b7_30 : V7 ⟨5,5⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b7_18 b7_29

lemma b7_31 : V7 ⟨5,5⟩ ⟨16,0⟩ ⟨16,0⟩ :=
  sB (k := 31) b7_17 b7_30

lemma b7_32 : V7 ⟨5,5⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b7_16 b7_31

lemma b7_33 : V7 ⟨4,5⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sA (k := 4) b7_15 b7_32

lemma b7_34 : V7 ⟨4,5⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  sB (k := 15) b7_14 b7_33

lemma b7_35 : V7 ⟨4,5⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_13 b7_34

lemma b7_36 : V7 ⟨6,7⟩ ⟨8,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_37 : V7 ⟨6,7⟩ ⟨8,15⟩ ⟨8,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_38 : V7 ⟨6,7⟩ ⟨16,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_39 : V7 ⟨6,7⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 1) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_40 : V7 ⟨6,6⟩ ⟨32,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_41 : V7 ⟨6,6⟩ ⟨32,0⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_42 : V7 ⟨6,6⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b7_40 b7_41

lemma b7_43 : V7 ⟨7,7⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_44 : V7 ⟨6,7⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sA (k := 6) b7_42 b7_43

lemma b7_45 : V7 ⟨6,7⟩ ⟨16,0⟩ ⟨16,0⟩ :=
  sB (k := 31) b7_39 b7_44

lemma b7_46 : V7 ⟨6,7⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b7_38 b7_45

lemma b7_47 : V7 ⟨6,7⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  sB (k := 15) b7_37 b7_46

lemma b7_48 : V7 ⟨6,7⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_36 b7_47

lemma b7_49 : V7 ⟨4,7⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sA (k := 5) b7_35 b7_48

lemma b7_50 : V7 ⟨4,7⟩ ⟨4,0⟩ ⟨4,0⟩ :=
  sB (k := 7) b7_12 b7_49

lemma b7_51 : V7 ⟨4,7⟩ ⟨4,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b7_11 b7_50

lemma b7_52 : V7 ⟨4,7⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sC (k := 1) b7_10 b7_51

lemma b7_53 : V7 ⟨4,7⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b7_9 b7_52

lemma b7_54 : V7 ⟨8,0⟩ ⟨2,3⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_55 : V7 ⟨8,15⟩ ⟨2,3⟩ ⟨2,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_56 : V7 ⟨16,0⟩ ⟨2,3⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_57 : V7 ⟨16,31⟩ ⟨2,3⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_58 : V7 ⟨32,0⟩ ⟨2,3⟩ ⟨4,7⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_59 : V7 ⟨32,63⟩ ⟨2,2⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_60 : V7 ⟨64,0⟩ ⟨2,2⟩ ⟨8,15⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_61 : V7 ⟨64,127⟩ ⟨2,2⟩ ⟨16,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_62 : V7 ⟨128,0⟩ ⟨2,2⟩ ⟨16,31⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_63 : V7 ⟨128,0⟩ ⟨2,2⟩ ⟨32,63⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_64 : V7 ⟨128,255⟩ ⟨2,2⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_65 : V7 ⟨256,0⟩ ⟨2,2⟩ ⟨64,127⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_66 : V7 ⟨256,0⟩ ⟨2,2⟩ ⟨128,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_67 : V7 ⟨256,0⟩ ⟨2,2⟩ ⟨64,0⟩ :=
  sC (k := 127) b7_65 b7_66

lemma b7_68 : V7 ⟨128,0⟩ ⟨2,2⟩ ⟨64,0⟩ :=
  sA (k := 255) b7_64 b7_67

lemma b7_69 : V7 ⟨128,0⟩ ⟨2,2⟩ ⟨32,0⟩ :=
  sC (k := 63) b7_63 b7_68

lemma b7_70 : V7 ⟨128,0⟩ ⟨2,2⟩ ⟨16,0⟩ :=
  sC (k := 31) b7_62 b7_69

lemma b7_71 : V7 ⟨64,0⟩ ⟨2,2⟩ ⟨16,0⟩ :=
  sA (k := 127) b7_61 b7_70

lemma b7_72 : V7 ⟨64,0⟩ ⟨2,2⟩ ⟨8,0⟩ :=
  sC (k := 15) b7_60 b7_71

lemma b7_73 : V7 ⟨32,0⟩ ⟨2,2⟩ ⟨8,0⟩ :=
  sA (k := 63) b7_59 b7_72

lemma b7_74 : V7 ⟨32,63⟩ ⟨3,3⟩ ⟨8,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_75 : V7 ⟨64,0⟩ ⟨3,3⟩ ⟨8,15⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_76 : V7 ⟨64,0⟩ ⟨3,3⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_77 : V7 ⟨64,0⟩ ⟨3,3⟩ ⟨8,0⟩ :=
  sC (k := 15) b7_75 b7_76

lemma b7_78 : V7 ⟨32,0⟩ ⟨3,3⟩ ⟨8,0⟩ :=
  sA (k := 63) b7_74 b7_77

lemma b7_79 : V7 ⟨32,0⟩ ⟨2,3⟩ ⟨8,0⟩ :=
  sB (k := 2) b7_73 b7_78

lemma b7_80 : V7 ⟨32,0⟩ ⟨2,3⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_58 b7_79

lemma b7_81 : V7 ⟨16,0⟩ ⟨2,3⟩ ⟨4,0⟩ :=
  sA (k := 31) b7_57 b7_80

lemma b7_82 : V7 ⟨16,0⟩ ⟨2,3⟩ ⟨2,0⟩ :=
  sC (k := 3) b7_56 b7_81

lemma b7_83 : V7 ⟨8,0⟩ ⟨2,3⟩ ⟨2,0⟩ :=
  sA (k := 15) b7_55 b7_82

lemma b7_84 : V7 ⟨8,0⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  sC (k := 1) b7_54 b7_83

lemma b7_85 : V7 ⟨8,15⟩ ⟨4,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_86 : V7 ⟨16,0⟩ ⟨4,7⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_87 : V7 ⟨16,31⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_88 : V7 ⟨32,0⟩ ⟨8,15⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_89 : V7 ⟨32,63⟩ ⟨16,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_90 : V7 ⟨64,0⟩ ⟨16,31⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_91 : V7 ⟨64,127⟩ ⟨32,0⟩ ⟨1,1⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_92 : V7 ⟨128,0⟩ ⟨32,63⟩ ⟨1,1⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_93 : V7 ⟨128,255⟩ ⟨64,0⟩ ⟨1,1⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_94 : V7 ⟨256,0⟩ ⟨64,127⟩ ⟨1,1⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_95 : V7 ⟨256,0⟩ ⟨128,0⟩ ⟨1,1⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_96 : V7 ⟨256,0⟩ ⟨64,0⟩ ⟨1,1⟩ :=
  sB (k := 127) b7_94 b7_95

lemma b7_97 : V7 ⟨128,0⟩ ⟨64,0⟩ ⟨1,1⟩ :=
  sA (k := 255) b7_93 b7_96

lemma b7_98 : V7 ⟨128,0⟩ ⟨32,0⟩ ⟨1,1⟩ :=
  sB (k := 63) b7_92 b7_97

lemma b7_99 : V7 ⟨64,0⟩ ⟨32,0⟩ ⟨1,1⟩ :=
  sA (k := 127) b7_91 b7_98

lemma b7_100 : V7 ⟨64,0⟩ ⟨16,0⟩ ⟨1,1⟩ :=
  sB (k := 31) b7_90 b7_99

lemma b7_101 : V7 ⟨32,0⟩ ⟨16,0⟩ ⟨1,1⟩ :=
  sA (k := 63) b7_89 b7_100

lemma b7_102 : V7 ⟨32,0⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  sB (k := 15) b7_88 b7_101

lemma b7_103 : V7 ⟨16,0⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  sA (k := 31) b7_87 b7_102

lemma b7_104 : V7 ⟨16,0⟩ ⟨4,0⟩ ⟨1,1⟩ :=
  sB (k := 7) b7_86 b7_103

lemma b7_105 : V7 ⟨8,0⟩ ⟨4,0⟩ ⟨1,1⟩ :=
  sA (k := 15) b7_85 b7_104

lemma b7_106 : V7 ⟨8,15⟩ ⟨4,0⟩ ⟨2,3⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_107 : V7 ⟨8,15⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_108 : V7 ⟨8,15⟩ ⟨8,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_109 : V7 ⟨8,11⟩ ⟨8,15⟩ ⟨8,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_110 : V7 ⟨8,11⟩ ⟨16,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_111 : V7 ⟨8,11⟩ ⟨16,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_112 : V7 ⟨8,11⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b7_110 b7_111

lemma b7_113 : V7 ⟨8,11⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  sB (k := 15) b7_109 b7_112

lemma b7_114 : V7 ⟨12,15⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_115 : V7 ⟨8,15⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  sA (k := 11) b7_113 b7_114

lemma b7_116 : V7 ⟨8,15⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_108 b7_115

lemma b7_117 : V7 ⟨8,15⟩ ⟨4,0⟩ ⟨4,0⟩ :=
  sB (k := 7) b7_107 b7_116

lemma b7_118 : V7 ⟨8,15⟩ ⟨4,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b7_106 b7_117

lemma b7_119 : V7 ⟨16,0⟩ ⟨4,7⟩ ⟨2,3⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_120 : V7 ⟨16,31⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_121 : V7 ⟨32,0⟩ ⟨8,15⟩ ⟨2,3⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_122 : V7 ⟨32,0⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_123 : V7 ⟨32,0⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  sB (k := 15) b7_121 b7_122

lemma b7_124 : V7 ⟨16,0⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  sA (k := 31) b7_120 b7_123

lemma b7_125 : V7 ⟨16,0⟩ ⟨4,0⟩ ⟨2,3⟩ :=
  sB (k := 7) b7_119 b7_124

lemma b7_126 : V7 ⟨16,31⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b7_127 : V7 ⟨32,0⟩ ⟨4,7⟩ ⟨4,7⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_128 : V7 ⟨32,0⟩ ⟨4,7⟩ ⟨8,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_129 : V7 ⟨32,0⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_127 b7_128

lemma b7_130 : V7 ⟨16,0⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  sA (k := 31) b7_126 b7_129

lemma b7_131 : V7 ⟨16,31⟩ ⟨8,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b7_132 : V7 ⟨16,31⟩ ⟨8,0⟩ ⟨8,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_133 : V7 ⟨16,31⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b7_131 b7_132

lemma b7_134 : V7 ⟨32,0⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b7_135 : V7 ⟨16,0⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sA (k := 31) b7_133 b7_134

lemma b7_136 : V7 ⟨16,0⟩ ⟨4,0⟩ ⟨4,0⟩ :=
  sB (k := 7) b7_130 b7_135

lemma b7_137 : V7 ⟨16,0⟩ ⟨4,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b7_125 b7_136

lemma b7_138 : V7 ⟨8,0⟩ ⟨4,0⟩ ⟨2,0⟩ :=
  sA (k := 15) b7_118 b7_137

lemma b7_139 : V7 ⟨8,0⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sC (k := 1) b7_105 b7_138

lemma b7_140 : V7 ⟨8,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b7_84 b7_139

lemma b7_141 : V7 ⟨4,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sA (k := 7) b7_53 b7_140

lemma b7_142 : V7 ⟨4,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sB (k := 1) b7_8 b7_141

lemma b7_143 : V7 ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 3) b7_5 b7_142

lemma b7_144 : V7 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 1) b7_0 b7_143

lemma triples7 : V7 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ := b7_144
end A245212Local

namespace A245212Local
lemma b11_0 : V11 ⟨1,1⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_1 : V11 ⟨2,3⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_2 : V11 ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_3 : V11 ⟨4,7⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_4 : V11 ⟨4,7⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_5 : V11 ⟨4,7⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b11_3 b11_4

lemma b11_6 : V11 ⟨8,0⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_7 : V11 ⟨8,15⟩ ⟨4,7⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_8 : V11 ⟨8,15⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_9 : V11 ⟨8,15⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_10 : V11 ⟨8,11⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_11 : V11 ⟨12,15⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_12 : V11 ⟨12,15⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_13 : V11 ⟨12,15⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sB (k := 15) b11_11 b11_12

lemma b11_14 : V11 ⟨8,15⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sA (k := 11) b11_10 b11_13

lemma b11_15 : V11 ⟨8,15⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b11_9 b11_14

lemma b11_16 : V11 ⟨8,15⟩ ⟨8,0⟩ ⟨1,0⟩ :=
  sC (k := 1) b11_8 b11_15

lemma b11_17 : V11 ⟨8,15⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sB (k := 7) b11_7 b11_16

lemma b11_18 : V11 ⟨16,0⟩ ⟨4,7⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_19 : V11 ⟨16,31⟩ ⟨4,7⟩ ⟨2,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_20 : V11 ⟨32,0⟩ ⟨4,7⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_21 : V11 ⟨32,0⟩ ⟨4,5⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_22 : V11 ⟨32,0⟩ ⟨6,7⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_23 : V11 ⟨32,0⟩ ⟨4,7⟩ ⟨4,0⟩ :=
  sB (k := 5) b11_21 b11_22

lemma b11_24 : V11 ⟨32,0⟩ ⟨4,7⟩ ⟨2,0⟩ :=
  sC (k := 3) b11_20 b11_23

lemma b11_25 : V11 ⟨16,0⟩ ⟨4,7⟩ ⟨2,0⟩ :=
  sA (k := 31) b11_19 b11_24

lemma b11_26 : V11 ⟨16,0⟩ ⟨4,7⟩ ⟨1,0⟩ :=
  sC (k := 1) b11_18 b11_25

lemma b11_27 : V11 ⟨16,0⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_28 : V11 ⟨16,31⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_29 : V11 ⟨16,31⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_30 : V11 ⟨16,31⟩ ⟨16,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_31 : V11 ⟨16,23⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_32 : V11 ⟨16,19⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_33 : V11 ⟨16,19⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_34 : V11 ⟨16,17⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_35 : V11 ⟨16,17⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_36 : V11 ⟨16,17⟩ ⟨128,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_37 : V11 ⟨16,16⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_38 : V11 ⟨16,16⟩ ⟨256,0⟩ ⟨64,127⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_39 : V11 ⟨16,16⟩ ⟨256,511⟩ ⟨128,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_40 : V11 ⟨16,16⟩ ⟨512,0⟩ ⟨128,255⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_41 : V11 ⟨16,16⟩ ⟨512,0⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_42 : V11 ⟨16,16⟩ ⟨512,0⟩ ⟨128,0⟩ :=
  sC (k := 255) b11_40 b11_41

lemma b11_43 : V11 ⟨16,16⟩ ⟨256,0⟩ ⟨128,0⟩ :=
  sB (k := 511) b11_39 b11_42

lemma b11_44 : V11 ⟨16,16⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sC (k := 127) b11_38 b11_43

lemma b11_45 : V11 ⟨16,16⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sB (k := 255) b11_37 b11_44

lemma b11_46 : V11 ⟨17,17⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_47 : V11 ⟨17,17⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_48 : V11 ⟨17,17⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sB (k := 255) b11_46 b11_47

lemma b11_49 : V11 ⟨16,17⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sA (k := 16) b11_45 b11_48

lemma b11_50 : V11 ⟨16,17⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b11_36 b11_49

lemma b11_51 : V11 ⟨16,17⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b11_35 b11_50

lemma b11_52 : V11 ⟨16,17⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b11_34 b11_51

lemma b11_53 : V11 ⟨18,19⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_54 : V11 ⟨18,19⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_55 : V11 ⟨18,19⟩ ⟨128,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_56 : V11 ⟨18,19⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_57 : V11 ⟨18,19⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b11_55 b11_56

lemma b11_58 : V11 ⟨18,19⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b11_54 b11_57

lemma b11_59 : V11 ⟨18,19⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b11_53 b11_58

lemma b11_60 : V11 ⟨16,19⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sA (k := 17) b11_52 b11_59

lemma b11_61 : V11 ⟨16,19⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b11_33 b11_60

lemma b11_62 : V11 ⟨16,19⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_32 b11_61

lemma b11_63 : V11 ⟨20,23⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_64 : V11 ⟨20,23⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_65 : V11 ⟨20,23⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_66 : V11 ⟨20,23⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_67 : V11 ⟨20,23⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_68 : V11 ⟨20,23⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b11_66 b11_67

lemma b11_69 : V11 ⟨20,23⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b11_65 b11_68

lemma b11_70 : V11 ⟨20,23⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b11_64 b11_69

lemma b11_71 : V11 ⟨20,23⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_63 b11_70

lemma b11_72 : V11 ⟨16,23⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sA (k := 19) b11_62 b11_71

lemma b11_73 : V11 ⟨16,23⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sB (k := 31) b11_31 b11_72

lemma b11_74 : V11 ⟨24,31⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_75 : V11 ⟨24,31⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 6) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_76 : V11 ⟨24,31⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_77 : V11 ⟨24,31⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_78 : V11 ⟨24,31⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b11_76 b11_77

lemma b11_79 : V11 ⟨24,31⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_75 b11_78

lemma b11_80 : V11 ⟨24,31⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sB (k := 31) b11_74 b11_79

lemma b11_81 : V11 ⟨16,31⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sA (k := 23) b11_73 b11_80

lemma b11_82 : V11 ⟨16,31⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b11_30 b11_81

lemma b11_83 : V11 ⟨16,31⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sB (k := 15) b11_29 b11_82

lemma b11_84 : V11 ⟨16,31⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b11_28 b11_83

lemma b11_85 : V11 ⟨32,0⟩ ⟨8,15⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_86 : V11 ⟨32,63⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_87 : V11 ⟨64,0⟩ ⟨16,31⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_88 : V11 ⟨64,127⟩ ⟨32,0⟩ ⟨2,3⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_89 : V11 ⟨128,0⟩ ⟨32,63⟩ ⟨2,3⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_90 : V11 ⟨128,0⟩ ⟨64,0⟩ ⟨2,2⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_91 : V11 ⟨128,255⟩ ⟨64,0⟩ ⟨3,3⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_92 : V11 ⟨256,0⟩ ⟨64,127⟩ ⟨3,3⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_93 : V11 ⟨256,0⟩ ⟨128,0⟩ ⟨3,3⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_94 : V11 ⟨256,0⟩ ⟨64,0⟩ ⟨3,3⟩ :=
  sB (k := 127) b11_92 b11_93

lemma b11_95 : V11 ⟨128,0⟩ ⟨64,0⟩ ⟨3,3⟩ :=
  sA (k := 255) b11_91 b11_94

lemma b11_96 : V11 ⟨128,0⟩ ⟨64,0⟩ ⟨2,3⟩ :=
  sC (k := 2) b11_90 b11_95

lemma b11_97 : V11 ⟨128,0⟩ ⟨32,0⟩ ⟨2,3⟩ :=
  sB (k := 63) b11_89 b11_96

lemma b11_98 : V11 ⟨64,0⟩ ⟨32,0⟩ ⟨2,3⟩ :=
  sA (k := 127) b11_88 b11_97

lemma b11_99 : V11 ⟨64,0⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  sB (k := 31) b11_87 b11_98

lemma b11_100 : V11 ⟨32,0⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  sA (k := 63) b11_86 b11_99

lemma b11_101 : V11 ⟨32,0⟩ ⟨8,0⟩ ⟨2,3⟩ :=
  sB (k := 15) b11_85 b11_100

lemma b11_102 : V11 ⟨32,63⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  by refine cy (cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_103 : V11 ⟨64,0⟩ ⟨8,15⟩ ⟨4,7⟩ :=
  by refine vR (k := 3) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_104 : V11 ⟨64,0⟩ ⟨8,11⟩ ⟨8,15⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_105 : V11 ⟨64,127⟩ ⟨8,11⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_106 : V11 ⟨128,0⟩ ⟨8,9⟩ ⟨16,31⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_107 : V11 ⟨128,255⟩ ⟨8,9⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_108 : V11 ⟨256,0⟩ ⟨8,8⟩ ⟨32,63⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_109 : V11 ⟨256,511⟩ ⟨8,8⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_110 : V11 ⟨512,0⟩ ⟨8,8⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_111 : V11 ⟨256,0⟩ ⟨8,8⟩ ⟨64,0⟩ :=
  sA (k := 511) b11_109 b11_110

lemma b11_112 : V11 ⟨256,0⟩ ⟨8,8⟩ ⟨32,0⟩ :=
  sC (k := 63) b11_108 b11_111

lemma b11_113 : V11 ⟨256,0⟩ ⟨9,9⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_114 : V11 ⟨256,0⟩ ⟨8,9⟩ ⟨32,0⟩ :=
  sB (k := 8) b11_112 b11_113

lemma b11_115 : V11 ⟨128,0⟩ ⟨8,9⟩ ⟨32,0⟩ :=
  sA (k := 255) b11_107 b11_114

lemma b11_116 : V11 ⟨128,0⟩ ⟨8,9⟩ ⟨16,0⟩ :=
  sC (k := 31) b11_106 b11_115

lemma b11_117 : V11 ⟨128,0⟩ ⟨10,11⟩ ⟨16,31⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_118 : V11 ⟨128,0⟩ ⟨10,11⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_119 : V11 ⟨128,0⟩ ⟨10,11⟩ ⟨16,0⟩ :=
  sC (k := 31) b11_117 b11_118

lemma b11_120 : V11 ⟨128,0⟩ ⟨8,11⟩ ⟨16,0⟩ :=
  sB (k := 9) b11_116 b11_119

lemma b11_121 : V11 ⟨64,0⟩ ⟨8,11⟩ ⟨16,0⟩ :=
  sA (k := 127) b11_105 b11_120

lemma b11_122 : V11 ⟨64,0⟩ ⟨8,11⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_104 b11_121

lemma b11_123 : V11 ⟨64,0⟩ ⟨12,15⟩ ⟨8,15⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_124 : V11 ⟨64,127⟩ ⟨12,15⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_125 : V11 ⟨128,0⟩ ⟨12,15⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_126 : V11 ⟨64,0⟩ ⟨12,15⟩ ⟨16,0⟩ :=
  sA (k := 127) b11_124 b11_125

lemma b11_127 : V11 ⟨64,0⟩ ⟨12,15⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_123 b11_126

lemma b11_128 : V11 ⟨64,0⟩ ⟨8,15⟩ ⟨8,0⟩ :=
  sB (k := 11) b11_122 b11_127

lemma b11_129 : V11 ⟨64,0⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  sC (k := 7) b11_103 b11_128

lemma b11_130 : V11 ⟨32,0⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  sA (k := 63) b11_102 b11_129

lemma b11_131 : V11 ⟨32,63⟩ ⟨16,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_132 : V11 ⟨32,63⟩ ⟨16,31⟩ ⟨8,15⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_133 : V11 ⟨32,47⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_134 : V11 ⟨48,63⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b11_135 : V11 ⟨32,63⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  sA (k := 47) b11_133 b11_134

lemma b11_136 : V11 ⟨32,63⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_132 b11_135

lemma b11_137 : V11 ⟨32,63⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_138 : V11 ⟨32,63⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_139 : V11 ⟨32,63⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_137 b11_138

lemma b11_140 : V11 ⟨32,63⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sB (k := 31) b11_136 b11_139

lemma b11_141 : V11 ⟨32,63⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b11_131 b11_140

lemma b11_142 : V11 ⟨64,0⟩ ⟨16,31⟩ ⟨4,7⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_143 : V11 ⟨64,127⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b11_144 : V11 ⟨128,0⟩ ⟨32,63⟩ ⟨4,7⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_145 : V11 ⟨128,0⟩ ⟨64,0⟩ ⟨4,7⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_146 : V11 ⟨128,0⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  sB (k := 63) b11_144 b11_145

lemma b11_147 : V11 ⟨64,0⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  sA (k := 127) b11_143 b11_146

lemma b11_148 : V11 ⟨64,0⟩ ⟨16,0⟩ ⟨4,7⟩ :=
  sB (k := 31) b11_142 b11_147

lemma b11_149 : V11 ⟨64,0⟩ ⟨16,31⟩ ⟨8,15⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_150 : V11 ⟨64,0⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_151 : V11 ⟨64,0⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sC (k := 15) b11_149 b11_150

lemma b11_152 : V11 ⟨64,0⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b11_153 : V11 ⟨64,0⟩ ⟨16,0⟩ ⟨8,0⟩ :=
  sB (k := 31) b11_151 b11_152

lemma b11_154 : V11 ⟨64,0⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b11_148 b11_153

lemma b11_155 : V11 ⟨32,0⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sA (k := 63) b11_141 b11_154

lemma b11_156 : V11 ⟨32,0⟩ ⟨8,0⟩ ⟨4,0⟩ :=
  sB (k := 15) b11_130 b11_155

lemma b11_157 : V11 ⟨32,0⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b11_101 b11_156

lemma b11_158 : V11 ⟨16,0⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sA (k := 31) b11_84 b11_157

lemma b11_159 : V11 ⟨16,0⟩ ⟨8,0⟩ ⟨1,0⟩ :=
  sC (k := 1) b11_27 b11_158

lemma b11_160 : V11 ⟨16,0⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sB (k := 7) b11_26 b11_159

lemma b11_161 : V11 ⟨8,0⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sA (k := 15) b11_17 b11_160

lemma b11_162 : V11 ⟨8,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b11_6 b11_161

lemma b11_163 : V11 ⟨4,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sA (k := 7) b11_5 b11_162

lemma b11_164 : V11 ⟨4,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sB (k := 1) b11_2 b11_163

lemma b11_165 : V11 ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 3) b11_1 b11_164

lemma b11_166 : V11 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 1) b11_0 b11_165

lemma triples11 : V11 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ := b11_166
end A245212Local

namespace A245212Local
lemma b13_0 : V13 ⟨1,1⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_1 : V13 ⟨2,3⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_2 : V13 ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_3 : V13 ⟨4,7⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_4 : V13 ⟨8,0⟩ ⟨2,3⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_5 : V13 ⟨8,15⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_6 : V13 ⟨16,0⟩ ⟨4,7⟩ ⟨1,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_7 : V13 ⟨16,0⟩ ⟨8,0⟩ ⟨1,1⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_8 : V13 ⟨16,31⟩ ⟨8,15⟩ ⟨2,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_9 : V13 ⟨16,31⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_10 : V13 ⟨16,23⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_11 : V13 ⟨24,31⟩ ⟨16,31⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_12 : V13 ⟨24,31⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_13 : V13 ⟨24,31⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_14 : V13 ⟨24,31⟩ ⟨32,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_12 b13_13

lemma b13_15 : V13 ⟨24,31⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sB (k := 31) b13_11 b13_14

lemma b13_16 : V13 ⟨16,31⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sA (k := 23) b13_10 b13_15

lemma b13_17 : V13 ⟨16,31⟩ ⟨16,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b13_9 b13_16

lemma b13_18 : V13 ⟨16,31⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sB (k := 15) b13_8 b13_17

lemma b13_19 : V13 ⟨32,0⟩ ⟨8,15⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_20 : V13 ⟨32,63⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_21 : V13 ⟨64,0⟩ ⟨8,15⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_22 : V13 ⟨64,0⟩ ⟨8,15⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_23 : V13 ⟨64,0⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_21 b13_22

lemma b13_24 : V13 ⟨32,0⟩ ⟨8,15⟩ ⟨4,0⟩ :=
  sA (k := 63) b13_20 b13_23

lemma b13_25 : V13 ⟨32,0⟩ ⟨8,15⟩ ⟨2,0⟩ :=
  sC (k := 3) b13_19 b13_24

lemma b13_26 : V13 ⟨32,0⟩ ⟨16,0⟩ ⟨2,3⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_27 : V13 ⟨32,63⟩ ⟨16,31⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_28 : V13 ⟨32,47⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_29 : V13 ⟨48,63⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_30 : V13 ⟨32,63⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sA (k := 47) b13_28 b13_29

lemma b13_31 : V13 ⟨32,63⟩ ⟨16,31⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_27 b13_30

lemma b13_32 : V13 ⟨32,63⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_33 : V13 ⟨32,47⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_34 : V13 ⟨32,39⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_35 : V13 ⟨40,47⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_36 : V13 ⟨32,47⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sA (k := 39) b13_34 b13_35

lemma b13_37 : V13 ⟨32,39⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_38 : V13 ⟨32,35⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_39 : V13 ⟨36,39⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_40 : V13 ⟨32,39⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  sA (k := 35) b13_38 b13_39

lemma b13_41 : V13 ⟨32,35⟩ ⟨128,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_42 : V13 ⟨32,33⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_43 : V13 ⟨34,35⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_44 : V13 ⟨32,35⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  sA (k := 33) b13_42 b13_43

lemma b13_45 : V13 ⟨32,33⟩ ⟨256,0⟩ ⟨64,127⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_46 : V13 ⟨32,33⟩ ⟨256,511⟩ ⟨128,255⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_47 : V13 ⟨32,32⟩ ⟨256,511⟩ ⟨256,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_48 : V13 ⟨33,33⟩ ⟨256,511⟩ ⟨256,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_49 : V13 ⟨32,33⟩ ⟨256,511⟩ ⟨256,0⟩ :=
  sA (k := 32) b13_47 b13_48

lemma b13_50 : V13 ⟨32,33⟩ ⟨256,511⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_46 b13_49

lemma b13_51 : V13 ⟨32,33⟩ ⟨512,0⟩ ⟨128,255⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_52 : V13 ⟨32,32⟩ ⟨512,1023⟩ ⟨256,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_53 : V13 ⟨32,32⟩ ⟨1024,0⟩ ⟨256,511⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_54 : V13 ⟨32,32⟩ ⟨1024,1535⟩ ⟨512,1023⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_55 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨512,767⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_56 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨768,1023⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_57 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨512,1023⟩ :=
  sC (k := 767) b13_55 b13_56

lemma b13_58 : V13 ⟨32,32⟩ ⟨1024,2047⟩ ⟨512,1023⟩ :=
  sB (k := 1535) b13_54 b13_57

lemma b13_59 : V13 ⟨32,32⟩ ⟨1024,1279⟩ ⟨1024,0⟩ :=
  by refine cy (cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_60 : V13 ⟨32,32⟩ ⟨1280,1535⟩ ⟨1024,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_61 : V13 ⟨32,32⟩ ⟨1024,1535⟩ ⟨1024,0⟩ :=
  sB (k := 1279) b13_59 b13_60

lemma b13_62 : V13 ⟨32,32⟩ ⟨1536,1791⟩ ⟨1024,2047⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_63 : V13 ⟨32,32⟩ ⟨1792,2047⟩ ⟨1024,2047⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_64 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨1024,2047⟩ :=
  sB (k := 1791) b13_62 b13_63

lemma b13_65 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨2048,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_66 : V13 ⟨32,32⟩ ⟨1536,2047⟩ ⟨1024,0⟩ :=
  sC (k := 2047) b13_64 b13_65

lemma b13_67 : V13 ⟨32,32⟩ ⟨1024,2047⟩ ⟨1024,0⟩ :=
  sB (k := 1535) b13_61 b13_66

lemma b13_68 : V13 ⟨32,32⟩ ⟨1024,2047⟩ ⟨512,0⟩ :=
  sC (k := 1023) b13_58 b13_67

lemma b13_69 : V13 ⟨32,32⟩ ⟨2048,4095⟩ ⟨512,767⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_70 : V13 ⟨32,32⟩ ⟨2048,4095⟩ ⟨768,1023⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_71 : V13 ⟨32,32⟩ ⟨2048,4095⟩ ⟨512,1023⟩ :=
  sC (k := 767) b13_69 b13_70

lemma b13_72 : V13 ⟨32,32⟩ ⟨4096,0⟩ ⟨512,1023⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_73 : V13 ⟨32,32⟩ ⟨2048,0⟩ ⟨512,1023⟩ :=
  sB (k := 4095) b13_71 b13_72

lemma b13_74 : V13 ⟨32,32⟩ ⟨2048,0⟩ ⟨1024,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_75 : V13 ⟨32,32⟩ ⟨2048,0⟩ ⟨512,0⟩ :=
  sC (k := 1023) b13_73 b13_74

lemma b13_76 : V13 ⟨32,32⟩ ⟨1024,0⟩ ⟨512,0⟩ :=
  sB (k := 2047) b13_68 b13_75

lemma b13_77 : V13 ⟨32,32⟩ ⟨1024,0⟩ ⟨256,0⟩ :=
  sC (k := 511) b13_53 b13_76

lemma b13_78 : V13 ⟨32,32⟩ ⟨512,0⟩ ⟨256,0⟩ :=
  sB (k := 1023) b13_52 b13_77

lemma b13_79 : V13 ⟨33,33⟩ ⟨512,1023⟩ ⟨256,511⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_80 : V13 ⟨33,33⟩ ⟨512,1023⟩ ⟨512,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_81 : V13 ⟨33,33⟩ ⟨512,1023⟩ ⟨256,0⟩ :=
  sC (k := 511) b13_79 b13_80

lemma b13_82 : V13 ⟨33,33⟩ ⟨1024,0⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_83 : V13 ⟨33,33⟩ ⟨512,0⟩ ⟨256,0⟩ :=
  sB (k := 1023) b13_81 b13_82

lemma b13_84 : V13 ⟨32,33⟩ ⟨512,0⟩ ⟨256,0⟩ :=
  sA (k := 32) b13_78 b13_83

lemma b13_85 : V13 ⟨32,33⟩ ⟨512,0⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_51 b13_84

lemma b13_86 : V13 ⟨32,33⟩ ⟨256,0⟩ ⟨128,0⟩ :=
  sB (k := 511) b13_50 b13_85

lemma b13_87 : V13 ⟨32,33⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sC (k := 127) b13_45 b13_86

lemma b13_88 : V13 ⟨34,35⟩ ⟨256,0⟩ ⟨64,127⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_89 : V13 ⟨34,35⟩ ⟨256,511⟩ ⟨128,255⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_90 : V13 ⟨34,35⟩ ⟨256,383⟩ ⟨256,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_91 : V13 ⟨34,35⟩ ⟨384,511⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_92 : V13 ⟨34,35⟩ ⟨256,511⟩ ⟨256,0⟩ :=
  sB (k := 383) b13_90 b13_91

lemma b13_93 : V13 ⟨34,35⟩ ⟨256,511⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_89 b13_92

lemma b13_94 : V13 ⟨34,35⟩ ⟨512,0⟩ ⟨128,255⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_95 : V13 ⟨34,35⟩ ⟨512,0⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_96 : V13 ⟨34,35⟩ ⟨512,0⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_94 b13_95

lemma b13_97 : V13 ⟨34,35⟩ ⟨256,0⟩ ⟨128,0⟩ :=
  sB (k := 511) b13_93 b13_96

lemma b13_98 : V13 ⟨34,35⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sC (k := 127) b13_88 b13_97

lemma b13_99 : V13 ⟨32,35⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sA (k := 33) b13_87 b13_98

lemma b13_100 : V13 ⟨32,35⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sB (k := 255) b13_44 b13_99

lemma b13_101 : V13 ⟨32,35⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_41 b13_100

lemma b13_102 : V13 ⟨36,39⟩ ⟨128,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_103 : V13 ⟨36,37⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_104 : V13 ⟨38,39⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_105 : V13 ⟨36,39⟩ ⟨128,255⟩ ⟨64,0⟩ :=
  sA (k := 37) b13_103 b13_104

lemma b13_106 : V13 ⟨36,37⟩ ⟨256,0⟩ ⟨64,127⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_107 : V13 ⟨36,37⟩ ⟨256,0⟩ ⟨128,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_108 : V13 ⟨36,37⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sC (k := 127) b13_106 b13_107

lemma b13_109 : V13 ⟨38,39⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_110 : V13 ⟨36,39⟩ ⟨256,0⟩ ⟨64,0⟩ :=
  sA (k := 37) b13_108 b13_109

lemma b13_111 : V13 ⟨36,39⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  sB (k := 255) b13_105 b13_110

lemma b13_112 : V13 ⟨36,39⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_102 b13_111

lemma b13_113 : V13 ⟨32,39⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sA (k := 35) b13_101 b13_112

lemma b13_114 : V13 ⟨32,39⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b13_40 b13_113

lemma b13_115 : V13 ⟨32,39⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_37 b13_114

lemma b13_116 : V13 ⟨40,47⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_117 : V13 ⟨40,47⟩ ⟨64,127⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_118 : V13 ⟨40,43⟩ ⟨64,127⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_119 : V13 ⟨44,47⟩ ⟨64,127⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_120 : V13 ⟨40,47⟩ ⟨64,127⟩ ⟨64,0⟩ :=
  sA (k := 43) b13_118 b13_119

lemma b13_121 : V13 ⟨40,47⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_117 b13_120

lemma b13_122 : V13 ⟨40,47⟩ ⟨128,0⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_123 : V13 ⟨40,47⟩ ⟨128,0⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_124 : V13 ⟨40,47⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_122 b13_123

lemma b13_125 : V13 ⟨40,47⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b13_121 b13_124

lemma b13_126 : V13 ⟨40,47⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_116 b13_125

lemma b13_127 : V13 ⟨32,47⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sA (k := 39) b13_115 b13_126

lemma b13_128 : V13 ⟨32,47⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b13_36 b13_127

lemma b13_129 : V13 ⟨32,47⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_33 b13_128

lemma b13_130 : V13 ⟨48,63⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_131 : V13 ⟨48,63⟩ ⟨32,63⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_132 : V13 ⟨48,63⟩ ⟨32,47⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_133 : V13 ⟨48,63⟩ ⟨48,63⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_134 : V13 ⟨48,63⟩ ⟨32,63⟩ ⟨32,0⟩ :=
  sB (k := 47) b13_132 b13_133

lemma b13_135 : V13 ⟨48,63⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_131 b13_134

lemma b13_136 : V13 ⟨48,63⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_137 : V13 ⟨48,55⟩ ⟨64,127⟩ ⟨32,63⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_138 : V13 ⟨48,55⟩ ⟨64,127⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_139 : V13 ⟨48,55⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_137 b13_138

lemma b13_140 : V13 ⟨56,63⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_141 : V13 ⟨48,63⟩ ⟨64,127⟩ ⟨32,0⟩ :=
  sA (k := 55) b13_139 b13_140

lemma b13_142 : V13 ⟨48,63⟩ ⟨128,0⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_143 : V13 ⟨48,63⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  sB (k := 127) b13_141 b13_142

lemma b13_144 : V13 ⟨48,63⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_136 b13_143

lemma b13_145 : V13 ⟨48,63⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b13_135 b13_144

lemma b13_146 : V13 ⟨48,63⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_130 b13_145

lemma b13_147 : V13 ⟨32,63⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sA (k := 47) b13_129 b13_146

lemma b13_148 : V13 ⟨32,63⟩ ⟨32,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_32 b13_147

lemma b13_149 : V13 ⟨32,63⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sB (k := 31) b13_31 b13_148

lemma b13_150 : V13 ⟨64,0⟩ ⟨16,31⟩ ⟨4,7⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_151 : V13 ⟨64,127⟩ ⟨16,31⟩ ⟨8,15⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_152 : V13 ⟨64,95⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_153 : V13 ⟨96,127⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_154 : V13 ⟨64,127⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  sA (k := 95) b13_152 b13_153

lemma b13_155 : V13 ⟨64,95⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_156 : V13 ⟨96,127⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_157 : V13 ⟨64,127⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  sA (k := 95) b13_155 b13_156

lemma b13_158 : V13 ⟨64,127⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  sB (k := 23) b13_154 b13_157

lemma b13_159 : V13 ⟨64,127⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_151 b13_158

lemma b13_160 : V13 ⟨128,0⟩ ⟨16,31⟩ ⟨8,15⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_161 : V13 ⟨128,255⟩ ⟨16,19⟩ ⟨16,31⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_162 : V13 ⟨128,191⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_163 : V13 ⟨192,255⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_164 : V13 ⟨128,255⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  sA (k := 191) b13_162 b13_163

lemma b13_165 : V13 ⟨128,255⟩ ⟨16,19⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_161 b13_164

lemma b13_166 : V13 ⟨128,255⟩ ⟨20,23⟩ ⟨16,31⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_167 : V13 ⟨128,191⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_168 : V13 ⟨192,255⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_169 : V13 ⟨128,255⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  sA (k := 191) b13_167 b13_168

lemma b13_170 : V13 ⟨128,255⟩ ⟨20,23⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_166 b13_169

lemma b13_171 : V13 ⟨128,255⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  sB (k := 19) b13_165 b13_170

lemma b13_172 : V13 ⟨256,0⟩ ⟨16,19⟩ ⟨16,31⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_173 : V13 ⟨256,511⟩ ⟨16,17⟩ ⟨32,63⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_174 : V13 ⟨256,383⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_175 : V13 ⟨384,511⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_176 : V13 ⟨256,511⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  sA (k := 383) b13_174 b13_175

lemma b13_177 : V13 ⟨256,511⟩ ⟨16,17⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_173 b13_176

lemma b13_178 : V13 ⟨256,511⟩ ⟨18,19⟩ ⟨32,63⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_179 : V13 ⟨256,383⟩ ⟨18,19⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_180 : V13 ⟨384,511⟩ ⟨18,19⟩ ⟨64,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_181 : V13 ⟨256,511⟩ ⟨18,19⟩ ⟨64,0⟩ :=
  sA (k := 383) b13_179 b13_180

lemma b13_182 : V13 ⟨256,511⟩ ⟨18,19⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_178 b13_181

lemma b13_183 : V13 ⟨256,511⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  sB (k := 17) b13_177 b13_182

lemma b13_184 : V13 ⟨512,0⟩ ⟨16,17⟩ ⟨32,63⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_185 : V13 ⟨512,1023⟩ ⟨16,17⟩ ⟨64,127⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_186 : V13 ⟨512,767⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_187 : V13 ⟨768,1023⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_188 : V13 ⟨512,1023⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  sA (k := 767) b13_186 b13_187

lemma b13_189 : V13 ⟨512,767⟩ ⟨17,17⟩ ⟨128,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_190 : V13 ⟨768,1023⟩ ⟨17,17⟩ ⟨128,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_191 : V13 ⟨512,1023⟩ ⟨17,17⟩ ⟨128,0⟩ :=
  sA (k := 767) b13_189 b13_190

lemma b13_192 : V13 ⟨512,1023⟩ ⟨16,17⟩ ⟨128,0⟩ :=
  sB (k := 16) b13_188 b13_191

lemma b13_193 : V13 ⟨512,1023⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  sC (k := 127) b13_185 b13_192

lemma b13_194 : V13 ⟨1024,0⟩ ⟨16,17⟩ ⟨64,127⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_195 : V13 ⟨1024,2047⟩ ⟨16,16⟩ ⟨128,255⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_196 : V13 ⟨1024,1535⟩ ⟨16,16⟩ ⟨256,511⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_197 : V13 ⟨1024,1535⟩ ⟨16,16⟩ ⟨512,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_198 : V13 ⟨1024,1535⟩ ⟨16,16⟩ ⟨256,0⟩ :=
  sC (k := 511) b13_196 b13_197

lemma b13_199 : V13 ⟨1536,2047⟩ ⟨16,16⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_200 : V13 ⟨1024,2047⟩ ⟨16,16⟩ ⟨256,0⟩ :=
  sA (k := 1535) b13_198 b13_199

lemma b13_201 : V13 ⟨1024,2047⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_195 b13_200

lemma b13_202 : V13 ⟨2048,0⟩ ⟨16,16⟩ ⟨128,255⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_203 : V13 ⟨2048,0⟩ ⟨16,16⟩ ⟨256,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_204 : V13 ⟨2048,0⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  sC (k := 255) b13_202 b13_203

lemma b13_205 : V13 ⟨1024,0⟩ ⟨16,16⟩ ⟨128,0⟩ :=
  sA (k := 2047) b13_201 b13_204

lemma b13_206 : V13 ⟨1024,0⟩ ⟨17,17⟩ ⟨128,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_207 : V13 ⟨1024,0⟩ ⟨16,17⟩ ⟨128,0⟩ :=
  sB (k := 16) b13_205 b13_206

lemma b13_208 : V13 ⟨1024,0⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  sC (k := 127) b13_194 b13_207

lemma b13_209 : V13 ⟨512,0⟩ ⟨16,17⟩ ⟨64,0⟩ :=
  sA (k := 1023) b13_193 b13_208

lemma b13_210 : V13 ⟨512,0⟩ ⟨16,17⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_184 b13_209

lemma b13_211 : V13 ⟨512,0⟩ ⟨18,19⟩ ⟨32,63⟩ :=
  by refine vR (k := 4) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_212 : V13 ⟨512,0⟩ ⟨18,19⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_213 : V13 ⟨512,0⟩ ⟨18,19⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_211 b13_212

lemma b13_214 : V13 ⟨512,0⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  sB (k := 17) b13_210 b13_213

lemma b13_215 : V13 ⟨256,0⟩ ⟨16,19⟩ ⟨32,0⟩ :=
  sA (k := 511) b13_183 b13_214

lemma b13_216 : V13 ⟨256,0⟩ ⟨16,19⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_172 b13_215

lemma b13_217 : V13 ⟨256,0⟩ ⟨20,23⟩ ⟨16,31⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_218 : V13 ⟨256,511⟩ ⟨20,23⟩ ⟨32,63⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_219 : V13 ⟨256,511⟩ ⟨20,23⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_220 : V13 ⟨256,511⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_218 b13_219

lemma b13_221 : V13 ⟨512,0⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_222 : V13 ⟨256,0⟩ ⟨20,23⟩ ⟨32,0⟩ :=
  sA (k := 511) b13_220 b13_221

lemma b13_223 : V13 ⟨256,0⟩ ⟨20,23⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_217 b13_222

lemma b13_224 : V13 ⟨256,0⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  sB (k := 19) b13_216 b13_223

lemma b13_225 : V13 ⟨128,0⟩ ⟨16,23⟩ ⟨16,0⟩ :=
  sA (k := 255) b13_171 b13_224

lemma b13_226 : V13 ⟨128,255⟩ ⟨24,31⟩ ⟨16,31⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_227 : V13 ⟨128,191⟩ ⟨24,31⟩ ⟨32,63⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_228 : V13 ⟨128,191⟩ ⟨24,31⟩ ⟨64,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_229 : V13 ⟨128,191⟩ ⟨24,31⟩ ⟨32,0⟩ :=
  sC (k := 63) b13_227 b13_228

lemma b13_230 : V13 ⟨192,255⟩ ⟨24,31⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_231 : V13 ⟨128,255⟩ ⟨24,31⟩ ⟨32,0⟩ :=
  sA (k := 191) b13_229 b13_230

lemma b13_232 : V13 ⟨128,255⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_226 b13_231

lemma b13_233 : V13 ⟨256,0⟩ ⟨24,31⟩ ⟨16,31⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_234 : V13 ⟨256,0⟩ ⟨24,31⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_235 : V13 ⟨256,0⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_233 b13_234

lemma b13_236 : V13 ⟨128,0⟩ ⟨24,31⟩ ⟨16,0⟩ :=
  sA (k := 255) b13_232 b13_235

lemma b13_237 : V13 ⟨128,0⟩ ⟨16,31⟩ ⟨16,0⟩ :=
  sB (k := 23) b13_225 b13_236

lemma b13_238 : V13 ⟨128,0⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_160 b13_237

lemma b13_239 : V13 ⟨64,0⟩ ⟨16,31⟩ ⟨8,0⟩ :=
  sA (k := 127) b13_159 b13_238

lemma b13_240 : V13 ⟨64,0⟩ ⟨16,31⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_150 b13_239

lemma b13_241 : V13 ⟨64,127⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_242 : V13 ⟨128,0⟩ ⟨32,63⟩ ⟨4,7⟩ :=
  by refine vR (k := 5) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_243 : V13 ⟨128,255⟩ ⟨64,0⟩ ⟨4,5⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_244 : V13 ⟨256,0⟩ ⟨64,127⟩ ⟨4,5⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_245 : V13 ⟨256,0⟩ ⟨128,0⟩ ⟨4,4⟩ :=
  by refine vU ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_246 : V13 ⟨256,511⟩ ⟨128,0⟩ ⟨5,5⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_247 : V13 ⟨512,0⟩ ⟨128,255⟩ ⟨5,5⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_248 : V13 ⟨512,1023⟩ ⟨256,511⟩ ⟨5,5⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_249 : V13 ⟨512,1023⟩ ⟨512,0⟩ ⟨5,5⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_250 : V13 ⟨512,1023⟩ ⟨256,0⟩ ⟨5,5⟩ :=
  sB (k := 511) b13_248 b13_249

lemma b13_251 : V13 ⟨1024,0⟩ ⟨256,0⟩ ⟨5,5⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_252 : V13 ⟨512,0⟩ ⟨256,0⟩ ⟨5,5⟩ :=
  sA (k := 1023) b13_250 b13_251

lemma b13_253 : V13 ⟨512,0⟩ ⟨128,0⟩ ⟨5,5⟩ :=
  sB (k := 255) b13_247 b13_252

lemma b13_254 : V13 ⟨256,0⟩ ⟨128,0⟩ ⟨5,5⟩ :=
  sA (k := 511) b13_246 b13_253

lemma b13_255 : V13 ⟨256,0⟩ ⟨128,0⟩ ⟨4,5⟩ :=
  sC (k := 4) b13_245 b13_254

lemma b13_256 : V13 ⟨256,0⟩ ⟨64,0⟩ ⟨4,5⟩ :=
  sB (k := 127) b13_244 b13_255

lemma b13_257 : V13 ⟨128,0⟩ ⟨64,0⟩ ⟨4,5⟩ :=
  sA (k := 255) b13_243 b13_256

lemma b13_258 : V13 ⟨128,255⟩ ⟨64,0⟩ ⟨6,7⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_259 : V13 ⟨256,0⟩ ⟨64,127⟩ ⟨6,7⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_260 : V13 ⟨256,511⟩ ⟨128,255⟩ ⟨6,7⟩ :=
  by refine vR (k := 6) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_261 : V13 ⟨256,511⟩ ⟨256,0⟩ ⟨6,7⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_262 : V13 ⟨256,511⟩ ⟨128,0⟩ ⟨6,7⟩ :=
  sB (k := 255) b13_260 b13_261

lemma b13_263 : V13 ⟨512,0⟩ ⟨128,0⟩ ⟨6,7⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_264 : V13 ⟨256,0⟩ ⟨128,0⟩ ⟨6,7⟩ :=
  sA (k := 511) b13_262 b13_263

lemma b13_265 : V13 ⟨256,0⟩ ⟨64,0⟩ ⟨6,7⟩ :=
  sB (k := 127) b13_259 b13_264

lemma b13_266 : V13 ⟨128,0⟩ ⟨64,0⟩ ⟨6,7⟩ :=
  sA (k := 255) b13_258 b13_265

lemma b13_267 : V13 ⟨128,0⟩ ⟨64,0⟩ ⟨4,7⟩ :=
  sC (k := 5) b13_257 b13_266

lemma b13_268 : V13 ⟨128,0⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  sB (k := 63) b13_242 b13_267

lemma b13_269 : V13 ⟨64,0⟩ ⟨32,0⟩ ⟨4,7⟩ :=
  sA (k := 127) b13_241 b13_268

lemma b13_270 : V13 ⟨64,127⟩ ⟨32,63⟩ ⟨8,15⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_271 : V13 ⟨64,95⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 5) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_272 : V13 ⟨96,127⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_273 : V13 ⟨64,127⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  sA (k := 95) b13_271 b13_272

lemma b13_274 : V13 ⟨64,127⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  sB (k := 63) b13_270 b13_273

lemma b13_275 : V13 ⟨64,95⟩ ⟨32,47⟩ ⟨16,31⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_276 : V13 ⟨64,95⟩ ⟨48,63⟩ ⟨16,31⟩ :=
  by refine vR (k := 8) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_277 : V13 ⟨64,95⟩ ⟨32,63⟩ ⟨16,31⟩ :=
  sB (k := 47) b13_275 b13_276

lemma b13_278 : V13 ⟨64,79⟩ ⟨32,47⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 3) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_279 : V13 ⟨80,95⟩ ⟨32,47⟩ ⟨32,0⟩ :=
  by refine cy (cy (vR (k := 2) ?_ ?_ ?_ ?_ ?_)) <;> decide +kernel

lemma b13_280 : V13 ⟨64,95⟩ ⟨32,47⟩ ⟨32,0⟩ :=
  sA (k := 79) b13_278 b13_279

lemma b13_281 : V13 ⟨64,95⟩ ⟨48,63⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_282 : V13 ⟨64,95⟩ ⟨32,63⟩ ⟨32,0⟩ :=
  sB (k := 47) b13_280 b13_281

lemma b13_283 : V13 ⟨64,95⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_277 b13_282

lemma b13_284 : V13 ⟨96,127⟩ ⟨32,47⟩ ⟨16,31⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_285 : V13 ⟨96,127⟩ ⟨48,63⟩ ⟨16,31⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_286 : V13 ⟨96,127⟩ ⟨32,63⟩ ⟨16,31⟩ :=
  sB (k := 47) b13_284 b13_285

lemma b13_287 : V13 ⟨96,127⟩ ⟨32,63⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_288 : V13 ⟨96,127⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_286 b13_287

lemma b13_289 : V13 ⟨64,127⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sA (k := 95) b13_283 b13_288

lemma b13_290 : V13 ⟨64,79⟩ ⟨64,127⟩ ⟨16,31⟩ :=
  by refine cy (vR (k := 4) ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

lemma b13_291 : V13 ⟨80,95⟩ ⟨64,127⟩ ⟨16,31⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_292 : V13 ⟨64,95⟩ ⟨64,127⟩ ⟨16,31⟩ :=
  sA (k := 79) b13_290 b13_291

lemma b13_293 : V13 ⟨64,95⟩ ⟨128,0⟩ ⟨16,31⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_294 : V13 ⟨64,95⟩ ⟨64,0⟩ ⟨16,31⟩ :=
  sB (k := 127) b13_292 b13_293

lemma b13_295 : V13 ⟨64,95⟩ ⟨64,0⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_296 : V13 ⟨64,95⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_294 b13_295

lemma b13_297 : V13 ⟨96,127⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_298 : V13 ⟨64,127⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  sA (k := 95) b13_296 b13_297

lemma b13_299 : V13 ⟨64,127⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b13_289 b13_298

lemma b13_300 : V13 ⟨64,127⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_274 b13_299

lemma b13_301 : V13 ⟨128,0⟩ ⟨32,63⟩ ⟨8,15⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_302 : V13 ⟨128,255⟩ ⟨64,127⟩ ⟨8,11⟩ :=
  by refine vR (k := 8) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_303 : V13 ⟨128,255⟩ ⟨64,127⟩ ⟨12,15⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_304 : V13 ⟨128,255⟩ ⟨64,127⟩ ⟨8,15⟩ :=
  sC (k := 11) b13_302 b13_303

lemma b13_305 : V13 ⟨128,255⟩ ⟨128,0⟩ ⟨8,15⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_306 : V13 ⟨128,255⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  sB (k := 127) b13_304 b13_305

lemma b13_307 : V13 ⟨256,0⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_308 : V13 ⟨128,0⟩ ⟨64,0⟩ ⟨8,15⟩ :=
  sA (k := 255) b13_306 b13_307

lemma b13_309 : V13 ⟨128,0⟩ ⟨32,0⟩ ⟨8,15⟩ :=
  sB (k := 63) b13_301 b13_308

lemma b13_310 : V13 ⟨128,255⟩ ⟨32,47⟩ ⟨16,31⟩ :=
  by refine vR (k := 7) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_311 : V13 ⟨128,255⟩ ⟨48,63⟩ ⟨16,31⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_312 : V13 ⟨128,255⟩ ⟨32,63⟩ ⟨16,31⟩ :=
  sB (k := 47) b13_310 b13_311

lemma b13_313 : V13 ⟨128,255⟩ ⟨32,63⟩ ⟨32,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_314 : V13 ⟨128,255⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sC (k := 31) b13_312 b13_313

lemma b13_315 : V13 ⟨256,0⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_316 : V13 ⟨128,0⟩ ⟨32,63⟩ ⟨16,0⟩ :=
  sA (k := 255) b13_314 b13_315

lemma b13_317 : V13 ⟨128,0⟩ ⟨64,0⟩ ⟨16,0⟩ :=
  by refine vL ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

lemma b13_318 : V13 ⟨128,0⟩ ⟨32,0⟩ ⟨16,0⟩ :=
  sB (k := 63) b13_316 b13_317

lemma b13_319 : V13 ⟨128,0⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sC (k := 15) b13_309 b13_318

lemma b13_320 : V13 ⟨64,0⟩ ⟨32,0⟩ ⟨8,0⟩ :=
  sA (k := 127) b13_300 b13_319

lemma b13_321 : V13 ⟨64,0⟩ ⟨32,0⟩ ⟨4,0⟩ :=
  sC (k := 7) b13_269 b13_320

lemma b13_322 : V13 ⟨64,0⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sB (k := 31) b13_240 b13_321

lemma b13_323 : V13 ⟨32,0⟩ ⟨16,0⟩ ⟨4,0⟩ :=
  sA (k := 63) b13_149 b13_322

lemma b13_324 : V13 ⟨32,0⟩ ⟨16,0⟩ ⟨2,0⟩ :=
  sC (k := 3) b13_26 b13_323

lemma b13_325 : V13 ⟨32,0⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sB (k := 15) b13_25 b13_324

lemma b13_326 : V13 ⟨16,0⟩ ⟨8,0⟩ ⟨2,0⟩ :=
  sA (k := 31) b13_18 b13_325

lemma b13_327 : V13 ⟨16,0⟩ ⟨8,0⟩ ⟨1,0⟩ :=
  sC (k := 1) b13_7 b13_326

lemma b13_328 : V13 ⟨16,0⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sB (k := 7) b13_6 b13_327

lemma b13_329 : V13 ⟨8,0⟩ ⟨4,0⟩ ⟨1,0⟩ :=
  sA (k := 15) b13_5 b13_328

lemma b13_330 : V13 ⟨8,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sB (k := 3) b13_4 b13_329

lemma b13_331 : V13 ⟨4,0⟩ ⟨2,0⟩ ⟨1,0⟩ :=
  sA (k := 7) b13_3 b13_330

lemma b13_332 : V13 ⟨4,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sB (k := 1) b13_2 b13_331

lemma b13_333 : V13 ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 3) b13_1 b13_332

lemma b13_334 : V13 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ :=
  sA (k := 1) b13_0 b13_333

lemma triples13 : V13 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ := b13_334
end A245212Local
namespace A245212Local
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Multiplicativity of the weighted sum, as in the earlier A245212 reduction. -/
private lemma weighted_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
    (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  let F : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
  have hf : F.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have he (n : ℕ) : F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    change ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta) n = _
    rw [ArithmeticFunction.mul_zeta_apply]
    simp only [pmul_apply, id_apply, sigma_zero_apply]
  simpa only [he] using hf.map_mul_of_coprime hc

private lemma weighted_at (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d*d.divisors.card) = moment p e := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp [moment,Nat.divisors_prime_pow hp]
private lemma sigma_at (p e : ℕ) (hp : p.Prime) : σ 1 (p^e)=geom p e := by
  simp [sigma_apply_prime_pow hp,geom]

theorem safe_gap {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p<q) (hqr : q<r) (safe : Safe p q r a b c) :
    let n := p^a*q^b*r^c
    OeisA245212.a n ≠ (σ 1 n : ℤ) := by
  intro n eq
  have hn : n ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)
  have hs : (∑ d ∈ n.divisors,d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors,d*d.divisors.card := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn, sum_insert Nat.self_notMem_properDivisors]
  have balance : (∑ d ∈ n.divisors,d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card := by
    rw [hs]
    unfold OeisA245212.a at eq
    zify
    linarith
  have hc1 := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a |>.pow_right b
  have hc2 := ((((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a).mul_left
    (((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left b)).pow_right c
  dsimp only [n] at balance
  rw [weighted_mul _ _ hc2,weighted_mul _ _ hc1,weighted_at p a hp,weighted_at q b hq,weighted_at r c hr,
    isMultiplicative_sigma.map_mul_of_coprime hc2,isMultiplicative_sigma.map_mul_of_coprime hc1,
    sigma_at p a hp,sigma_at q b hq,sigma_at r c hr,hc2.card_divisors_mul,hc1.card_divisors_mul,
    Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,Nat.divisors_prime_pow hr] at balance
  simp only [card_map,card_range] at balance
  apply safe
  exact balance.trans (by unfold top; ring)

end A245212Local
open A245212Local
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro r a b c hr ha hb hc
  have fa : Fits ⟨1,0⟩ a := ⟨ha,Or.inl rfl⟩
  have fb : Fits ⟨1,0⟩ b := ⟨hb,Or.inl rfl⟩
  have fc : Fits ⟨1,0⟩ c := ⟨hc,Or.inl rfl⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact safe_gap (by decide) (by decide) (by decide) (by decide) (by decide) (triples7 a b c fa fb fc)
  · exact safe_gap (by decide) (by decide) (by decide) (by decide) (by decide) (triples11 a b c fa fb fc)
  · exact safe_gap (by decide) (by decide) (by decide) (by decide) (by decide) (triples13 a b c fa fb fc)
