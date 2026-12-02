import FormalConjectures.ErdosProblems.«5»
import Mathlib

/-! Erdős and Ricci's positive-measure theorem for normalized prime gaps.
The prime-pair window sieve, elementary estimates, and geometric blocks are
adapted from @Genbox's Erdős 968 proof (#3395). The covering argument below
uses disjoint equal-length windows that recur on arbitrarily large blocks. -/

noncomputable section
open Finset Filter Asymptotics
namespace ErdősRicci
def bad (t p : ℕ) : Finset ℕ := {0, (p-t%p)%p}
def rho (t p : ℕ) := (bad t p).card
def q38 (t d : ℕ) := ∏ p ∈ d.primeFactors, rho t p
def q5 (t p r : ℕ) : ℝ := (rho t p:ℝ)/p - (if r ∈ bad t p then 1 else 0)
def K (t d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, q5 t p (n%p)

theorem q23 (t : ℕ) {p : ℕ} (hp : 0 < p) : bad t p ⊆ range p := by
  intro r hr
  rcases mem_insert.mp hr with h|h
  · simpa [h] using hp
  · exact mem_range.mpr ((mem_singleton.mp h).trans_lt (Nat.mod_lt _ hp))

theorem q45 (t : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) : |q5 t p r| ≤ 1 := by
  have h : (rho t p:ℝ)/(p:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).2 (by
    exact_mod_cast (card_le_card (q23 t hp.pos)).trans_eq (card_range p))
  unfold q5
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [show (0:ℝ) ≤ (rho t p:ℝ)/p by positivity]

theorem q47 (t d n : ℕ) : |K t d n| ≤ 1 := by
  rw [K,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => q45 t (Nat.prime_of_mem_primeFactors hp) _)

theorem q55 (t : ℕ) {d n : ℕ} (hd : Squarefree d) (hn : n.Prime)
    (hnt : (n+t).Prime) (hlt : d < n) : K t d n = (q38 t d:ℝ)/(d:ℝ) := by
  have no (p : ℕ) (hp : p ∈ d.primeFactors) : n%p ∉ bad t p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pl := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hlt
    intro h
    rcases mem_insert.mp h with zero|other
    · have e := (Nat.prime_dvd_prime_iff_eq pp hn).mp (Nat.dvd_of_mod_eq_zero zero)
      omega
    · have e := mem_singleton.mp other
      have dvd : p ∣ n+t := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,e]
        by_cases ht : t%p=0
        · simp [ht]
        · have r := Nat.mod_lt t pp.pos
          rw [Nat.mod_eq_of_lt (show p-t%p < p by omega),Nat.sub_add_cancel r.le,Nat.mod_self]
      have eq := (Nat.prime_dvd_prime_iff_eq pp hnt).mp dvd
      omega
  unfold K q38
  push_cast
  calc
    _ = ∏ p ∈ d.primeFactors, ((rho t p:ℝ)/p) := by
      apply prod_congr rfl
      intro p hp
      simp [q5,no p hp]
    _ = _ := by
      rw [prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

theorem q54 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (start : ℕ)
    (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (∏ p ∈ P, p), ∏ p ∈ P, g p ((start+i)%p) =
    ∏ p ∈ P, ∑ j ∈ range p, g p j := by
  classical
  let a (p : P) := p.val
  have hne (p : P) : a p ≠ 0 := (hp _ p.prop).ne_zero
  let (p : P) : NeZero (a p) := ⟨hne p⟩
  let m := ∏ p : P, a p
  have : NeZero m := ⟨prod_ne_zero_iff.mpr (fun p _ => hne p)⟩
  let e := ZMod.prodEquivPi a (fun i j hij => (Nat.coprime_primes (hp _ i.prop) (hp _ j.prop)).mpr
    (fun eq => hij (Subtype.ext eq)))
  let shift := Equiv.addLeft (start : ZMod m)
  let F (v : (p : P) → ZMod (a p)) := ∏ p, g p.val (v p).val
  have aux (q : ℕ) [NeZero q] (i : Fin q) : ZMod.finEquiv q i = (i.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  have eqg (i : Fin m) : F (e (shift (ZMod.finEquiv m i))) = ∏ p ∈ P, g p ((start+i.val)%p) := by
    change (∏ p : P, g p.val ((e ((start:ZMod m)+ZMod.finEquiv m i)) p).val) = _
    rw [aux, ← Nat.cast_add]
    rw [map_natCast]
    change (∏ p : P, g p.val (((start+i.val:ℕ) : ZMod (a p)).val)) = _
    simp only [ZMod.val_natCast]
    exact prod_coe_sort P (fun p => g p ((start+i.val)%p))
  have hm : m = ∏ p ∈ P, p := prod_coe_sort P id
  rw [← hm,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin m, F (e (shift (ZMod.finEquiv m i))) := sum_congr rfl (fun i _ => (eqg i).symm)
    _ = ∑ v, F v := Equiv.sum_comp (((ZMod.finEquiv m).toEquiv.trans shift).trans e.toEquiv) F
    _ = ∏ p : P, ∑ j : ZMod (a p), g p.val j.val := (Fintype.prod_sum (fun (p : P) (j : ZMod (a p)) => g p.val j.val)).symm
    _ = ∏ p : P, ∑ j ∈ range p.val, g p.val j := by
      apply prod_congr rfl
      intro p _
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      calc
        _ = ∑ i : Fin (a p), g p.val (ZMod.finEquiv (a p) i).val := by
          apply sum_congr rfl
          intro i _
          rw [aux,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
        _ = _ := Equiv.sum_comp (ZMod.finEquiv (a p)).toEquiv (fun j => g p.val j.val)
    _ = _ := prod_coe_sort P (fun p => ∑ j ∈ range p, g p j)

def q51 (t d p r : ℕ) : ℝ := if p ∈ d.primeFactors then q5 t p r else 1

theorem q39 (t : ℕ) {d : ℕ} {P : Finset ℕ} (h : d.primeFactors ⊆ P) (n : ℕ) :
    K t d n = ∏ p ∈ P, q51 t d p (n%p) := by
  calc
    _ = ∏ p ∈ d.primeFactors, q51 t d p (n%p) := by
      apply prod_congr rfl
      intro p hp
      simp [q51,hp]
    _ = _ := prod_subset h (by intro p _ hp; simp [q51,hp])

theorem q22 (t : ℕ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    (∑ r ∈ range p, if r ∈ bad t p then x else 0) = (rho t p:ℝ)*x := by
  rw [← sum_filter]
  have eq : (range p).filter (· ∈ bad t p) = bad t p := by
    ext r
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => q23 t hp h)
  simp [eq,rho]

theorem q20 (t : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, q5 t p r = 0 := by
  simp only [q5,sum_sub_distrib,q22 t hp,sum_const,card_range,nsmul_eq_mul]
  have h : (0:ℝ)<p := by exact_mod_cast hp
  field_simp
  ring

theorem q50 (t : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, q5 t p r * q5 t p r ≤ (rho t p:ℝ) := by
  let a := (rho t p:ℝ)/p
  have e (r : ℕ) : q5 t p r * q5 t p r =
      a^2 + (if r ∈ bad t p then 1-2*a else 0) := by
    unfold q5; dsimp [a]; split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib,q22 t hp]
  simp only [sum_const,card_range,nsmul_eq_mul]
  dsimp [a]
  have h : (0:ℝ)<p := by exact_mod_cast hp
  field_simp
  nlinarith [sq_nonneg (rho t p:ℝ),mul_nonneg h.le (sq_nonneg (rho t p:ℝ))]

def q13 (d e : ℕ) := ∏ p ∈ d.primeFactors ∪ e.primeFactors, p

theorem q9 {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    0 < q13 d e ∧ q13 d e ≤ d*e := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have h1 : 0 < q13 d e := prod_pos (fun p hp => (pp p hp).pos)
  have h2 : 0 < ∏ p ∈ d.primeFactors ∩ e.primeFactors, p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos)
  refine ⟨h1, ?_⟩
  calc
    _ ≤ q13 d e * (∏ p ∈ d.primeFactors ∩ e.primeFactors, p) := Nat.le_mul_of_pos_right _ h2
    _ = d*e := by rw [q13,prod_union_inter,Nat.prod_primeFactors_of_squarefree hd,Nat.prod_primeFactors_of_squarefree he]

theorem q59 (t : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start : ℕ) :
    ∑ i ∈ range (q13 d e), K t d (start+i)*K t e (start+i) ≤
      if d=e then (q38 t d:ℝ) else 0 := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  let g (p r : ℕ) := q51 t d p r * q51 t e p r
  have ec (n : ℕ) : K t d n*K t e n = ∏ p ∈ P, g p (n%p) := by
    rw [q39 t (P := P) subset_union_left, q39 t (d := e) (P := P) subset_union_right,
      ← prod_mul_distrib]
  simp_rw [ec]
  change ∑ i ∈ range (∏ p ∈ P, p), _ ≤ _
  rw [q54 P pp start g]
  by_cases eq : d=e
  · subst e
    rw [if_pos rfl]
    change _ ≤ ((∏ p ∈ d.primeFactors, rho t p : ℕ):ℝ)
    push_cast
    dsimp [P]
    rw [union_idempotent]
    apply Finset.prod_le_prod
    · intro p _
      exact sum_nonneg fun i _ => mul_self_nonneg _
    · intro p hp
      simpa only [g,q51,if_pos hp] using q50 t (Nat.prime_of_mem_primeFactors hp).pos
  · rw [if_neg eq]
    apply le_of_eq
    apply prod_eq_zero_iff.mpr
    have neq : d.primeFactors ≠ e.primeFactors := by
      intro hp
      have := congrArg (fun x : Finset ℕ => ∏ p ∈ x, p) hp
      simp [Nat.prod_primeFactors_of_squarefree hd,Nat.prod_primeFactors_of_squarefree he] at this
      contradiction
    obtain ⟨p,hp⟩ := Finset.ext_iff.not.mp neq |> Classical.not_forall.mp
    by_cases hpd : p ∈ d.primeFactors
    · have hpe : p ∉ e.primeFactors := by tauto
      have hm : p ∈ P := mem_union_left _ hpd
      exact ⟨p,hm,by simpa only [g,q51,if_pos hpd,if_neg hpe,mul_one] using q20 t (pp p hm).pos⟩
    · have hpe : p ∈ e.primeFactors := by tauto
      have hm : p ∈ P := mem_union_right _ hpe
      exact ⟨p,hm,by simpa only [g,q51,if_neg hpd,if_pos hpe,one_mul] using q20 t (pp p hm).pos⟩
theorem q26 (t : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start h : ℕ) :
    ∑ i ∈ range h, K t d (start+i)*K t e (start+i) ≤
      (if d=e then (h:ℝ)*q38 t d/d else 0) + d*e := by
  let m := q13 d e
  have hm := (q9 hd he).1
  have hm0 : 0 < m := hm
  have hblocks (b : ℕ) :
      ∑ i ∈ range (b*m), K t d (start+i)*K t e (start+i) ≤ (b:ℝ)*(if d=e then (q38 t d:ℝ) else 0) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add ih
      simpa [Nat.add_assoc] using q59 t hd he (start+b*m)
  have hrest (b r : ℕ) : ∑ i ∈ range r, K t d (start+(b+i))*K t e (start+(b+i)) ≤ r := by
    calc
      _ ≤ ∑ i ∈ range r, (1:ℝ) := sum_le_sum fun i _ =>
        (le_abs_self _).trans (by rw [abs_mul]; exact
          (mul_le_mul (q47 t d _) (q47 t e _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = _ := by simp
  have hx : h/m*m+h%m = h := Nat.div_add_mod' h m
  conv_lhs => rw [← hx,sum_range_add]
  have H := add_le_add (hblocks (h/m)) (hrest (h/m*m) (h%m))
  apply H.trans
  have hr : ((h%m:ℕ):ℝ) ≤ (d:ℝ)*e := by
    exact_mod_cast (Nat.mod_lt h hm0).le.trans (q9 hd he).2
  apply add_le_add _ hr
  by_cases eq : d=e
  · subst e
    have hdm : m=d := by simp [m,q13,Nat.prod_primeFactors_of_squarefree hd]
    simp only [if_true,hdm]
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero : (0:ℝ) < d)]
    have hd' : ((h/d:ℕ):ℝ)*d ≤ h := by exact_mod_cast Nat.div_mul_le_self h d
    nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (q38 t d) : (0:ℝ) ≤ _)]
  · simp [eq]

def q4 (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter Squarefree
def q53 (t Q : ℕ) : ℝ := ∑ d ∈ q4 Q, (q38 t d:ℝ)/(d:ℝ)
def q21 (t Q n : ℕ) : ℝ := ∑ d ∈ q4 Q, K t d n

theorem q57 (t start h Q : ℕ) :
    ∑ i ∈ range h, q21 t Q (start+i)^2 ≤ h*q53 t Q + (Q:ℝ)^4 := by
  let D := q4 Q
  have hd (d : ℕ) (h : d ∈ D) : d ≤ Q ∧ Squarefree d := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp h).2,h'⟩
  have hcard : D.card ≤ Q := (card_le_card (filter_subset _ _)).trans_eq
    (show (Icc 1 Q).card = Q by simp)
  have hsum (i : ℕ) : q21 t Q (start+i)^2 =
      ∑ d ∈ D, ∑ e ∈ D, K t d (start+i)*K t e (start+i) := by
    simp [q21,D,pow_two,mul_sum,mul_comm]
  simp_rw [hsum]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d=e then (h:ℝ)*q38 t d/d else 0)+(Q:ℝ)^2) := by
      apply sum_le_sum
      intro d hD
      rw [sum_comm]
      apply sum_le_sum
      intro e hE
      apply (q26 t (hd d hD).2 (hd e hE).2 start h).trans
      apply add_le_add le_rfl
      exact_mod_cast (Nat.mul_le_mul (hd d hD).1 (hd e hE).1).trans_eq (pow_two Q).symm
    _ = h * q53 t Q + (D.card:ℝ)^2*Q^2 := by
      simp [sum_add_distrib, q53,← mul_sum,div_eq_mul_inv,D,mul_assoc,pow_two]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (Q:ℝ)^2*Q^2 := by gcongr
        _ = _ := by ring


def q15 (Q : ℕ) : ℝ := ∑ d ∈ q4 Q, 1/(d:ℝ)
def q1 : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2

theorem q28 (Q : ℕ) : Real.log (Q+1 : ℕ) ≤ q1*q15 Q := by
  classical
  let I := Icc 1 Q
  let D := q4 Q
  choose a b eqn sf using Nat.sq_mul_squarefree
  let pair (n : ℕ) := (b n,a n)
  have hinj : Function.Injective pair := by
    intro n m h
    have eb : b n = b m := congrArg Prod.fst h
    have ea : a n = a m := congrArg Prod.snd h
    rw [←eqn n,eb,ea,eqn m]
  have sub : I.image pair ⊆ I ×ˢ D := by
    rintro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨hn1,hnQ⟩ := mem_Icc.mp hn
    have e := eqn n
    have ha : 0 < a n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at e; omega
    have hb : 0 < b n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at e; omega
    have ha' := Nat.le_mul_of_pos_left (a n) (pow_pos hb 2)
    have hb' := Nat.le_mul_of_pos_right (b n ^ 2) ha
    have hb2 : b n ≤ b n^2 := by nlinarith
    change (b n,a n) ∈ I ×ˢ D
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hb,by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by dsimp; omega⟩,sf n⟩⟩
  let wt (u : ℕ × ℕ) : ℝ := (1/(u.1:ℝ)^2)*(1/(u.2:ℝ))
  calc
    _ ≤ (harmonic Q : ℝ) := log_add_one_le_harmonic Q
    _ = ∑ n ∈ I, wt (pair n) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      apply sum_congr rfl
      intro n _
      have e := eqn n
      dsimp [wt,pair]
      conv_lhs => rw [←e]
      push_cast
      simp [one_div,mul_comm]
    _ = ∑ u ∈ I.image pair, wt u := (sum_image hinj.injOn).symm
    _ ≤ ∑ u ∈ I ×ˢ D, wt u := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by dsimp [wt]; positivity)
    _ = (∑ b ∈ I, 1/(b:ℝ)^2)*q15 Q := by
      rw [sum_product]
      simp [wt,D,q15,sum_mul,mul_sum]
      exact sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)

def q27 (Q : ℕ) : ℝ := ∑ d ∈ q4 Q, (d.divisors.card:ℝ)/d

theorem q32 (R : ℕ) :
    q15 R ^ 2 ≤ q1*q27 (R^2) := by
  classical
  let D := q4 R
  let E := q4 (R^2)
  let I := Icc 1 R
  let g (x : ℕ×ℕ) := x.1.gcd x.2
  let u (x : ℕ×ℕ) := x.1/g x
  let v (x : ℕ×ℕ) := x.2/g x
  let d (x : ℕ×ℕ) := u x*v x
  let T := I ×ˢ (E.sigma fun k : ℕ => k.divisors)
  let embed (x : ℕ×ℕ) : ℕ × (Σ _ : ℕ, ℕ) := (g x,⟨d x,u x⟩)
  let w (y : ℕ × (Σ _ : ℕ, ℕ)) : ℝ := (1/(y.1:ℝ)^2)*(1/(y.2.1:ℝ))
  have gu (x : ℕ×ℕ) : g x*u x = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gv (x : ℕ×ℕ) : g x*v x = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have dataFor {a : ℕ} (ha : a ∈ D) : 0 < a ∧ a ≤ R ∧ Squarefree a := by
    have z := mem_filter.mp ha
    exact ⟨(mem_Icc.mp z.1).1,(mem_Icc.mp z.1).2,z.2⟩
  have up (x : ℕ×ℕ) (hx : x ∈ D ×ˢ D) : 0 < u x := by
    have a := (dataFor (mem_product.mp hx).1).1
    by_contra! hz
    have ee := gu x
    rw [show u x=0 by omega,mul_zero] at ee
    omega
  have map {x : ℕ×ℕ} (hx : x ∈ D ×ˢ D) : embed x ∈ T := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨ap,ar,asf⟩ := dataFor ha
    obtain ⟨bp,br,bsf⟩ := dataFor hb
    have gp : 0 < g x := Nat.gcd_pos_of_pos_left _ ap
    have ga := Nat.le_of_dvd ap (Nat.gcd_dvd_left x.1 x.2)
    have ua := Nat.div_le_self x.1 (g x)
    have vb := Nat.div_le_self x.2 (g x)
    have dsf : Squarefree (d x) := (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd gp)).mpr
      ⟨asf.squarefree_of_dvd (dvd_of_mul_left_dvd (gu x).dvd),bsf.squarefree_of_dvd (dvd_of_mul_left_dvd (gv x).dvd)⟩
    have dr : d x ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul (ua.trans ar) (vb.trans br)
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨gp,ga.trans ar⟩,mem_sigma.mpr ⟨?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero dsf.ne_zero,dr⟩,dsf⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,dsf.ne_zero⟩
  have inj : Set.InjOn embed ↑(D ×ˢ D) := by
    intro x hx y hy e
    have eg : g x = g y := congrArg Prod.fst e
    have ed : u x*v x = u y*v y := congrArg (fun z => z.2.1) e
    have eu : u x = u y := congrArg (fun z => z.2.2) e
    rw [←eu] at ed
    have ev := Nat.eq_of_mul_eq_mul_left (up x hx) ed
    exact Prod.ext (by rw [←gu x,←gu y,eg,eu]) (by rw [←gv x,←gv y,eg,ev])
  have sub : (D ×ˢ D).image embed ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact map hx
  have wh (x : ℕ×ℕ) : w (embed x) = (1/(x.1:ℝ))*(1/(x.2:ℝ)) := by
    have eq : g x^2*d x=x.1*x.2 := by rw [←gu x,←gv x]; dsimp [d]; ring
    dsimp [w,embed]
    simp only [one_div,←mul_inv_rev]
    congr 1
    exact_mod_cast (show d x*g x^2=x.2*x.1 by simpa [mul_comm] using eq)
  calc
    _ = ∑ x ∈ D ×ˢ D, w (embed x) := by
      simp_rw [wh]
      rw [sum_product,pow_two]
      dsimp [q15,D]
      simp only [sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ y ∈ (D ×ˢ D).image embed, w y := (sum_image inj).symm
    _ ≤ ∑ y ∈ T, w y := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ I, 1/(i:ℝ)^2)*(∑ k ∈ E, (k.divisors.card:ℝ)/k) := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [sum_sigma,mul_sum]
      apply sum_congr rfl
      intro k _
      simp [w,div_eq_mul_inv]
      ring
    _ ≤ q1*q27 (R^2) := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)


def q41 (t : ℕ) : ℝ := ∑ g ∈ t.divisors, (g.divisors.card:ℝ)/g

theorem q43 {k t : ℕ} (hk : Squarefree k) (cop : k.Coprime t) :
    q38 t k = k.divisors.card := by
  rw [q38,Nat.card_divisors hk.ne_zero]
  apply prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have npt : ¬ p ∣ t := by
    intro h
    exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd h)
  have z : t%p ≠ 0 := fun e => npt (Nat.dvd_of_mod_eq_zero e)
  have lt := Nat.mod_lt t pp.pos
  have r : (p-t%p)%p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.factorization_eq_one_of_squarefree hk pp pd]
  simp [rho,bad,Ne.symm r]

theorem q42 {t : ℕ} (ht : 0 < t) (Q : ℕ) :
    q27 Q ≤ q41 t * q53 t Q := by
  classical
  let D := q4 Q
  let pair (d : ℕ) := (d.gcd t,d/d.gcd t)
  let w (p : ℕ × ℕ) : ℝ := ((p.1.divisors.card:ℝ)/p.1)*((q38 t p.2:ℝ)/p.2)
  have ep (d : ℕ) : (pair d).1*(pair d).2=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have inj : Function.Injective pair := by
    intro d e h
    simpa only [ep] using congrArg (fun p : ℕ × ℕ => p.1*p.2) h
  have into {d : ℕ} (hd : d ∈ D) : pair d ∈ t.divisors ×ˢ D := by
    obtain ⟨hds,hs⟩ := mem_filter.mp hd
    have sk : Squarefree (pair d).2 := hs.squarefree_of_dvd (dvd_of_mul_left_dvd (ep d).dvd)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,ht.ne'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sk.ne_zero,
        (Nat.div_le_self ..).trans (mem_Icc.mp hds).2⟩,sk⟩⟩
  have wh {d : ℕ} (hd : d ∈ D) : w (pair d)=(d.divisors.card:ℝ)/d := by
    have hs := (mem_filter.mp hd).2
    have sk := (mem_filter.mp (mem_product.mp (into hd)).2).2
    have cop : (pair d).1.Coprime (pair d).2 := Nat.coprime_of_squarefree_mul ((ep d).symm ▸ hs)
    have cnt : d.divisors.card = (pair d).1.divisors.card * (pair d).2.divisors.card := by
      simpa only [ep] using cop.card_divisors_mul
    dsimp only [w]
    rw [q43 sk (Nat.coprime_div_gcd_of_squarefree hs ht.ne'),div_mul_div_comm,cnt,Nat.cast_mul]
    congr 1
    exact_mod_cast ep d
  calc
    _ = ∑ p ∈ D.image pair, w p := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl fun d hd => (wh hd).symm
    _ ≤ ∑ p ∈ t.divisors ×ˢ D, w p :=
      sum_le_sum_of_subset_of_nonneg (by rintro p hp; obtain ⟨d,hd,rfl⟩ := mem_image.mp hp; exact into hd)
        (fun p _ _ => by dsimp [w]; positivity)
    _ = _ := by
      rw [sum_product]
      simp [w,q41,q53,D,sum_mul,mul_sum]
      exact sum_comm


theorem q18 (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ n ∈ Icc 1 N, ∑ a ∈ n.divisors, f a (n/a) ≤
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N/a), f a b := by
  classical
  let I := Icc 1 N
  let S := I.sigma fun n : ℕ => n.divisors
  let T := I.sigma fun a : ℕ => Icc 1 (N/a)
  let pair (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨z.2,z.1/z.2⟩
  have recon {z : Σ _ : ℕ, ℕ} (hz : z ∈ S) : (pair z).1*(pair z).2=z.1 := by
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn pair ↑S := by
    intro x hx y hy h
    have h₂ := congrArg Sigma.fst h
    have h₁ := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) h
    change (pair x).1*(pair x).2=(pair y).1*(pair y).2 at h₁
    rw [recon hx, recon hy] at h₁
    cases x; cases y; simp_all [pair]
  have sub : S.image pair ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxN,hxa⟩ := mem_sigma.mp hx
    obtain ⟨ha,hn⟩ := Nat.mem_divisors.mp hxa
    have a0 : 0 < x.2 := Nat.pos_of_mem_divisors hxa
    have aN := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ha
    have nN := (mem_Icc.mp hxN).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨a0,aN.trans nN⟩,
      mem_Icc.mpr ⟨Nat.div_pos aN a0,Nat.div_le_div_right nN⟩⟩
  calc
    _ = ∑ x ∈ S, f (pair x).1 (pair x).2 := by rw [sum_sigma]
    _ = ∑ z ∈ S.image pair, f z.1 z.2 := by rw [sum_image inj]
    _ ≤ ∑ z ∈ T, f z.1 z.2 := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hf ..)
    _ = _ := by rw [sum_sigma]



def q29 (t start h : ℕ) : Finset ℕ :=
  (range h).filter fun i => (start+i).Prime ∧ (start+i+t).Prime

theorem q40 {t R start h : ℕ} (ht : 0 < t) (hR : 1 ≤ R)
    (hr : R^2 < start) (hh : (R^2)^4 ≤ h) :
    ((q29 t start h).card:ℝ) * Real.log (R+1:ℕ)^2 ≤
      (2*q1^3)*(h:ℝ)*q41 t := by
  classical
  let M := q53 t (R^2)
  let P := q29 t start h
  have hQ : 1 ≤ R^2 := Nat.one_le_pow _ _ hR
  have h1 : 1 ≤ M := by
    have hm : 1 ∈ q4 (R^2) := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hQ⟩,by simp⟩
    have eq : (q38 t 1:ℝ)/(1:ℝ)=1 := by simp [q38]
    rw [←eq]
    simpa only [Nat.cast_one,M,q53] using single_le_sum (f:=fun d : ℕ => (q38 t d:ℝ)/(d:ℝ)) (fun d _ => by positivity) hm
  have cap : (P.card:ℝ)*M^2 ≤ h*M+((R^2:ℕ):ℝ)^4 := by
    calc
      _ = ∑ i ∈ P, q21 t (R^2) (start+i)^2 := by
        have same (i : ℕ) (hi : i ∈ P) : q21 t (R^2) (start+i) = M := by
          obtain ⟨_,hn,hn'⟩ := mem_filter.mp hi
          apply sum_congr rfl
          intro d hd
          obtain ⟨hb,hsf⟩ := mem_filter.mp hd
          exact q55 t hsf hn hn' ((mem_Icc.mp hb).2.trans_lt (by omega))
        rw [sum_congr rfl (fun i hi => congrArg (·^2) (same i hi))]
        simp
      _ ≤ ∑ i ∈ range h, q21 t (R^2) (start+i)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := q57 t start h _
  have cp : (P.card:ℝ)*M ≤ 2*h := by
    apply (le_of_mul_le_mul_right _ (by linarith : 0 < M))
    have hh' : ((R^2:ℕ):ℝ)^4 ≤ h := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  have hZ : 0 ≤ q1 := tsum_nonneg fun _ => by positivity
  have hlog : 0 ≤ Real.log (R+1:ℕ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 R)
  have hlog2 : Real.log (R+1:ℕ)^2 ≤ q1^3*(q41 t*M) := by
    calc
      _ ≤ (q1 * q15 R)^2 := by nlinarith only [sq_le_sq' (by linarith [q28 R]) (q28 R)]
      _ = q1^2*q15 R^2 := mul_pow .. 
      _ ≤ q1^2*(q1*q27 (R^2)) := by gcongr; exact q32 R
      _ ≤ q1^2*(q1*(q41 t*M)) := by gcongr; exact q42 ht _
      _ = _ := by ring
  have hL : 0 ≤ q41 t := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ P.card*(q1^3*(q41 t*M)) := by gcongr
    _ = (q1^3*q41 t)*(P.card*M) := by ring
    _ ≤ (q1^3*q41 t)*(2*h) := by gcongr
    _ = _ := by ring


def Y (k : ℕ) : ℕ := (2^k)^16


theorem q61 (k : ℕ) : Real.log (Y k:ℝ)=16*k*Real.log 2 := by
  simp [Y,Real.log_pow]
  ring

theorem q58 : Tendsto Y atTop atTop := by
  have h : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply tendsto_atTop_mono (f:=fun k : ℕ => 2^k) _ h
  intro k
  exact Nat.le_self_pow (by decide) _

theorem q17 : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · convert Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num) using 1
    norm_num
  · convert Real.log_le_sub_one_of_pos (x:=(2:ℝ)) (by norm_num) using 1
    norm_num



theorem q35 : ∀ᶠ x : ℝ in atTop,
    x*Real.log 2/4 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)*Real.log x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2/4 by positivity),
    eventually_ge_atTop (8:ℝ)] with x hx h8
  have xp : 0 < x := by linarith
  have logx := Real.log_nonneg (by linarith : (1:ℝ) ≤ x)
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg logx,abs_of_pos xp] at hx
  have hlog : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) xp.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have H := (div_le_iff₀ (Real.log_pos (by linarith : 1 < x))).mp
    (Chebyshev.pi_ge' (by linarith : 1 < x))
  nlinarith [mul_nonneg (sub_nonneg.mpr h8) hl.le]



set_option maxHeartbeats 800000 in
theorem q48 (H : ℕ) :
    ∑ s ∈ Icc 1 H, (s.divisors.card:ℝ)/(s:ℝ)^2 ≤ q1^2 := by
  let I := Icc 1 H
  have zbound (s : Finset ℕ) : ∑ a ∈ s, 1/(a:ℝ)^2 ≤ q1 :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s (fun _ _ => by positivity)
  have hZ : 0 ≤ q1 := tsum_nonneg fun _ => by positivity
  calc
    _ = ∑ s ∈ I, ∑ a ∈ s.divisors, (1/(a:ℝ)^2)*(1/((s/a:ℕ):ℝ)^2) := by
      apply sum_congr rfl
      intro s hs
      have h (a : ℕ) (ha : a ∈ s.divisors) : (1/(a:ℝ)^2)*(1/((s/a:ℕ):ℝ)^2) = 1/(s:ℝ)^2 := by
        have e : (a:ℝ)*((s/a:ℕ):ℝ) = (s:ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
        rw [div_mul_div_comm,one_mul,←mul_pow,e]
      rw [sum_congr rfl h]
      simp [div_eq_mul_inv]
    _ ≤ ∑ a ∈ I, ∑ b ∈ Icc 1 (H/a), (1/(a:ℝ)^2)*(1/(b:ℝ)^2) :=
      q18 H (fun a b => (1/(a:ℝ)^2)*(1/(b:ℝ)^2)) (fun _ _ => by positivity)
    _ ≤ ∑ a ∈ I, (1/(a:ℝ)^2)*q1 := by
      apply sum_le_sum
      intro a _
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (zbound _) (by positivity)
    _ ≤ _ := by rw [←sum_mul,pow_two]; exact mul_le_mul_of_nonneg_right (zbound I) hZ

set_option maxHeartbeats 800000 in
theorem q49 (H : ℕ) :
    ∑ s ∈ Icc 1 H, (s.divisors.card:ℝ)/(s:ℝ) ≤ (1+Real.log H)^2 := by
  classical
  let I := Icc 1 H
  have hsum : ∑ a ∈ I, (a:ℝ)⁻¹ ≤ 1+Real.log H := by
    simpa only [I,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log H
  have hn : 0 ≤ ∑ a ∈ I, (a:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ s ∈ I, ∑ a ∈ s.divisors, (a:ℝ)⁻¹*((s/a:ℕ):ℝ)⁻¹ := by
      apply sum_congr rfl
      intro s _
      have h (a : ℕ) (ha : a ∈ s.divisors) : (a:ℝ)⁻¹*((s/a:ℕ):ℝ)⁻¹ = (s:ℝ)⁻¹ := by
        rw [← mul_inv]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
      rw [sum_congr rfl h]
      simp [div_eq_mul_inv]
    _ ≤ ∑ a ∈ I, ∑ b ∈ Icc 1 (H/a), (a:ℝ)⁻¹*(b:ℝ)⁻¹ :=
      q18 H (fun a b => (a:ℝ)⁻¹*(b:ℝ)⁻¹) (fun _ _ => by positivity)
    _ ≤ ∑ a ∈ I, (a:ℝ)⁻¹*∑ b ∈ I, (b:ℝ)⁻¹ := by
      apply sum_le_sum
      intro a _
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self ..)) (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [←sum_mul,←sq]; exact pow_le_pow_left₀ hn hsum 2

theorem q14 (a w s : ℕ) (hs : 0<s) :
    (((Ioc a (a+w)).filter (s ∣ ·)).card:ℝ) ≤ (w:ℝ)/s+1 := by
  classical
  let F (v : ℕ) := (Ioc 0 v).filter (s ∣ ·)
  let S := (Ioc a (a+w)).filter (s ∣ ·)
  have join : F a ∪ S = F (a+w) := by ext t; simp [F,S]; omega
  have dis : Disjoint (F a) S := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_Ioc.mp (mem_filter.mp hx).1).2
    have h' := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have he := card_union_of_disjoint dis
  rw [join] at he
  dsimp [F] at he
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at he
  have hu := Nat.div_mul_le_self (a+w) s
  have hl := Nat.mod_add_div a s
  rw [Nat.mul_comm s (a/s)] at hl
  have hm := Nat.mod_lt a hs
  have hnat : S.card*s ≤ w+s := by
    rw [he,Nat.add_mul] at hu
    omega
  have hreal : (S.card:ℝ)*s ≤ w+s := by exact_mod_cast hnat
  change (S.card:ℝ) ≤ _
  have hsp : (0:ℝ)<s := by exact_mod_cast hs
  calc
    _ ≤ ((w:ℝ)+s)/s := (le_div_iff₀ hsp).2 hreal
    _ = _ := by field_simp

theorem q36 (a w : ℕ) : ∑ t ∈ Ioc a (a+w), q41 t ≤
    w*q1^2 + (1+Real.log (a+w:ℕ))^2 := by
  classical
  let I := Icc 1 (a+w)
  let J := Ioc a (a+w)
  let f (s : ℕ) : ℝ := (s.divisors.card:ℝ)/s
  have eq (t : ℕ) (ht : t∈J) : I.filter (· ∣ t)=t.divisors := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
    ext s
    simp only [I,mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,hd⟩; exact ⟨hd,by omega⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),(Nat.le_of_dvd (by omega) hd).trans hu⟩,hd⟩
  have row (t : ℕ) (ht : t∈J) :
      q41 t = ∑ s ∈ I, if s∣t then f s else 0 := by rw [←sum_filter,eq t ht]; rfl
  calc
    _ = ∑ t ∈ J, ∑ s ∈ I, if s∣t then f s else 0 := sum_congr rfl row
    _ = ∑ s ∈ I, ∑ t ∈ J, if s∣t then f s else 0 := sum_comm
    _ ≤ ∑ s ∈ I, ((w:ℝ)/s+1)*f s := by
      apply sum_le_sum
      intro s hs
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (q14 a w s (mem_Icc.mp hs).1) (by dsimp [f]; positivity)
    _ = (w:ℝ)*(∑ s ∈ I, (s.divisors.card:ℝ)/(s:ℝ)^2) + ∑ s ∈ I, f s := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      dsimp [f]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (q48 _) (by positivity)) (q49 _)


def X (k : ℕ) : ℕ := 134217728*k*Y k

theorem q31 (k : ℕ) : 0 < Y k := by unfold Y; positivity

theorem q60 (k : ℕ) : Y (k+1) = 65536*Y k := by
  unfold Y; rw [pow_succ 2 k,mul_pow]; ring

theorem q16 : ∀ᶠ k : ℕ in atTop, ∀ i ≤ 65536*Y k, Nat.nth Nat.Prime i ≤ X k := by
  have yk (k : ℕ) : k ≤ Y k := (Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide : 16≠0) _))
  have xge (k : ℕ) (hk : 1≤k) : Y k ≤ X k := by unfold X; nlinarith [q31 k]
  have xt : Tendsto X atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 1).mono fun k hk => xge k hk) q58
  have tx : Tendsto (fun k : ℕ => (X k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp xt
  filter_upwards [tx.eventually q35,q58.eventually_ge_atTop 134217728,eventually_ge_atTop 1] with k hm hy hk i hi
  rw [Nat.floor_natCast] at hm
  have xcube : X k ≤ Y k ^ 3 := by
    unfold X; rw [pow_succ,pow_two]; gcongr; exact yk k
  have y : (0:ℝ)<Y k := by exact_mod_cast q31 k
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  have x : (0:ℝ)<X k := by exact_mod_cast (q31 k).trans_le (xge k hk)
  have hlog := Real.log_le_log x (show (X k:ℝ) ≤ (Y k:ℝ)^3 by exact_mod_cast xcube)
  rw [Real.log_pow,q61] at hlog
  norm_num at hlog
  have hlu : Real.log (X k:ℝ) ≤ 48*k := by nlinarith [mul_le_mul_of_nonneg_left q17.2 kr.le]
  have hcount : 65536*Y k < (X k).primeCounting := by
    by_contra! hc
    have hcr : ((X k).primeCounting:ℝ) ≤ 65536*(Y k:ℝ) := by exact_mod_cast hc
    have hxp : (X k:ℝ)=134217728*(k:ℝ)*(Y k:ℝ) := by simp [X]
    have lo := mul_le_mul_of_nonneg_left q17.1 x.le
    have up := mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg (X k).primeCounting (α:=ℝ))
    have mid := mul_le_mul_of_nonneg_right hcr (show (0:ℝ)≤48*k by positivity)
    have chain := hm.trans (up.trans mid)
    rw [hxp] at lo chain
    nlinarith only [lo,chain,mul_pos kr y]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (hi.trans_lt hcount))

def gap (i : ℕ) : ℕ := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
theorem q33 (B q : ℝ) (hB : 0<B) (hq : 0<q) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1≤t → (t:ℝ)≤B*k → (1+Real.log t)^2 ≤ q*k := by
  have tend : Tendsto (fun k : ℕ => B*(k:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB tendsto_natCast_atTop_atTop
  have dl := (Real.isLittleO_pow_log_id_atTop (n:=2)).bound (show 0<q/(4*B) by positivity)
  filter_upwards [tend.eventually dl,tend.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop 1] with k he hlarge hk t ht hb
  have k0 : (0:ℝ)<k := by exact_mod_cast hk
  have l0 : 0≤Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have l1 : Real.log t ≤ Real.log (B*k) := Real.log_le_log (by positivity) hb
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (B*k))),id_eq,abs_of_pos (mul_pos hB k0)] at he
  have e : q/(4*B)*(B*k)=q*k/4 := by field_simp
  rw [e] at he
  nlinarith only [he,pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log t)
    (by linarith : 1+Real.log t ≤ 2*Real.log (B*k)) 2]

theorem q34 {k a w : ℕ} (S : Finset ℕ)
    (hs : ∀ i∈S, Y k ≤ i ∧ Nat.nth Nat.Prime i ≤ X k ∧ gap i ∈ Ioc a (a+w))
    (hk : 1≤k) :
    (S.card:ℝ)*(k:ℝ)^2 ≤ 8*q1^3*(X k)*(w*q1^2+(1+Real.log (a+w:ℕ))^2) := by
  classical
  let R : ℕ := 2^k
  let M := Y k
  let H := X k
  let G := Ioc a (a+w)
  let P := G.sigma (fun t => q29 t M H)
  let tag (i : ℕ) : Σ _ : ℕ, ℕ := ⟨gap i,Nat.nth Nat.Prime i-M⟩
  have inj : Set.InjOn tag ↑S := by
    intro i hi j hj he
    have h := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    have hi' := (hs i hi).1.trans ((Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i))
    have hj' := (hs j hj).1.trans ((Nat.le_add_right j 2).trans (Nat.add_two_le_nth_prime j))
    change Nat.nth Nat.Prime i-Y k=Nat.nth Nat.Prime j-Y k at h
    have eq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j := by omega
    exact (Nat.nth_strictMono (p:=Nat.Prime) Nat.infinite_setOfPred_prime).injective eq
  have sub : S.image tag ⊆ P := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hM,hH,hG⟩ := hs i hi
    have mp := hM.trans ((Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i))
    have hh : Nat.nth Nat.Prime i-M<H := by
      dsimp [M,H]; have hy := q31 k; omega
    have pn (n : ℕ) : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    have succ := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)
    refine mem_sigma.mpr ⟨hG,mem_filter.mpr ⟨mem_range.mpr hh,?_,?_⟩⟩
    · simpa only [tag,M,Nat.add_sub_of_le mp] using pn i
    · simpa only [tag,M,gap,Nat.add_sub_of_le mp,Nat.add_sub_of_le succ.le] using pn (i+1)
  have cardn : S.card ≤ ∑ t ∈ G, (q29 t M H).card := by
    rw [←card_sigma,←card_image_of_injOn inj]; exact card_le_card sub
  have cardr : (S.card:ℝ) ≤ ∑ t ∈ G, ((q29 t M H).card:ℝ) := by exact_mod_cast cardn
  have r1 : 1<R := one_lt_pow₀ (by decide) (by omega : k≠0)
  have corners : R^2 < M ∧ (R^2)^4 ≤ H := by
    have e : (R^2)^4=R^8 := (pow_mul ..).symm
    have mh : M≤H := by dsimp [H,X,M]; nlinarith [q31 k]
    exact ⟨pow_lt_pow_right₀ r1 (by decide : 2<16), e ▸ (pow_le_pow_right₀ r1.le (by decide : 8≤16)).trans mh⟩
  have lr : (k:ℝ)/2 ≤ Real.log (R+1:ℕ) := by
    have e : Real.log (R:ℝ) = k*Real.log 2 := by simp [R,Real.log_pow]
    have h := Real.log_le_log (by positivity : 0<(R:ℝ)) (by exact_mod_cast Nat.le_add_right R 1 : (R:ℝ) ≤ (R+1:ℕ))
    rw [e] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left q17.1 (Nat.cast_nonneg k (α:=ℝ))]
  have z : 0≤q1 := tsum_nonneg (fun _ => by positivity)
  have each (t : ℕ) (ht : t∈G) : ((q29 t M H).card:ℝ)* (k:ℝ)^2 ≤ 8*q1^3*(X k)*q41 t := by
    have f := q40 (t:=t) (R:=R) (start:=M) (h:=H) (by have l := (mem_Ioc.mp ht).1; omega) r1.le corners.1 corners.2
    change _ ≤ _*(X k:ℝ)*_ at f
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lr 2) (Nat.cast_nonneg (q29 t M H).card (α:=ℝ))
    nlinarith only [h,f]
  calc
    _ ≤ (∑ t ∈ G, ((q29 t M H).card:ℝ))*(k:ℝ)^2 := mul_le_mul_of_nonneg_right cardr (sq_nonneg _)
    _ ≤ ∑ t ∈ G, 8*q1^3*(X k)*q41 t := by rw [sum_mul]; exact sum_le_sum each
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (q36 a w) (by positivity)




open scoped Topology

abbrev B : ℕ := 268435456

def q7 (k : ℕ) := Ico (Y k) (2*Y k)
def q24 (k : ℕ) := (q7 k).filter fun i => gap i ≤ B*k
def bin (M s j : ℕ) := (q7 (M*s)).filter fun i =>
  gap i ∈ Ioc (j*s) (j*s+s)
def q3 (M : ℕ) : Finset ℕ := by
  classical exact (range (B*M)).filter fun j => ∃ᶠ s : ℕ in atTop, (bin M s j).Nonempty

lemma q56 (a d : ℕ) :
    (∑ i ∈ Ico a (a+d), gap i) + Nat.nth Nat.Prime a = Nat.nth Nat.Prime (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega)]
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self (a+d))
    change Nat.nth Nat.Prime (a+d) < Nat.nth Nat.Prime (a+d+1) at h
    dsimp [gap]
    dsimp [gap] at ih
    omega

lemma q46 : ∀ᶠ k : ℕ in atTop, Y k ≤ 2*(q24 k).card := by
  filter_upwards [q16,eventually_ge_atTop 1] with k hprime hk
  have hsum : (∑ i ∈ q7 k, gap i) ≤ X k := by
    have h := q56 (Y k) (Y k)
    rw [← two_mul] at h
    exact (Nat.le_add_right _ _).trans (h.trans_le (hprime _ (by omega)))
  let bad := q7 k \ q24 k
  have hc : bad.card + (q24 k).card = Y k := by
    dsimp only [bad]
    rw [card_sdiff_add_card_eq_card (show q24 k ⊆ q7 k from filter_subset ..)]
    simp [q7]; omega
  have hbad : bad.card * (B*k) ≤ X k := calc
    _ = ∑ _i ∈ bad, B*k := by simp
    _ ≤ ∑ i ∈ bad, gap i := sum_le_sum fun i hi => by
      obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
      exact (lt_of_not_ge (fun H => hno (mem_filter.mpr ⟨hi,H⟩))).le
    _ ≤ _ := (sum_le_sum_of_subset sdiff_subset).trans hsum
  have cancel : (2*bad.card)*(134217728*k) ≤ Y k*(134217728*k) := by
    dsimp [B,X] at hbad
    nlinarith only [hbad]
  have := Nat.le_of_mul_le_mul_right cancel (by positivity)
  omega

def q2 : ℝ := 1 + 8*134217728*q1^3*(q1^2+1)

lemma q44 : 0 ≤ q1 := tsum_nonneg fun i => by positivity

lemma q11 : 0 < q2 := by
  dsimp [q2]; have := q44; positivity

lemma q25 {M : ℕ} (hM : 0 < M) :
    Tendsto (fun s : ℕ => M*s) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun s hs => hs.trans (Nat.le_mul_of_pos_left s hM)

lemma q52 {M : ℕ} (hM : 0<M) : ∀ᶠ s : ℕ in atTop, ∀ j < B*M,
    ((bin M s j).card:ℝ) * M ≤ q2 * Y (M*s) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have err := (q25 hM).eventually (q33 (B:ℝ) (1/M) (by norm_num [B]) (by positivity))
  filter_upwards [(q25 hM).eventually q16,err,eventually_ge_atTop 1] with s hp he hs j hj
  let k := M*s
  have hk : 0 < k := Nat.mul_pos hM hs
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu : j*s+s ≤ B*(M*s) := by
    simpa [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right s (Nat.succ_le_of_lt hj)
  have he' := he (j*s+s) (by omega) (by exact_mod_cast hu)
  have he'' : (1+Real.log (j*s+s:ℕ))^2 ≤ s := by
    push_cast at he'
    simpa [hm.ne',div_eq_mul_inv,mul_left_comm,mul_assoc,mul_comm] using he'
  have h := q34 (k := k) (a := j*s) (w := s) (bin M s j) (by
    intro i hi
    obtain ⟨hi',hd⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi'
    exact ⟨lo,hp i (by change i < 2*Y k at up; change i ≤ 65536*Y k; omega),hd⟩) hk
  have hx : (X k : ℝ) = 134217728*(k:ℝ)*Y k := by simp [X]
  have hz := q44
  have hbound : ((bin M s j).card:ℝ)*(k:ℝ)^2 ≤
      (8*q1^3*134217728*(q1^2+1)) * Y k * (k:ℝ) * s := by
    rw [hx] at h
    apply h.trans
    calc _ ≤ 8*q1^3*(134217728*(k:ℝ)*Y k) * (s*q1^2+s) := by
          have hnn : 0 ≤ 8*q1^3*(134217728*(k:ℝ)*Y k) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith only [he'']) hnn
         _ = _ := by ring
  have hscale : (k:ℝ) = (M:ℝ)*s := by simp [k]
  apply (le_of_mul_le_mul_right (a := (k:ℝ)*(s:ℝ)) ?_ (by positivity : 0 < (k:ℝ)*(s:ℝ)))
  calc ((bin M s j).card:ℝ)*M*((k:ℝ)*s) = ((bin M s j).card:ℝ)*(k:ℝ)^2 := by rw [hscale]; ring
    _ ≤ _ := hbound
    _ ≤ q2 * Y (M*s) * ((k:ℝ)*s) := by
      change _ ≤ q2 * Y k * _
      dsimp [q2]
      nlinarith only [show 0 ≤ (Y k:ℝ)*(k:ℝ)*s by positivity]

lemma q19 {M : ℕ} (hM : 0<M) :
    (M:ℝ) ≤ 2*q2*(q3 M).card := by
  classical
  have hfin : ∀ᶠ s : ℕ in atTop, ∀ j ∈ range (B*M), (bin M s j).Nonempty → j ∈ q3 M := by
    apply (eventually_all_finset _).2
    intro j hj
    by_cases h : ∃ᶠ s : ℕ in atTop, (bin M s j).Nonempty
    · exact Eventually.of_forall fun _ _ => mem_filter.mpr ⟨hj,h⟩
    · exact (not_frequently.mp h).mono fun _ hno hyes => (hno hyes).elim
  obtain ⟨s,hs,hb,ha,hmany⟩ := (eventually_ge_atTop 1 |>.and
    ((q52 hM).and (hfin.and ((q25 hM).eventually q46)))).exists
  let k := M*s
  have hsub : q24 k ⊆ (q3 M).biUnion (bin M s) := by
    intro i hi
    obtain ⟨hi',hgap⟩ := mem_filter.mp hi
    let j := (gap i - 1)/s
    have hp : 0 < gap i := Nat.sub_pos_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i))
    have hd := Nat.div_add_mod (gap i - 1) s
    have hr := Nat.mod_lt (gap i - 1) hs
    have hge : j*s < gap i ∧ gap i ≤ j*s+s := by dsimp [j]; rw [Nat.mul_comm s] at hd; omega
    have hj : j < B*M := by
      apply (Nat.div_lt_iff_lt_mul hs).mpr
      change gap i ≤ B*(M*s) at hgap
      rw [Nat.mul_assoc]
      omega
    have hmem : i ∈ bin M s j := mem_filter.mpr ⟨hi',mem_Ioc.mpr hge⟩
    exact mem_biUnion.mpr ⟨j,ha j (mem_range.mpr hj) ⟨i,hmem⟩,hmem⟩
  have hc : (q24 k).card ≤ ∑ j ∈ q3 M, (bin M s j).card :=
    (card_le_card hsub).trans (card_biUnion_le ..)
  have htr : ((q24 k).card:ℝ) ≤ ∑ j ∈ q3 M, ((bin M s j).card:ℝ) := by exact_mod_cast hc
  have hrow : ((q24 k).card:ℝ)*M ≤ (q3 M).card*(q2*Y k) := calc
    _ ≤ (∑ j ∈ q3 M, ((bin M s j).card:ℝ)) * M := mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg _)
    _ = _ := sum_mul ..
    _ ≤ ∑ _j ∈ q3 M, q2*Y k := sum_le_sum fun j hj => hb j (mem_range.mp (mem_filter.mp hj).1)
    _ = _ := by simp
  have hmr : (Y k:ℝ) ≤ 2*((q24 k).card:ℝ) := by exact_mod_cast hmany
  have hpos : 0 < (Y k:ℝ) := by exact_mod_cast q31 k
  apply (le_of_mul_le_mul_right (a := (Y k:ℝ)) ?_ hpos)
  nlinarith only [hrow,mul_le_mul_of_nonneg_right hmr (Nat.cast_nonneg M (α := ℝ))]


open MeasureTheory Real Erdos5

private def α : ℝ := 16*log 2
private lemma q10 : 1 ≤ α := by dsimp [α]; linarith [q17.1]
private lemma q8 : 0 < α := by linarith [q10]

private lemma q30 {M s j i : ℕ} (hM : 0<M) (hs : B ≤ s)
    (hj : j < B*M) (hi : i ∈ bin M s j) :
    normalizedGap i ∈ Set.Icc (((j:ℝ)-1)/(M*α)) (((j:ℝ)+1)/(M*α)) := by
  let k := M*s
  let den : ℝ := M*α
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by dsimp [B] at hs; omega)
  have hden : 0 < den := mul_pos hM' q8
  obtain ⟨hib,hig⟩ := mem_filter.mp hi
  obtain ⟨hlo,hup⟩ := mem_Ico.mp hib
  obtain ⟨hgl,hgu⟩ := mem_Ioc.mp hig
  have hY : (0:ℝ)<Y k := by exact_mod_cast q31 k
  have hlogY : log (Y k : ℝ) = den*s := by
    rw [q61]; dsimp [α,den,k]; push_cast; ring
  have hloglo : den*s ≤ log i := hlogY ▸ Real.log_le_log hY (by exact_mod_cast hlo)
  have hip : 0 < (i:ℝ) := hY.trans_le (by exact_mod_cast hlo)
  have hlogup : log i ≤ den*s+log 2 := by
    have hri : (i:ℝ) ≤ 2*(Y k:ℝ) := by exact_mod_cast hup.le
    simpa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hY.ne',hlogY,add_comm] using Real.log_le_log hip hri
  have hlog : 0 < log i := (mul_pos hden hs').trans_le hloglo
  have hgl' : (j:ℝ)*s ≤ (gap i:ℝ) := by exact_mod_cast hgl.le
  have hgu' : (gap i:ℝ) ≤ ((j:ℝ)+1)*s := by rw [add_mul,one_mul]; exact_mod_cast hgu
  have hjs : (j:ℝ) ≤ M*s := by
    exact_mod_cast (hj.le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left M hs))
  have hsig : (j:ℝ)*log 2 ≤ den*s := calc
    _ ≤ (M*s:ℝ)*log 2 := mul_le_mul_of_nonneg_right hjs (by linarith [q17.1])
    _ ≤ (M*s:ℝ)*α := by gcongr; dsimp [α]; linarith [q17.1]
    _ = _ := by dsimp [den]; ring
  change ((j:ℝ)-1)/den ≤ (gap i:ℝ)/log i ∧ (gap i:ℝ)/log i ≤ ((j:ℝ)+1)/den
  constructor
  · by_cases h : (j:ℝ) ≤ 1
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le).trans (by positivity)
    apply (div_le_div_iff₀ hden hlog).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlogup (show 0 ≤ (j:ℝ)-1 by linarith),
      mul_le_mul_of_nonneg_right hgl' hden.le, hsig, q17.1]
  · apply (div_le_div_iff₀ hlog hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hgu' hden.le,
      mul_le_mul_of_nonneg_left hloglo (show 0 ≤ (j:ℝ)+1 by positivity)]

private def q6 : Set ℝ := limitPointSet ∩ Set.Icc 0 (B:ℝ)

private lemma q37 {M j : ℕ} (hM : 0<M) (hj : j ∈ q3 M) :
    ∃ y ∈ q6, y ∈ Set.Icc (((j:ℝ)-1)/(M*α)) (((j:ℝ)+1)/(M*α)) := by
  classical
  obtain ⟨jrange,hfreq⟩ := mem_filter.mp hj
  have jlt := mem_range.mp jrange
  have hf : ∃ᶠ n : ℕ in atTop, normalizedGap n ∈
      Set.Icc (((j:ℝ)-1)/(M*α)) (((j:ℝ)+1)/(M*α)) := by
    apply frequently_atTop.2
    intro N
    obtain ⟨s,hs,⟨i,hi⟩⟩ := frequently_atTop.mp hfreq (max N B)
    have hlo := (mem_Ico.mp (mem_filter.mp hi).1).1
    have hpow : M*s ≤ Y (M*s) :=
      Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide : 16≠0) _)
    exact ⟨i, (le_max_left N B).trans (hs.trans ((Nat.le_mul_of_pos_left s hM).trans
      (hpow.trans hlo))),q30 hM ((le_max_right N B).trans hs) jlt hi⟩
  obtain ⟨y,hy,hc⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hf
  have hS : y ∈ limitPointSet := hc
  have hj' : (j:ℝ)+1 ≤ B*M := by exact_mod_cast Nat.succ_le_of_lt jlt
  have hM' : (0:ℝ)< M := by exact_mod_cast hM
  have hb : ((j:ℝ)+1)/(M*α) ≤ B := by
    apply (div_le_iff₀ (mul_pos hM' q8)).mpr
    calc _ ≤ (B:ℝ)*M := hj'
         _ ≤ (B:ℝ)*(M*α) := by gcongr; exact le_mul_of_one_le_right hM'.le q10
  exact ⟨y,⟨hS,limitPointSet_subset_Ici hS,hy.2.trans hb⟩,hy⟩

private lemma q12 {M : ℕ} (hM : 0<M) :
    ENNReal.ofReal (1/(2*q2*α)) ≤ volume (Metric.cthickening (2/(M*α)) q6) := by
  classical
  let den : ℝ := M*α
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hd : 0<den := mul_pos hm q8
  let W (j : ℕ) := Set.Ioc ((j:ℝ)/den) (((j:ℝ)+1)/den)
  have hsub : (⋃ j ∈ q3 M, W j) ⊆ Metric.cthickening (2/den) q6 := by
    intro z hz
    obtain ⟨j,hj,hz'⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨y,hy,hxy⟩ := q37 hM hj
    apply Metric.mem_cthickening_of_dist_le z y _ q6 hy
    rw [Real.dist_eq,abs_le]
    change (j:ℝ)/den < z ∧ z ≤ ((j:ℝ)+1)/den at hz'
    change ((j:ℝ)-1)/den ≤ y ∧ y ≤ ((j:ℝ)+1)/den at hxy
    obtain ⟨zlo,zup⟩ := hz'
    obtain ⟨ylo,yup⟩ := hxy
    rw [div_lt_iff₀ hd] at zlo
    rw [le_div_iff₀ hd] at zup yup
    rw [div_le_iff₀ hd] at ylo
    constructor
    · rw [neg_le,le_div_iff₀ hd]; nlinarith
    · rw [le_div_iff₀ hd]; nlinarith
  have hdis : Set.PairwiseDisjoint (q3 M : Set ℕ) W := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hl|hg
    · apply Set.Ioc_disjoint_Ioc_of_le
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hl) hd.le
    · apply Disjoint.symm
      apply Set.Ioc_disjoint_Ioc_of_le
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hg) hd.le
  have hlen (j : ℕ) : volume (W j) = ENNReal.ofReal (1/den) := by
    change volume (Set.Ioc _ _) = _
    rw [Real.volume_Ioc]; congr 1; ring
  have hmasses : volume (⋃ j ∈ q3 M, W j) = ENNReal.ofReal ((q3 M).card*(1/den)) := by
    rw [measure_biUnion_finset hdis (fun j _ => measurableSet_Ioc)]
    simp_rw [hlen]
    rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  apply le_trans _ (measure_mono hsub)
  rw [hmasses]
  apply ENNReal.ofReal_le_ofReal
  have hC := q11
  have hh := q19 hM
  dsimp [den]
  rw [mul_one_div,div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hC) q8) (mul_pos hm q8)]
  nlinarith only [mul_le_mul_of_nonneg_right hh q8.le]

end ErdősRicci

open scoped Topology
open Finset Filter Real MeasureTheory Erdos5 ErdősRicci in
theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.erdos_ricci := by
  have hK : IsCompact q6 := isCompact_Icc.inter_left Erdos5.isClosed_limitPointSet
  have limitless : Tendsto (fun M : ℕ => (M:ℝ)*α) atTop atTop :=
    tendsto_atTop_mono (fun M : ℕ => le_mul_of_one_le_right (Nat.cast_nonneg M) q10)
      tendsto_natCast_atTop_atTop
  have hrad : Tendsto (fun M : ℕ => (2:ℝ)/(M*α)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop limitless
  have hlim := (tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℝ)) hK).comp
    hrad
  have hlo : ENNReal.ofReal (1/(2*q2*α)) ≤ volume q6 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with M hM using q12 hM
  exact ((ENNReal.ofReal_pos.mpr (by have := q11; have := q8; positivity)).trans_le hlo).trans_le
    (measure_mono Set.inter_subset_left)
