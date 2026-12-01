import OMAStatements.S_oeis_a382374
import Mathlib

-- Credit: @jsnider3

/-!
The greedy sequence of A382374 (each term the least unused positive integer whose Omega differs by
exactly one from the previous term) is a permutation of the positive integers. View the Omega values
as a walk on levels with steps of one. Each level is consumed in increasing order. If some level is
visited infinitely often, so are its neighbours, and then the least never-used integer m would be
taken at the next visit to a level next to Omega(m). It remains to rule out that the walk escapes to
infinity: if it did, the numbers U_i of upward crossings from level i would satisfy
2 U_i <= U_(i-1) + U_(i-2) - 1 at all large levels, by comparing the counts of integers with
Omega = i + 1 and Omega = i - 1 below the last term chosen at level i + 1 (an exact identity removing
factors of two, a bound on odd integers with many prime factors, and the Chebyshev-type estimate
21 pi(t) <= 10 pi(4 t)), which is impossible for positive integers.
-/

namespace OMAproof

open OMA.S_oeis_a382374 ArithmeticFunction

noncomputable abbrev term (n : ℕ) := a (n+1)

lemma q80 (n : ℕ) : (f n).headD 1 = term n := by
  cases n <;> simp [term, a, f]

def q79 (x y : ℕ) := x + 1 = y ∨ x = y + 1

def q58 (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ f n ∧ q79 (cardFactors m) (cardFactors (term n))}

lemma q73 (n : ℕ) : term (n+1) = sInf (q58 n) := by
  change sInf {k : ℕ | 0 < k ∧ k ∉ f n ∧
    (cardFactors k + 1 = cardFactors ((f n).headD 1) ∨
      cardFactors k = cardFactors ((f n).headD 1) + 1)} = _
  rw [q80]
  rfl

lemma q81 (n : ℕ) : f (n+1) = term (n+1) :: f n := rfl

lemma many (k B : ℕ) : ∃ x > B, cardFactors x = k+1 := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (B+1)
  have h : 0 < 2^k := pow_pos (by decide) _
  refine ⟨2^k*p, by nlinarith, ?_⟩
  rw [cardFactors_mul h.ne' hpp.ne_zero, cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime hpp]

lemma q47 (x n : ℕ) : x ∈ f n ↔ ∃ j ≤ n, term j = x := by
  induction n with
  | zero => simp [f, term, a, eq_comm]
  | succ n ih =>
    rw [q81, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨_, by omega, rfl⟩

lemma q37 (n : ℕ) : term (n+1) ∈ q58 n := by
  rw [q73]
  apply Nat.sInf_mem
  obtain ⟨x,hx,hx'⟩ := many (cardFactors (term n)) ((f n).toFinset.sup id)
  exact ⟨x, by omega, fun h ↦ (not_le.mpr hx) (Finset.le_sup (f := id)
    (List.mem_toFinset.mpr h)), Or.inr hx'⟩

lemma q78 (n : ℕ) : 0 < term n := by
  cases n with
  | zero => decide
  | succ n => exact (q37 n).1

lemma q61 : Function.Injective term := by
  have h (i j : ℕ) (hij : i < j) : term i ≠ term j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact fun he ↦ (q37 j).2.1
      ((q47 _ _).2 ⟨i, by omega, he⟩)
  intro i j hij
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (h i j hh hij).elim
  · exact hh
  · exact (h j i hh hij.symm).elim

lemma q54 {n x : ℕ} (hx : 0 < x) (hf : ∀ j ≤ n, term j ≠ x)
    (ha : q79 (cardFactors x) (cardFactors (term n))) : term (n+1) ≤ x := by
  rw [q73]
  exact Nat.sInf_le (s := q58 n) ⟨hx, fun h ↦ by obtain ⟨j,hj,h⟩ := (q47 _ _).1 h; exact hf j hj h, ha⟩

lemma q22 (u : ℕ → ℕ) (N : ℕ)
    (hc : ∀ i ≥ N, 2*u (i+2) < u i + u (i+1)) : False := by
  let M (i : ℕ) := max (u i) (u (i+1))
  have h (i : ℕ) (hi : N ≤ i) : u (i+2) < M i := by
    have := hc i hi
    dsimp [M]
    omega
  have hh (i : ℕ) (hi : N ≤ i) : M (i+2) < M i := by
    have h1 := h i hi
    have h2 := h (i+1) (by omega)
    dsimp [M] at *
    change u (i+3) < max (u (i+1)) (u (i+2)) at h2
    change max (u (i+2)) (u (i+3)) < _
    omega
  have bound (j : ℕ) : M (N+2*j) + j ≤ M N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := hh (N+2*j) (by omega)
      rw [show N+2*(j+1) = N+2*j+2 by omega]
      omega
  have := bound (M N+1)
  omega

noncomputable abbrev q4 (n : ℕ) := cardFactors (term n)

lemma q25 : q4 0 = 0 := by
  change cardFactors 1 = 0
  simp

lemma q26 (n : ℕ) : q79 (q4 (n+1)) (q4 n) := (q37 n).2.2

def q18 (i : ℕ) : Set ℕ := {n | q4 n = i}

lemma q15 {x i : ℕ} (hx : 0 < x) (hm : ∀ n, term n ≠ x)
    (ha : q79 (cardFactors x) i) : (q18 i).Finite := by
  apply Set.Finite.of_injOn (f := fun n ↦ term (n+1)) (t := Set.Iic x)
  · intro n hn
    change q4 n = i at hn
    exact q54 hx (fun j _ ↦ hm j) (by change q79 (cardFactors x) (q4 n); rw [hn]; exact ha)
  · intro i _ j _ he
    exact Nat.succ.inj (q61 he)
  · exact Set.finite_Iic _

lemma q13 {i j : ℕ} (hi : 0 < i) (hf : (q18 i).Finite)
    (ha : q79 i j) : (q18 j).Finite := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨B,hB⟩ := (hf.image term).bddAbove
  obtain ⟨x,hx,hl⟩ := many k B
  apply q15 (x := x) (by omega) _ (hl ▸ ha)
  intro n he
  exact (not_le.mpr hx) (hB ⟨n, by change q4 n = _; rw [q4, he, hl], he⟩)

lemma q70 {x : ℕ} (hx : 0 < x) (hm : ∀ n, term n ≠ x) :
    ∀ i, (q18 i).Finite := by
  let k := cardFactors x
  have hk : (q18 (k+1)).Finite := q15 hx hm (Or.inl rfl)
  have down (j : ℕ) : (q18 (k+1-j)).Finite := by
    induction j with
    | zero => exact hk
    | succ j ih =>
      by_cases h : j < k+1
      · exact q13 (i := k+1-j) (by omega) ih (Or.inr (by omega))
      · simpa [Nat.sub_eq_zero_of_le (show k+1 ≤ j by omega),
          Nat.sub_eq_zero_of_le (show k+1 ≤ j+1 by omega)] using ih
  have base := down k
  have h1 : (q18 1).Finite := by convert base using 1; congr 1; omega
  intro i
  cases i with
  | zero => exact q13 (by decide : 0 < 1) h1 (Or.inr rfl)
  | succ i =>
    induction i with
    | zero => exact h1
    | succ i ih => exact q13 (by omega) ih (Or.inl rfl)

def q41 (i : ℕ) : Set ℕ := {n | q4 n = i ∧ q4 (n+1) = i+1}

noncomputable def up (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ q4 n = i ∧ q4 (n+1) = i+1).card

noncomputable def down (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ q4 n = i+1 ∧ q4 (n+1) = i).card

noncomputable def q75 (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ q4 (n+1) = i).card

lemma q74 (i N : ℕ) : up i (N+1) = up i N +
    if q4 N = i ∧ q4 (N+1) = i+1 then 1 else 0 := by
  simp [up, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp

lemma q55 (i N : ℕ) : down i (N+1) = down i N +
    if q4 N = i+1 ∧ q4 (N+1) = i then 1 else 0 := by
  simp [down, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp

lemma q82 (i N : ℕ) :
    up i N = down i N + if i < q4 N then 1 else 0 := by
  induction N with
  | zero => simp [up, down, q25]
  | succ N ih =>
    rw [q74, q55, ih]
    have hs := q26 N
    unfold q79 at hs
    split_ifs <;> omega

lemma q76 (i N : ℕ) : q75 (i+1) N = up i N + down (i+1) N := by
  induction N with
  | zero => simp [q75, up, down]
  | succ N ih =>
    have h : q75 (i+1) (N+1) = q75 (i+1) N +
        if q4 (N+1) = i+1 then 1 else 0 := by
      simp [q75, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp
    rw [h, q74, q55, ih]
    have hs := q26 N
    unfold q79 at hs
    split_ifs <;> omega

lemma q42 (i N : ℕ) (hf : (q18 i).Finite) : up i N ≤ (q41 i).ncard := by
  have h : (q41 i).Finite := hf.subset (fun _ h ↦ h.1)
  unfold up
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun n hn ↦ (Finset.mem_filter.mp hn).2) h

lemma q83 (hf : ∀ i, (q18 i).Finite) (i : ℕ) : (q41 i).Nonempty := by
  classical
  have hn : ∃ n, i < q4 n := by
    by_contra! h
    have fin := (Set.finite_Iic i).biUnion (fun j _ ↦ hf j)
    apply Set.infinite_univ (α := ℕ)
    apply fin.subset
    intro n _
    exact Set.mem_iUnion₂.mpr ⟨q4 n,h n,rfl⟩
  let n := Nat.find hn
  have hh : i < q4 n := Nat.find_spec hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    intro hz; rw [hz, q25] at hh; omega)
  have hle : q4 j ≤ i := le_of_not_gt (Nat.find_min hn (show j < n by omega))
  rw [hj] at hh
  change i < q4 (j+1) at hh
  have hs := q26 j
  unfold q79 at hs
  exact ⟨j, by change q4 j = i ∧ q4 (j+1) = i+1; omega⟩

def q3 (i x : ℕ) := (Finset.Icc 1 x).filter fun y ↦ cardFactors y = i

lemma q44 (hf : ∀ i, (q18 i).Finite) (i : ℕ) :
    ∃ x, (q41 (i+2)).ncard ≤ (q3 (i+3) x).card ∧
      (q3 (i+1) x).card < (q41 i).ncard + (q41 (i+1)).ncard := by
  classical
  let r := q41 (i+2)
  have hr : r.Finite := (hf (i+2)).subset fun _ h ↦ h.1
  obtain ⟨n,hn,hm⟩ := Set.exists_max_image r (fun j ↦ term (j+1)) hr (q83 hf _)
  obtain ⟨h0,h1⟩ : q4 n = i+2 ∧ q4 (n+1) = i+3 := hn
  refine ⟨term (n+1), ?_, ?_⟩
  · rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun j ↦ term (j+1))
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨q78 _, hm _ hj⟩, hj.2⟩
    · intro j _ k _ he
      exact Nat.succ.inj (q61 he)
  · have hc : (q3 (i+1) (term (n+1))).card ≤ q75 (i+1) n := by
      apply Finset.card_le_card_of_surjOn (fun j ↦ term (j+1))
      intro y hy
      obtain ⟨hlo, hl⟩ := Finset.mem_filter.mp hy
      obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hlo
      have hlt : y < term (n+1) := by
        apply lt_of_le_of_ne hle
        intro he
        rw [he] at hl
        change q4 (n+1) = i+1 at hl
        omega
      have hmem : ∃ j ≤ n, term j = y := by
        by_contra! h
        have had : q79 (cardFactors y) (q4 n) := Or.inl (by omega)
        exact (not_le.mpr hlt) (q54 hp h had)
      obtain ⟨j,hj,he⟩ := hmem
      cases j with
      | zero =>
        have : q4 0 = i+1 := by change cardFactors (term 0) = _; rw [he, hl]
        simp [q25] at this
      | succ j =>
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by change cardFactors (term (j+1)) = _; rw [he,hl]⟩, he⟩
    have hb := q82 (i+1) n
    rw [if_pos (show i+1 < q4 n by omega)] at hb
    rw [q76] at hc
    have h2 := q42 i n (hf _)
    have h3 := q42 (i+1) n (hf _)
    omega

lemma q29
    (hg : ∀ B : ℕ, ∃ T : ℕ → ℕ, Monotone T ∧ B ≤ T 0 ∧
      (∀ i, 2 * T (i+1) ≤ (q3 (i+1) (T (i+2))).card) ∧
      ∃ N, ∀ i ≥ N, ∀ x ≤ T (i+2),
        2 * (q3 (i+3) x).card ≤ (q3 (i+1) x).card) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm
  by_contra! habs
  have hmiss (n : ℕ) : term n ≠ m := habs (n+1) (by omega)
  have hf := q70 hm hmiss
  choose x hx hy using q44 hf
  let u (i : ℕ) := (q41 i).ncard
  obtain ⟨T,hT,hB,hg,N,hc⟩ := hg (max (u 0) (u 1))
  have hinit : u 0 ≤ T 0 ∧ u 1 ≤ T 1 := by
    have h01 := hT (show 0 ≤ 1 by decide)
    omega
  have bound (i : ℕ) (hi : u i ≤ T i) (hj : u (i+1) ≤ T (i+1)) :
      x i ≤ T (i+2) := by
    by_contra! h
    have hs : q3 (i+1) (T (i+2)) ⊆ q3 (i+1) (x i) := by
      unfold q3
      exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h.le)
    have hcard := Finset.card_le_card hs
    have hy' : (q3 (i+1) (x i)).card < u i + u (i+1) := hy i
    have := hg i
    have hiT : T i ≤ T (i+1) := hT (Nat.le_succ i)
    omega
  have ub (i : ℕ) : u i ≤ T i ∧ u (i+1) ≤ T (i+1) := by
    induction i with
    | zero => exact hinit
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have hb := bound i ih.1 ih.2
      have hs : (q3 (i+3) (x i)).card ≤ x i := by
        exact (Finset.card_filter_le ..).trans (by simp)
      exact (hx i).trans (hs.trans hb)
  apply q22 u N
  intro i hi
  have h := hc i hi (x i) (bound i (ub i).1 (ub i).2)
  have h1 : u (i+2) ≤ _ := hx i
  have h2 : _ < u i + u (i+1) := hy i
  omega

lemma q17 (k b : ℕ) (hk : 3 ≤ k) (hb : 2*k*b ≤ 2^k) :
    b ≤ Nat.primeCounting (2^k) := by
  have hp : 2*(k+1) ≤ 2^k := by
    clear hb
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2^k : ℝ) + 1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
    linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^k+1) hpow
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hh := Chebyshev.pi_ge (2^k)
  push_cast at hh
  rw [Real.log_pow] at hh
  have hden : 0 < (k:ℝ)*Real.log 2 := by positivity
  rw [div_le_iff₀ hden] at hh
  have hp' : 2*((k:ℝ)+1) ≤ 2^k := by exact_mod_cast hp
  have hb' : 2*(k:ℝ)*b ≤ 2^k := by exact_mod_cast hb
  exact_mod_cast (show (b:ℝ) ≤ Nat.primeCounting (2^k) by
    apply le_of_mul_le_mul_right (a := (k:ℝ)*Real.log 2) _ hden
    nlinarith [mul_le_mul_of_nonneg_right hp' h2.le,
      mul_le_mul_of_nonneg_right hb' h2.le])

lemma q31 (i y : ℕ) : Nat.primeCounting y ≤ (q3 (i+1) (2^i*y)).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun p ↦ 2^i*p)
  · intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos (by decide) i) hp.pos,
      Nat.mul_le_mul_left _ hle⟩, by
      rw [cardFactors_mul (by positivity) hp.ne_zero, cardFactors_apply_prime_pow Nat.prime_two,
        cardFactors_apply_prime hp]⟩
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) i) he

def q16 (A i : ℕ) := 2^((A+i)^2)

lemma q38 {A : ℕ} (hA : 12 ≤ A) (i : ℕ) :
    2*q16 A (i+1) ≤ (q3 (i+1) (q16 A (i+2))).card := by
  let j := A+(i+1)
  have hj : 12 ≤ j := by dsimp [j]; omega
  have hpoly (n : ℕ) (hn : 12 ≤ n) : 4*(n^2+n) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2]; nlinarith
  have hnum : 2*(j^2+j)*(2*2^(j^2)) ≤ 2^(j^2+j) := by
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (2^(j^2)) (hpoly j hj)]
  have hp := q17 (j^2+j) (2*2^(j^2)) (by nlinarith) hnum
  have hsub : 2^i * 2^(j^2+j) ≤ q16 A (i+2) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [j]
    nlinarith
  have hs : q3 (i+1) (2^i * 2^(j^2+j)) ⊆ q3 (i+1) (q16 A (i+2)) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hsub)
  exact hp.trans ((q31 i _).trans (Finset.card_le_card hs))

def q8 (n : ℕ) := n.primeFactors.sup id

lemma q62 {n : ℕ} (hn : 1 < n) : q8 n ∈ n.primeFactors := by
  have h : n.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  simpa [q8] using (Finset.sup_mem_of_nonempty (f := id) h)

lemma q63 {b p : ℕ} (hb : b ≠ 0) (hp : p.Prime) (hle : q8 b ≤ p) :
    q8 (b*p) = p := by
  simp [q8, Nat.primeFactors_mul hb hp.ne_zero, hp.primeFactors] at *
  exact hle

def base (n : ℕ) := n / q8 n

lemma q28 {n : ℕ} (hn : 1 < n) :
    (q8 n).Prime ∧ 0 < base n ∧ base n * q8 n = n ∧ q8 (base n) ≤ q8 n := by
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp (q62 hn)
  have he : base n * q8 n = n := Nat.div_mul_cancel hd
  have hb : 0 < base n := by by_contra! h; simp [show base n = 0 by omega] at he; omega
  refine ⟨hp,hb,he,?_⟩
  apply Finset.sup_le
  intro p hp'
  apply Finset.le_sup (f := id)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp',
    dvd_trans (Nat.dvd_of_mem_primeFactors hp') ⟨q8 n, he.symm⟩, h0⟩

def q27 (b x : ℕ) := (x/b).primesLE.filter fun p ↦ q8 b ≤ p

lemma q59 {i x b : ℕ} (hb : 0 < b) (hi : cardFactors b = i) :
    ((q3 (i+1) x).filter fun n ↦ base n = b).card = (q27 b x).card := by
  symm
  apply Finset.card_bij (fun p _ ↦ b*p)
  · intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have h5 := q63 hb.ne' h4 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hb h4.pos, ?_⟩, ?_⟩, ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).mp h3
    · rw [cardFactors_mul hb.ne' h4.ne_zero, hi, cardFactors_apply_prime h4]
    · simp [base,h5,h4.pos]
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_left hb he
  · intro n hn
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpos,hl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp0,hle⟩ := Finset.mem_Icc.mp hpos
    have hne : 1 < n := by
      by_contra! h
      have hn1 : n = 1 := by omega
      simp [hn1] at hl
    obtain ⟨hp,_,hprod,hmax⟩ := q28 hne
    rw [he] at hprod hmax
    refine ⟨q8 n, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,hmax⟩, hprod⟩
    rw [Nat.le_div_iff_mul_le hb, mul_comm, hprod]
    exact hle

lemma q20 (i x : ℕ) {X : ℕ} (hx : x ≤ X) :
    (q3 (i+1) x).card = ∑ b ∈ q3 i X, (q27 b x).card := by
  have maps : Set.MapsTo base (q3 (i+1) x) (q3 i X) := by
    intro n hn
    obtain ⟨hpos,hl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp0,hle⟩ := Finset.mem_Icc.mp hpos
    have hne : 1 < n := by
      by_contra! h
      have hn1 : n = 1 := by omega
      simp [hn1] at hl
    obtain ⟨hp,hb,he,_⟩ := q28 hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,
      (Nat.div_le_self ..).trans (hle.trans hx)⟩, ?_⟩
    rw [← he, cardFactors_mul hb.ne' hp.ne_zero, cardFactors_apply_prime hp] at hl
    omega
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro b h
  obtain ⟨hpos,hi⟩ := Finset.mem_filter.mp h
  exact q59 (Finset.mem_Icc.mp hpos).1 hi

lemma q43 (b x : ℕ) : (q27 b x).card =
    (x/b).primeCounting - (q8 b - 1).primeCounting := by
  unfold q27
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  by_cases h : q8 b - 1 ≤ x/b
  · have he : ((x/b).primesLE.filter fun p ↦ q8 b ≤ p) =
        (x/b).primesLE \ (q8 b - 1).primesLE := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
      by_cases hp : p.Prime
      · simp only [hp, and_true]; have := hp.pos; omega
      · simp [hp]
    rw [he,Finset.card_sdiff_of_subset]
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h1.trans h,h2⟩
  · have hh := Nat.monotone_primeCounting (le_of_not_ge h)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.sub_eq_zero_of_le hh]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    have := (Nat.mem_primesLE.mp hp1).1
    omega

lemma q48 (hπ : ∀ n : ℕ, 21*n.primeCounting ≤ 10*(4*n).primeCounting)
    (i x : ℕ) : 21*(q3 (i+1) (x/4)).card ≤ 10*(q3 (i+1) x).card := by
  rw [q20 i (x/4) (X := x) (Nat.div_le_self ..), q20 i x le_rfl,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [q43, q43]
  have hn : 4*(x/4/b) ≤ x/b := by
    have hbpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    apply (Nat.le_div_iff_mul_le hbpos).mpr
    have he := Nat.div_mul_le_self (x/4) b
    have h4 := Nat.div_mul_le_self x 4
    nlinarith
  have h := hπ (x/4/b)
  have h' := Nat.monotone_primeCounting hn
  omega

noncomputable def q12 (s : ℝ) : ℕ →* ℝ where
  toFun n := if Odd n then (5/2 : ℝ)^(cardFactors n) * (n:ℝ)^(-s) else 0
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : Odd a <;> by_cases hb : Odd b
    · have ha' : a ≠ 0 := by rintro rfl; simp at ha
      have hb' : b ≠ 0 := by rintro rfl; simp at hb
      simp [ha, hb, cardFactors_mul ha' hb', pow_add,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    all_goals simp [Nat.odd_mul, ha, hb]

noncomputable def q5 (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-s)
  map_one' := by simp
  map_mul' a b := by simp [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma q11 {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    0 ≤ q5 s p ∧ q5 s p ≤ (p:ℝ)⁻¹ := by
  change 0 ≤ (p:ℝ)^(-s) ∧ _
  refine ⟨by positivity, ?_⟩
  change (p:ℝ)^(-s) ≤ _
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

lemma q14 {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    ‖q5 s p‖ < 1 := by
  obtain ⟨h1,h2⟩ := q11 hs hp
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma q19 (s : ℝ) (n : ℕ) : 0 ≤ q12 s n := by
  change 0 ≤ if Odd n then (5/2:ℝ)^(cardFactors n)*(n:ℝ)^(-s) else 0
  split_ifs <;> positivity

lemma q32 {s : ℝ} {p : ℕ} (hp : p.Prime) :
    q12 s p = if Odd p then 5/2 * q5 s p else 0 := by
  simp [q12, q5, cardFactors_apply_prime hp]

lemma q23 {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    ‖q12 s p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (q19 ..), q32 hp]
  split_ifs with h
  · have h3 : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := hp.two_le; obtain ⟨j,hj⟩ := h; omega)
    have h1 := (q11 hs hp).2
    have h2 : (p:ℝ)⁻¹ ≤ 1/3 := by rw [one_div]; exact inv_anti₀ (by norm_num) h3
    linarith
  · norm_num

lemma q30 {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    (1-q12 s p)⁻¹ ≤ ((1-q5 s p)⁻¹)^16 := by
  let z := q5 s p
  have hz : 0 ≤ z := (q11 hs hp).1
  have hz1 : z < 1 := lt_of_le_of_lt (le_abs_self _) (q14 hs hp)
  have hpos : 0 < 1-z := by linarith
  have hw := q23 hs hp
  rw [Real.norm_eq_abs, abs_of_nonneg (q19 ..)] at hw
  change _ ≤ ((1-z)⁻¹)^16
  rw [inv_pow, inv_le_inv₀ (by linarith) (pow_pos hpos _)]
  rw [q32 hp]
  by_cases ho : Odd p
  · simp only [if_pos ho]
    change (1-z)^16 ≤ 1-5/2*z
    have h3 : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega)
    have hz3 : z ≤ 1/3 := (q11 hs hp).2.trans (by
      rw [one_div]; exact inv_anti₀ (by norm_num) h3)
    have hb := one_add_mul_le_pow (show -2 ≤ z by linarith) 16
    norm_num at hb
    have hh : (1-z)^16*(1+16*z) ≤ 1 := calc
      _ ≤ (1-z)^16*(1+z)^16 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((1-z)*(1+z))^16 := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg z])
    have hmul : 1 ≤ (1-5/2*z)*(1+16*z) := by nlinarith [mul_nonneg hz (show 0 ≤ 1/3-z by linarith)]
    exact le_of_mul_le_mul_right (hh.trans hmul) (by positivity : 0 < 1+16*z)
  · simp only [if_neg ho,sub_zero]
    exact pow_le_one₀ hpos.le (by linarith)

lemma q49 {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, q5 s n ≤ 1 + 1/(s-1) := by
  have hneg : -s < -1 := by linarith
  have hsum : Summable (fun n : ℕ ↦ (n:ℝ)^(-s)) := Real.summable_nat_rpow.mpr hneg
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ ↦ t^(-s)) 1
    (fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by
      have hxx : 1 ≤ x := by simpa using hx
      linarith) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt hneg (by norm_num)) (fun x hx ↦ by
      have : (0:ℝ) < x := lt_trans (by norm_num : (0:ℝ) < 1) (by simpa using hx : (1:ℝ) < x)
      positivity)
  rw [integral_Ioi_rpow_of_lt hneg (by norm_num)] at htail
  change ∑' n : ℕ, (n:ℝ)^(-s) ≤ _
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Real.one_rpow, Real.zero_rpow (by linarith : -s ≠ 0), zero_add] 
  norm_num at htail
  have he : -1 / (-s + 1) = 1 / (s-1) := by field_simp [show -s+1 ≠ 0 by linarith, show s-1 ≠ 0 by linarith]; ring
  rw [he] at htail
  convert add_le_add_right htail 1 using 1; push_cast; ring_nf

def q24 (k x : ℕ) := (q3 k x).filter Odd

lemma q71 {s : ℝ} (hs : 1 < s) (k x : ℕ) :
    ∑ n ∈ q24 k x, q12 s n ≤ (1+1/(s-1))^16 := by
  classical
  let P := Finset.range (x+1)
  let F := Nat.factoredNumbers P
  have hm : ∀ n ∈ q24 k x, n ∈ F := by
    intro n hn
    obtain ⟨h1,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp h1
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp); omega)
  have hw := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := q12 s) (q23 hs) P).2
  have hr := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := q5 s) (q14 hs) P).2
  let inc (n : ↥(q24 k x)) : F := ⟨n, hm _ n.2⟩
  have inj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun t : F ↦ t.val) h)
  have h0 (p : ℕ) (hp : p.Prime) : 0 ≤ (1-q5 s p)⁻¹ := by
    apply inv_nonneg.mpr
    have h := q14 hs hp
    have h' := le_abs_self (q5 s p)
    rw [Real.norm_eq_abs] at h
    linarith
  have hw0 (p : ℕ) (hp : p.Prime) : 0 ≤ (1-q12 s p)⁻¹ := by
    apply inv_nonneg.mpr
    have h := q23 hs hp
    have h' := le_abs_self (q12 s p)
    rw [Real.norm_eq_abs] at h
    linarith
  calc
    _ = ∑' n : ↥(q24 k x), q12 s (inc n).val := by
      rw [tsum_fintype]
      exact (Finset.sum_attach (q24 k x) (q12 s)).symm
    _ ≤ ∑' n : F, q12 s n.val := tsum_comp_le_tsum_of_inj hw.summable (fun _ ↦ q19 ..) inj
    _ = _ := hw.tsum_eq
    _ ≤ ∏ p ∈ P with p.Prime, ((1-q5 s p)⁻¹)^16 :=
      Finset.prod_le_prod (fun p hp ↦ hw0 _ (Finset.mem_filter.mp hp).2)
        (fun p hp ↦ q30 hs (Finset.mem_filter.mp hp).2)
    _ = (∑' n : F, q5 s n.val)^16 := by rw [Finset.prod_pow, hr.tsum_eq]
    _ ≤ _ := by
      have hsum : Summable (q5 s : ℕ → ℝ) := Real.summable_nat_rpow.mpr (by linarith)
      have hnn (n : ℕ) : 0 ≤ q5 s n := Real.rpow_nonneg (by positivity) _
      apply pow_le_pow_left₀ (tsum_nonneg (fun _ ↦ hnn _))
      exact (tsum_comp_le_tsum_of_inj hsum hnn (Subtype.coe_injective (p := fun n ↦ n ∈ F))).trans
        (q49 hs)

lemma q56 (k x d : ℕ) (hd : 0 < d) (hx : x ≤ 2^d) :
    (5/2:ℝ)^k*(q24 k x).card ≤ 2*x*(1+(d:ℝ))^16 := by
  let s : ℝ := 1+(d:ℝ)⁻¹
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 1 < s := by dsimp [s]; linarith [inv_pos.mpr hd']
  have h (n : ℕ) (hn : n ∈ q24 k x) : (5/2:ℝ)^k ≤ 2*x*q12 s n := by
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hn1,hnx⟩ := Finset.mem_Icc.mp hI
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn1
    have hn2 : (n:ℝ)^((d:ℝ)⁻¹) ≤ 2 := by
      have h' := Real.rpow_le_rpow hn'.le (show (n:ℝ) ≤ (2:ℝ)^d by exact_mod_cast hnx.trans hx)
        (inv_nonneg.mpr hd'.le)
      rwa [← Real.rpow_natCast_mul (by norm_num), mul_inv_cancel₀ hd'.ne', Real.rpow_one] at h'
    have hpow : (n:ℝ)^s ≤ 2*x := by
      rw [show s = 1+(d:ℝ)⁻¹ from rfl, Real.rpow_add hn', Real.rpow_one]
      have := Nat.cast_le (α := ℝ).mpr hnx
      nlinarith [mul_le_mul_of_nonneg_left hn2 hn'.le]
    simp only [q12, MonoidHom.coe_mk, OneHom.coe_mk, if_pos ho, hk, Real.rpow_neg hn'.le]
    have hpos := Real.rpow_pos_of_pos hn' s
    calc
      _ = (n:ℝ)^s * ((5/2:ℝ)^k * ((n:ℝ)^s)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [mul_comm ((5/2:ℝ)^k)]
  apply hsum.trans
  have hw := q71 hs k x
  have he : 1/(s-1) = d := by simp [s]
  rw [he] at hw
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma q50 {k x n : ℕ} (hn : n ∈ q3 k x) : 2^k ≤ x := by
  obtain ⟨hm,h⟩ := Finset.mem_filter.mp hn
  obtain ⟨hpos,hx⟩ := Finset.mem_Icc.mp hm
  rw [← h, cardFactors_apply]
  have := n.primeFactorsList.pow_card_le_prod 2 (fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (by omega)] at this
  exact this.trans hx

lemma q33 (k x : ℕ) : (q3 (k+1) x).card =
    (q24 (k+1) x).card + (q3 k (x/2)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := q3 (k+1) x) Odd]
  congr 1
  symm
  apply Finset.card_bij (fun n _ ↦ 2*n)
  · intro n hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      by rw [cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_two, hk]; omega⟩,
      by simp⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hI
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp ho
    have he : 2*j = n := by omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,he⟩
    rw [← he, cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_two] at hk
    omega

lemma q64 {i x d : ℕ} (hx : 2^(i+3) ≤ x) (hd : x ≤ 2^d) :
    x ≤ 8*2^i*d*(q3 (i+1) x).card := by
  let y := x/2^i
  let l := Nat.log 2 y
  have hp : 0 < 2^i := pow_pos (by decide) _
  have hy : 2^3 ≤ y := (Nat.le_div_iff_mul_le hp).mpr (by simpa [pow_add, mul_comm] using hx)
  have hy0 : y ≠ 0 := by omega
  have hl : 3 ≤ l := (Nat.le_log_iff_pow_le (by decide) hy0).mpr hy
  have hpow : 2^l ≤ y := Nat.pow_log_le_self _ hy0
  have hld : l ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hpow.trans ((Nat.div_le_self ..).trans hd)
  let b := 2^l/(2*l)
  have hπ := q17 l b hl (by
    dsimp [b]; simpa [mul_comm] using Nat.div_mul_le_self (2^l) (2*l))
  have hπ1 : 1 ≤ (2^l).primeCounting := by
    have h2 := Nat.monotone_primeCounting (show 2 ≤ 2^l by calc
      2 ≤ 2^3 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hl)
    exact le_trans (by decide : 1 ≤ Nat.primeCounting 2) h2
  have he : 2^l ≤ 4*l*(2^l).primeCounting := by
    have := Nat.lt_mul_div_succ (2^l) (show 0 < 2*l by omega)
    change 2^l < 2*l*(b+1) at this
    nlinarith [Nat.mul_le_mul_left l hπ, Nat.mul_le_mul_left l hπ1]
  have hb : (2^l).primeCounting ≤ (q3 (i+1) x).card := by
    apply (q31 i (2^l)).trans
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Icc_subset_Icc_right
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hpow
  have hylt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  change y < 2^(l+1) at hylt
  have hxlt : x < (2^l*2)*2^i := (Nat.div_lt_iff_lt_mul hp).mp (by simpa [pow_succ] using hylt)
  calc
    x ≤ 2^l*2*2^i := hxlt.le
    _ ≤ (4*l*(2^l).primeCounting)*2*2^i := by gcongr
    _ ≤ (4*d*(q3 (i+1) x).card)*2*2^i := by gcongr
    _ = _ := by ring

open Filter Topology

lemma q65 (A : ℕ) : ∃ N : ℕ, ∀ i : ℕ, i ≥ N →
    3200*(1+((A:ℝ)+i+2)^2)^17*(4/5:ℝ)^i ≤ 1 := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 34 (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num : (4/5:ℝ)<1)
  have lim2 := lim.const_mul (3200*5^17)
  rw [mul_zero] at lim2
  have hh := lim2.eventually_le_const (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨max N (A+2), fun i hi ↦ ?_⟩
  have hbig : (A:ℝ)+2 ≤ i := by exact_mod_cast (show A+2 ≤ i by omega)
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hsq : 1+((A:ℝ)+i+2)^2 ≤ 5*(i:ℝ)^2 := by
    nlinarith [sq_nonneg ((i:ℝ)-1), mul_nonneg (sub_nonneg.mpr hbig)
      (show 0 ≤ (A:ℝ)+3*i+2 by positivity)]
  calc
    _ ≤ 3200*(5*(i:ℝ)^2)^17*(4/5:ℝ)^i := by gcongr
    _ = (3200*5^17)*((i:ℝ)^34*(4/5)^i) := by ring
    _ ≤ 1 := hN i (by omega)

lemma numerical_coverage
    (hπ : ∀ n : ℕ, 21*n.primeCounting ≤ 10*(4*n).primeCounting) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  apply q29
  intro B
  let A := B+12
  refine ⟨q16 A, fun i j hij ↦ Nat.pow_le_pow_right (by decide) (by gcongr),
    ?_, q38 (by dsimp [A]; omega), ?_⟩
  · dsimp [q16,A]
    have : B < 2^B := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  obtain ⟨N,hN⟩ := q65 A
  refine ⟨N,fun i hi x hx ↦ ?_⟩
  by_cases h : (q3 (i+3) x).Nonempty
  · obtain ⟨m,hm⟩ := h
    let d := (A+(i+2))^2
    have hd : 0 < d := by dsimp [d]; positivity
    have low := q64 (q50 hm) (d := d) hx (i := i)
    have e1 := q56 (i+3) x d hd hx
    have e2 := q56 (i+2) (x/2) d hd ((Nat.div_le_self ..).trans hx)
    let c := (q3 (i+1) x).card
    have hlow : (x:ℝ) ≤ 8*2^(i:ℕ)*(d:ℝ)*c := by exact_mod_cast low
    have hhalf : ((x/2:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.div_le_self x 2
    have hpos : 0 < (5/2:ℝ)^i := by positivity
    have herr : (5/2:ℝ)^i * ((q24 (i+3) x).card + ((q24 (i+2) (x/2)).card:ℝ))
        ≤ 32*2^i*(1+(d:ℝ))^17*c := by
      rw [pow_add] at e1 e2
      norm_num at e1 e2
      nlinarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ (1+(d:ℝ))^16 by positivity),
        mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (1+(d:ℝ))^16 by positivity),
        mul_nonneg hpos.le (Nat.cast_nonneg (q24 (i+3) x).card),
        mul_nonneg hpos.le (Nat.cast_nonneg (q24 (i+2) (x/2)).card),
        mul_nonneg (show (0:ℝ) ≤ 2^i*(1+(d:ℝ))^16 by positivity) (Nat.cast_nonneg c)]
    have hsmall : 3200*(1+(d:ℝ))^17*(4/5:ℝ)^i ≤ 1 := by
      simpa [d,add_assoc] using hN i hi
    have heq : (4/5:ℝ)^i*(5/2:ℝ)^i = 2^i := by rw [← mul_pow]; norm_num
    have herr' : 100*((q24 (i+3) x).card+(q24 (i+2) (x/2)).card) ≤ c := by
      exact_mod_cast (show 100*(((q24 (i+3) x).card:ℝ)+(q24 (i+2) (x/2)).card) ≤ c by
        apply le_of_mul_le_mul_left (a := (5/2:ℝ)^i) _ hpos
        calc
          _ ≤ 100*(32*2^i*(1+(d:ℝ))^17*c) := by linarith
          _ = (5/2:ℝ)^i*((3200*(1+(d:ℝ))^17*(4/5:ℝ)^i)*c) := by rw [← heq]; ring
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg c)) hpos.le)
    have hq := q48 hπ i x
    have hs1 := q33 (i+2) x
    have hs2 := q33 (i+1) (x/2)
    rw [Nat.div_div_eq_div_mul] at hs2
    change (q3 (i+2) (x/2)).card = _ + (q3 (i+1) (x/4)).card at hs2
    change (q3 (i+3) x).card = (q24 (i+3) x).card + (q3 (i+2) (x/2)).card at hs1
    change (q3 (i+2) (x/2)).card = (q24 (i+2) (x/2)).card + _ at hs2
    dsimp [c] at herr'
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

open Finset

lemma q34 (X n : ℕ) (hn : n ≤ X) :
    Real.log n.factorial = ∑ d ∈ Icc 1 X, (n/d:ℕ)*vonMangoldt d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih (by omega)]
    have hl : Real.log (n+1 : ℕ) =
        ∑ d ∈ Icc 1 X, if d ∣ n+1 then vonMangoldt d else 0 := by
      rw [← Finset.sum_filter, ← vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn⟩,hd⟩
      · exact fun h ↦ ⟨h.2, by omega⟩
    rw [hl, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [Nat.succ_div]
    split_ifs <;> push_cast <;> ring

noncomputable def q7 (m : ℕ) :=
  Real.log (30*m).factorial + Real.log m.factorial - Real.log (15*m).factorial -
    Real.log (10*m).factorial - Real.log (6*m).factorial

def q6 (t : ℕ) : ℤ := (t:ℤ) + (t/30:ℕ) - (t/2:ℕ) - (t/3:ℕ) - (t/5:ℕ)

lemma q35 (t : ℕ) : 0 ≤ q6 t ∧ q6 t ≤ 1 := by
  have h (j : Fin 30) : 0 ≤ q6 j ∧ q6 j ≤ 1 := by decide +revert
  have ht := h ⟨t%30,Nat.mod_lt _ (by decide)⟩
  dsimp [q6] at *
  omega

lemma q57 (m : ℕ) : q7 m =
    ∑ d ∈ Icc 1 (30*m), (q6 (30*m/d):ℝ)*vonMangoldt d := by
  unfold q7
  repeat rw [q34 (30*m) _ (by omega)]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have divc (c a : ℕ) (hc : 0 < c) (ha : 30*m = c*a) :
      30*m/d/c = a/d := by
    rw [ha,Nat.div_div_eq_div_mul,mul_comm d c,Nat.mul_div_mul_left _ _ hc]
  simp only [q6, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  rw [divc 30 m (by decide) rfl,divc 2 (15*m) (by decide) (by ring),
    divc 3 (10*m) (by decide) (by ring),divc 5 (6*m) (by decide) (by ring)]
  ring

lemma q60 (m : ℕ) : q7 m ≤ Chebyshev.psi (30*m : ℕ) := by
  rw [q57, Chebyshev.psi]
  simp only [Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  apply sum_le_sum
  intro d _
  exact mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (q35 _).2)

lemma q51 (m : ℕ) :
    Chebyshev.theta (30*m : ℕ) ≤ q7 m + Chebyshev.theta (5*m : ℕ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    q57]
  have hsub : (5*m).primesLE ⊆ (30*m).primesLE := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  rw [← sum_sdiff hsub]
  apply add_le_add_left
  calc
    _ = ∑ p ∈ (30*m).primesLE \ (5*m).primesLE,
        (q6 (30*m/p):ℝ)*vonMangoldt p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp1
      have hl : 5*m < p := by
        by_contra! h
        exact hp2 (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
      have hlo : 1 ≤ 30*m/p := Nat.one_le_div_iff hpr.pos |>.mpr hle
      have hhi : 30*m/p < 6 := (Nat.div_lt_iff_lt_mul hpr.pos).mpr (by omega)
      have he : q6 (30*m/p) = 1 := by unfold q6; omega
      rw [he, vonMangoldt_apply_prime hpr]
      simp
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
        exact mem_Icc.mpr ⟨hpr.one_le,hle⟩
      · intro d _ _
        exact mul_nonneg (by exact_mod_cast (q35 _).1) vonMangoldt_nonneg

noncomputable def q46 (t : ℝ) := t*Real.log t - t + Real.log t/2

lemma q21 {n : ℕ} (hn : 0 < n) :
    q46 n ≤ Real.log n.factorial ∧ Real.log n.factorial ≤ q46 n + 2 := by
  have low := Stirling.le_log_factorial_stirling hn.ne'
  have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change Real.log (Stirling.stirlingSeq (j+1)) ≤ Real.log (Stirling.stirlingSeq 1) at hi
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at hi
  simp only [Real.log_div (by positivity : Real.exp 1 ≠ 0) (by positivity : Real.sqrt 2 ≠ 0),
    Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : ((j+1:ℕ):ℝ) ≠ 0),
    Real.log_div (by positivity : ((j+1:ℕ):ℝ) ≠ 0) (by positivity : Real.exp 1 ≠ 0), Real.log_exp] at hi
  dsimp [q46]
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma q36 {m : ℕ} (hm : 0 < m) :
    27.4*m-13 ≤ q7 m ∧ q7 m ≤ 28*m+10 := by
  have hf (k : ℕ) (hk : 0 < k) := q21 (Nat.mul_pos hk hm)
  have h30 := hf 30 (by decide)
  have h15 := hf 15 (by decide)
  have h10 := hf 10 (by decide)
  have h6 := hf 6 (by decide)
  have h1 := q21 hm
  unfold q46 at h30 h15 h10 h6 h1
  push_cast at h30 h15 h10 h6
  rw [Real.log_mul (by norm_num) (by positivity)] at h30 h15 h10 h6
  have l30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [l30] at h30
  rw [l15] at h15
  rw [l10] at h10
  rw [l6] at h6
  have coeff : 27.6 ≤ 14*Real.log 2 + 9*Real.log 3 + 5*Real.log 5 ∧
      14*Real.log 2 + 9*Real.log 3 + 5*Real.log 5 ≤ 28 := by
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/10)
  rw [Real.log_div (by positivity) (by norm_num),l10] at hlog
  have hln := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  unfold q7
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right coeff.1 (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right coeff.2 (Nat.cast_nonneg m), Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma q77 {n : ℕ} (hn : 4096 ≤ n) : 0.9*n ≤ Chebyshev.psi n := by
  let m := n/30
  have hm : 0 < m := by dsimp [m]; omega
  have h1 := (q36 hm).1
  have h2 := q60 m
  have h3 := Chebyshev.psi_mono (show ((30*m:ℕ):ℝ) ≤ n by
    exact_mod_cast (show 30*m ≤ n by dsimp [m]; omega))
  have h4 : (n:ℝ) ≤ 30*m+29 := by exact_mod_cast (show n ≤ 30*m+29 by dsimp [m]; omega)
  have h5 : (136:ℝ) ≤ m := by exact_mod_cast (show 136 ≤ m by dsimp [m]; omega)
  linarith

lemma q66 {n : ℕ} (hn : 4096 ≤ n) : Chebyshev.theta n ≤ 1.18*n := by
  let m := (n+29)/30
  have hm : 0 < m := by dsimp [m]; omega
  have h1 := (q36 hm).2
  have h2 := q51 m
  have h3 := Chebyshev.theta_mono (show (n:ℝ) ≤ (30*m:ℕ) by
    exact_mod_cast (show n ≤ 30*m by dsimp [m]; omega))
  have h4 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((5*m:ℕ):ℝ) by positivity)
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h5 : (30:ℝ)*m ≤ n+29 := by exact_mod_cast (show 30*m ≤ n+29 by dsimp [m]; omega)
  have h6 : (4096:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h2 h3 h4
  nlinarith [mul_le_mul_of_nonneg_right hl4 (show 0 ≤ 5*(m:ℝ) by positivity)]

open MeasureTheory

lemma q52 {x : ℝ} (hx : 64 ≤ x) :
    ∫ t in (64:ℝ)..x, Chebyshev.theta t/(t*Real.log t^2) ≤ 2.8*x/(Real.log x)^2 := by
  have log64 : 4 < Real.log 64 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have log4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hdiff (t : ℝ) (ht : 64 ≤ t) :
      HasDerivAt (fun z : ℝ ↦ 2.8*z/(Real.log z)^2)
        (2.8*(Real.log t-2)/(Real.log t)^3) t := by
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    apply (((hasDerivAt_id t).const_mul (2.8:ℝ)).div
      ((Real.hasDerivAt_log ht0).pow 2) (pow_ne_zero _ hl0)).congr_deriv
    simp only [id_eq, mul_one, Pi.pow_apply]
    field_simp
    ring
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun t ↦ Chebyshev.theta t/(t*Real.log t^2)) hx
    (fun t ht ↦ (hdiff t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t ht.1.le).hasDerivWithinAt)
    ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Set.Icc_subset_Icc_left (by norm_num : (2:ℝ) ≤ 64)))
    (by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl := Real.log_le_log (by norm_num : (0:ℝ)<64) ht.1.le
      have hlt : 0 < Real.log t := by linarith
      have h := (Chebyshev.theta_le_log4_mul_x ht0.le).trans
        (mul_le_mul_of_nonneg_right log4 ht0.le)
      calc
        _ ≤ (1.4*t)/(t*Real.log t^2) := by gcongr
        _ = 1.4/(Real.log t)^2 := by field_simp
        _ ≤ _ := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [mul_nonneg (sq_nonneg (Real.log t)) (show 0 ≤ Real.log t-4 by linarith)])
  exact hint.trans (sub_le_self _ (by positivity))

lemma q53 {n : ℕ} (hn : 32768 ≤ n) :
    (n.primeCounting : ℝ)*Real.log n ≤ 1.5*n := by
  have hn' : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have L : 10 ≤ Real.log n := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<32768) hn'
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hl
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/32768 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hlog
  have hconst : 64*Real.log n ≤ 0.023*n := by linarith [Real.log_two_lt_d9]
  have hh := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (n:ℝ)) (by linarith)
  have hsmall := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := 64) (by norm_num)
  rw [Nat.floor_natCast] at hh
  norm_num only [Nat.floor_ofNat] at hsmall
  have pint (a b : ℝ) (hab : a ≤ b) (ha : 2 ≤ a) : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t/(t*Real.log t^2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (fun t ht ↦ ⟨ha.trans ht.1.le, ht.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (pint 2 64 (by norm_num) le_rfl)
    (pint 64 n (by linarith) (by norm_num))] at hh
  have hπ64 : Nat.primeCounting 64 ≤ 64 := by decide
  have h64 : (Nat.primeCounting 64:ℝ) ≤ 64 := by exact_mod_cast hπ64
  have hi := q52 (x := (n:ℝ)) (by linarith)
  have hθ := q66 (show 4096 ≤ n by omega)
  have hθ64 : 0 ≤ Chebyshev.theta 64 / Real.log 64 :=
    div_nonneg (Chebyshev.theta_nonneg _) (Real.log_nonneg (by norm_num))
  have hL : 0 < Real.log n := by linarith
  have hh' : (n.primeCounting:ℝ) ≤ (1.18*n)/Real.log n + 64 + (2.8*n)/(Real.log n)^2 := by
    have := div_le_div_of_nonneg_right hθ hL.le
    linarith
  have hh'' := mul_le_mul_of_nonneg_right hh' hL.le
  have hterm : (2.8*n)/Real.log n ≤ 0.28*n := by
    rw [div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_right L (Nat.cast_nonneg n)]
  field_simp [hL.ne'] at hh''
  nlinarith [mul_le_mul_of_nonneg_right hconst hL.le,
    (div_le_iff₀ hL).mp hterm, mul_pos hL (show 0 < Real.log n by linarith)]

lemma q67 {n : ℕ} (hn : 32768 ≤ n) :
    21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  have hn' : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have L : 10 ≤ Real.log n := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<32768) hn'
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hl
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have hlow := (q77 (show 4096 ≤ 4*n by omega)).trans (Chebyshev.psi_le_primeCounting_mul_log (4*n))
  push_cast at hlow
  rw [Real.log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hlow
  have hUp := q53 hn
  have log4 : 2*Real.log 2 + Real.log n ≤ 1.14*Real.log n := by linarith [Real.log_two_lt_d9]
  have hlow' := mul_le_mul_of_nonneg_left log4 (Nat.cast_nonneg (4*n).primeCounting)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right (a := Real.log n) _ (by linarith)
  nlinarith

def q68 (n d : ℕ) : ℕ → Bool
  | 0 => true
  | f+1 => if n < d*d then true else if n%d = 0 then false else q68 n (d+1) f

lemma q72 (n d f : ℕ) : q68 n d f = true ↔
    ∀ q, d ≤ q → q < d+f → q*q ≤ n → ¬q ∣ n := by
  induction f generalizing d with
  | zero => simp [q68]; omega
  | succ f ih =>
    rw [q68]
    split_ifs with hs hd
    · simp only [true_iff]
      intro q hq _ hqn
      nlinarith [Nat.mul_self_le_mul_self hq]
    · simp only [false_iff, not_forall]
      push Not
      exact ⟨d, le_rfl, by omega, by omega, Nat.dvd_of_mod_eq_zero hd⟩
    · rw [ih]
      constructor
      · intro h q hq hf hsq
        rcases Nat.eq_or_lt_of_le hq with rfl | hq
        · exact fun hdiv ↦ hd (Nat.mod_eq_zero_of_dvd hdiv)
        · exact h q (by omega) (by omega) hsq
      · intro h q hq hf hsq
        exact h q (by omega) (by omega) hsq

def q39 (n : ℕ) := decide (2 ≤ n) && q68 n 2 363

lemma q45 {n : ℕ} (hn : n ≤ 131072) : q39 n = true ↔ n.Prime := by
  rw [q39, Bool.and_eq_true, decide_eq_true_eq, q72, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,fun q hq hs ↦ h2 q hq ?_ (Nat.le_sqrt.mp hs)⟩
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    have := Nat.le_sqrt.mp hs
    omega
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun q hq _ hs ↦ h2 q hq (Nat.le_sqrt.mpr hs)⟩

def q40 (ps : List ℕ) (x : ℕ) := (Finset.Icc 1 x).filter fun n ↦ ∀ p ∈ ps, ¬p ∣ n

def q91 (ps : List ℕ) (x : ℕ) : ℕ := match ps with
  | [] => x
  | p::tl => if x ≤ 1 then x else q91 tl x - q91 tl (x/p)

lemma q69 (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (x : ℕ) :
    q91 ps x = (q40 ps x).card := by
  induction ps generalizing x with
  | nil => simp [q40,q91]
  | cons p ps ih =>
    obtain ⟨hnot,hns⟩ := List.nodup_cons.mp hn
    have hpp := hp p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q h ↦ hp q (List.mem_cons_of_mem _ h)
    by_cases hx : x ≤ 1
    · interval_cases x
      · simp [q91,q40]
      · have he : q40 (p::ps) 1 = {1} := by
          ext n
          simp only [q40,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h,h'⟩,_⟩; omega
          · rintro rfl
            exact ⟨⟨le_rfl,le_rfl⟩,fun q hq hd ↦ (hp q hq).ne_one (Nat.dvd_one.mp hd)⟩
        simp [q91,he]
    have he : q40 (p::ps) x = (q40 ps x).filter fun n ↦ ¬p ∣ n := by
      ext n
      simp only [q40, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
      tauto
    have hd : ((q40 ps x).filter fun n ↦ p ∣ n).card = (q40 ps (x/p)).card := by
      symm
      apply Finset.card_bij (fun m _ ↦ p*m)
      · intro m hm
        obtain ⟨hI,hq⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm0,hmx⟩ := Finset.mem_Icc.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hpp.pos hm0, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hpp.pos).mp hmx⟩,?_⟩,
          dvd_mul_right ..⟩
        intro q hmem hdiv
        rcases (hps q hmem).dvd_mul.mp hdiv with h | h
        · rcases (Nat.dvd_prime hpp).mp h with h1 | h1
          · exact (hps q hmem).ne_one h1
          · exact hnot (h1 ▸ hmem)
        · exact hq q hmem h
      · intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hpp.pos h
      · intro n hh
        obtain ⟨hm,⟨m,rfl⟩⟩ := Finset.mem_filter.mp hh
        obtain ⟨hI,hq⟩ := Finset.mem_filter.mp hm
        obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hI
        exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          by_contra! hm
          have hm0 : m = 0 := by omega
          simp [hm0] at hpos,
          (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa [mul_comm] using hle)⟩,
          fun q hmem hdiv ↦ hq q hmem (dvd_mul_of_dvd_right hdiv _)⟩,rfl⟩
    rw [q91,if_neg hx,ih hns hps,ih hns hps,he]
    have heq := Finset.card_filter_add_card_filter_not (s := q40 ps x) (fun n ↦ p ∣ n)
    omega

def q10 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

lemma q9 (p : ℕ) : p ∈ q10 ↔ p ≤ 281 ∧ p.Prime := by
  have he : q10 = (List.range 282).filter q39 := by decide
  rw [he,List.mem_filter,List.mem_range]
  by_cases h : p ≤ 281
  · rw [q45 (by omega)]
    simp [h,show p < 282 by omega]
  · simp [h,show ¬ p < 282 by omega]

lemma q1 {n : ℕ} (hn0 : 1 ≤ n) (hn : n ≤ 77908) :
    n.primeCounting = q91 q10 n + (q10.filter fun p ↦ decide (p ≤ n)).length - 1 := by
  have hnod : q10.Nodup := by decide
  rw [q69 _ hnod (fun p hp ↦ ((q9 p).mp hp).2)]
  have hset : q40 q10 n = insert 1 (n.primesLE \ (min n 281).primesLE) := by
    ext q
    simp only [q40, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_sdiff,
      Nat.mem_primesLE,le_min_iff]
    constructor
    · rintro ⟨⟨hq0,hq⟩,hfree⟩
      by_cases h1 : q = 1
      · exact Or.inl h1
      have hprime : q.Prime := by
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega,fun d hd hsq hdiv ↦ ?_⟩
        obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        have hple := Nat.le_of_dvd (by omega) hpd
        have hdsmall : d ≤ 281 := by
          by_contra! hh
          have := Nat.mul_self_le_mul_self hh
          have := Nat.le_sqrt.mp hsq
          omega
        exact hfree p ((q9 p).mpr ⟨hple.trans hdsmall,hp⟩) (hpd.trans hdiv)
      exact Or.inr ⟨⟨hq,hprime⟩,fun hh ↦ hfree q ((q9 q).mpr ⟨hh.1.2,hprime⟩) dvd_rfl⟩
    · rintro (rfl | ⟨⟨h1,hprime⟩,h2⟩)
      · exact ⟨⟨le_rfl,hn0⟩,fun p h hd ↦ ((q9 p).mp h).2.ne_one (Nat.dvd_one.mp hd)⟩
      · refine ⟨⟨hprime.pos,h1⟩,fun p hh hd ↦ ?_⟩
        obtain ⟨hle,hp⟩ := (q9 p).mp hh
        rcases (Nat.dvd_prime hprime).mp hd with h | rfl
        · exact hp.ne_one h
        · exact h2 ⟨⟨h1,hle⟩,hprime⟩
  have htab : (q10.filter fun p ↦ decide (p ≤ n)).toFinset = (min n 281).primesLE := by
    ext p
    simp [q9, Nat.mem_primesLE, and_comm, and_left_comm]
  have hlen := List.toFinset_card_of_nodup (hnod.filter (fun p ↦ decide (p ≤ n)))
  rw [htab,Nat.primesLE_card_eq_primeCounting] at hlen
  have hsub : (min n 281).primesLE ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (min_le_left ..),hp⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [Nat.mem_primesLE]), Finset.card_sdiff_of_subset hsub,
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have := Nat.monotone_primeCounting (min_le_left n 281)
  omega

lemma q2 {a b n v w : ℕ} (ha : (4*a).primeCounting = v)
    (hb : b.primeCounting = w) (hvw : 21*w ≤ 10*v) (hl : a ≤ n) (hu : n ≤ b) :
    21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  have h1 := Nat.monotone_primeCounting hu
  have h2 := Nat.monotone_primeCounting (Nat.mul_le_mul_left 4 hl)
  omega

lemma q120 : Nat.primeCounting 0 = 0 := rfl
set_option maxHeartbeats 4000000 in
lemma q121 : Nat.primeCounting 1 = 0 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q122 : Nat.primeCounting 2 = 1 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q123 : Nat.primeCounting 4 = 2 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q124 : Nat.primeCounting 6 = 3 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q125 : Nat.primeCounting 8 = 4 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q112 : Nat.primeCounting 10 = 4 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q113 : Nat.primeCounting 12 = 5 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q114 : Nat.primeCounting 16 = 6 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q115 : Nat.primeCounting 20 = 8 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q101 : Nat.primeCounting 28 = 9 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q116 : Nat.primeCounting 44 = 14 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q117 : Nat.primeCounting 46 = 14 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q118 : Nat.primeCounting 68 = 19 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q119 : Nat.primeCounting 72 = 20 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q102 : Nat.primeCounting 112 = 29 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q103 : Nat.primeCounting 116 = 30 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q104 : Nat.primeCounting 180 = 41 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q105 : Nat.primeCounting 188 = 42 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q106 : Nat.primeCounting 282 = 60 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q107 : Nat.primeCounting 292 = 61 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q108 : Nat.primeCounting 452 = 87 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q109 : Nat.primeCounting 466 = 90 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q110 : Nat.primeCounting 724 = 128 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q111 : Nat.primeCounting 768 = 135 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q92 : Nat.primeCounting 1132 = 189 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q93 : Nat.primeCounting 1290 = 209 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q94 : Nat.primeCounting 1868 = 285 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q95 : Nat.primeCounting 2202 = 327 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q96 : Nat.primeCounting 3076 = 439 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q97 : Nat.primeCounting 3760 = 522 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q98 : Nat.primeCounting 5164 = 687 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q99 : Nat.primeCounting 6448 = 836 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q100 : Nat.primeCounting 8812 = 1097 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q84 : Nat.primeCounting 11160 = 1351 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q85 : Nat.primeCounting 15044 = 1757 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q86 : Nat.primeCounting 19476 = 2209 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q87 : Nat.primeCounting 25796 = 2839 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q88 : Nat.primeCounting 32768 = 3512 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q89 : Nat.primeCounting 44644 = 4640 :=
  (q1 (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma q90 : Nat.primeCounting 77908 = 7655 :=
  (q1 (by decide) (by decide)).trans (by decide)

lemma prime_four (n : ℕ) : 21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  by_cases h1 : n ≤ 1
  · exact q2 (a := 0) q120 q121 (by decide) (by omega) h1
  by_cases h2 : n ≤ 2
  · exact q2 (a := 2) q125 q122 (by decide) (by omega) h2
  by_cases h4 : n ≤ 4
  · exact q2 (a := 3) q113 q123 (by decide) (by omega) h4
  by_cases h6 : n ≤ 6
  · exact q2 (a := 5) q115 q124 (by decide) (by omega) h6
  by_cases h10 : n ≤ 10
  · exact q2 (a := 7) q101 q112 (by decide) (by omega) h10
  by_cases h16 : n ≤ 16
  · exact q2 (a := 11) q116 q114 (by decide) (by omega) h16
  by_cases h28 : n ≤ 28
  · exact q2 (a := 17) q118 q101 (by decide) (by omega) h28
  by_cases h46 : n ≤ 46
  · exact q2 (a := 29) q103 q117 (by decide) (by omega) h46
  by_cases h72 : n ≤ 72
  · exact q2 (a := 47) q105 q119 (by decide) (by omega) h72
  by_cases h112 : n ≤ 112
  · exact q2 (a := 73) q107 q102 (by decide) (by omega) h112
  by_cases h180 : n ≤ 180
  · exact q2 (a := 113) q108 q104 (by decide) (by omega) h180
  by_cases h282 : n ≤ 282
  · exact q2 (a := 181) q110 q106 (by decide) (by omega) h282
  by_cases h466 : n ≤ 466
  · exact q2 (a := 283) q92 q109 (by decide) (by omega) h466
  by_cases h768 : n ≤ 768
  · exact q2 (a := 467) q94 q111 (by decide) (by omega) h768
  by_cases h1290 : n ≤ 1290
  · exact q2 (a := 769) q96 q93 (by decide) (by omega) h1290
  by_cases h2202 : n ≤ 2202
  · exact q2 (a := 1291) q98 q95 (by decide) (by omega) h2202
  by_cases h3760 : n ≤ 3760
  · exact q2 (a := 2203) q100 q97 (by decide) (by omega) h3760
  by_cases h6448 : n ≤ 6448
  · exact q2 (a := 3761) q85 q99 (by decide) (by omega) h6448
  by_cases h11160 : n ≤ 11160
  · exact q2 (a := 6449) q87 q84 (by decide) (by omega) h11160
  by_cases h19476 : n ≤ 19476
  · exact q2 (a := 11161) q89 q86 (by decide) (by omega) h19476
  by_cases h32768 : n ≤ 32768
  · exact q2 (a := 19477) q90 q88 (by decide) (by omega) h32768
  exact q67 (by omega)

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a382374.main := by
  exact OMAproof.numerical_coverage OMAproof.prime_four
