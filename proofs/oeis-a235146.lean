import OMAStatements.S_oeis_a235146
import Mathlib

open OMA.S_oeis_a235146

abbrev rb (n : ℕ) : ℕ := Nat.ofDigits 2 (Nat.digits 2 n).reverse
abbrev a27 (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (if p = 2 then 2 else rb p) ^ n.factorization p
noncomputable abbrev a45 (k : ℕ) : ℕ :=
  sInf {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ a27^[j + m] k = a27^[j] k}

/-!
Counterexample to Antti Karttunen's 2014 directional conjecture in OEIS A235146.
The first positive integer of preperiod 9 is 133819379. Its binary reversal
108969215 is smaller. The forward orbit reaches 547421875, a fx point,
at step 9. An inverse search certifies that every smaller input has preperiod
at most 8, using the prime-factor recurrence described in OEIS a45.
Reversing a binary wd preserves divisibility by three. In a nontrivial
inverse step its odd cofactor is therefore at least five, so the next
prime factor has at least two fewer binary digits.

Source: https://oeis.org/A235146
Prime-factor recurrence: https://oeis.org/a45
Credit: @Venkat-RJ
-/


namespace A235146Bridge
open OMA.S_oeis_a235146

def Base (p : ℕ) : Prop :=
  p = 2 ∨ (rb p).Prime ∧ rb p ≠ 2 ∧ rb (rb p) = p

def Good : ℕ → ℕ → Prop
  | 0, p => Base p
  | h+1, p => Base p ∨ ∀ q ∈ (rb p).primeFactors, Good h q

instance (p : ℕ) : Decidable (Base p) := by unfold Base; infer_instance

instance goodDecidable : (h p : ℕ) → Decidable (Good h p)
  | 0, p => inferInstanceAs (Decidable (Base p))
  | h+1, p => by
    letI (q : ℕ) : Decidable (Good h q) := goodDecidable h q
    change Decidable (Base p ∨ ∀ q ∈ (rb p).primeFactors, Good h q)
    infer_instance

theorem reversal_involutive {n : ℕ} (hn : Odd n) : rb (rb n) = n := by
  have hn' := Nat.odd_iff.mp hn
  have he : Nat.digits 2 n = 1 :: Nat.digits 2 (n/2) := by
    rw [Nat.digits_def' (by decide +kernel : 1 < 2) (by omega : 0 < n), hn']
  have rebuild : Nat.digits 2 (rb n) = (Nat.digits 2 n).reverse := by
    unfold rb
    apply Nat.digits_ofDigits 2 (by decide +kernel)
    · intro a ha
      exact Nat.digits_lt_base (by decide +kernel) (List.mem_reverse.mp ha)
    · rw [he]
      simp
  unfold rb
  change Nat.ofDigits 2 (Nat.digits 2 (rb n)).reverse = n
  rw [rebuild, List.reverse_reverse, Nat.ofDigits_digits]

theorem bR {p : ℕ} (hp : p.Prime) (hr : (rb p).Prime) : Base p := by
  by_cases he : p = 2
  · exact Or.inl he
  have hrev := reversal_involutive (hp.odd_of_ne_two he)
  refine Or.inr ⟨hr, ?_, hrev⟩
  intro h
  rw [h] at hrev
  have h2 : rb 2 = 1 := by decide +kernel
  rw [h2] at hrev
  exact hp.one_lt.ne hrev

theorem map_prime {p : ℕ} (hp : p.Prime) :
    a27 p = if p = 2 then 2 else rb p := by
  simp [a27, hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem map_mul (a b : ℕ) : a27 (a*b) = a27 a * a27 b := by
  by_cases ha : a = 0
  · simp [ha, a27]
  by_cases hb : b = 0
  · simp [hb, a27]
  simp only [a27, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [← Nat.prod_factorization_eq_prod_primeFactors, ← Nat.prod_factorization_eq_prod_primeFactors,
    ← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)

def hom : ℕ →* ℕ where
  toFun := a27
  map_one' := by simp [a27]
  map_mul' := map_mul

def iterHom : ℕ → (ℕ →* ℕ)
  | 0 => MonoidHom.id ℕ
  | h+1 => hom.comp (iterHom h)

theorem iterHom_apply (h k : ℕ) : iterHom h k = a27^[h] k := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change a27 (iterHom h k) = _
    rw [ih, Function.iterate_succ_apply']

/-- A common period of two for all prime factors gives the same period
for their product, including arbitrary prime powers. -/
theorem combine (h k : ℕ)
    (hk : ∀ p ∈ k.primeFactors, a27^[h+2] p = a27^[h] p) :
    a27^[h+2] k = a27^[h] k := by
  by_cases h0 : k = 0
  · subst k
    have hz (j : ℕ) : a27^[j] 0 = 0 :=
      Function.IsFixedPt.iterate (f := a27) (x := 0) (by rfl) j
    simp only [hz]
  rw [← iterHom_apply, ← iterHom_apply]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [map_pow, map_pow, iterHom_apply, iterHom_apply, hk p hp]

theorem base_period {p : ℕ} (hp : p.Prime) (hb : Base p) : a27^[2] p = p := by
  change a27 (a27 p) = p
  rcases hb with rfl | ⟨hr, hn, hi⟩
  · rw [map_prime Nat.prime_two]
    simp [map_prime Nat.prime_two]
  · by_cases h : p = 2
    · subst p
      simp [map_prime Nat.prime_two]
    · rw [map_prime hp, if_neg h, map_prime hr, if_neg hn, hi]

theorem period_of_good (h : ℕ) : ∀ k : ℕ, (∀ p ∈ k.primeFactors, Good h p) →
    a27^[h+2] k = a27^[h] k := by
  induction h with
  | zero =>
    intro k hk
    apply combine
    intro p hp
    exact base_period (Nat.prime_of_mem_primeFactors hp) (hk p hp)
  | succ h ih =>
    intro k hk
    apply combine
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hk p hp with hb | hg
    · rw [Function.iterate_add_apply]
      rw [base_period hprime hb]
    · by_cases he : p = 2
      · rw [Function.iterate_add_apply, base_period hprime (Or.inl he)]
      · have hh := ih (rb p) hg
        rw [show h+1+2 = (h+2)+1 by omega, Function.iterate_succ_apply a27 (h+2),
          Function.iterate_succ_apply a27 h, map_prime hprime, if_neg he]
        exact hh

theorem preperiod_le (h k : ℕ) (hk : ∀ p ∈ k.primeFactors, Good h p) :
    a45 k ≤ h := by
  apply Nat.sInf_le
  exact ⟨2, by decide +kernel, period_of_good h k hk⟩

theorem revbits_odd {n : ℕ} (hn : n ≠ 0) : Odd (rb n) := by
  let L := Nat.digits 2 n
  have hL : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : L.getLast hL = 1 := by
    have hnz := Nat.getLast_digit_ne_zero 2 hn
    have hlt := Nat.digits_lt_base (by decide +kernel : 1 < 2) (L.getLast_mem (h := hL))
    change L.getLast hL ≠ 0 at hnz
    omega
  have he : L.reverse = 1 :: L.dropLast.reverse := by
    calc
      L.reverse = (L.dropLast ++ [L.getLast hL]).reverse :=
        congrArg List.reverse (List.dropLast_append_getLast hL).symm
      _ = 1 :: L.dropLast.reverse := by simp [hlast]
  change Odd (Nat.ofDigits 2 L.reverse)
  rw [he, Nat.ofDigits_cons]
  exact ⟨Nat.ofDigits 2 L.dropLast.reverse, by omega⟩

theorem revbits_lt_twice {n : ℕ} (hn : n ≠ 0) : rb n < 2 * n := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
      (by decide +kernel) (fun _ hx => Nat.digits_lt_base (by decide +kernel) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at h
  exact h.trans_le (Nat.base_pow_length_digits_le' 0 n hn)

theorem bad_child {h p : ℕ} (hp : p.Prime) (hb : ¬ Good (h+1) p) :
    ∃ q ∈ (rb p).primeFactors, q.Prime ∧ Odd q ∧ q < p ∧ ¬ Good h q := by
  have hnbase : ¬ Base p := fun h => hb (Or.inl h)
  have hnprime : ¬ (rb p).Prime := hnbase ∘ bR hp
  have trouble : ¬ ∀ q ∈ (rb p).primeFactors, Good h q := fun h => hb (Or.inr h)
  push Not at trouble
  obtain ⟨q, hq, hbad⟩ := trouble
  have hprim := Nat.prime_of_mem_primeFactors hq
  obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hq
  have hod := revbits_odd hp.ne_zero
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hlt : q < p := by
    have hle := Nat.mul_le_mul_left q ht2
    have hrev := revbits_lt_twice hp.ne_zero
    omega
  refine ⟨q, hq, hprim, hprim.odd_of_ne_two ?_, hlt, hbad⟩
  rintro rfl
  obtain ⟨j,hj⟩ := hod
  omega

theorem bad_factor {h k : ℕ} (hk : h < a45 k) :
    ∃ p ∈ k.primeFactors, p.Prime ∧ p ≤ k ∧ ¬ Good h p := by
  by_contra! hn
  apply (not_le_of_gt hk)
  apply preperiod_le
  intro p hp
  exact hn p hp (Nat.prime_of_mem_primeFactors hp)
    (Nat.le_of_mem_primeFactors hp)

theorem revbits_bound {n k : ℕ} (h : n < 2^k) : rb n < 2^k := by
  have hl := (Nat.digits_length_le_iff (by decide +kernel : 1 < 2) n).2 h
  have hlt := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
    (by decide +kernel) (fun _ hx => Nat.digits_lt_base (by decide +kernel) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at hlt
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide +kernel) hl)

end A235146Bridge

namespace A235146Fast
open OMA.S_oeis_a235146

/-- Low w bits in rvs order, including any leading zero padding. -/
def fx : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => n % 2 * 2^w + fx w (n/2)

-- Entry i is the eight-bit reversal of i, stored in bits 8i through 8i+7.
def byteTable : ℕ := 0xff7fbf3fdf5f9f1fef6faf2fcf4f8f0ff777b737d7579717e767a727c7478707fb7bbb3bdb5b9b1beb6bab2bcb4b8b0bf373b333d3539313e363a323c3438303fd7dbd3ddd5d9d1ded6dad2dcd4d8d0df575b535d5559515e565a525c5458505f979b939d9599919e969a929c9498909f171b131d1519111e161a121c1418101fe7ebe3ede5e9e1eee6eae2ece4e8e0ef676b636d6569616e666a626c6468606fa7aba3ada5a9a1aea6aaa2aca4a8a0af272b232d2529212e262a222c2428202fc7cbc3cdc5c9c1cec6cac2ccc4c8c0cf474b434d4549414e464a424c4448404f878b838d8589818e868a828c8488808f070b030d0509010e060a020c0408000

def bt (n : ℕ) : ℕ := (byteTable >>> (8 * (n % 256))) % 256

def wd (n : ℕ) : ℕ :=
  bt n * 16777216 + bt (n / 256) * 65536 +
    bt (n / 65536) * 256 + bt (n / 16777216)

def rvs (n : ℕ) : ℕ := wd n >>> (31 - n.log2)

private theorem fixed_mod (w n : ℕ) : fx w (n % 2^w) = fx w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [fx, pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ih]

private theorem byte_eq (n : ℕ) : bt n = fx 8 n := by
  have table_ok : ∀ i : Fin 256, bt i.val = fx 8 i.val := by decide +kernel
  have he := table_ok ⟨n % 256, Nat.mod_lt _ (by decide +kernel)⟩
  simpa only [bt, Nat.mod_mod, show (256 : ℕ) = 2^8 by decide +kernel, fixed_mod] using he

private theorem fixed_add (a b n : ℕ) :
    fx (a+b) n = fx a n * 2^b + fx b (n / 2^a) := by
  induction a generalizing n with
  | zero => simp [fx]
  | succ a ih =>
    rw [Nat.succ_add, fx, ih, fx, Nat.div_div_eq_div_mul, pow_add]
    rw [pow_succ' 2 a]
    ring

private theorem word_eq (n : ℕ) : wd n = fx 32 n := by
  unfold wd
  simp only [byte_eq]
  rw [show 32 = 8 + 24 by decide +kernel, fixed_add 8 24,
      show 24 = 8 + 16 by decide +kernel, fixed_add 8 16,
      show 16 = 8 + 8 by decide +kernel, fixed_add 8 8]
  norm_num [Nat.div_div_eq_div_mul]
  omega

private theorem fixed_digits (l : List ℕ) (hl : ∀ a ∈ l, a < 2) :
    fx l.length (Nat.ofDigits 2 l) = Nat.ofDigits 2 l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail : ∀ b ∈ l, b < 2 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, fx, Nat.ofDigits_cons, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
    rw [show (a + 2 * Nat.ofDigits 2 l) % 2 = a by omega,
        show (a + 2 * Nat.ofDigits 2 l) / 2 = Nat.ofDigits 2 l by omega, ih htail]
    ring

private theorem fixed_zero (w : ℕ) : fx w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [fx, ih]

theorem rvs_eq {n : ℕ} (h : n < 2^27) : rvs n = rb n := by
  by_cases h0 : n = 0
  · subst n; decide +kernel
  let L := (Nat.digits 2 n).length
  have hL : L ≤ 27 := (Nat.digits_length_le_iff (by decide +kernel : 1 < 2) n).2 h
  have he : fx L n = rb n := by
    have t := fixed_digits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide +kernel) ha)
    simpa only [L, rb, Nat.ofDigits_digits] using t
  have hp : n / 2^L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide +kernel))
  have hshift : 32 - L = 31 - n.log2 := by
    dsimp [L]
    rw [Nat.length_digits 2 n (by decide +kernel) h0, Nat.log2_eq_log_two]
    omega
  unfold rvs
  rw [word_eq, show 32 = L + (32-L) by omega, fixed_add, hp, fixed_zero, add_zero,
      hshift, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), he]

end A235146Fast

open OMA.S_oeis_a235146
open Function

namespace A235146Counterexample

private theorem map_mul (m n : ℕ) : a27 (m*n) = a27 m * a27 n := by
  by_cases hm : m=0
  · simp [hm, a27]
  by_cases hn : n=0
  · simp [hn, a27]
  simp only [a27, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn)]
  change (m*n).factorization.prod _ = m.factorization.prod _ * n.factorization.prod _
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index' (by simp) (by intros; exact pow_add ..)]

private theorem prime_map {p : ℕ} (h : p.Prime) (hn : p≠2) : a27 p = rb p := by
  simp [a27, h.ne_zero, h.primeFactors, h.factorization, hn]

private theorem prime_5 : a27 5 = 5 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_7 : a27 7 = 7 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_11 : a27 11 = 13 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_13 : a27 13 = 11 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_19 : a27 19 = 25 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_89 : a27 89 = 77 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_379 : a27 379 = 445 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_4231 : a27 4231 = 7201 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_25253 : a27 25253 = 21155 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_80239 : a27 80239 = 126265 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_671467 : a27 671467 = 882629 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_3823411 : a27 3823411 = 3357335 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_21793843 : a27 21793843 = 26763877 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem prime_133819379 : a27 133819379 = 108969215 := by
  rw [prime_map (by norm_num) (by decide +kernel)]
  decide +kernel

private theorem step_0 : a27 133819379 = 108969215 := by
  exact prime_133819379

private theorem step_1 : a27 108969215 = 133819385 := by
  change a27 (5*21793843) = _
  simp only [map_mul, prime_5, prime_21793843]

private theorem step_2 : a27 133819385 = 117506725 := by
  change a27 (5*7*3823411) = _
  simp only [map_mul, prime_5, prime_7, prime_3823411]

private theorem step_3 : a27 117506725 = 154460075 := by
  change a27 (5*5*7*671467) = _
  simp only [map_mul, prime_5, prime_7, prime_671467]

private theorem step_4 : a27 154460075 = 287252875 := by
  change a27 (5*5*7*11*80239) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_80239]

private theorem step_5 : a27 287252875 = 203616875 := by
  change a27 (5*5*5*7*13*25253) = _
  simp only [map_mul, prime_5, prime_7, prime_13, prime_25253]

private theorem step_6 : a27 203616875 = 409556875 := by
  change a27 (5*5*5*5*7*11*4231) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_4231]

private theorem step_7 : a27 409556875 = 535390625 := by
  change a27 (5*5*5*5*7*13*19*379) = _
  simp only [map_mul, prime_5, prime_7, prime_13, prime_19, prime_379]

private theorem step_8 : a27 535390625 = 547421875 := by
  change a27 (5*5*5*5*5*5*5*7*11*89) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_89]

private theorem step_9 : a27 547421875 = 547421875 := by
  change a27 (5*5*5*5*5*5*5*7*7*11*13) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_13]

private theorem repeated_eq_fixed {α : Type*} (f : α → α) (x y : α) (M j m : ℕ)
    (hm : 0 < m) (hM : f^[M] x = y) (hy : f y = y)
    (hrepeat : f^[j+m] x = f^[j] x) : f^[j] x = y := by
  have hp : f^[m] (f^[j] x) = f^[j] x := by
    rw [← iterate_add_apply, Nat.add_comm]; exact hrepeat
  have H : f^[j+m*M] x = f^[j] x := by
    rw [Nat.add_comm, iterate_add_apply, iterate_mul, iterate_fixed hp]
  rw [← H]
  have le : M ≤ j+m*M := by nlinarith
  rw [show j+m*M = (j+m*M-M)+M by omega, iterate_add_apply, hM, iterate_fixed hy]

theorem preperiod : a45 133819379 = 9 := by
  have v0 : a27^[0] 133819379 = 133819379 := rfl
  have v1 : a27^[1] 133819379 = 108969215 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', v0, step_0]
  have v2 : a27^[2] 133819379 = 133819385 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', v1, step_1]
  have v3 : a27^[3] 133819379 = 117506725 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', v2, step_2]
  have v4 : a27^[4] 133819379 = 154460075 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', v3, step_3]
  have v5 : a27^[5] 133819379 = 287252875 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', v4, step_4]
  have v6 : a27^[6] 133819379 = 203616875 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', v5, step_5]
  have v7 : a27^[7] 133819379 = 409556875 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', v6, step_6]
  have v8 : a27^[8] 133819379 = 535390625 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', v7, step_7]
  have v9 : a27^[9] 133819379 = 547421875 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', v8, step_8]
  let S := {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ a27^[j+m] 133819379 = a27^[j] 133819379}
  change sInf S = 9
  have member : 9 ∈ S := by
    refine ⟨1,by decide +kernel,?_⟩
    rw [iterate_succ_apply',v9,step_9]
  apply le_antisymm (Nat.sInf_le member)
  obtain ⟨m,hm,hr⟩ := Nat.sInf_mem (s := S) ⟨9,member⟩
  let j := sInf S
  change 9 ≤ j
  have H := repeated_eq_fixed a27 133819379 547421875 9 j m hm v9 step_9 hr
  by_contra! h
  interval_cases j <;> omega

theorem reversal : rb 133819379 = 108969215 := by decide +kernel

theorem prime : Nat.Prime 133819379 := by norm_num

theorem reversed_composite : ¬ Nat.Prime (rb 133819379) := by
  rw [reversal]; norm_num

theorem run_reversal : A056539 133819379 = 108969215 := by decide +kernel

theorem comparison : A056539 133819379 < 133819379 := by decide +kernel

theorem disproof_of_minimality
    (h : ∀ k : ℕ, k < 133819379 → a45 k ≠ 9) :
    ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  intro claim
  have least : IsLeast {k : ℕ | a45 k=9} 133819379 := by
    refine ⟨preperiod,?_⟩
    intro k hk
    by_contra! small
    exact h k small hk
  exact (Nat.not_lt_of_ge comparison.le) (claim 9 (by decide +kernel) 133819379 least).2.2

end A235146Counterexample

/-!
Every prime failing the sufficient preperiod bound generates an inverse
chain. Filtering these chains gives a finite criterion for the disproof.
-/

namespace A235146Chain

open OMA.S_oeis_a235146 A235146Bridge

inductive UpChain : ℕ → ℕ → Prop
  | base {p : ℕ} (hp : p.Prime) (hlo : 19 ≤ p) : UpChain 0 p
  | step {d p q c : ℕ} (hp : p.Prime)
      (hrev : rb (q*c) = p) (heq : rb p = q*c)
      (hc : 3 ≤ c) (hod : c % 2 = 1) (prev : UpChain d q) :
      UpChain (d+1) p

theorem of_bad {h p : ℕ} (hp : p.Prime) (hn : ¬ Good h p) : UpChain h p := by
  induction h generalizing p with
  | zero =>
    apply UpChain.base hp
    by_contra! low
    have small : ∀ i : Fin 19, i.val.Prime → Base i.val := by decide +kernel
    exact hn (small ⟨p,low⟩ hp)
  | succ h ih =>
    obtain ⟨q,hq,hprime,_,_,hbad⟩ := bad_child hp hn
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors hq
    have hbase : ¬ Base p := fun h => hn (Or.inl h)
    have hpodd : Odd p := hp.odd_of_ne_two (fun e => hbase (Or.inl e))
    have hcodd : Odd c := by
      have hodd := revbits_odd hp.ne_zero
      rw [hc] at hodd
      exact (Nat.odd_mul.mp hodd).2
    have hc1 : c ≠ 1 := by
      intro e
      rw [e,mul_one] at hc
      exact hbase (bR hp (by simpa only [hc] using hprime))
    refine UpChain.step hp ?_ hc (by have := Nat.odd_iff.mp hcodd; omega)
      (Nat.odd_iff.mp hcodd) (ih hprime hbad)
    rw [← hc]
    exact reversal_involutive hpodd

theorem disproof_of_prime_check
    (check : ∀ p < 133819379, p.Prime → UpChain 8 p → Good 8 p) :
    ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  apply A235146Counterexample.disproof_of_minimality
  intro k hk hvalue
  have bounded : a45 k ≤ 8 := by
    apply preperiod_le
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpbound := (Nat.le_of_mem_primeFactors hp).trans_lt hk
    by_contra hbad
    exact hbad (check p hpbound hprime (of_bad hprime hbad))
  omega

end A235146Chain

namespace A235146ReverseThree
open OMA.S_oeis_a235146

private theorem reversed_binary_mod_three (l : List ℕ) :
    ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 =
      2^l.length * ((Nat.ofDigits 2 l : ℕ) : ZMod 3) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    simp only [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero, add_zero,
      List.length_reverse, Nat.ofDigits_cons, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hfour : (4 : ZMod 3) = 1 := by decide +kernel
    calc
      _ = ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 + 2^l.length*2*(a : ZMod 3) := by ring
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 1 + 2^l.length*2*(a : ZMod 3) := by rw [ih, mul_one]
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 4 + 2^l.length*2*(a : ZMod 3) := by rw [hfour]
      _ = _ := by ring

/-- Reversal preserves binary alternation up to sign modulo three. -/
theorem three_dvd_revbits_iff (n : ℕ) : 3 ∣ rb n ↔ 3 ∣ n := by
  have he := reversed_binary_mod_three (Nat.digits 2 n)
  simp only [Nat.ofDigits_digits] at he
  change (rb n : ZMod 3) * 2 = 2^(Nat.digits 2 n).length * (n : ZMod 3) at he
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have h₂ : (2 : ZMod 3) ≠ 0 := by decide +kernel
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ h₂)
  · intro h
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right h₂

theorem cofactor_ge_five {p q c : ℕ} (hp : p.Prime) (he : rb p = q*c)
    (hc : 3 ≤ c) (ho : c % 2 = 1) (hq : q.Prime) : 5 ≤ c := by
  by_contra! h
  have hc3 : c = 3 := by omega
  have hd : 3 ∣ rb p := by rw [he, hc3]; exact dvd_mul_left 3 q
  have hdp := (three_dvd_revbits_iff p).1 hd
  have hp3 : p = 3 := by rcases (Nat.dvd_prime hp).1 hdp with h | h <;> omega
  have hr3 : rb 3 = 3 := by decide +kernel
  have hq2 := hq.two_le
  rw [hp3, hr3, hc3] at he
  omega

end A235146ReverseThree

namespace A235146Enumeration

def sP : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def wh : ℕ := 2305567963945518424753102147331756070

def pb (p : ℕ) : Bool :=
  if p ≤ 97 then sP.contains p else p.gcd wh == 1

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : pb p = true := by
  unfold pb
  split_ifs with h
  · have small : ∀ i : Fin 98, i.val.Prime → sP.contains i.val = true := by decide +kernel
    exact small ⟨p, by omega⟩ hp
  · apply beq_iff_eq.mpr
    change p.Coprime wh
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hfact : wh ∣ (97 : ℕ).factorial := by decide +kernel
    have := hp.dvd_factorial.mp (hd.trans hfact)
    omega

/-- A bounded universal test. Its two halves have logarithmic stack depth. -/
def aB (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => test start
  | h+1, start => aB test h start && aB test h (start+2^h)

theorem of_allBlock {test : ℕ → Bool} {h start : ℕ}
    (hall : aB test h start = true) {i : ℕ} (lo : start ≤ i) (hi : i < start+2^h) :
    test i = true := by
  induction h generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    have : start = i := by omega
    simpa only [aB, this] using hall
  | succ h ih =>
    simp only [aB, Bool.and_eq_true] at hall
    obtain ⟨l,r⟩ := hall
    rw [pow_succ] at hi
    by_cases hleft : i < start + 2^h
    · exact ih l lo hleft
    · exact ih r (by omega) (by omega)

/-- Test precisely the initial segment of length n using binary blocks. -/
def aBl (test : ℕ → Bool) (n : ℕ) : Bool :=
  aB (fun i => i ≥ n || test i) n.log2.succ 0

theorem of_allBefore {test : ℕ → Bool} {n i : ℕ}
    (h : aBl test n = true) (hi : i < n) : test i = true := by
  have b := of_allBlock (h := n.log2.succ) (start := 0) h (i := i) (by omega)
    (by have x : n < 2^(n.log2.succ) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega); omega)
  simpa [show ¬ i ≥ n by omega] using b

/-- After removing r nonlinear prime-factor steps from a 27-bit input,
the next composite reversal has at most 27-2r bits because the cofactor is at least five. -/
def cp (r : ℕ) : ℕ := if r = 0 then 133819378 else (2^(29-2*r)-1)/5

def sc (rv : ℕ → ℕ) (lf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => lf q
  | r+1, q =>
    let ceiling := 2^(27-2*r)-1
    let count := (ceiling/q - 3)/2
    aBl (fun i =>
      let p := rv (q*(2*i+5))
      p > cp r || !pb p || sc rv lf r p) count

end A235146Enumeration

namespace A235146Numeric
open A235146Enumeration A235146Fast

def cds : List ℕ := [
  35943373, 36380677, 41743259, 46681757, 49646287, 57967267,
  59061173, 59742157, 61894177, 69850243, 70752949, 71556643,
  73120477, 75820247, 77023123, 78827303, 79235813, 79554467,
  81114577, 81615631, 82376167, 83172119, 86723107, 94993831,
  95266267, 96217817, 98097763, 98895031, 100780417, 105035519,
  106089589, 106265713, 106412539, 106890107, 107373089, 108044297,
  108093329, 109174943, 109306543, 110046863, 111290623, 111729181,
  112771037, 112997099, 113597711, 115547363, 116713699, 118849103,
  119883893, 120412013, 120677399, 123005431, 123099173, 123482719,
  124358657, 124425823, 128488667, 128919187, 133672603]

def lf (p : ℕ) : Bool := cds.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cp 8 || !pb p || sc rvs lf 8 p

end A235146Numeric

namespace A235146Numeric
open A235146Enumeration A235146Fast

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(27-2*r)-1)/q - 3)/2
  i ≥ count || (let p := rvs (q*(2*i+5))
                p > cp r || !pb p || sc rvs lf r p)

abbrev sB (h a : ℕ) := aB seed h a = true
abbrev eB (r q h a : ℕ) := aB (edge r q) h a = true
abbrev ps (r q : ℕ) := sc rvs lf r q = true

theorem jB {f : ℕ → Bool} {h a : ℕ}
    (left : aB f h a = true) (right : aB f h (a+2^h) = true) :
    aB f (h+1) a = true := by
  simp only [aB, left, right, Bool.and_self]

theorem fC {r q i p : ℕ} (eq : rvs (q*(2*i+5)) = p)
    (child : ps r p) : eB r q 0 i := by
  change sc rvs lf r p = true at child
  simp [eB, aB, edge, eq, child]

theorem seedFromChild {i : ℕ} (child : ps 8 (2*i+19)) : sB 0 i := by
  change sc rvs lf 8 (2*i+19) = true at child
  simp [sB, aB, seed, child]

theorem fE {r q h : ℕ}
    (eq : (((2^(27-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : eB r q h 0) : ps (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : sB 10 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cp 8) : ps 8 q := by
  have small : q ≤ 1638 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 10) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [ps, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Numeric

namespace A235146Numeric
open A235146Enumeration A235146Fast

set_option maxHeartbeats 0 in
private theorem grp0 : eB 7 19 1 0 ∧ eB 7 19 0 2 ∧ eB 6 139 0 0 ∧ eB 5 719 4 0 := by
  have b0 : eB 7 19 1 0 := by decide +kernel
  have b1 : eB 7 19 0 2 := by decide +kernel
  have b2 : eB 6 139 0 0 := by decide +kernel
  have b3 : eB 5 719 0 0 := by decide +kernel
  have b4 : eB 4 4793 3 0 := by decide +kernel
  have b5 : eB 4 4793 3 8 := by decide +kernel
  have b6 : eB 4 4793 4 0 := jB b4 b5
  have b7 : eB 4 4793 4 16 := by decide +kernel
  have b8 : eB 4 4793 5 0 := jB b6 b7
  have b9 : eB 4 4793 5 32 := by decide +kernel
  have b10 : eB 4 4793 6 0 := jB b8 b9
  have b11 : ps 5 4793 := fE (by decide +kernel) b10
  have b12 : eB 5 719 0 1 := fC (p := 4793) (by decide +kernel) b11
  have b13 : eB 5 719 1 0 := jB b3 b12
  have b14 : eB 5 719 1 2 := by decide +kernel
  have b15 : eB 5 719 2 0 := jB b13 b14
  have b16 : eB 5 719 2 4 := by decide +kernel
  have b17 : eB 5 719 3 0 := jB b15 b16
  have b18 : eB 5 719 3 8 := by decide +kernel
  have b19 : eB 5 719 4 0 := jB b17 b18
  exact ⟨b0, b1, b2, b19⟩

set_option maxHeartbeats 0 in
private theorem grp1 : eB 6 139 6 0 ∧ eB 6 139 6 64 := by
  have b20 : eB 5 719 4 16 := by decide +kernel
  have b21 : eB 5 719 5 0 := jB grp0.2.2.2 b20
  have b22 : eB 5 719 5 32 := by decide +kernel
  have b23 : eB 5 719 6 0 := jB b21 b22
  have b24 : eB 5 719 6 64 := by decide +kernel
  have b25 : eB 5 719 7 0 := jB b23 b24
  have b26 : ps 6 719 := fE (by decide +kernel) b25
  have b27 : eB 6 139 0 1 := fC (p := 719) (by decide +kernel) b26
  have b28 : eB 6 139 1 0 := jB grp0.2.2.1 b27
  have b29 : eB 6 139 1 2 := by decide +kernel
  have b30 : eB 6 139 2 0 := jB b28 b29
  have b31 : eB 6 139 2 4 := by decide +kernel
  have b32 : eB 6 139 3 0 := jB b30 b31
  have b33 : eB 6 139 3 8 := by decide +kernel
  have b34 : eB 6 139 4 0 := jB b32 b33
  have b35 : eB 6 139 4 16 := by decide +kernel
  have b36 : eB 6 139 5 0 := jB b34 b35
  have b37 : eB 6 139 5 32 := by decide +kernel
  have b38 : eB 6 139 6 0 := jB b36 b37
  have b39 : eB 6 139 6 64 := by decide +kernel
  exact ⟨b38, b39⟩

set_option maxHeartbeats 0 in
private theorem grp2 : eB 7 19 2 0 ∧ eB 7 19 1 4 ∧ eB 6 389 2 0 ∧ eB 6 389 2 4 := by
  have b40 : eB 6 139 7 0 := jB grp1.1 grp1.2
  have b41 : ps 7 139 := fE (by decide +kernel) b40
  have b42 : eB 7 19 0 3 := fC (p := 139) (by decide +kernel) b41
  have b43 : eB 7 19 1 2 := jB grp0.2.1 b42
  have b44 : eB 7 19 2 0 := jB grp0.1 b43
  have b45 : eB 6 239 3 0 := by decide +kernel
  have b46 : eB 6 239 3 8 := by decide +kernel
  have b47 : eB 6 239 4 0 := jB b45 b46
  have b48 : eB 6 239 4 16 := by decide +kernel
  have b49 : eB 6 239 5 0 := jB b47 b48
  have b50 : eB 6 239 5 32 := by decide +kernel
  have b51 : eB 6 239 6 0 := jB b49 b50
  have b52 : eB 6 239 6 64 := by decide +kernel
  have b53 : eB 6 239 7 0 := jB b51 b52
  have b54 : ps 7 239 := fE (by decide +kernel) b53
  have b55 : eB 7 19 0 4 := fC (p := 239) (by decide +kernel) b54
  have b56 : eB 7 19 0 5 := by decide +kernel
  have b57 : eB 7 19 1 4 := jB b55 b56
  have b58 : eB 6 389 2 0 := by decide +kernel
  have b59 : eB 6 389 2 4 := by decide +kernel
  exact ⟨b44, b57, b58, b59⟩

set_option maxHeartbeats 0 in
private theorem grp3 : eB 7 19 4 0 ∧ eB 7 19 4 16 := by
  have b60 : eB 6 389 3 0 := jB grp2.2.2.1 grp2.2.2.2
  have b61 : eB 6 389 3 8 := by decide +kernel
  have b62 : eB 6 389 4 0 := jB b60 b61
  have b63 : eB 6 389 4 16 := by decide +kernel
  have b64 : eB 6 389 5 0 := jB b62 b63
  have b65 : eB 6 389 5 32 := by decide +kernel
  have b66 : eB 6 389 6 0 := jB b64 b65
  have b67 : ps 7 389 := fE (by decide +kernel) b66
  have b68 : eB 7 19 0 6 := fC (p := 389) (by decide +kernel) b67
  have b69 : eB 7 19 0 7 := by decide +kernel
  have b70 : eB 7 19 1 6 := jB b68 b69
  have b71 : eB 7 19 2 4 := jB grp2.2.1 b70
  have b72 : eB 7 19 3 0 := jB grp2.1 b71
  have b73 : eB 7 19 1 8 := by decide +kernel
  have b74 : eB 7 19 1 10 := by decide +kernel
  have b75 : eB 7 19 2 8 := jB b73 b74
  have b76 : eB 7 19 2 12 := by decide +kernel
  have b77 : eB 7 19 3 8 := jB b75 b76
  have b78 : eB 7 19 4 0 := jB b72 b77
  have b79 : eB 7 19 4 16 := by decide +kernel
  exact ⟨b78, b79⟩

set_option maxHeartbeats 0 in
private theorem grp4 : sB 1 0 ∧ eB 6 103 0 0 ∧ eB 5 557 1 0 ∧ eB 5 557 0 2 ∧ ps 5 7933 := by
  have b80 : eB 7 19 5 0 := jB grp3.1 grp3.2
  have b81 : eB 7 19 5 32 := by decide +kernel
  have b82 : eB 7 19 6 0 := jB b80 b81
  have b83 : eB 7 19 6 64 := by decide +kernel
  have b84 : eB 7 19 7 0 := jB b82 b83
  have b85 : eB 7 19 7 128 := by decide +kernel
  have b86 : eB 7 19 8 0 := jB b84 b85
  have b87 : ps 8 19 := fE (by decide +kernel) b86
  have b88 : sB 0 0 := seedFromChild b87
  have b89 : sB 0 1 := by decide +kernel
  have b90 : sB 1 0 := jB b88 b89
  have b91 : eB 6 103 0 0 := by decide +kernel
  have b92 : eB 5 557 1 0 := by decide +kernel
  have b93 : eB 5 557 0 2 := by decide +kernel
  have b94 : eB 4 7933 3 0 := by decide +kernel
  have b95 : eB 4 7933 3 8 := by decide +kernel
  have b96 : eB 4 7933 4 0 := jB b94 b95
  have b97 : eB 4 7933 4 16 := by decide +kernel
  have b98 : eB 4 7933 5 0 := jB b96 b97
  have b99 : ps 5 7933 := fE (by decide +kernel) b98
  exact ⟨b90, b91, b92, b93, b99⟩

set_option maxHeartbeats 0 in
private theorem grp5 : eB 6 103 2 0 := by
  have b100 : eB 5 557 0 3 := fC (p := 7933) (by decide +kernel) grp4.2.2.2.2
  have b101 : eB 5 557 1 2 := jB grp4.2.2.2.1 b100
  have b102 : eB 5 557 2 0 := jB grp4.2.2.1 b101
  have b103 : eB 5 557 1 4 := by decide +kernel
  have b104 : eB 5 557 1 6 := by decide +kernel
  have b105 : eB 5 557 2 4 := jB b103 b104
  have b106 : eB 5 557 3 0 := jB b102 b105
  have b107 : eB 5 557 3 8 := by decide +kernel
  have b108 : eB 5 557 4 0 := jB b106 b107
  have b109 : eB 5 557 4 16 := by decide +kernel
  have b110 : eB 5 557 5 0 := jB b108 b109
  have b111 : eB 5 557 5 32 := by decide +kernel
  have b112 : eB 5 557 6 0 := jB b110 b111
  have b113 : eB 5 557 6 64 := by decide +kernel
  have b114 : eB 5 557 7 0 := jB b112 b113
  have b115 : ps 6 557 := fE (by decide +kernel) b114
  have b116 : eB 6 103 0 1 := fC (p := 557) (by decide +kernel) b115
  have b117 : eB 6 103 1 0 := jB grp4.2.1 b116
  have b118 : eB 6 103 1 2 := by decide +kernel
  have b119 : eB 6 103 2 0 := jB b117 b118
  exact b119

set_option maxHeartbeats 0 in
private theorem grp6 : eB 7 23 1 0 ∧ eB 7 23 0 2 ∧ eB 6 191 3 0 := by
  have b120 : eB 6 103 2 4 := by decide +kernel
  have b121 : eB 6 103 3 0 := jB grp5 b120
  have b122 : eB 6 103 3 8 := by decide +kernel
  have b123 : eB 6 103 4 0 := jB b121 b122
  have b124 : eB 6 103 4 16 := by decide +kernel
  have b125 : eB 6 103 5 0 := jB b123 b124
  have b126 : eB 6 103 5 32 := by decide +kernel
  have b127 : eB 6 103 6 0 := jB b125 b126
  have b128 : eB 6 103 6 64 := by decide +kernel
  have b129 : eB 6 103 7 0 := jB b127 b128
  have b130 : eB 6 103 7 128 := by decide +kernel
  have b131 : eB 6 103 8 0 := jB b129 b130
  have b132 : ps 7 103 := fE (by decide +kernel) b131
  have b133 : eB 7 23 0 0 := fC (p := 103) (by decide +kernel) b132
  have b134 : eB 7 23 0 1 := by decide +kernel
  have b135 : eB 7 23 1 0 := jB b133 b134
  have b136 : eB 7 23 0 2 := by decide +kernel
  have b137 : eB 6 191 2 0 := by decide +kernel
  have b138 : eB 6 191 2 4 := by decide +kernel
  have b139 : eB 6 191 3 0 := jB b137 b138
  exact ⟨b135, b136, b139⟩

set_option maxHeartbeats 0 in
private theorem grp7 : eB 7 23 6 0 := by
  have b140 : eB 6 191 3 8 := by decide +kernel
  have b141 : eB 6 191 4 0 := jB grp6.2.2 b140
  have b142 : eB 6 191 4 16 := by decide +kernel
  have b143 : eB 6 191 5 0 := jB b141 b142
  have b144 : eB 6 191 5 32 := by decide +kernel
  have b145 : eB 6 191 6 0 := jB b143 b144
  have b146 : eB 6 191 6 64 := by decide +kernel
  have b147 : eB 6 191 7 0 := jB b145 b146
  have b148 : ps 7 191 := fE (by decide +kernel) b147
  have b149 : eB 7 23 0 3 := fC (p := 191) (by decide +kernel) b148
  have b150 : eB 7 23 1 2 := jB grp6.2.1 b149
  have b151 : eB 7 23 2 0 := jB grp6.1 b150
  have b152 : eB 7 23 2 4 := by decide +kernel
  have b153 : eB 7 23 3 0 := jB b151 b152
  have b154 : eB 7 23 3 8 := by decide +kernel
  have b155 : eB 7 23 4 0 := jB b153 b154
  have b156 : eB 7 23 4 16 := by decide +kernel
  have b157 : eB 7 23 5 0 := jB b155 b156
  have b158 : eB 7 23 5 32 := by decide +kernel
  have b159 : eB 7 23 6 0 := jB b157 b158
  exact b159

set_option maxHeartbeats 0 in
private theorem grp8 : sB 2 0 ∧ sB 0 4 ∧ eB 7 29 0 0 ∧ eB 7 29 0 1 := by
  have b160 : eB 7 23 6 64 := by decide +kernel
  have b161 : eB 7 23 7 0 := jB grp7 b160
  have b162 : eB 7 23 7 128 := by decide +kernel
  have b163 : eB 7 23 8 0 := jB b161 b162
  have b164 : ps 8 23 := fE (by decide +kernel) b163
  have b165 : sB 0 2 := seedFromChild b164
  have b166 : sB 0 3 := by decide +kernel
  have b167 : sB 1 2 := jB b165 b166
  have b168 : sB 2 0 := jB grp4.1 b167
  have b169 : sB 0 4 := by decide +kernel
  have b170 : eB 6 137 4 0 := by decide +kernel
  have b171 : eB 6 137 4 16 := by decide +kernel
  have b172 : eB 6 137 5 0 := jB b170 b171
  have b173 : eB 6 137 5 32 := by decide +kernel
  have b174 : eB 6 137 6 0 := jB b172 b173
  have b175 : eB 6 137 6 64 := by decide +kernel
  have b176 : eB 6 137 7 0 := jB b174 b175
  have b177 : ps 7 137 := fE (by decide +kernel) b176
  have b178 : eB 7 29 0 0 := fC (p := 137) (by decide +kernel) b177
  have b179 : eB 7 29 0 1 := by decide +kernel
  exact ⟨b168, b169, b178, b179⟩

set_option maxHeartbeats 0 in
private theorem grp9 : sB 1 4 := by
  have b180 : eB 7 29 1 0 := jB grp8.2.2.1 grp8.2.2.2
  have b181 : eB 7 29 1 2 := by decide +kernel
  have b182 : eB 7 29 2 0 := jB b180 b181
  have b183 : eB 7 29 1 4 := by decide +kernel
  have b184 : eB 7 29 1 6 := by decide +kernel
  have b185 : eB 7 29 2 4 := jB b183 b184
  have b186 : eB 7 29 3 0 := jB b182 b185
  have b187 : eB 7 29 3 8 := by decide +kernel
  have b188 : eB 7 29 4 0 := jB b186 b187
  have b189 : eB 7 29 4 16 := by decide +kernel
  have b190 : eB 7 29 5 0 := jB b188 b189
  have b191 : eB 7 29 5 32 := by decide +kernel
  have b192 : eB 7 29 6 0 := jB b190 b191
  have b193 : eB 7 29 6 64 := by decide +kernel
  have b194 : eB 7 29 7 0 := jB b192 b193
  have b195 : eB 7 29 7 128 := by decide +kernel
  have b196 : eB 7 29 8 0 := jB b194 b195
  have b197 : ps 8 29 := fE (by decide +kernel) b196
  have b198 : sB 0 5 := seedFromChild b197
  have b199 : sB 1 4 := jB grp8.2.1 b198
  exact b199

set_option maxHeartbeats 0 in
private theorem grp10 : sB 3 0 ∧ sB 0 8 ∧ eB 5 547 1 0 ∧ eB 5 547 0 2 ∧ eB 4 4157 3 0 ∧ eB 4 4157 3 8 := by
  have b200 : sB 1 6 := by decide +kernel
  have b201 : sB 2 4 := jB grp9 b200
  have b202 : sB 3 0 := jB grp8.1 b201
  have b203 : sB 0 8 := by decide +kernel
  have b204 : eB 5 547 1 0 := by decide +kernel
  have b205 : eB 5 547 0 2 := by decide +kernel
  have b206 : eB 3 17989 4 0 := by decide +kernel
  have b207 : eB 3 17989 4 16 := by decide +kernel
  have b208 : eB 3 17989 5 0 := jB b206 b207
  have b209 : eB 3 17989 5 32 := by decide +kernel
  have b210 : eB 3 17989 6 0 := jB b208 b209
  have b211 : ps 4 17989 := fE (by decide +kernel) b210
  have b212 : eB 4 4157 0 0 := fC (p := 17989) (by decide +kernel) b211
  have b213 : eB 4 4157 0 1 := by decide +kernel
  have b214 : eB 4 4157 1 0 := jB b212 b213
  have b215 : eB 4 4157 1 2 := by decide +kernel
  have b216 : eB 4 4157 2 0 := jB b214 b215
  have b217 : eB 4 4157 2 4 := by decide +kernel
  have b218 : eB 4 4157 3 0 := jB b216 b217
  have b219 : eB 4 4157 3 8 := by decide +kernel
  exact ⟨b202, b203, b204, b205, b218, b219⟩

set_option maxHeartbeats 0 in
private theorem grp11 : ps 6 547 := by
  have b220 : eB 4 4157 4 0 := jB grp10.2.2.2.2.1 grp10.2.2.2.2.2
  have b221 : eB 4 4157 4 16 := by decide +kernel
  have b222 : eB 4 4157 5 0 := jB b220 b221
  have b223 : eB 4 4157 5 32 := by decide +kernel
  have b224 : eB 4 4157 6 0 := jB b222 b223
  have b225 : ps 5 4157 := fE (by decide +kernel) b224
  have b226 : eB 5 547 0 3 := fC (p := 4157) (by decide +kernel) b225
  have b227 : eB 5 547 1 2 := jB grp10.2.2.2.1 b226
  have b228 : eB 5 547 2 0 := jB grp10.2.2.1 b227
  have b229 : eB 5 547 2 4 := by decide +kernel
  have b230 : eB 5 547 3 0 := jB b228 b229
  have b231 : eB 5 547 3 8 := by decide +kernel
  have b232 : eB 5 547 4 0 := jB b230 b231
  have b233 : eB 5 547 4 16 := by decide +kernel
  have b234 : eB 5 547 5 0 := jB b232 b233
  have b235 : eB 5 547 5 32 := by decide +kernel
  have b236 : eB 5 547 6 0 := jB b234 b235
  have b237 : eB 5 547 6 64 := by decide +kernel
  have b238 : eB 5 547 7 0 := jB b236 b237
  have b239 : ps 6 547 := fE (by decide +kernel) b238
  exact b239

set_option maxHeartbeats 0 in
private theorem grp12 : eB 7 37 0 0 ∧ eB 7 37 0 1 := by
  have b240 : eB 6 157 0 0 := fC (p := 547) (by decide +kernel) grp11
  have b241 : eB 6 157 0 1 := by decide +kernel
  have b242 : eB 6 157 1 0 := jB b240 b241
  have b243 : eB 6 157 1 2 := by decide +kernel
  have b244 : eB 6 157 2 0 := jB b242 b243
  have b245 : eB 6 157 1 4 := by decide +kernel
  have b246 : eB 6 157 1 6 := by decide +kernel
  have b247 : eB 6 157 2 4 := jB b245 b246
  have b248 : eB 6 157 3 0 := jB b244 b247
  have b249 : eB 6 157 3 8 := by decide +kernel
  have b250 : eB 6 157 4 0 := jB b248 b249
  have b251 : eB 6 157 4 16 := by decide +kernel
  have b252 : eB 6 157 5 0 := jB b250 b251
  have b253 : eB 6 157 5 32 := by decide +kernel
  have b254 : eB 6 157 6 0 := jB b252 b253
  have b255 : eB 6 157 6 64 := by decide +kernel
  have b256 : eB 6 157 7 0 := jB b254 b255
  have b257 : ps 7 157 := fE (by decide +kernel) b256
  have b258 : eB 7 37 0 0 := fC (p := 157) (by decide +kernel) b257
  have b259 : eB 7 37 0 1 := by decide +kernel
  exact ⟨b258, b259⟩

set_option maxHeartbeats 0 in
private theorem grp13 : sB 1 8 ∧ sB 0 10 ∧ eB 5 1019 0 0 ∧ eB 4 6011 4 0 ∧ eB 4 6011 4 16 := by
  have b260 : eB 7 37 1 0 := jB grp12.1 grp12.2
  have b261 : eB 7 37 1 2 := by decide +kernel
  have b262 : eB 7 37 2 0 := jB b260 b261
  have b263 : eB 7 37 2 4 := by decide +kernel
  have b264 : eB 7 37 3 0 := jB b262 b263
  have b265 : eB 7 37 3 8 := by decide +kernel
  have b266 : eB 7 37 4 0 := jB b264 b265
  have b267 : eB 7 37 4 16 := by decide +kernel
  have b268 : eB 7 37 5 0 := jB b266 b267
  have b269 : eB 7 37 5 32 := by decide +kernel
  have b270 : eB 7 37 6 0 := jB b268 b269
  have b271 : eB 7 37 6 64 := by decide +kernel
  have b272 : eB 7 37 7 0 := jB b270 b271
  have b273 : ps 8 37 := fE (by decide +kernel) b272
  have b274 : sB 0 9 := seedFromChild b273
  have b275 : sB 1 8 := jB grp10.2.1 b274
  have b276 : sB 0 10 := by decide +kernel
  have b277 : eB 5 1019 0 0 := by decide +kernel
  have b278 : eB 4 6011 4 0 := by decide +kernel
  have b279 : eB 4 6011 4 16 := by decide +kernel
  exact ⟨b275, b276, b277, b278, b279⟩

set_option maxHeartbeats 0 in
private theorem grp14 : eB 6 179 1 0 := by
  have b280 : eB 4 6011 5 0 := jB grp13.2.2.2.1 grp13.2.2.2.2
  have b281 : eB 4 6011 5 32 := by decide +kernel
  have b282 : eB 4 6011 6 0 := jB b280 b281
  have b283 : ps 5 6011 := fE (by decide +kernel) b282
  have b284 : eB 5 1019 0 1 := fC (p := 6011) (by decide +kernel) b283
  have b285 : eB 5 1019 1 0 := jB grp13.2.2.1 b284
  have b286 : eB 5 1019 1 2 := by decide +kernel
  have b287 : eB 5 1019 2 0 := jB b285 b286
  have b288 : eB 5 1019 2 4 := by decide +kernel
  have b289 : eB 5 1019 3 0 := jB b287 b288
  have b290 : eB 5 1019 3 8 := by decide +kernel
  have b291 : eB 5 1019 4 0 := jB b289 b290
  have b292 : eB 5 1019 4 16 := by decide +kernel
  have b293 : eB 5 1019 5 0 := jB b291 b292
  have b294 : eB 5 1019 5 32 := by decide +kernel
  have b295 : eB 5 1019 6 0 := jB b293 b294
  have b296 : ps 6 1019 := fE (by decide +kernel) b295
  have b297 : eB 6 179 0 0 := fC (p := 1019) (by decide +kernel) b296
  have b298 : eB 6 179 0 1 := by decide +kernel
  have b299 : eB 6 179 1 0 := jB b297 b298
  exact b299

set_option maxHeartbeats 0 in
private theorem grp15 : eB 7 41 3 0 := by
  have b300 : eB 6 179 1 2 := by decide +kernel
  have b301 : eB 6 179 2 0 := jB grp14 b300
  have b302 : eB 6 179 2 4 := by decide +kernel
  have b303 : eB 6 179 3 0 := jB b301 b302
  have b304 : eB 6 179 3 8 := by decide +kernel
  have b305 : eB 6 179 4 0 := jB b303 b304
  have b306 : eB 6 179 4 16 := by decide +kernel
  have b307 : eB 6 179 5 0 := jB b305 b306
  have b308 : eB 6 179 5 32 := by decide +kernel
  have b309 : eB 6 179 6 0 := jB b307 b308
  have b310 : eB 6 179 6 64 := by decide +kernel
  have b311 : eB 6 179 7 0 := jB b309 b310
  have b312 : ps 7 179 := fE (by decide +kernel) b311
  have b313 : eB 7 41 0 0 := fC (p := 179) (by decide +kernel) b312
  have b314 : eB 7 41 0 1 := by decide +kernel
  have b315 : eB 7 41 1 0 := jB b313 b314
  have b316 : eB 7 41 1 2 := by decide +kernel
  have b317 : eB 7 41 2 0 := jB b315 b316
  have b318 : eB 7 41 2 4 := by decide +kernel
  have b319 : eB 7 41 3 0 := jB b317 b318
  exact b319

set_option maxHeartbeats 0 in
private theorem grp16 : sB 2 8 ∧ eB 7 43 5 0 ∧ eB 7 43 5 32 := by
  have b320 : eB 7 41 3 8 := by decide +kernel
  have b321 : eB 7 41 4 0 := jB grp15 b320
  have b322 : eB 7 41 4 16 := by decide +kernel
  have b323 : eB 7 41 5 0 := jB b321 b322
  have b324 : eB 7 41 5 32 := by decide +kernel
  have b325 : eB 7 41 6 0 := jB b323 b324
  have b326 : eB 7 41 6 64 := by decide +kernel
  have b327 : eB 7 41 7 0 := jB b325 b326
  have b328 : ps 8 41 := fE (by decide +kernel) b327
  have b329 : sB 0 11 := seedFromChild b328
  have b330 : sB 1 10 := jB grp13.2.1 b329
  have b331 : sB 2 8 := jB grp13.1 b330
  have b332 : eB 7 43 2 0 := by decide +kernel
  have b333 : eB 7 43 2 4 := by decide +kernel
  have b334 : eB 7 43 3 0 := jB b332 b333
  have b335 : eB 7 43 3 8 := by decide +kernel
  have b336 : eB 7 43 4 0 := jB b334 b335
  have b337 : eB 7 43 4 16 := by decide +kernel
  have b338 : eB 7 43 5 0 := jB b336 b337
  have b339 : eB 7 43 5 32 := by decide +kernel
  exact ⟨b331, b338, b339⟩

set_option maxHeartbeats 0 in
private theorem grp17 : sB 1 12 ∧ sB 1 14 := by
  have b340 : eB 7 43 6 0 := jB grp16.2.1 grp16.2.2
  have b341 : eB 7 43 6 64 := by decide +kernel
  have b342 : eB 7 43 7 0 := jB b340 b341
  have b343 : ps 8 43 := fE (by decide +kernel) b342
  have b344 : sB 0 12 := seedFromChild b343
  have b345 : sB 0 13 := by decide +kernel
  have b346 : sB 1 12 := jB b344 b345
  have b347 : eB 7 47 3 0 := by decide +kernel
  have b348 : eB 7 47 3 8 := by decide +kernel
  have b349 : eB 7 47 4 0 := jB b347 b348
  have b350 : eB 7 47 4 16 := by decide +kernel
  have b351 : eB 7 47 5 0 := jB b349 b350
  have b352 : eB 7 47 5 32 := by decide +kernel
  have b353 : eB 7 47 6 0 := jB b351 b352
  have b354 : eB 7 47 6 64 := by decide +kernel
  have b355 : eB 7 47 7 0 := jB b353 b354
  have b356 : ps 8 47 := fE (by decide +kernel) b355
  have b357 : sB 0 14 := seedFromChild b356
  have b358 : sB 0 15 := by decide +kernel
  have b359 : sB 1 14 := jB b357 b358
  exact ⟨b346, b359⟩

set_option maxHeartbeats 0 in
private theorem grp18 : sB 4 0 ∧ sB 3 16 ∧ sB 1 24 ∧ sB 0 26 := by
  have b360 : sB 2 12 := jB grp17.1 grp17.2
  have b361 : sB 3 8 := jB grp16.1 b360
  have b362 : sB 4 0 := jB grp10.1 b361
  have b363 : sB 2 16 := by decide +kernel
  have b364 : sB 0 20 := by decide +kernel
  have b365 : eB 7 61 4 0 := by decide +kernel
  have b366 : eB 7 61 4 16 := by decide +kernel
  have b367 : eB 7 61 5 0 := jB b365 b366
  have b368 : eB 7 61 5 32 := by decide +kernel
  have b369 : eB 7 61 6 0 := jB b367 b368
  have b370 : eB 7 61 6 64 := by decide +kernel
  have b371 : eB 7 61 7 0 := jB b369 b370
  have b372 : ps 8 61 := fE (by decide +kernel) b371
  have b373 : sB 0 21 := seedFromChild b372
  have b374 : sB 1 20 := jB b364 b373
  have b375 : sB 1 22 := by decide +kernel
  have b376 : sB 2 20 := jB b374 b375
  have b377 : sB 3 16 := jB b363 b376
  have b378 : sB 1 24 := by decide +kernel
  have b379 : sB 0 26 := by decide +kernel
  exact ⟨b362, b377, b378, b379⟩

set_option maxHeartbeats 0 in
private theorem grp19 : sB 2 24 ∧ sB 1 28 ∧ sB 0 30 ∧ sB 0 31 := by
  have b380 : sB 0 27 := by decide +kernel
  have b381 : sB 1 26 := jB grp18.2.2.2 b380
  have b382 : sB 2 24 := jB grp18.2.2.1 b381
  have b383 : sB 1 28 := by decide +kernel
  have b384 : eB 7 79 0 0 := by decide +kernel
  have b385 : eB 7 79 0 1 := by decide +kernel
  have b386 : eB 7 79 1 0 := jB b384 b385
  have b387 : eB 7 79 1 2 := by decide +kernel
  have b388 : eB 7 79 2 0 := jB b386 b387
  have b389 : eB 7 79 2 4 := by decide +kernel
  have b390 : eB 7 79 3 0 := jB b388 b389
  have b391 : eB 7 79 3 8 := by decide +kernel
  have b392 : eB 7 79 4 0 := jB b390 b391
  have b393 : eB 7 79 4 16 := by decide +kernel
  have b394 : eB 7 79 5 0 := jB b392 b393
  have b395 : eB 7 79 5 32 := by decide +kernel
  have b396 : eB 7 79 6 0 := jB b394 b395
  have b397 : ps 8 79 := fE (by decide +kernel) b396
  have b398 : sB 0 30 := seedFromChild b397
  have b399 : sB 0 31 := by decide +kernel
  exact ⟨b382, b383, b398, b399⟩

set_option maxHeartbeats 0 in
private theorem grp20 : sB 5 0 ∧ sB 1 32 ∧ sB 0 34 ∧ eB 7 89 4 0 := by
  have b400 : sB 1 30 := jB grp19.2.2.1 grp19.2.2.2
  have b401 : sB 2 28 := jB grp19.2.1 b400
  have b402 : sB 3 24 := jB grp19.1 b401
  have b403 : sB 4 16 := jB grp18.2.1 b402
  have b404 : sB 5 0 := jB grp18.1 b403
  have b405 : eB 7 83 5 0 := by decide +kernel
  have b406 : eB 7 83 5 32 := by decide +kernel
  have b407 : eB 7 83 6 0 := jB b405 b406
  have b408 : ps 8 83 := fE (by decide +kernel) b407
  have b409 : sB 0 32 := seedFromChild b408
  have b410 : sB 0 33 := by decide +kernel
  have b411 : sB 1 32 := jB b409 b410
  have b412 : sB 0 34 := by decide +kernel
  have b413 : eB 7 89 1 0 := by decide +kernel
  have b414 : eB 7 89 1 2 := by decide +kernel
  have b415 : eB 7 89 2 0 := jB b413 b414
  have b416 : eB 7 89 2 4 := by decide +kernel
  have b417 : eB 7 89 3 0 := jB b415 b416
  have b418 : eB 7 89 3 8 := by decide +kernel
  have b419 : eB 7 89 4 0 := jB b417 b418
  exact ⟨b404, b411, b412, b419⟩

set_option maxHeartbeats 0 in
private theorem grp21 : sB 4 32 ∧ sB 3 48 ∧ sB 3 56 := by
  have b420 : eB 7 89 4 16 := by decide +kernel
  have b421 : eB 7 89 5 0 := jB grp20.2.2.2 b420
  have b422 : eB 7 89 5 32 := by decide +kernel
  have b423 : eB 7 89 6 0 := jB b421 b422
  have b424 : ps 8 89 := fE (by decide +kernel) b423
  have b425 : sB 0 35 := seedFromChild b424
  have b426 : sB 1 34 := jB grp20.2.2.1 b425
  have b427 : sB 2 32 := jB grp20.2.1 b426
  have b428 : sB 2 36 := by decide +kernel
  have b429 : sB 3 32 := jB b427 b428
  have b430 : sB 1 40 := by decide +kernel
  have b431 : sB 1 42 := by decide +kernel
  have b432 : sB 2 40 := jB b430 b431
  have b433 : sB 1 44 := by decide +kernel
  have b434 : sB 1 46 := by decide +kernel
  have b435 : sB 2 44 := jB b433 b434
  have b436 : sB 3 40 := jB b432 b435
  have b437 : sB 4 32 := jB b429 b436
  have b438 : sB 3 48 := by decide +kernel
  have b439 : sB 3 56 := by decide +kernel
  exact ⟨b437, b438, b439⟩

set_option maxHeartbeats 0 in
private theorem grp22 : sB 7 0 ∧ sB 6 128 := by
  have b440 : sB 4 48 := jB grp21.2.1 grp21.2.2
  have b441 : sB 5 32 := jB grp21.1 b440
  have b442 : sB 6 0 := jB grp20.1 b441
  have b443 : sB 2 64 := by decide +kernel
  have b444 : sB 2 68 := by decide +kernel
  have b445 : sB 3 64 := jB b443 b444
  have b446 : sB 3 72 := by decide +kernel
  have b447 : sB 4 64 := jB b445 b446
  have b448 : sB 3 80 := by decide +kernel
  have b449 : sB 3 88 := by decide +kernel
  have b450 : sB 4 80 := jB b448 b449
  have b451 : sB 5 64 := jB b447 b450
  have b452 : sB 4 96 := by decide +kernel
  have b453 : sB 4 112 := by decide +kernel
  have b454 : sB 5 96 := jB b452 b453
  have b455 : sB 6 64 := jB b451 b454
  have b456 : sB 7 0 := jB b442 b455
  have b457 : sB 5 128 := by decide +kernel
  have b458 : sB 5 160 := by decide +kernel
  have b459 : sB 6 128 := jB b457 b458
  exact ⟨b456, b459⟩

set_option maxHeartbeats 0 in
private theorem grp23 : sB 10 0 := by
  have b460 : sB 6 192 := by decide +kernel
  have b461 : sB 7 128 := jB grp22.2 b460
  have b462 : sB 8 0 := jB grp22.1 b461
  have b463 : sB 6 256 := by decide +kernel
  have b464 : sB 6 320 := by decide +kernel
  have b465 : sB 7 256 := jB b463 b464
  have b466 : sB 7 384 := by decide +kernel
  have b467 : sB 8 256 := jB b465 b466
  have b468 : sB 9 0 := jB b462 b467
  have b469 : sB 7 512 := by decide +kernel
  have b470 : sB 7 640 := by decide +kernel
  have b471 : sB 8 512 := jB b469 b470
  have b472 : sB 8 768 := by decide +kernel
  have b473 : sB 9 512 := jB b471 b472
  have b474 : sB 10 0 := jB b468 b473
  exact b474

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ cp 8) : ps 8 q :=
  seed_of_blocks grp23 q hp ho lo hi

end A235146Numeric

namespace A235146Enumeration

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 8) :
    cp r < 2^(27-2*r) := by
  interval_cases r <;> decide +kernel

private theorem next_cap {r : ℕ} (h : r < 8) :
    cp (r+1) = (2^(27-2*r)-1)/5 := by
  interval_cases r <;> decide +kernel

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rv : ℕ → ℕ) (lf : ℕ → Bool)
    (rev_ok : ∀ n < 2^27, rv n = rb n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cp 8 →
      sc rv lf 8 q = true)
    {p : ℕ} (chain : UpChain 8 p) (bound : p ≤ cp 0) : lf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 8) (hpbound : p ≤ cp (8-d)) :
      sc rv lf (8-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 8-(d+1)
      have hrlt : r < 8 := by dsimp [r]; omega
      change p ≤ cp r at hpbound
      have hp_lt : p < 2^(27-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(27-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cp (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide +kernel : 0 < 5)]
        omega
      have hindex : 8-d = r+1 := by dsimp [r]; omega
      have hscan : sc rv lf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(27-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(27-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [sc] at hscan
      have test := of_allBefore hscan hi
      have pr : rv (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide +kernel) (by omega))
      change sc rv lf r p = true
      simpa only [pr, show ¬p > cp r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide +kernel) bound

end A235146Enumeration

/-!
The terminal rvs-search frontier contains 59 pb starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 8`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146 A235146Numeric
namespace A235146Leaves

private theorem pC {p : ℕ} {fs : List ℕ} (hp : p.Prime)
    (hfs : ∀ q ∈ fs, Nat.Prime q) : ∀ q ∈ p :: fs, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hfs q h

private theorem pNb : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem binary_pow (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec, npowBinRec.go]
  | succ n ih => rw [npowBinRec_succ, pow_succ, ih]

private theorem lu (n a : ℕ) (fs : List ℕ) (hv : fs.prod = n-1)
    (full : npowBinRec (n-1) (a : ZMod n) = 1)
    (tests : fs.all (fun q => decide (npowBinRec ((n-1)/q) (a : ZMod n) ≠ 1)) = true)
    (primes : ∀ q ∈ fs, Nat.Prime q) : n.Prime := by
  apply lucas_primality n a ((binary_pow _ _).symm.trans full)
  intro q hq hd
  rw [← hv] at hd
  obtain ⟨f, hf, hdiv⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f hf)).mp hdiv
  rw [← binary_pow]
  exact of_decide_eq_true (List.all_eq_true.mp tests q hf)

private theorem goodBase {p : ℕ} (hb : Base p) : (h : ℕ) → Good h p
  | 0 => hb
  | _+1 => Or.inl hb

private theorem gC {p h : ℕ} {fs : List ℕ} (hp : p.Prime) (hg : Good h p)
    (hfs : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) :
    ∀ q ∈ p :: fs, Nat.Prime q ∧ Good h q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact ⟨hp, hg⟩
  · exact hfs q hmem

private theorem gN (h : ℕ) : ∀ q ∈ ([] : List ℕ), Nat.Prime q ∧ Good h q := by simp

private theorem gF {p h : ℕ} (fs : List ℕ) (product : rb p = fs.prod)
    (allGood : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) : Good (h+1) p := by
  right
  intro q hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [product] at hd
  obtain ⟨f, hf, hdiv⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (allGood f hf).1).mp hdiv
  exact (allGood q hf).2

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p647 : Nat.Prime 647 := by norm_num

private theorem p827 : Nat.Prime 827 := by norm_num

private theorem p883 : Nat.Prime 883 := by norm_num

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p937 : Nat.Prime 937 := by norm_num

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1381 : Nat.Prime 1381 := by norm_num

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1663 : Nat.Prime 1663 := by norm_num

private theorem p1933 : Nat.Prime 1933 := by norm_num

private theorem p1949 : Nat.Prime 1949 := by norm_num

private theorem p1987 : Nat.Prime 1987 := by norm_num

private theorem p3343 : Nat.Prime 3343 := by norm_num

private theorem p3851 : Nat.Prime 3851 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4201 : Nat.Prime 4201 := by norm_num

private theorem p4243 : Nat.Prime 4243 := by norm_num

private theorem p4691 : Nat.Prime 4691 := by norm_num

private theorem p4801 : Nat.Prime 4801 := by norm_num

private theorem p4861 : Nat.Prime 4861 := by norm_num

private theorem p4919 : Nat.Prime 4919 := by norm_num

private theorem p5381 : Nat.Prime 5381 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6121 : Nat.Prime 6121 := by norm_num

private theorem p6317 : Nat.Prime 6317 := by norm_num

private theorem p6473 : Nat.Prime 6473 := by norm_num

private theorem p7577 : Nat.Prime 7577 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8969 : Nat.Prime 8969 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p10651 : Nat.Prime 10651 :=
  lu 10651 7 [2, 3, 5, 5, 71] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p5 (pC p5 (pC p71 pNb)))))

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p11399 : Nat.Prime 11399 :=
  lu 11399 11 [2, 41, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p41 (pC p139 pNb)))

private theorem p6551 : Nat.Prime 6551 := by norm_num

private theorem p13103 : Nat.Prime 13103 :=
  lu 13103 5 [2, 6551] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p6551 pNb))

private theorem p15667 : Nat.Prime 15667 :=
  lu 15667 2 [2, 3, 7, 373] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p7 (pC p373 pNb))))

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 :=
  lu 17989 2 [2, 2, 3, 1499] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p1499 pNb))))

private theorem p29527 : Nat.Prime 29527 :=
  lu 29527 3 [2, 3, 7, 19, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p7 (pC p19 (pC p37 pNb)))))

private theorem p32563 : Nat.Prime 32563 :=
  lu 32563 2 [2, 3, 3, 3, 3, 3, 67] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p3 (pC p3 (pC p3 (pC p67 pNb)))))))

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p36241 : Nat.Prime 36241 :=
  lu 36241 19 [2, 2, 2, 2, 3, 5, 151] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p2 (pC p3 (pC p5 (pC p151 pNb)))))))

private theorem p36697 : Nat.Prime 36697 :=
  lu 36697 5 [2, 2, 2, 3, 11, 139] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p3 (pC p11 (pC p139 pNb))))))

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p44501 : Nat.Prime 44501 :=
  lu 44501 2 [2, 2, 5, 5, 5, 89] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p5 (pC p5 (pC p5 (pC p89 pNb))))))

private theorem p1549 : Nat.Prime 1549 := by norm_num

private theorem p46471 : Nat.Prime 46471 :=
  lu 46471 3 [2, 3, 5, 1549] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p5 (pC p1549 pNb))))

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p46727 : Nat.Prime 46727 :=
  lu 46727 5 [2, 61, 383] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p61 (pC p383 pNb)))

private theorem p47653 : Nat.Prime 47653 :=
  lu 47653 13 [2, 2, 3, 11, 19, 19] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p11 (pC p19 (pC p19 pNb))))))

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p57709 : Nat.Prime 57709 :=
  lu 57709 2 [2, 2, 3, 3, 7, 229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p3 (pC p7 (pC p229 pNb))))))

private theorem p57773 : Nat.Prime 57773 :=
  lu 57773 3 [2, 2, 11, 13, 101] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p11 (pC p13 (pC p101 pNb)))))

private theorem p1171 : Nat.Prime 1171 := by norm_num

private theorem p103049 : Nat.Prime 103049 :=
  lu 103049 3 [2, 2, 2, 11, 1171] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p11 (pC p1171 pNb)))))

private theorem p617 : Nat.Prime 617 := by norm_num

private theorem p122167 : Nat.Prime 122167 :=
  lu 122167 3 [2, 3, 3, 11, 617] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p11 (pC p617 pNb)))))

private theorem p152219 : Nat.Prime 152219 :=
  lu 152219 2 [2, 11, 11, 17, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p11 (pC p11 (pC p17 (pC p37 pNb)))))

private theorem p161047 : Nat.Prime 161047 :=
  lu 161047 5 [2, 3, 3, 23, 389] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p23 (pC p389 pNb)))))

private theorem p170363 : Nat.Prime 170363 :=
  lu 170363 2 [2, 103, 827] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p103 (pC p827 pNb)))

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 :=
  lu 193741 2 [2, 2, 3, 5, 3229] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p5 (pC p3229 pNb)))))

private theorem p8747 : Nat.Prime 8747 := by norm_num

private theorem p209929 : Nat.Prime 209929 :=
  lu 209929 7 [2, 2, 2, 3, 8747] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p3 (pC p8747 pNb)))))

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 :=
  lu 87433 5 [2, 2, 2, 3, 3643] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p3 (pC p3643 pNb)))))

private theorem p524599 : Nat.Prime 524599 :=
  lu 524599 3 [2, 3, 87433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p87433 pNb)))

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p163729 : Nat.Prime 163729 :=
  lu 163729 7 [2, 2, 2, 2, 3, 3, 3, 379] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p2 (pC p3 (pC p3 (pC p3 (pC p379 pNb))))))))

private theorem p654917 : Nat.Prime 654917 :=
  lu 654917 2 [2, 2, 163729] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p163729 pNb)))

private theorem p2591 : Nat.Prime 2591 := by norm_num

private theorem p730663 : Nat.Prime 730663 :=
  lu 730663 3 [2, 3, 47, 2591] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p47 (pC p2591 pNb))))

private theorem p12041 : Nat.Prime 12041 :=
  lu 12041 3 [2, 2, 2, 5, 7, 43] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p5 (pC p7 (pC p43 pNb))))))

private theorem p2480447 : Nat.Prime 2480447 :=
  lu 2480447 5 [2, 103, 12041] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p103 (pC p12041 pNb)))

private theorem p5849 : Nat.Prime 5849 := by norm_num

private theorem p2538467 : Nat.Prime 2538467 :=
  lu 2538467 5 [2, 7, 31, 5849] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p7 (pC p31 (pC p5849 pNb))))

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p708823 : Nat.Prime 708823 :=
  lu 708823 5 [2, 3, 3, 53, 743] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p53 (pC p743 pNb)))))

private theorem p2835293 : Nat.Prime 2835293 :=
  lu 2835293 2 [2, 2, 708823] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p708823 pNb)))

private theorem p3202939 : Nat.Prime 3202939 :=
  lu 3202939 2 [2, 3, 3, 107, 1663] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p107 (pC p1663 pNb)))))

private theorem p983 : Nat.Prime 983 := by norm_num

private theorem p1777 : Nat.Prime 1777 := by norm_num

private theorem p3493583 : Nat.Prime 3493583 :=
  lu 3493583 5 [2, 983, 1777] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p983 (pC p1777 pNb)))

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p6944779 : Nat.Prime 6944779 :=
  lu 6944779 7 [2, 3, 3, 3, 3, 163, 263] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p3 (pC p3 (pC p163 (pC p263 pNb)))))))

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p9112091 : Nat.Prime 9112091 :=
  lu 9112091 2 [2, 5, 13, 29, 2417] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p5 (pC p13 (pC p29 (pC p2417 pNb)))))

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p1303 : Nat.Prime 1303 := by norm_num

private theorem p11419493 : Nat.Prime 11419493 :=
  lu 11419493 2 [2, 2, 7, 313, 1303] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p7 (pC p313 (pC p1303 pNb)))))

private theorem p2137 : Nat.Prime 2137 := by norm_num

private theorem p13587047 : Nat.Prime 13587047 :=
  lu 13587047 5 [2, 11, 17, 17, 2137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p11 (pC p17 (pC p17 (pC p2137 pNb)))))

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p57413 : Nat.Prime 57413 :=
  lu 57413 2 [2, 2, 31, 463] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p31 (pC p463 pNb))))

private theorem p344479 : Nat.Prime 344479 :=
  lu 344479 6 [2, 3, 57413] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p57413 pNb)))

private theorem p14468119 : Nat.Prime 14468119 :=
  lu 14468119 3 [2, 3, 7, 344479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p7 (pC p344479 pNb))))

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p25981 : Nat.Prime 25981 :=
  lu 25981 11 [2, 2, 3, 5, 433] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p5 (pC p433 pNb)))))

private theorem p15120943 : Nat.Prime 15120943 :=
  lu 15120943 5 [2, 3, 97, 25981] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p97 (pC p25981 pNb))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p23899 : Nat.Prime 23899 :=
  lu 23899 2 [2, 3, 7, 569] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p7 (pC p569 pNb))))

private theorem p95597 : Nat.Prime 95597 :=
  lu 95597 2 [2, 2, 23899] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p23899 pNb)))

private theorem p2867911 : Nat.Prime 2867911 :=
  lu 2867911 3 [2, 3, 5, 95597] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p5 (pC p95597 pNb))))

private theorem p17207467 : Nat.Prime 17207467 :=
  lu 17207467 3 [2, 3, 2867911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p2867911 pNb)))

private theorem p2939 : Nat.Prime 2939 := by norm_num

private theorem p18039583 : Nat.Prime 18039583 :=
  lu 18039583 3 [2, 3, 3, 11, 31, 2939] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p3 (pC p11 (pC p31 (pC p2939 pNb))))))

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lu 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p3 (pC p13 (pC p241 (pC p971 pNb)))))

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p73309 : Nat.Prime 73309 :=
  lu 73309 2 [2, 2, 3, 41, 149] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p41 (pC p149 pNb)))))

private theorem p19646813 : Nat.Prime 19646813 :=
  lu 19646813 2 [2, 2, 67, 73309] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p67 (pC p73309 pNb))))

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p20586017 : Nat.Prime 20586017 :=
  lu 20586017 3 [2, 2, 2, 2, 2, 11, 233, 251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p2 (pC p2 (pC p11 (pC p233 (pC p251 pNb))))))))

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p26017 : Nat.Prime 26017 :=
  lu 26017 5 [2, 2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p2 (pC p2 (pC p2 (pC p3 (pC p271 pNb)))))))

private theorem p24664117 : Nat.Prime 24664117 :=
  lu 24664117 2 [2, 2, 3, 79, 26017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (pC p2 (pC p2 (pC p3 (pC p79 (pC p26017 pNb)))))

private theorem g0_5 : Good 0 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 0

private theorem g0_23 : Good 0 23 :=
  goodBase (bR p23 ((show rb 23 = 29 from by decide +kernel).symm ▸ p29)) 0

private theorem g0_37 : Good 0 37 :=
  goodBase (bR p37 ((show rb 37 = 41 from by decide +kernel).symm ▸ p41)) 0

private theorem g0_41 : Good 0 41 :=
  goodBase (bR p41 ((show rb 41 = 37 from by decide +kernel).symm ▸ p37)) 0

private theorem g1_5 : Good 1 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 1

private theorem g1_7 : Good 1 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 1

private theorem g1_103 : Good 1 103 :=
  gF [5, 23] (by decide +kernel) (gC p5 g0_5 (gC p23 g0_23 (gN 0)))

private theorem g1_157 : Good 1 157 :=
  gF [5, 37] (by decide +kernel) (gC p5 g0_5 (gC p37 g0_37 (gN 0)))

private theorem g1_179 : Good 1 179 :=
  gF [5, 41] (by decide +kernel) (gC p5 g0_5 (gC p41 g0_41 (gN 0)))

private theorem g2_7 : Good 2 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 2

private theorem g2_11 : Good 2 11 :=
  goodBase (bR p11 ((show rb 11 = 13 from by decide +kernel).symm ▸ p13)) 2

private theorem g2_547 : Good 2 547 :=
  gF [5, 157] (by decide +kernel) (gC p5 g1_5 (gC p157 g1_157 (gN 1)))

private theorem g2_557 : Good 2 557 :=
  gF [7, 103] (by decide +kernel) (gC p7 g1_7 (gC p103 g1_103 (gN 1)))

private theorem g2_1019 : Good 2 1019 :=
  gF [5, 179] (by decide +kernel) (gC p5 g1_5 (gC p179 g1_179 (gN 1)))

private theorem g3_5 : Good 3 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 3

private theorem g3_7 : Good 3 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 3

private theorem g3_23 : Good 3 23 :=
  goodBase (bR p23 ((show rb 23 = 29 from by decide +kernel).symm ▸ p29)) 3

private theorem g3_47 : Good 3 47 :=
  goodBase (bR p47 ((show rb 47 = 61 from by decide +kernel).symm ▸ p61)) 3

private theorem g3_4157 : Good 3 4157 :=
  gF [11, 547] (by decide +kernel) (gC p11 g2_11 (gC p547 g2_547 (gN 2)))

private theorem g3_6011 : Good 3 6011 :=
  gF [7, 1019] (by decide +kernel) (gC p7 g2_7 (gC p1019 g2_1019 (gN 2)))

private theorem g3_7933 : Good 3 7933 :=
  gF [11, 557] (by decide +kernel) (gC p11 g2_11 (gC p557 g2_557 (gN 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_7 : Good 4 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 4

private theorem g4_17 : Good 4 17 :=
  goodBase (bR p17 ((show rb 17 = 17 from by decide +kernel).symm ▸ p17)) 4

private theorem g4_19 : Good 4 19 :=
  gF [5, 5] (by decide +kernel) (gC p5 g3_5 (gC p5 g3_5 (gN 3)))

private theorem g4_31 : Good 4 31 :=
  goodBase (bR p31 ((show rb 31 = 31 from by decide +kernel).symm ▸ p31)) 4

private theorem g4_37 : Good 4 37 :=
  goodBase (bR p37 ((show rb 37 = 41 from by decide +kernel).symm ▸ p41)) 4

private theorem g4_41 : Good 4 41 :=
  goodBase (bR p41 ((show rb 41 = 37 from by decide +kernel).symm ▸ p37)) 4

private theorem g4_43 : Good 4 43 :=
  goodBase (bR p43 ((show rb 43 = 53 from by decide +kernel).symm ▸ p53)) 4

private theorem g4_103 : Good 4 103 :=
  gF [5, 23] (by decide +kernel) (gC p5 g3_5 (gC p23 g3_23 (gN 3)))

private theorem g4_107 : Good 4 107 :=
  goodBase (bR p107 ((show rb 107 = 107 from by decide +kernel).symm ▸ p107)) 4

private theorem g4_1249 : Good 4 1249 :=
  gF [23, 47] (by decide +kernel) (gC p23 g3_23 (gC p47 g3_47 (gN 3)))

private theorem g4_17989 : Good 4 17989 :=
  gF [5, 4157] (by decide +kernel) (gC p5 g3_5 (gC p4157 g3_4157 (gN 3)))

private theorem g4_29527 : Good 4 29527 :=
  gF [5, 6011] (by decide +kernel) (gC p5 g3_5 (gC p6011 g3_6011 (gN 3)))

private theorem g4_36697 : Good 4 36697 :=
  gF [5, 7933] (by decide +kernel) (gC p5 g3_5 (gC p7933 g3_7933 (gN 3)))

private theorem g4_47653 : Good 4 47653 :=
  gF [7, 6011] (by decide +kernel) (gC p7 g3_7 (gC p6011 g3_6011 (gN 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 5

private theorem g5_11 : Good 5 11 :=
  goodBase (bR p11 ((show rb 11 = 13 from by decide +kernel).symm ▸ p13)) 5

private theorem g5_13 : Good 5 13 :=
  goodBase (bR p13 ((show rb 13 = 11 from by decide +kernel).symm ▸ p11)) 5

private theorem g5_17 : Good 5 17 :=
  goodBase (bR p17 ((show rb 17 = 17 from by decide +kernel).symm ▸ p17)) 5

private theorem g5_19 : Good 5 19 :=
  gF [5, 5] (by decide +kernel) (gC p5 g4_5 (gC p5 g4_5 (gN 4)))

private theorem g5_23 : Good 5 23 :=
  goodBase (bR p23 ((show rb 23 = 29 from by decide +kernel).symm ▸ p29)) 5

private theorem g5_113 : Good 5 113 :=
  goodBase (bR p113 ((show rb 113 = 71 from by decide +kernel).symm ▸ p71)) 5

private theorem g5_179 : Good 5 179 :=
  gF [5, 41] (by decide +kernel) (gC p5 g4_5 (gC p41 g4_41 (gN 4)))

private theorem g5_389 : Good 5 389 :=
  gF [17, 19] (by decide +kernel) (gC p17 g4_17 (gC p19 g4_19 (gN 4)))

private theorem g5_557 : Good 5 557 :=
  gF [7, 103] (by decide +kernel) (gC p7 g4_7 (gC p103 g4_103 (gN 4)))

private theorem g5_631 : Good 5 631 :=
  goodBase (bR p631 ((show rb 631 = 953 from by decide +kernel).symm ▸ p953)) 5

private theorem g5_937 : Good 5 937 :=
  goodBase (bR p937 ((show rb 937 = 599 from by decide +kernel).symm ▸ p599)) 5

private theorem g5_1381 : Good 5 1381 :=
  gF [31, 43] (by decide +kernel) (gC p31 g4_31 (gC p43 g4_43 (gN 4)))

private theorem g5_161047 : Good 5 161047 :=
  gF [5, 47653] (by decide +kernel) (gC p5 g4_5 (gC p47653 g4_47653 (gN 4)))

private theorem g5_193741 : Good 5 193741 :=
  gF [5, 36697] (by decide +kernel) (gC p5 g4_5 (gC p36697 g4_36697 (gN 4)))

private theorem g5_209929 : Good 5 209929 :=
  gF [5, 29527] (by decide +kernel) (gC p5 g4_5 (gC p29527 g4_29527 (gN 4)))

private theorem g5_654917 : Good 5 654917 :=
  gF [37, 17989] (by decide +kernel) (gC p37 g4_37 (gC p17989 g4_17989 (gN 4)))

private theorem g5_730663 : Good 5 730663 :=
  gF [7, 107, 1249] (by decide +kernel) (gC p7 g4_7 (gC p107 g4_107 (gC p1249 g4_1249 (gN 4))))

private theorem g6_5 : Good 6 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 6

private theorem g6_7 : Good 6 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 6

private theorem g6_11 : Good 6 11 :=
  goodBase (bR p11 ((show rb 11 = 13 from by decide +kernel).symm ▸ p13)) 6

private theorem g6_13 : Good 6 13 :=
  goodBase (bR p13 ((show rb 13 = 11 from by decide +kernel).symm ▸ p11)) 6

private theorem g6_17 : Good 6 17 :=
  goodBase (bR p17 ((show rb 17 = 17 from by decide +kernel).symm ▸ p17)) 6

private theorem g6_19 : Good 6 19 :=
  gF [5, 5] (by decide +kernel) (gC p5 g5_5 (gC p5 g5_5 (gN 5)))

private theorem g6_23 : Good 6 23 :=
  goodBase (bR p23 ((show rb 23 = 29 from by decide +kernel).symm ▸ p29)) 6

private theorem g6_29 : Good 6 29 :=
  goodBase (bR p29 ((show rb 29 = 23 from by decide +kernel).symm ▸ p23)) 6

private theorem g6_37 : Good 6 37 :=
  goodBase (bR p37 ((show rb 37 = 41 from by decide +kernel).symm ▸ p41)) 6

private theorem g6_43 : Good 6 43 :=
  goodBase (bR p43 ((show rb 43 = 53 from by decide +kernel).symm ▸ p53)) 6

private theorem g6_53 : Good 6 53 :=
  goodBase (bR p53 ((show rb 53 = 43 from by decide +kernel).symm ▸ p43)) 6

private theorem g6_61 : Good 6 61 :=
  goodBase (bR p61 ((show rb 61 = 47 from by decide +kernel).symm ▸ p47)) 6

private theorem g6_71 : Good 6 71 :=
  goodBase (bR p71 ((show rb 71 = 113 from by decide +kernel).symm ▸ p113)) 6

private theorem g6_73 : Good 6 73 :=
  goodBase (bR p73 ((show rb 73 = 73 from by decide +kernel).symm ▸ p73)) 6

private theorem g6_97 : Good 6 97 :=
  goodBase (bR p97 ((show rb 97 = 67 from by decide +kernel).symm ▸ p67)) 6

private theorem g6_101 : Good 6 101 :=
  goodBase (bR p101 ((show rb 101 = 83 from by decide +kernel).symm ▸ p83)) 6

private theorem g6_103 : Good 6 103 :=
  gF [5, 23] (by decide +kernel) (gC p5 g5_5 (gC p23 g5_23 (gN 5)))

private theorem g6_109 : Good 6 109 :=
  gF [7, 13] (by decide +kernel) (gC p7 g5_7 (gC p13 g5_13 (gN 5)))

private theorem g6_113 : Good 6 113 :=
  goodBase (bR p113 ((show rb 113 = 71 from by decide +kernel).symm ▸ p71)) 6

private theorem g6_349 : Good 6 349 :=
  goodBase (bR p349 ((show rb 349 = 373 from by decide +kernel).symm ▸ p373)) 6

private theorem g6_521 : Good 6 521 :=
  goodBase (bR p521 ((show rb 521 = 577 from by decide +kernel).symm ▸ p577)) 6

private theorem g6_919 : Good 6 919 :=
  gF [5, 11, 17] (by decide +kernel) (gC p5 g5_5 (gC p11 g5_11 (gC p17 g5_17 (gN 5))))

private theorem g6_1019 : Good 6 1019 :=
  gF [5, 179] (by decide +kernel) (gC p5 g5_5 (gC p179 g5_179 (gN 5)))

private theorem g6_1987 : Good 6 1987 :=
  goodBase (bR p1987 ((show rb 1987 = 1567 from by decide +kernel).symm ▸ p1567)) 6

private theorem g6_4201 : Good 6 4201 :=
  goodBase (bR p4201 ((show rb 4201 = 4801 from by decide +kernel).symm ▸ p4801)) 6

private theorem g6_10651 : Good 6 10651 :=
  gF [5, 5, 557] (by decide +kernel) (gC p5 g5_5 (gC p5 g5_5 (gC p557 g5_557 (gN 5))))

private theorem g6_32563 : Good 6 32563 :=
  gF [19, 1381] (by decide +kernel) (gC p19 g5_19 (gC p1381 g5_1381 (gN 5)))

private theorem g6_44501 : Good 6 44501 :=
  gF [113, 389] (by decide +kernel) (gC p113 g5_113 (gC p389 g5_389 (gN 5)))

private theorem g6_57709 : Good 6 57709 :=
  goodBase (bR p57709 ((show rb 57709 = 46727 from by decide +kernel).symm ▸ p46727)) 6

private theorem g6_524599 : Good 6 524599 :=
  gF [5, 193741] (by decide +kernel) (gC p5 g5_5 (gC p193741 g5_193741 (gN 5)))

private theorem g6_2480447 : Good 6 2480447 :=
  gF [7, 631, 937] (by decide +kernel) (gC p7 g5_7 (gC p631 g5_631 (gC p937 g5_937 (gN 5))))

private theorem g6_2538467 : Good 6 2538467 :=
  gF [5, 654917] (by decide +kernel) (gC p5 g5_5 (gC p654917 g5_654917 (gN 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  gF [19, 161047] (by decide +kernel) (gC p19 g5_19 (gC p161047 g5_161047 (gN 5)))

private theorem g6_3202939 : Good 6 3202939 :=
  gF [5, 730663] (by decide +kernel) (gC p5 g5_5 (gC p730663 g5_730663 (gN 5)))

private theorem g6_3493583 : Good 6 3493583 :=
  gF [19, 209929] (by decide +kernel) (gC p19 g5_19 (gC p209929 g5_209929 (gN 5)))

private theorem g7_5 : Good 7 5 :=
  goodBase (bR p5 ((show rb 5 = 5 from by decide +kernel).symm ▸ p5)) 7

private theorem g7_7 : Good 7 7 :=
  goodBase (bR p7 ((show rb 7 = 7 from by decide +kernel).symm ▸ p7)) 7

private theorem g7_11 : Good 7 11 :=
  goodBase (bR p11 ((show rb 11 = 13 from by decide +kernel).symm ▸ p13)) 7

private theorem g7_13 : Good 7 13 :=
  goodBase (bR p13 ((show rb 13 = 11 from by decide +kernel).symm ▸ p11)) 7

private theorem g7_103 : Good 7 103 :=
  gF [5, 23] (by decide +kernel) (gC p5 g6_5 (gC p23 g6_23 (gN 6)))

private theorem g7_107 : Good 7 107 :=
  goodBase (bR p107 ((show rb 107 = 107 from by decide +kernel).symm ▸ p107)) 7

private theorem g7_157 : Good 7 157 :=
  gF [5, 37] (by decide +kernel) (gC p5 g6_5 (gC p37 g6_37 (gN 6)))

private theorem g7_181 : Good 7 181 :=
  goodBase (bR p181 ((show rb 181 = 173 from by decide +kernel).symm ▸ p173)) 7

private theorem g7_317 : Good 7 317 :=
  gF [13, 29] (by decide +kernel) (gC p13 g6_13 (gC p29 g6_29 (gN 6)))

private theorem g7_347 : Good 7 347 :=
  gF [19, 23] (by decide +kernel) (gC p19 g6_19 (gC p23 g6_23 (gN 6)))

private theorem g7_631 : Good 7 631 :=
  goodBase (bR p631 ((show rb 631 = 953 from by decide +kernel).symm ▸ p953)) 7

private theorem g7_647 : Good 7 647 :=
  gF [17, 53] (by decide +kernel) (gC p17 g6_17 (gC p53 g6_53 (gN 6)))

private theorem g7_827 : Good 7 827 :=
  goodBase (bR p827 ((show rb 827 = 883 from by decide +kernel).symm ▸ p883)) 7

private theorem g7_1217 : Good 7 1217 :=
  goodBase (bR p1217 ((show rb 1217 = 1049 from by decide +kernel).symm ▸ p1049)) 7

private theorem g7_1327 : Good 7 1327 :=
  gF [19, 103] (by decide +kernel) (gC p19 g6_19 (gC p103 g6_103 (gN 6)))

private theorem g7_1663 : Good 7 1663 :=
  gF [5, 11, 37] (by decide +kernel) (gC p5 g6_5 (gC p11 g6_11 (gC p37 g6_37 (gN 6))))

private theorem g7_1933 : Good 7 1933 :=
  goodBase (bR p1933 ((show rb 1933 = 1423 from by decide +kernel).symm ▸ p1423)) 7

private theorem g7_1949 : Good 7 1949 :=
  goodBase (bR p1949 ((show rb 1949 = 1487 from by decide +kernel).symm ▸ p1487)) 7

private theorem g7_3343 : Good 7 3343 :=
  goodBase (bR p3343 ((show rb 3343 = 3851 from by decide +kernel).symm ▸ p3851)) 7

private theorem g7_4243 : Good 7 4243 :=
  gF [7, 919] (by decide +kernel) (gC p7 g6_7 (gC p919 g6_919 (gN 6)))

private theorem g7_4691 : Good 7 4691 :=
  goodBase (bR p4691 ((show rb 4691 = 6473 from by decide +kernel).symm ▸ p6473)) 7

private theorem g7_5381 : Good 7 5381 :=
  gF [53, 97] (by decide +kernel) (gC p53 g6_53 (gC p97 g6_97 (gN 6)))

private theorem g7_6121 : Good 7 6121 :=
  goodBase (bR p6121 ((show rb 6121 = 4861 from by decide +kernel).symm ▸ p4861)) 7

private theorem g7_6317 : Good 7 6317 :=
  gF [5, 19, 61] (by decide +kernel) (gC p5 g6_5 (gC p19 g6_19 (gC p61 g6_61 (gN 6))))

private theorem g7_7577 : Good 7 7577 :=
  goodBase (bR p7577 ((show rb 7577 = 4919 from by decide +kernel).symm ▸ p4919)) 7

private theorem g7_8969 : Good 7 8969 :=
  gF [5, 17, 109] (by decide +kernel) (gC p5 g6_5 (gC p17 g6_17 (gC p109 g6_109 (gN 6))))

private theorem g7_11399 : Good 7 11399 :=
  gF [7, 29, 71] (by decide +kernel) (gC p7 g6_7 (gC p29 g6_29 (gC p71 g6_71 (gN 6))))

private theorem g7_13103 : Good 7 13103 :=
  goodBase (bR p13103 ((show rb 13103 = 15667 from by decide +kernel).symm ▸ p15667)) 7

private theorem g7_36241 : Good 7 36241 :=
  gF [101, 349] (by decide +kernel) (gC p101 g6_101 (gC p349 g6_349 (gN 6)))

private theorem g7_46471 : Good 7 46471 :=
  goodBase (bR p46471 ((show rb 46471 = 57773 from by decide +kernel).symm ▸ p57773)) 7

private theorem g7_103049 : Good 7 103049 :=
  gF [73, 1019] (by decide +kernel) (gC p73 g6_73 (gC p1019 g6_1019 (gN 6)))

private theorem g7_122167 : Good 7 122167 :=
  gF [61, 1987] (by decide +kernel) (gC p61 g6_61 (gC p1987 g6_1987 (gN 6)))

private theorem g7_152219 : Good 7 152219 :=
  gF [5, 44501] (by decide +kernel) (gC p5 g6_5 (gC p44501 g6_44501 (gN 6)))

private theorem g7_170363 : Good 7 170363 :=
  gF [7, 32563] (by decide +kernel) (gC p7 g6_7 (gC p32563 g6_32563 (gN 6)))

private theorem g7_6944779 : Good 7 6944779 :=
  gF [13, 524599] (by decide +kernel) (gC p13 g6_13 (gC p524599 g6_524599 (gN 6)))

private theorem g7_9112091 : Good 7 9112091 :=
  gF [5, 2835293] (by decide +kernel) (gC p5 g6_5 (gC p2835293 g6_2835293 (gN 6)))

private theorem g7_11419493 : Good 7 11419493 :=
  gF [5, 521, 4201] (by decide +kernel) (gC p5 g6_5 (gC p521 g6_521 (gC p4201 g6_4201 (gN 6))))

private theorem g7_13587047 : Good 7 13587047 :=
  gF [13, 109, 10651] (by decide +kernel) (gC p13 g6_13 (gC p109 g6_109 (gC p10651 g6_10651 (gN 6))))

private theorem g7_14468119 : Good 7 14468119 :=
  gF [29, 524599] (by decide +kernel) (gC p29 g6_29 (gC p524599 g6_524599 (gN 6)))

private theorem g7_15120943 : Good 7 15120943 :=
  gF [5, 3202939] (by decide +kernel) (gC p5 g6_5 (gC p3202939 g6_3202939 (gN 6)))

private theorem g7_17207467 : Good 7 17207467 :=
  gF [11, 2538467] (by decide +kernel) (gC p11 g6_11 (gC p2538467 g6_2538467 (gN 6)))

private theorem g7_18039583 : Good 7 18039583 :=
  gF [5, 113, 57709] (by decide +kernel) (gC p5 g6_5 (gC p113 g6_113 (gC p57709 g6_57709 (gN 6))))

private theorem g7_18252859 : Good 7 18252859 :=
  gF [5, 11, 524599] (by decide +kernel) (gC p5 g6_5 (gC p11 g6_11 (gC p524599 g6_524599 (gN 6))))

private theorem g7_19646813 : Good 7 19646813 :=
  gF [7, 3493583] (by decide +kernel) (gC p7 g6_7 (gC p3493583 g6_3493583 (gN 6)))

private theorem g7_20586017 : Good 7 20586017 :=
  gF [7, 2480447] (by decide +kernel) (gC p7 g6_7 (gC p2480447 g6_2480447 (gN 6)))

private theorem g7_24664117 : Good 7 24664117 :=
  gF [43, 524599] (by decide +kernel) (gC p43 g6_43 (gC p524599 g6_524599 (gN 6)))

private theorem g8_35943373 : Good 8 35943373 :=
  gF [5, 827, 11399] (by decide +kernel) (gC p5 g7_5 (gC p827 g7_827 (gC p11399 g7_11399 (gN 7))))

private theorem g8_41743259 : Good 8 41743259 :=
  gF [5, 11419493] (by decide +kernel) (gC p5 g7_5 (gC p11419493 g7_11419493 (gN 7)))

private theorem g8_49646287 : Good 8 49646287 :=
  gF [7, 9112091] (by decide +kernel) (gC p7 g7_7 (gC p9112091 g7_9112091 (gN 7)))

private theorem g8_59061173 : Good 8 59061173 :=
  gF [5, 9112091] (by decide +kernel) (gC p5 g7_5 (gC p9112091 g7_9112091 (gN 7)))

private theorem g8_61894177 : Good 8 61894177 :=
  gF [5, 6944779] (by decide +kernel) (gC p5 g7_5 (gC p6944779 g7_6944779 (gN 7)))

private theorem g8_69850243 : Good 8 69850243 :=
  gF [7, 14468119] (by decide +kernel) (gC p7 g7_7 (gC p14468119 g7_14468119 (gN 7)))

private theorem g8_71556643 : Good 8 71556643 :=
  gF [5, 103, 317, 631] (by decide +kernel) (gC p5 g7_5 (gC p103 g7_103 (gC p317 g7_317 (gC p631 g7_631 (gN 7)))))

private theorem g8_73120477 : Good 8 73120477 :=
  gF [5, 19646813] (by decide +kernel) (gC p5 g7_5 (gC p19646813 g7_19646813 (gN 7)))

private theorem g8_75820247 : Good 8 75820247 :=
  gF [5, 24664117] (by decide +kernel) (gC p5 g7_5 (gC p24664117 g7_24664117 (gN 7)))

private theorem g8_77023123 : Good 8 77023123 :=
  gF [7, 15120943] (by decide +kernel) (gC p7 g7_7 (gC p15120943 g7_15120943 (gN 7)))

private theorem g8_81114577 : Good 8 81114577 :=
  gF [5, 1933, 7577] (by decide +kernel) (gC p5 g7_5 (gC p1933 g7_1933 (gC p7577 g7_7577 (gN 7))))

private theorem g8_81615631 : Good 8 81615631 :=
  gF [7, 18039583] (by decide +kernel) (gC p7 g7_7 (gC p18039583 g7_18039583 (gN 7)))

private theorem g8_86723107 : Good 8 86723107 :=
  gF [5, 20586017] (by decide +kernel) (gC p5 g7_5 (gC p20586017 g7_20586017 (gN 7)))

private theorem g8_94993831 : Good 8 94993831 :=
  gF [7, 17207467] (by decide +kernel) (gC p7 g7_7 (gC p17207467 g7_17207467 (gN 7)))

private theorem g8_100780417 : Good 8 100780417 :=
  gF [5, 13587047] (by decide +kernel) (gC p5 g7_5 (gC p13587047 g7_13587047 (gN 7)))

private theorem g8_106265713 : Good 8 106265713 :=
  gF [5, 1663, 8969] (by decide +kernel) (gC p5 g7_5 (gC p1663 g7_1663 (gC p8969 g7_8969 (gN 7))))

private theorem g8_106412539 : Good 8 106412539 :=
  gF [5, 647, 36241] (by decide +kernel) (gC p5 g7_5 (gC p647 g7_647 (gC p36241 g7_36241 (gN 7))))

private theorem g8_109174943 : Good 8 109174943 :=
  gF [7, 181, 103049] (by decide +kernel) (gC p7 g7_7 (gC p181 g7_181 (gC p103049 g7_103049 (gN 7))))

private theorem g8_111290623 : Good 8 111290623 :=
  gF [5, 157, 170363] (by decide +kernel) (gC p5 g7_5 (gC p157 g7_157 (gC p170363 g7_170363 (gN 7))))

private theorem g8_112997099 : Good 8 112997099 :=
  gF [7, 347, 46471] (by decide +kernel) (gC p7 g7_7 (gC p347 g7_347 (gC p46471 g7_46471 (gN 7))))

private theorem g8_113597711 : Good 8 113597711 :=
  gF [5, 4691, 5381] (by decide +kernel) (gC p5 g7_5 (gC p4691 g7_4691 (gC p5381 g7_5381 (gN 7))))

private theorem g8_119883893 : Good 8 119883893 :=
  gF [5, 18252859] (by decide +kernel) (gC p5 g7_5 (gC p18252859 g7_18252859 (gN 7)))

private theorem g8_120412013 : Good 8 120412013 :=
  gF [5, 157, 122167] (by decide +kernel) (gC p5 g7_5 (gC p157 g7_157 (gC p122167 g7_122167 (gN 7))))

private theorem g8_120677399 : Good 8 120677399 :=
  gF [7, 1327, 13103] (by decide +kernel) (gC p7 g7_7 (gC p1327 g7_1327 (gC p13103 g7_13103 (gN 7))))

private theorem g8_123005431 : Good 8 123005431 :=
  gF [11, 11419493] (by decide +kernel) (gC p11 g7_11 (gC p11419493 g7_11419493 (gN 7)))

private theorem g8_123482719 : Good 8 123482719 :=
  gF [11, 1949, 6121] (by decide +kernel) (gC p11 g7_11 (gC p1949 g7_1949 (gC p6121 g7_6121 (gN 7))))

private theorem g8_124358657 : Good 8 124358657 :=
  gF [13, 1217, 4243] (by decide +kernel) (gC p13 g7_13 (gC p1217 g7_1217 (gC p4243 g7_4243 (gN 7))))

private theorem g8_128919187 : Good 8 128919187 :=
  gF [5, 3343, 6317] (by decide +kernel) (gC p5 g7_5 (gC p3343 g7_3343 (gC p6317 g7_6317 (gN 7))))

private theorem g8_133672603 : Good 8 133672603 :=
  gF [7, 107, 152219] (by decide +kernel) (gC p7 g7_7 (gC p107 g7_107 (gC p152219 g7_152219 (gN 7))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : lf p = true) : Good 8 p := by
  have hmem : p ∈ cds := List.contains_iff_mem.mp h
  simp only [cds, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g8_35943373
  · have h := (Nat.dvd_prime hp).mp (show 907 ∣ 36380677 from ⟨40111, rfl⟩)
    omega
  · exact g8_41743259
  · have h := (Nat.dvd_prime hp).mp (show 109 ∣ 46681757 from ⟨428273, rfl⟩)
    omega
  · exact g8_49646287
  · have h := (Nat.dvd_prime hp).mp (show 103 ∣ 57967267 from ⟨562789, rfl⟩)
    omega
  · exact g8_59061173
  · have h := (Nat.dvd_prime hp).mp (show 131 ∣ 59742157 from ⟨456047, rfl⟩)
    omega
  · exact g8_61894177
  · exact g8_69850243
  · have h := (Nat.dvd_prime hp).mp (show 227 ∣ 70752949 from ⟨311687, rfl⟩)
    omega
  · exact g8_71556643
  · exact g8_73120477
  · exact g8_75820247
  · exact g8_77023123
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 78827303 from ⟨314053, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 101 ∣ 79235813 from ⟨784513, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2971 ∣ 79554467 from ⟨26777, rfl⟩)
    omega
  · exact g8_81114577
  · exact g8_81615631
  · have h := (Nat.dvd_prime hp).mp (show 4933 ∣ 82376167 from ⟨16699, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 227 ∣ 83172119 from ⟨366397, rfl⟩)
    omega
  · exact g8_86723107
  · exact g8_94993831
  · have h := (Nat.dvd_prime hp).mp (show 5237 ∣ 95266267 from ⟨18191, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4463 ∣ 96217817 from ⟨21559, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 479 ∣ 98097763 from ⟨204797, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1723 ∣ 98895031 from ⟨57397, rfl⟩)
    omega
  · exact g8_100780417
  · have h := (Nat.dvd_prime hp).mp (show 293 ∣ 105035519 from ⟨358483, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 167 ∣ 106089589 from ⟨635267, rfl⟩)
    omega
  · exact g8_106265713
  · exact g8_106412539
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 106890107 from ⟨425857, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2543 ∣ 107373089 from ⟨42223, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6427 ∣ 108044297 from ⟨16811, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 443 ∣ 108093329 from ⟨244003, rfl⟩)
    omega
  · exact g8_109174943
  · have h := (Nat.dvd_prime hp).mp (show 101 ∣ 109306543 from ⟨1082243, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 193 ∣ 110046863 from ⟨570191, rfl⟩)
    omega
  · exact g8_111290623
  · have h := (Nat.dvd_prime hp).mp (show 887 ∣ 111729181 from ⟨125963, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 112771037 from ⟨449287, rfl⟩)
    omega
  · exact g8_112997099
  · exact g8_113597711
  · have h := (Nat.dvd_prime hp).mp (show 193 ∣ 115547363 from ⟨598691, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 199 ∣ 116713699 from ⟨586501, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1483 ∣ 118849103 from ⟨80141, rfl⟩)
    omega
  · exact g8_119883893
  · exact g8_120412013
  · exact g8_120677399
  · exact g8_123005431
  · have h := (Nat.dvd_prime hp).mp (show 1181 ∣ 123099173 from ⟨104233, rfl⟩)
    omega
  · exact g8_123482719
  · exact g8_124358657
  · have h := (Nat.dvd_prime hp).mp (show 3709 ∣ 124425823 from ⟨33547, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10853 ∣ 128488667 from ⟨11839, rfl⟩)
    omega
  · exact g8_128919187
  · exact g8_133672603

end A235146Leaves

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  apply A235146Chain.disproof_of_prime_check
  intro p hbound hp hchain
  apply A235146Leaves.good_leaf p hp
  apply A235146Enumeration.leaf_of_chain A235146Fast.rvs A235146Numeric.lf
    (fun _ h => A235146Fast.rvs_eq h) A235146Numeric.seed_scan hchain
  change p ≤ 133819378
  omega
