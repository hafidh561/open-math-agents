import OMAStatements.S_oeis_a258326

/-!
# A258326 agrees with A073271 from index 101 on, outside the two known exceptions

Telescoping the defining recurrence gives `a n = pr n + pr (n+2) - pr (n+1) - 1`, and the
floor quotient `b n = pr n * pr (n+2) / pr (n+1)` then agrees with `a n` exactly when
`(pr (n+1) - pr n) * (pr (n+2) - pr (n+1)) ≤ pr (n+1)`. The finite range up to index 100,
minus the exceptions 3 and 8, is checked in the kernel from a table of the first 102 primes;
each table entry is certified against `Nat.nth` by comparing it with its predecessor through
one primality check and one empty-interval check. H1 and H2 are the square-crossing cases
from index 101 on, with Bertrand's postulate covering a right gap of 2.

The equivalence, the square-root jump lemma, the split H1/H2 and the finite-check pattern
are those of the reduction of liquidk, PR #138310; the table certification below replaces
`Nat.count` by a chain along consecutive entries.

Source: https://oeis.org/A258326
-/

namespace OMA.R_oeis_a258326_R2

open OMA.S_oeis_a258326

lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    a n = (pr n : ℤ) + pr (n + 2) - pr (n + 1) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  clear hn
  induction k with
  | zero => norm_num [a, pr, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k ih =>
    rw [a, ih]
    ring

lemma quotient_eq_iff_gap_product (p q r : ℤ) (hq : 0 < q) (hpq : p < q) (hqr : q < r) :
    p + r - q - 1 = p * r / q ↔ (q - p) * (r - q) ≤ q := by
  rw [eq_comm, Int.ediv_eq_iff_of_pos hq]
  have hpos := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  constructor
  · rintro ⟨hlo, _⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

lemma pr_lt_next (n : ℕ) (hn : 1 ≤ n) : pr n < pr (n + 1) := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

/-- Equality at every positive index is exactly the product bound for its two adjacent prime gaps. -/
lemma eq_iff_gap_product (n : ℕ) (hn : 1 ≤ n) :
    a n = (b n : ℤ) ↔ (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  have hpq := pr_lt_next n hn
  have hqr := pr_lt_next (n + 1) (by omega)
  have hq : 0 < pr (n + 1) := by omega
  rw [a_closed n hn, b, Int.natCast_ediv, Nat.cast_mul,
    quotient_eq_iff_gap_product _ _ _ (by exact_mod_cast hq) (by exact_mod_cast hpq)
      (by exact_mod_cast hqr)]
  rw [← Nat.cast_sub hpq.le, ← Nat.cast_sub hqr.le, ← Nat.cast_mul]
  norm_cast





/-- A block of two-step differences telescopes into the spans of two overlapping blocks. -/
lemma le_previous {n s : ℕ} (hn : 1 ≤ n) (hs : s.Prime) (hlt : s < pr (n + 1)) : s ≤ pr n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa [pr] using Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := k) (a := s) (by simpa [pr] using hlt) hs

lemma next_le_prime {n s : ℕ} (hn : 1 ≤ n) (hs : s.Prime) (hlt : pr n < s) : pr (n + 1) ≤ s := by
  by_contra! h
  exact hlt.not_ge (le_previous hn hs h)

lemma pr_eq_of_chain (l : List ℕ) (h0 : l.getD 0 0 = 2)
    (hstep : ∀ i : Fin (l.length - 1),
      (l.getD (i.val + 1) 0).Prime ∧ l.getD i.val 0 < l.getD (i.val + 1) 0 ∧
        ∀ m ∈ Finset.Ioo (l.getD i.val 0) (l.getD (i.val + 1) 0), ¬ m.Prime) :
    ∀ i, i < l.length → pr (i + 1) = l.getD i 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [h0]
    simpa [pr] using Nat.nth_prime_zero_eq_two
  | succ i ih =>
    intro hi
    obtain ⟨hb, hinc, hgap⟩ := hstep ⟨i, by omega⟩
    have ha : pr (i + 1) = l.getD i 0 := ih (by omega)
    have hpr : pr (i + 1) < pr (i + 2) := pr_lt_next (i + 1) (by omega)
    have hle : pr (i + 2) ≤ l.getD (i + 1) 0 := next_le_prime (by omega) hb (by rw [ha]; exact hinc)
    have hge : ¬ pr (i + 2) < l.getD (i + 1) 0 := by
      intro hlt
      exact hgap (pr (i + 2))
        (Finset.mem_Ioo.mpr ⟨by rw [← ha]; exact hpr, hlt⟩)
        (Nat.prime_nth_prime (i + 1))
    exact le_antisymm hle (Nat.le_of_not_lt hge)

lemma sum_large_of_product_large (u v L : ℕ) (h : L ^ 2 < u * v) : 2 * L + 1 ≤ u + v := by
  by_contra! hsmall
  have hs := Nat.pow_le_pow_left (show u + v ≤ 2 * L by omega) 2
  nlinarith only [hs, four_mul_le_sq_add u v, h]

/-- A violating pair of adjacent gaps forces a jump of the integer square root. -/
lemma sqrt_jump_of_gap_product (p q r : ℕ) (hpq : p ≤ q) (hqr : q < r)
    (hfail : q < (q - p) * (r - q)) : p.sqrt + 1 ≤ r.sqrt := by
  have hsub : r - q = (r - q - 1) + 1 := by omega
  have hprod : p < (q - p) * (r - q - 1) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hfail
    omega
  have hsum := sum_large_of_product_large _ _ p.sqrt ((Nat.sqrt_le' p).trans_lt hprod)
  have hspan : p + (q - p) + (r - q - 1) + 1 = r := by omega
  apply Nat.le_sqrt'.mpr
  nlinarith only [hsum, hspan, Nat.sqrt_le' p]

set_option maxRecDepth 10000 in
/-- The product bound holds through index 100, outside the two exceptions of the sequence. -/
lemma gap_product_le (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 100) (h3 : n ≠ 3) (h8 : n ≠ 8) :
    (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  let table : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]
  let p (i : ℕ) := table.getD i 0
  have hlen : table.length = 102 := by decide
  have hchain : ∀ i, i < table.length → pr (i + 1) = table.getD i 0 :=
    pr_eq_of_chain table (by decide) (by decide)
  have entry (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 102) : pr k = p (k - 1) := by
    have h := hchain (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h
    exact h
  have bounds : ∀ i : Fin 100, i.val ≠ 2 → i.val ≠ 7 →
      (p (i.val + 1) - p i.val) * (p (i.val + 2) - p (i.val + 1)) ≤ p (i.val + 1) := by
    decide
  have h3' : n - 1 ≠ 2 := fun h => h3 (by omega)
  have h8' : n - 1 ≠ 7 := fun h => h8 (by omega)
  have hb := bounds ⟨n - 1, by omega⟩ h3' h8' 
  rw [Nat.sub_add_cancel hn, show n - 1 + 2 = n + 1 by omega] at hb
  rw [entry n hn (by omega), entry (n + 1) (by omega) (by omega), entry (n + 2) (by omega) (by omega)]
  exact hb

def H1 : Prop := ∀ n : ℕ, 101 ≤ n →
  let q := pr (n + 1)
  let g := q - pr n
  (pr n).sqrt < q.sqrt → ¬ (q + 2).Prime → ∃ s : ℕ, s.Prime ∧ q < s ∧ g * (s - q) ≤ q

/-- A prime gap which crosses a square and starts at q is preceded by a prime in a short interval below q. -/
def H2 : Prop := ∀ n : ℕ, 101 ≤ n →
  let q := pr (n + 1)
  let h := pr (n + 2) - q
  q.sqrt < (pr (n + 2)).sqrt → ∃ s : ℕ, s.Prime ∧ s < q ∧ (q - s) * h ≤ q

lemma gap_left_twice_le_middle (n : ℕ) (hn : 1 ≤ n) : 2 * (pr (n + 1) - pr n) ≤ pr (n + 1) := by
  have hp := Nat.prime_nth_prime (n - 1)
  have ppos : 0 < pr n := hp.pos
  obtain ⟨s, hs, hps, hs2⟩ := Nat.exists_prime_lt_and_le_two_mul (pr n) ppos.ne'
  have := next_le_prime hn hs hps
  omega

lemma gaps_bound_large (front : H1) (back : H2) (n : ℕ) (hn : 101 ≤ n) :
    (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  let q := pr (n + 1)
  let g := q - pr n
  let h := pr (n + 2) - q
  change g * h ≤ q
  have hn1 : 1 ≤ n := by omega
  have hn2 : 1 ≤ n + 1 := by omega
  by_cases ht : (q + 2).Prime
  · have hle : pr (n + 2) ≤ q + 2 := next_le_prime hn2 ht (by dsimp [q]; omega)
    have hh : h ≤ 2 := by dsimp [h]; omega
    calc g * h ≤ g * 2 := Nat.mul_le_mul_left _ hh
         _ = 2 * g := Nat.mul_comm _ _
         _ ≤ q := gap_left_twice_le_middle n hn1
  by_cases hg : (pr n).sqrt < q.sqrt
  · obtain ⟨s, hs, hqs, hbound⟩ := front n hn hg ht
    have hle : pr (n + 2) ≤ s := next_le_prime hn2 hs hqs
    exact (Nat.mul_le_mul_left g (Nat.sub_le_sub_right hle q)).trans hbound
  by_contra! hbad
  have hleft := pr_lt_next n hn1
  have hright := pr_lt_next (n + 1) hn2
  have hjump := sqrt_jump_of_gap_product (pr n) q (pr (n + 2)) hleft.le hright hbad
  have hh : q.sqrt < (pr (n + 2)).sqrt := by omega
  obtain ⟨s, hs, hsq, hbound⟩ := back n hn hh
  have hle : s ≤ pr n := le_previous hn1 hs hsq
  exact hbad.not_ge ((Nat.mul_le_mul_right h (Nat.sub_le_sub_left hle q)).trans hbound)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258326.main := by
  intro front back n hn h3 h8
  apply (eq_iff_gap_product n hn).mpr
  by_cases h : n ≤ 100
  · exact gap_product_le n hn h h3 h8
  · exact gaps_bound_large front back n (by omega)


end OMA.R_oeis_a258326_R2
