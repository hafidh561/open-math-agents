import OMAStatements.S_oeis_a109853

-- Based on https://github.com/lefttosolve2/open-math-agents/pull/57125

namespace OMA.S_oeis_a109852

/-- The next term after the list `L = [a(1), ..., a(N-1)]`, where `N = L.length + 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let N := L.length + 1
  let p := 2 ^ Nat.log 2 N
  let k := N - p
  let t := if k = 0 then 1 else L.getD (p - k - 1) 0
  sInf {x : ℕ | 0 < x ∧ t ∣ x ∧ x ∉ L}

/-- `terms j = [a(1), ..., a(j+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | j + 1 => terms j ++ [next (terms j)]

/-- A109852(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

end OMA.S_oeis_a109852


namespace Proof_S_oeis_a109852

open OMA.S_oeis_a109852

noncomputable def History (n : ℕ) : List ℕ := terms (n - 2)

lemma terms_length (j : ℕ) : (terms j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

lemma history_length {n : ℕ} (hn : 2 ≤ n) : (History n).length = n := by
  unfold History
  rw [terms_length]
  omega

lemma history_step {n : ℕ} (hn : 2 ≤ n) :
    History (n + 1) = History n ++ [next (History n)] := by
  unfold History
  rw [show n + 1 - 2 = (n - 2) + 1 by omega, terms]

lemma terms_getD {j k l : ℕ} (h : j ≤ k) (hl : l < (terms j).length) :
    (terms k).getD l 0 = (terms j).getD l 0 := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hj ih =>
    rw [terms, List.getD_append, ih]
    rw [terms_length] at hl ⊢
    omega

lemma history_getD {i n : ℕ} (hi : 0 < i) (hn : 2 ≤ n) (hin : i ≤ n) :
    (History n).getD (i - 1) 0 = a i := by
  unfold History a
  let j := min (n - 2) i
  have hj : i - 1 < (terms j).length := by
    rw [terms_length]
    dsimp [j]
    omega
  exact (terms_getD (Nat.min_le_left _ _) hj).trans
    (terms_getD (Nat.min_le_right _ _) hj).symm

lemma history_mono {n m : ℕ} (h : n ≤ m) : History n ⊆ History m := by
  have h' : n - 2 ≤ m - 2 := by omega
  unfold History
  suffices ∀ j k : ℕ, j ≤ k → terms j ⊆ terms k from this _ _ h'
  intro j k hj
  induction k, hj using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ k _ ih =>
    intro x hx
    exact List.mem_append_left _ (ih hx)

lemma mem_history_iff {x n : ℕ} (hn : 2 ≤ n) :
    x ∈ History n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ a i = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    refine ⟨k + 1, by omega, by rw [history_length hn] at hk; omega, ?_⟩
    rw [← history_getD (by omega) hn (by rw [history_length hn] at hk; omega),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk]
    exact hget
  · rintro ⟨i, hi, hin, rfl⟩
    have hk : i - 1 < (History n).length := by rw [history_length hn]; omega
    rw [← history_getD hi hn hin, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

lemma a_step {n : ℕ} (hn : 2 ≤ n) : a (n + 1) = next (History n) := by
  rw [← history_getD (by omega) (by omega) le_rfl, history_step hn,
    Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [history_length hn]),
    history_length hn, Nat.sub_self]
  rfl

def divisor (L : List ℕ) : ℕ :=
  let N := L.length + 1
  let p := 2 ^ Nat.log 2 N
  let k := N - p
  if k = 0 then 1 else L.getD (p - k - 1) 0

def candidates (L : List ℕ) (d : ℕ) : Set ℕ := {x | 0 < x ∧ d ∣ x ∧ x ∉ L}

lemma next_eq (L : List ℕ) : next L = sInf (candidates L (divisor L)) := rfl

lemma candidates_nonempty (L : List ℕ) {d : ℕ} (hd : 0 < d) :
    (candidates L d).Nonempty := by
  refine ⟨d * (L.sum + 1), Nat.mul_pos hd (by omega), dvd_mul_right _ _, ?_⟩
  intro hm
  have h := List.le_sum_of_mem hm
  have := Nat.mul_le_mul_right (L.sum + 1) hd
  omega

lemma next_least (L : List ℕ) (hd : 0 < divisor L) :
    IsLeast (candidates L (divisor L)) (next L) := by
  rw [next_eq]
  exact ⟨Nat.sInf_mem (candidates_nonempty L hd), fun x hx => Nat.sInf_le hx⟩

lemma divisor_cases (L : List ℕ) : divisor L = 1 ∨ divisor L ∈ L := by
  unfold divisor
  dsimp only
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hle := Nat.pow_log_le_self 2 (show L.length + 1 ≠ 0 by omega)
    have hk : 2 ^ Nat.log 2 (L.length + 1) - (L.length + 1 - 2 ^ Nat.log 2 (L.length + 1)) - 1 <
        L.length := by
      have hh : 0 < L.length + 1 - 2 ^ Nat.log 2 (L.length + 1) := Nat.pos_of_ne_zero h
      have hp : 0 < 2 ^ Nat.log 2 (L.length + 1) := by positivity
      omega
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

lemma terms_pos (j : ℕ) : ∀ x ∈ terms j, 0 < x := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    have hd : 0 < divisor (terms j) := by
      rcases divisor_cases (terms j) with h | h
      · omega
      · exact ih _ h
    intro x hx
    rw [terms, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (next_least _ hd).1.1

lemma history_next_least (n : ℕ) :
    IsLeast (candidates (History n) (divisor (History n))) (next (History n)) := by
  apply next_least
  rcases divisor_cases (History n) with h | h
  · omega
  · exact terms_pos _ _ h

lemma a_one : a 1 = 1 := by
  rw [← history_getD (by decide) (n := 2) (by decide) (by decide)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [← history_getD (by decide) (n := 2) (by decide) (by decide)]
  rfl

lemma a_ne_one {i : ℕ} (hi : 2 ≤ i) : a i ≠ 1 := by
  by_cases h : i = 2
  · subst i
    simp [a_two]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [a_step (by omega)]
    exact fun he => (history_next_least n).1.2.2
      (he.symm ▸ history_mono (show 2 ≤ n by omega) (by decide : 1 ∈ History 2))

lemma divisor_power {n : ℕ} (hn : 3 ≤ 2 ^ n) :
    divisor (History (2 ^ n - 1)) = 1 := by
  unfold divisor
  rw [history_length (by omega), show 2 ^ n - 1 + 1 = 2 ^ n by omega]
  dsimp only
  rw [Nat.log_pow (by decide : 1 < 2), Nat.sub_self, if_pos rfl]

lemma divisor_mirror {n i : ℕ} (hi : 0 < i) (hip : i < 2 ^ n)
    (_hN : 3 ≤ 2 * 2 ^ n - i) :
    divisor (History (2 * 2 ^ n - i - 1)) = a i := by
  have hlen : 2 ≤ 2 * 2 ^ n - i - 1 := by omega
  have harg : 2 * 2 ^ n - i - 1 + 1 = 2 * 2 ^ n - i := by omega
  have hlog : Nat.log 2 (2 * 2 ^ n - i) = n := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ']
      omega
  unfold divisor
  rw [history_length hlen, harg]
  dsimp only
  rw [hlog, if_neg (by omega), show 2 ^ n - (2 * 2 ^ n - i - 2 ^ n) - 1 = i - 1 by omega]
  exact history_getD hi hlen (by omega)

lemma only_boundary_prime {i : ℕ} (hi : 3 ≤ i) (hp : (a i).Prime) :
    ∃ n, i = 2 ^ n ∨ i = 2 ^ (n + 1) - 1 := by
  let n := Nat.log 2 i
  have h₁ : 2 ^ n ≤ i := Nat.pow_log_le_self 2 (by omega)
  have h₂ : i < 2 * 2 ^ n := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨n, ?_⟩
  by_cases h : i = 2 ^ n
  · exact Or.inl h
  right
  rw [pow_succ']
  by_contra he
  let j := 2 * 2 ^ n - i
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hj' : j < 2 ^ n := by dsimp [j]; omega
  have hij : i = 2 * 2 ^ n - j := by dsimp [j]; omega
  have hd : divisor (History (i - 1)) = a j := by
    rw [show i - 1 = 2 * 2 ^ n - j - 1 by omega]
    exact divisor_mirror (by omega) hj' (by omega)
  have ha : a i = next (History (i - 1)) := by
    nth_rw 1 [show i = (i - 1) + 1 by omega]
    exact a_step (by omega)
  have hleast := (history_next_least (i - 1)).1
  rw [hd, ← ha] at hleast
  rcases (Nat.dvd_prime hp).mp hleast.2.1 with heq | heq
  · exact a_ne_one hj heq
  · exact hleast.2.2 (heq ▸ (mem_history_iff (by omega)).2 ⟨j, by omega, by omega, rfl⟩)

noncomputable def done (n : ℕ) : List ℕ := History (2 ^ n - 2)

lemma pow_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hn

lemma done_mono {n m : ℕ} (h : n ≤ m) : done n ⊆ done m :=
  history_mono (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 2)

lemma multiply_round {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) (hmem : y ∈ done n) :
    ∃ z ∈ done (n + 1), 0 < z ∧ y ∣ z ∧ z ∉ done n ∧
      ∀ x, 0 < x → y ∣ x → x < z → x ∈ done (n + 1) := by
  have hp := pow_four hn
  obtain ⟨i, hi, hip, hiy⟩ := (mem_history_iff (n := 2 ^ n - 2) (by omega)).1 hmem
  have hi₂ : 2 ≤ i := by
    by_contra h
    rw [show i = 1 by omega, a_one] at hiy
    omega
  let k := 2 * 2 ^ n - i
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hk' : k ≤ 2 ^ (n + 1) - 2 := by rw [pow_succ']; dsimp [k]; omega
  have hs : a k = next (History (k - 1)) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]
    exact a_step (by omega)
  have hd : divisor (History (k - 1)) = y :=
    (divisor_mirror (by omega) (show i < 2 ^ n by omega) hk).trans hiy
  have h := history_next_least (k - 1)
  rw [hd, ← hs] at h
  refine ⟨a k, (mem_history_iff (by omega)).2 ⟨k, by omega, hk', rfl⟩, h.1.1, h.1.2.1, ?_, ?_⟩
  · exact fun hx => h.1.2.2 (history_mono (by dsimp [k]; omega) hx)
  · intro x hx hxy hlt
    by_contra hnot
    exact (Nat.not_le_of_lt hlt) (h.2 ⟨hx, hxy, fun hm => hnot (history_mono (by omega) hm)⟩)

lemma multiples_by_round {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) (hm : y ∈ done n)
    (k : ℕ) : ∀ j, 0 < j → j ≤ k + 1 → y * j ∈ done (n + k) := by
  induction k with
  | zero =>
    intro j hj hj'
    simpa [show j = 1 by omega] using hm
  | succ k ih =>
    have hny : y ∈ done (n + k) := done_mono (by omega) hm
    obtain ⟨z, hz, hzpos, ⟨l, hl⟩, hznot, hsmall⟩ :=
      multiply_round (by omega) hy hny
    have hlpos : 0 < l := by
      by_contra h
      have : l = 0 := by omega
      simp [this] at hl
      omega
    have hlarge : k + 1 < l := by
      by_contra h
      exact hznot (hl ▸ ih l hlpos (by omega))
    intro j hj hj'
    change y * j ∈ done (n + k + 1)
    rcases lt_or_eq_of_le (show j ≤ l by omega) with hlt | rfl
    · exact hsmall _ (Nat.mul_pos (by omega) hj) (dvd_mul_right _ _) (by
        rw [hl]
        exact Nat.mul_lt_mul_of_pos_left hlt (by omega))
    · simpa only [← hl] using hz

open Finset
open scoped Nat.Prime

/-- The central binomial coefficient bound retains the contribution from primes in (n, 2n]. -/
lemma central_binom_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n)) *
      4 ^ (2 * n / 3) := by
  let S := (2 * n).primesLE
  let f := fun p => p ^ n.centralBinom.factorization p
  have hprod : n.centralBinom = ∏ p ∈ S, f p := by
    unfold S
    rw [Nat.primesLE_eq_filter_range, ← n.prod_pow_factorization_centralBinom]
    symm
    exact Finset.prod_filter_of_ne fun p _ hp => by
      contrapose! hp
      simp [f, Nat.factorization_eq_zero_of_not_prime _ hp]
  let U := S.filter (· ≤ n)
  let V := S.filter (fun p => ¬ p ≤ n)
  have hsplit : (∏ p ∈ U, f p) * (∏ p ∈ V, f p) = ∏ p ∈ S, f p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hcardV : V.card = π (2 * n) - π n := by
    have hv : V = (2 * n).primesLE \ n.primesLE := by
      ext p
      simp only [V, S, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
      tauto
    rw [hv, Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega)),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hV : (∏ p ∈ V, f p) ≤ (2 * n) ^ (π (2 * n) - π n) := by
    rw [← hcardV, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
  let A := U.filter (· ≤ Nat.sqrt (2 * n))
  let B := U.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))
  have hsplit' : (∏ p ∈ A, f p) * (∏ p ∈ B, f p) = ∏ p ∈ U, f p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hA : (∏ p ∈ A, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    calc
      _ ≤ ∏ _p ∈ A, 2 * n :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ _ := by
        rw [Finset.prod_const]
        apply Nat.pow_le_pow_right (by omega)
        calc
          A.card ≤ (Icc 1 (Nat.sqrt (2 * n))).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [A, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
            exact Finset.mem_Icc.mpr ⟨hp.1.1.2.one_lt.le, hp.2⟩
          _ = _ := by simp
  have hB : (∏ p ∈ B, f p) ≤ 4 ^ (2 * n / 3) := by
    let T := B.filter (· ≤ 2 * n / 3)
    have ht : (∏ p ∈ T, f p) = ∏ p ∈ B, f p := by
      apply Finset.prod_filter_of_ne
      intro p hp hp'
      simp only [B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
      by_contra hpt
      apply hp'
      simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.1.2 (by omega : 2 * n < 3 * p)]
    rw [← ht]
    calc
      _ ≤ ∏ p ∈ T, p := by
        apply Finset.prod_le_prod'
        intro p hp
        simp only [T, B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
        have hp' : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp (by omega)
        exact (pow_right_mono₀ hp.1.1.1.2.one_lt.le
          (Nat.factorization_choose_le_one hp')).trans (pow_one p).le
      _ ≤ primorial (2 * n / 3) := by
        rw [primorial]
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          simp only [T, B, U, S, Finset.mem_filter, Nat.mem_primesLE] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.1.1.1.2⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow _
  rw [hprod, ← hsplit, ← hsplit']
  calc
    _ ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) *
      (2 * n) ^ (π (2 * n) - π n) := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hV
    _ = _ := by rw [mul_right_comm, pow_add]

lemma large_exponent_bound {j : ℕ} (hj : 9 ≤ j) :
    6 * ((j + 1) * (3 * 2 ^ (j + 1) + 1)) + 1 ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ' 4 j, pow_succ' 2 (j + 1)]
    have ha : j + 1 + 1 ≤ 2 * (j + 1) := by omega
    have hb : 3 * (2 * 2 ^ (j + 1)) + 1 ≤ 2 * (3 * 2 ^ (j + 1) + 1) := by omega
    have hc := Nat.mul_le_mul ha hb
    rw [show 2 * (j + 1) * (2 * (3 * 2 ^ (j + 1) + 1)) =
      4 * ((j + 1) * (3 * 2 ^ (j + 1) + 1)) by ring] at hc
    omega

/-- The binomial estimate gives an interval count whenever its elementary exponent bound holds. -/
lemma prime_interval_of_exponent {x b t : ℕ} (hbase : x ≤ 2 ^ b)
    (hsq : Nat.sqrt x ≤ t) (he : 3 * (b * (3 * t + 1)) + 1 ≤ x)
    (hx : 8 ≤ x) : π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  let n := x / 2
  have hn : 2 < n := by dsimp [n]; omega
  have hnx : 2 * n ≤ x := by dsimp [n]; omega
  have hsq' : Nat.sqrt (2 * n) ≤ Nat.sqrt x := Nat.sqrt_le_sqrt hnx
  have hm : π (2 * n) ≤ π x := Nat.monotone_primeCounting hnx
  by_contra h
  change ¬ (π n + (2 * Nat.sqrt x - 1) ≤ π x) at h
  have hb : Nat.sqrt (2 * n) + (π (2 * n) - π n) + 1 ≤ 3 * t + 1 := by omega
  have hpow : b * (3 * t + 1) + 2 * (2 * n / 3) ≤ 2 * n := by
    have he' : 3 * (b * (3 * t + 1)) ≤ 2 * n := by dsimp [n]; omega
    omega
  apply (Nat.not_le_of_lt (Nat.four_pow_lt_mul_centralBinom n (by omega)))
  calc
    _ ≤ n * ((2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n)) *
      4 ^ (2 * n / 3)) := Nat.mul_le_mul_left _ (central_binom_bound n hn)
    _ ≤ (2 * n) ^ (Nat.sqrt (2 * n) + (π (2 * n) - π n) + 1) *
      4 ^ (2 * n / 3) := by
        rw [← mul_assoc, pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ (2 ^ b) ^ (3 * t + 1) * 4 ^ (2 * n / 3) := by
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left (hnx.trans hbase) _).trans
        (Nat.pow_le_pow_right (by positivity) hb)
    _ ≤ 4 ^ n := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hpow

lemma prime_interval_large {x : ℕ} (hx : 4 ^ 9 ≤ x) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  let j := Nat.log 4 x
  let t := 2 ^ (j + 1)
  have hj : 9 ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have hx₁ : 4 ^ j ≤ x := Nat.pow_log_le_self _ (by omega)
  have hx₂ : x < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hsq : Nat.sqrt x < t := by
    apply Nat.sqrt_lt'.mpr
    rw [show t ^ 2 = 4 ^ (j + 1) by
      dsimp [t]
      rw [← pow_mul, mul_comm, pow_mul]
      rfl]
    exact hx₂
  apply prime_interval_of_exponent (b := 2 * (j + 1)) (t := t) _ hsq.le _ (by omega)
  · rw [pow_mul]
    exact hx₂.le
  · have he := (large_exponent_bound hj).trans hx₁
    change 6 * ((j + 1) * (3 * t + 1)) + 1 ≤ x at he
    convert he using 1
    ring

lemma prime_interval_from_24576 {x : ℕ} (hx : 24576 ≤ x) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  by_cases h₁ : x < 32768
  · exact prime_interval_of_exponent (b := 15) (t := 181) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 182 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₂ : x < 49152
  · exact prime_interval_of_exponent (b := 16) (t := 221) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 222 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₃ : x < 65536
  · exact prime_interval_of_exponent (b := 16) (t := 255) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 256 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₄ : x < 131072
  · exact prime_interval_of_exponent (b := 17) (t := 362) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 363 ^ 2 by omega); omega) (by omega) (by omega)
  by_cases h₅ : x < 262144
  · exact prime_interval_of_exponent (b := 18) (t := 511) (by omega)
      (by have h := Nat.sqrt_lt'.mpr (show x < 512 ^ 2 by omega); omega) (by omega) (by omega)
  exact prime_interval_large (by omega)

/-- A bounded trial division test for the finite prime counts. -/
def noDivisor (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if x % d = 0 then false else noDivisor x k (d + 1)

lemma noDivisor_correct (x k d : ℕ) :
    noDivisor x k d = true ↔ ∀ i, d ≤ i → i < d + k → ¬ i ∣ x := by
  induction k generalizing d with
  | zero => simp [noDivisor]; omega
  | succ k ih =>
    constructor
    · intro h i hdi hik
      by_cases hd : x % d = 0
      · simp [noDivisor, hd] at h
      by_cases he : i = d
      · subst i
        exact fun hh => hd (Nat.dvd_iff_mod_eq_zero.mp hh)
      · exact (ih (d + 1)).mp (by simpa [noDivisor, hd] using h) i (by omega) (by omega)
    · intro h
      have hd : x % d ≠ 0 := fun he => h d le_rfl (by omega) (Nat.dvd_iff_mod_eq_zero.mpr he)
      simp only [noDivisor, if_neg hd]
      exact (ih (d + 1)).mpr (fun i hi hj => h i (by omega) (by omega))

def primeTest (x : ℕ) : Bool := decide (2 ≤ x) && noDivisor x (Nat.sqrt x - 1) 2

lemma primeTest_correct (x : ℕ) : primeTest x = true ↔ x.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_correct, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, fun i hi hj => ht i hi (by omega)⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, fun i hi hj => ht i hi (by omega)⟩


private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

set_option maxRecDepth 10000 in
private lemma smallPrimes_correct : smallPrimes = (List.range 600).filter primeTest := by
  decide +kernel

private def smallPi (x : ℕ) : ℕ := smallPrimes.countP (fun p => decide (p ≤ x))

private lemma smallPi_correct {x : ℕ} (hx : x < 600) : smallPi x = π x := by
  rw [smallPi, smallPrimes_correct, List.countP_eq_length_filter, List.filter_filter]
  rw [show 600 = (x + 1) + (600 - (x + 1)) by omega, List.range_add, List.filter_append]
  have hm : ((List.range (600 - (x + 1))).map (fun i => x + 1 + i)).filter
      (fun a => decide (a ≤ x) && primeTest a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    simp [show ¬ x + 1 + i ≤ x by omega]
  rw [hm, List.append_nil]
  change _ = (List.range (x + 1)).countP (fun p => decide p.Prime)
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have hpx : p ≤ x := by have := List.mem_range.mp hp; omega
  simp only [hpx, decide_true, Bool.true_and]
  exact Bool.eq_iff_iff.mpr (by simp [primeTest_correct])

private def exceptions : List ℕ := [4, 6, 8, 9, 10, 12, 14, 15, 16, 21, 25, 35, 49]

private def arithmeticCheck (x : ℕ) : Bool :=
  decide (x < 2 ∨ x ∈ exceptions) || primeTest x ||
    decide (smallPi (x / x.minFac) + (2 * x.minFac - 1) ≤ smallPi x)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma checkedArithmetic : (List.range 600).all arithmeticCheck = true := by decide +kernel

private lemma arithmeticCheck_small {x : ℕ} (hx : x < 600) : arithmeticCheck x = true :=
  List.all_eq_true.mp checkedArithmetic x (List.mem_range.mpr hx)

private lemma composite_count_small {x : ℕ} (hx : 2 ≤ x) (h : x < 600)
    (hnp : ¬ x.Prime) (he : x ∉ exceptions) :
    π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x := by
  have hc := arithmeticCheck_small h
  have hy : x / x.minFac < 600 := (Nat.div_le_self _ _).trans_lt h
  simpa [arithmeticCheck, hx.not_gt, he, hnp, primeTest_correct,
    smallPi_correct h, smallPi_correct hy] using hc

private lemma smallPrimes_sorted : smallPrimes.Pairwise (· ≤ ·) := by decide +kernel

private def noPrimeDivisor (x : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if x < p ^ 2 then true else if x % p = 0 then false else noPrimeDivisor x ps

private lemma noPrimeDivisor_correct (x : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· ≤ ·)) :
    noPrimeDivisor x ps = true ↔ ∀ p ∈ ps, p ≤ Nat.sqrt x → ¬ p ∣ x := by
  induction ps with
  | nil => simp [noPrimeDivisor]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    specialize ih hs.2
    by_cases hp : x < p ^ 2
    · simp only [noPrimeDivisor, if_pos hp, true_iff]
      intro q hq hqx
      have hpq : p ≤ q := by
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact hs.1 q hq'
      exact (Nat.not_le_of_lt ((Nat.sqrt_lt'.mpr hp).trans_le hpq) hqx).elim
    · have hpx : p ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by simpa [pow_two] using le_of_not_gt hp)
      by_cases hd : x % p = 0
      · simp only [noPrimeDivisor, if_neg hp, if_pos hd, Bool.false_eq_true, false_iff]
        exact fun h => h p List.mem_cons_self hpx (Nat.dvd_iff_mod_eq_zero.mpr hd)
      · rw [noPrimeDivisor, if_neg hp, if_neg hd, ih]
        constructor
        · intro h q hq hqx
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact fun hdiv => hd (Nat.dvd_iff_mod_eq_zero.mp hdiv)
          · exact h q hq' hqx
        · intro h q hq
          exact h q (List.mem_cons_of_mem _ hq)

private def boundedPrimeTest (x : ℕ) : Bool := decide (2 ≤ x) && noPrimeDivisor x smallPrimes

private lemma boundedPrimeTest_correct {x : ℕ} (hx : x < 262144) :
    boundedPrimeTest x = true ↔ x.Prime := by
  rw [boundedPrimeTest, Bool.and_eq_true, decide_eq_true_eq,
    noPrimeDivisor_correct x smallPrimes smallPrimes_sorted]
  constructor
  · rintro ⟨h₂, h⟩
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs : x.minFac ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hn)
    have hl : Nat.sqrt x < 512 := Nat.sqrt_lt'.mpr (by omega)
    have hm : x.minFac ∈ smallPrimes := by
      rw [smallPrimes_correct, List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), (primeTest_correct _).mpr hp⟩
    exact h _ hm hs (Nat.minFac_dvd x)
  · intro h
    exact ⟨h.two_le, fun p hp hpx =>
      (Nat.prime_def_le_sqrt.mp h).2 p
        (by rw [smallPrimes_correct, List.mem_filter] at hp
            exact ((primeTest_correct _).mp hp.2).two_le) hpx⟩

private def packedGaps : List ℕ :=
  ((List.scanl (fun a _ => a >>> 5) 24353776972329355636428742145681591321872044934567074288835395034163857013570118152255448603046256355548253243645710659796932023228723877456105147005791457925218748891175296601119555021717065677120806922651341534945765972265679208275421756942904776960472609911941058880847607499902138404623128861801270923673499443941811600229412756372320758316718228290519368890517639427525027928441018863542614074623845491056649912510074358580786731362330071028482341577798753965312392237214810254839773715410169637256597418974456632815538107696272331071273579318707652831808930853889149134087868570285890077460129190870628541886485402152445210124178269973095338020451369431947675111026714829231865495452723674682873484185294750829001380273510254232981422396633821504462058277293452158600179766577261206221667586019365384831334386130978928243758730167678574761569910512328537702025557726538649380299120250283691083676545580492068722835283839645813163127977660890800631315612251651519660205046236684642939264549159604373972027383636491730368594792144576506891122443769649439569819576411407547311425982378850793669697166262353627202164368078941083741952824910537708867926764137946448124779387793635560770091237135265044713755544789906603343957008254282884636559491124727484576249771639109029080986533244326294740893960530899860733034635360943159422483222343226015606814185046183231070273048812077877201496480781667532558685741977889670452403060210088363513768763978077998711579729531429328372752256602845897047908131224791924438973660261012436642838677970175668828271929369781295244171627602484601166933344929392744935273499986123790577332024196561573558291456095551924042018007369500638369048431990333593377959500256092004570105849517589723605619117392138341336421275295794426441257824154009567824566527217487741000604888283381453056569000800543459578895050904606809478789665485885296392290983021828710361133042932545724978164525406967366772251316651089899127784460491665682021261619612237986806299032737345352440528654428296573533478667973650304969150332772921004231014346160638751865561075738430762560000421355941478961303802736857194100929511961213752936114519382535329088747253075244690080508837382587034425447066689632911757389893181547323244065043563532576834631715308387342460070166315183005485145103016996619631864030374171981623892678383080819979650319600587619880947693740577065400822524944107458145802808848690821579760984516181125254779322201034835648113931416851280122193650651512997556909959925538589639091368155030979010602331948664744908213903861679325656883198927230244980601953630347841213399822704630670579954655790832732975548971225644578415739481190181590820052485090685217297785305774776473517503492357690373630839663043206814734509568835695747129227080014303471370077495108101029223763902110456740075104950059115267945167255844242065526317675114323262033781410236516788913293311191591988344309812548338362019128676464362073866887860090953125669478565193150057323552088779838315311879887556523044488776500442236852985982644716201478335997375225751123427268407103253779461384676789174714786309595516079328900607413673389819278633701353273775941195844701355036389638949351669626584391547241372447995930720683954276735017983137309818187240101868667146296327915781808397759159235019794824792098 (List.range 2190)).map (fun n => n &&& 31)).take 2190

private def primesList : List ℕ := List.scanl (fun s g => s + 2 * g) 307 packedGaps

set_option maxRecDepth 10000 in
private lemma primesList_chain : primesList.IsChain (· < ·) := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma primesList_prime : primesList.all boundedPrimeTest = true := by decide +kernel

private lemma covers_checked_interval {x l u : ℕ} (hl : l ≤ x) (hu : x ≤ u)
    (hlu : u / 2 ≤ l) (hl' : l < 262144)
    (hk : 2 * Nat.sqrt u - 1 ≤
      (primesList.filter (fun p => decide (u / 2 < p ∧ p ≤ l))).length) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  have hsub : (primesList.filter (fun p => decide (u / 2 < p ∧ p ≤ l))).toFinset ⊆
      l.primesLE \ (u / 2).primesLE := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    obtain ⟨hps, hv⟩ := hp
    rw [decide_eq_true_eq] at hv
    have hpp := (boundedPrimeTest_correct (hv.2.trans_lt hl')).mp
      (List.all_eq_true.mp primesList_prime p hps)
    simp [Nat.mem_primesLE, hpp, hv.2, hv.1.not_ge]
  have hnod : (primesList.filter (fun p => decide (u / 2 < p ∧ p ≤ l))).Nodup :=
    (List.isChain_iff_pairwise.mp (primesList_chain.sublist
      (List.filter_sublist (p := fun p => decide (u / 2 < p ∧ p ≤ l))))).imp (fun h => h.ne)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnod,
    Finset.card_sdiff_of_subset (Nat.primesLE_mono hlu), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  have hlow : π (x / 2) ≤ π (u / 2) := Nat.monotone_primeCounting (by omega)
  have hhigh : π l ≤ π x := Nat.monotone_primeCounting hl
  have hsq := Nat.sqrt_le_sqrt hu
  have hmon : π (u / 2) ≤ π l := Nat.monotone_primeCounting hlu
  omega

private lemma count_le_iff {x j : ℕ} : π x ≤ j ↔ x < Nat.nth Nat.Prime j := by
  change Nat.count Nat.Prime (x + 1) ≤ j ↔ _
  rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.succ_le_iff]

private lemma count_prime_pos {x : ℕ} (hx : 2 ≤ x) : 1 ≤ π x := by
  have h : π 2 = 1 := by decide
  exact h.symm ▸ Nat.monotone_primeCounting hx

private lemma prime_index {x : ℕ} (hx : x.Prime) : Nat.nth Nat.Prime (π' x) = x :=
  Nat.nth_count hx

private lemma nth_one : Nat.nth Nat.Prime 1 = 3 := by
  have h : π' 3 = 1 := by decide
  exact h ▸ prime_index Nat.prime_three

private lemma earlier_power {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    2 ^ m ≤ 2 ^ n - 2 := by
  have hp := pow_four hm
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show m + 1 ≤ n by omega)
  rw [pow_succ'] at h
  omega

private lemma earlier_exponent {m n : ℕ} (hm : 2 ≤ m)
    (h : 2 ^ m - 1 ≤ 2 ^ n - 2) : m < n := by
  by_contra hh
  have hp := pow_four hm
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ m by omega)
  omega

private def PairAt (n : ℕ) : Prop :=
  a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
    a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)

private lemma small_prime_seen {n x : ℕ} (hn : 3 ≤ n) (hx : x.Prime)
    (hidx : π' x < 2 * n - 4) (ha₃ : a 3 = 3)
    (prev : ∀ m, 3 ≤ m → m < n → PairAt m) : x ∈ done n := by
  have hp := pow_four (show 2 ≤ n - 1 by omega)
  have hp' : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).2
  let j := π' x
  have hix : Nat.nth Nat.Prime j = x := prime_index hx
  by_cases hj : j < 2
  · have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with he | he
    · exact ⟨2, by omega, by omega,
        a_two.trans ((by simpa [he, Nat.nth_prime_zero_eq_two] using hix) : 2 = x)⟩
    · exact ⟨3, by omega, by omega,
        ha₃.trans ((by simpa [he, nth_one] using hix) : 3 = x)⟩
  let m := (j + 4) / 2
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hmn : m < n := by change j < 2 * n - 4 at hidx; dsimp [m]; omega
  have hp' := earlier_power (by omega : 2 ≤ m) hmn
  have hp'' := pow_four (by omega : 2 ≤ m)
  have hcases : j = 2 * m - 4 ∨ j = 2 * m - 3 := by dsimp [m]; omega
  rcases hcases with h | h
  · exact ⟨2 ^ m - 1, by omega, by omega, (prev m hm hmn).1.trans (h ▸ hix)⟩
  · exact ⟨2 ^ m, by omega, by omega, (prev m hm hmn).2.trans (h ▸ hix)⟩

private lemma later_prime_missing {n j : ℕ} (hn : 3 ≤ n) (hj : 2 * n - 4 ≤ j)
    (ha₃ : a 3 = 3) (ha₄ : a 4 = 4)
    (prev : ∀ m, 3 ≤ m → m < n → PairAt m) : Nat.nth Nat.Prime j ∉ done n := by
  intro hx
  have hp := pow_four (by omega : 2 ≤ n)
  obtain ⟨i, hi, hin, hix⟩ := (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).1 hx
  have hprime : (a i).Prime := hix ▸ Nat.prime_nth_prime j
  have hstrict (k : ℕ) := Nat.nth_lt_nth Nat.infinite_setOfPred_prime (k := k) (n := j)
  by_cases hsmall : i < 3
  · have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 1) (a_one ▸ hprime)
    · have hlt := (hstrict 0).mpr (show 0 < j by omega)
      rw [Nat.nth_prime_zero_eq_two] at hlt
      rw [a_two] at hix
      exact (ne_of_lt hlt) hix
  obtain ⟨b, hb | hb⟩ := only_boundary_prime (by omega) hprime
  · have hb₂ : 2 ≤ b := by
      by_contra h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 1 by omega)
      norm_num at hh
      omega
    by_cases he : b = 2
    · have hi₄ : i = 4 := by simpa [he] using hb
      rw [hi₄, ha₄] at hprime
      exact (by decide : ¬ Nat.Prime 4) hprime
    · have hbₙ := earlier_exponent hb₂ (show 2 ^ b - 1 ≤ 2 ^ n - 2 by omega)
      have hlt := (hstrict (2 * b - 3)).mpr (show 2 * b - 3 < j by omega)
      rw [hb, (prev b (by omega) hbₙ).2] at hix
      exact (ne_of_lt hlt) hix
  · let m := b + 1
    change i = 2 ^ m - 1 at hb
    have hm : 2 ≤ m := by
      by_contra h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 1 by omega)
      norm_num at hh
      omega
    by_cases he : m = 2
    · have hi₃ : i = 3 := by simpa [he] using hb
      have hlt := (hstrict 1).mpr (show 1 < j by omega)
      rw [hi₃, ha₃] at hix
      rw [nth_one] at hlt
      exact (ne_of_lt hlt) hix
    · have hmₙ := earlier_exponent hm (show 2 ^ m - 1 ≤ 2 ^ n - 2 by omega)
      have hlt := (hstrict (2 * m - 4)).mpr (show 2 * m - 4 < j by omega)
      rw [hb, (prev m (by omega) hmₙ).1] at hix
      exact (ne_of_lt hlt) hix

private lemma boundary_mex {i q : ℕ} (hi : 3 ≤ i) (hd : divisor (History (i - 1)) = 1)
    (hq : 0 < q) (hmiss : q ∉ History (i - 1))
    (hsmall : ∀ x, 0 < x → x < q → x ∈ History (i - 1)) : a i = q := by
  have hs : a i = next (History (i - 1)) := by
    nth_rw 1 [show i = (i - 1) + 1 by omega]
    exact a_step (by omega)
  have h := history_next_least (i - 1)
  rw [hd, ← hs] at h
  have hle := h.2 (show q ∈ candidates (History (i - 1)) 1 from ⟨hq, one_dvd _, hmiss⟩)
  exact le_antisymm hle (le_of_not_gt fun hlt => h.1.2.2 (hsmall _ h.1.1 hlt))

private lemma pair_from_coverage {n : ℕ} (hn : 3 ≤ n)
    (hm₁ : Nat.nth Nat.Prime (2 * n - 4) ∉ done n)
    (hm₂ : Nat.nth Nat.Prime (2 * n - 3) ∉ done n)
    (hc : ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
      (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n) : PairAt n := by
  let p := Nat.nth Nat.Prime (2 * n - 4)
  let q := Nat.nth Nat.Prime (2 * n - 3)
  have hpq : p < q := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp := (Nat.prime_nth_prime (2 * n - 4)).pos
  have hq := (Nat.prime_nth_prime (2 * n - 3)).pos
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpow : 8 ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hidx : 2 ^ (b + 1) - 1 - 1 = 2 ^ (b + 1) - 2 := by omega
  have hdiv₁ : divisor (History (2 ^ (b + 1) - 1 - 1)) = 1 := by
    rw [pow_succ', divisor_mirror (n := b) (i := 1) (by omega) ?_ (by simpa [pow_succ'] using
      (show 3 ≤ 2 ^ (b + 1) - 1 by omega)), a_one]
    rw [pow_succ'] at hpow
    omega
  have hfirst : a (2 ^ (b + 1) - 1) = p :=
    boundary_mex (by omega) hdiv₁ hp (by simpa only [hidx, p, done] using hm₁)
      (fun x hx hxp => by simpa only [hidx, done] using hc x hx (hxp.trans hpq) (Or.inr hxp))
  have hh : History (2 ^ (b + 1) - 1) = done (b + 1) ++ [p] := by
    have hl := history_step (show 2 ≤ 2 ^ (b + 1) - 2 by omega)
    rw [show 2 ^ (b + 1) - 2 + 1 = 2 ^ (b + 1) - 1 by omega] at hl
    have he := a_step (show 2 ≤ 2 ^ (b + 1) - 2 by omega)
    rw [show 2 ^ (b + 1) - 2 + 1 = 2 ^ (b + 1) - 1 by omega, hfirst] at he
    rw [hl, ← he]
    rfl
  have hsecond : a (2 ^ (b + 1)) = q := by
    apply boundary_mex (by omega) (divisor_power (by omega)) hq
    · rw [hh, List.mem_append, List.mem_singleton]
      exact fun h => h.elim hm₂ (ne_of_gt hpq)
    · intro x hx hlt
      rw [hh, List.mem_append, List.mem_singleton]
      by_cases hx' : x.Prime
      · have hix := prime_index hx'
        have hiq : π' x < 2 * (b + 1) - 3 :=
          (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by simpa only [hix] using hlt)
        by_cases he : π' x = 2 * (b + 1) - 4
        · right
          simpa only [he] using hix.symm
        · left
          have hip : π' x < 2 * (b + 1) - 4 := by omega
          exact hc x hx hlt (Or.inr (by rw [← hix]; exact
            (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hip))
      · exact Or.inl (hc x hx hlt (Or.inl hx'))
  exact ⟨hfirst, hsecond⟩

private lemma dyadic_pairs (exceptions : List ℕ)
    (ha₃ : a 3 = 3) (ha₄ : a 4 = 4)
    (arith : ∀ x, 2 ≤ x → ¬ x.Prime → x ∉ exceptions →
      π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x)
    (small : ∀ n x, 3 ≤ n → x ∈ exceptions → x < Nat.nth Nat.Prime (2 * n - 3) →
      x ∈ done n) :
    ∀ n, 3 ≤ n → PairAt n := by
  suffices ∀ n, 3 ≤ n → PairAt n ∧
    ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
      (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n by
    exact fun n hn => (this n hn).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have prev : ∀ m, 3 ≤ m → m < n → PairAt m := fun m hm hn' => (ih m hn' hm).1
    have hc : ∀ x, 0 < x → x < Nat.nth Nat.Prime (2 * n - 3) →
        (¬ x.Prime ∨ x < Nat.nth Nat.Prime (2 * n - 4)) → x ∈ done n := by
      intro x hx hq hp
      by_cases hx₁ : x = 1
      · subst x
        have hpow := pow_four (by omega : 2 ≤ n)
        exact history_mono (by omega : 2 ≤ 2 ^ n - 2) (by decide : 1 ∈ History 2)
      by_cases hprime : x.Prime
      · exact small_prime_seen hn hprime (by
          have hh := hp.resolve_left (not_not_intro hprime)
          exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by
            simpa only [prime_index hprime] using hh)) ha₃ prev
      by_cases hex : x ∈ exceptions
      · exact small n x hn hex hq
      let p := x.minFac
      let y := x / p
      have hpp : p.Prime := Nat.minFac_prime (by omega)
      have h₂p := hpp.two_le
      have hy : 2 ≤ y := h₂p.trans (Nat.minFac_le_div hx hprime)
      have hmul : y * p = x := Nat.div_mul_cancel (Nat.minFac_dvd x)
      have hcount : π y + (2 * p - 1) ≤ π x := arith x (by omega) hprime hex
      have hix : π x ≤ 2 * n - 3 := count_le_iff.mpr hq
      have hiy := count_prime_pos hy
      let m := n - (p - 1)
      have hm : 3 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hym : y < Nat.nth Nat.Prime (2 * m - 4) := count_le_iff.mp (by dsimp [m]; omega)
      have hyq : y < Nat.nth Nat.Prime (2 * m - 3) :=
        hym.trans ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega))
      have hmem := (ih m hmn hm).2 y (by omega) hyq (Or.inr hym)
      have hround := multiples_by_round (by omega) hy hmem (p - 1) p (by omega) (by omega)
      rwa [hmul, show m + (p - 1) = n by dsimp [m]; omega] at hround
    refine ⟨pair_from_coverage hn ?_ ?_ hc, hc⟩
    · exact later_prime_missing hn le_rfl ha₃ ha₄ prev
    · exact later_prime_missing hn (by omega) ha₃ ha₄ prev

/-- Validate a finite trace by checking the least-multiple condition at each step. -/
private def checkStep (L : List ℕ) (x : ℕ) : Bool :=
  let d := divisor L
  decide (0 < x ∧ d ∣ x ∧ x ∉ L) &&
    (List.range (x / d + 1)).all (fun i => decide (0 < i → d * i < x → d * i ∈ L))

private def checkTrace (L : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => checkStep L x && checkTrace (L ++ [x]) xs

private lemma checkStep_correct {j x : ℕ} (h : checkStep (terms j) x = true) :
    next (terms j) = x := by
  have hd : 0 < divisor (terms j) := by
    rcases divisor_cases (terms j) with h' | h'
    · omega
    · exact terms_pos _ _ h'
  have hnext : IsLeast (candidates (terms j) (divisor (terms j))) (next (terms j)) := by
    exact next_least _ hd
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  apply le_antisymm (hnext.2 h.1)
  by_contra hlt
  obtain ⟨i, hi⟩ := hnext.1.2.1
  have hip : 0 < i := by
    by_contra hh
    have hzero : i = 0 := by omega
    have := hnext.1.1
    simp [hi, hzero] at this
  have hix : divisor (terms j) * i < x := by omega
  have hdiv : i ≤ x / divisor (terms j) :=
    (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hix.le)
  exact hnext.1.2.2 (hi.symm ▸ h.2 i (by omega) hip hix)

private lemma checkTrace_correct (xs : List ℕ) (j : ℕ) (h : checkTrace (terms j) xs = true) :
    terms (j + xs.length) = terms j ++ xs := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    simp only [checkTrace, Bool.and_eq_true] at h
    have hs : terms (j + 1) = terms j ++ [x] := by
      rw [terms, checkStep_correct h.1]
    rw [List.length_cons, show j + (xs.length + 1) = j + 1 + xs.length by omega,
      ih (j + 1) (hs.symm ▸ h.2), hs, List.append_assoc]
    rfl

private def traceTail : List ℕ := [3, 4, 6, 8, 5, 7, 10, 16, 12, 20, 9, 14, 11, 13, 22, 28,
  18, 40, 24, 32, 30, 21, 15, 48, 36, 44, 27, 26, 17, 19, 34, 52,
  54, 88, 72, 96, 45, 42, 60, 64, 120, 80, 90, 56, 66, 39, 33, 70,
  63, 100, 84, 112, 50, 35, 25, 104, 78, 68, 51, 38, 23, 29, 46, 76,
  102, 136, 156, 208, 75, 105, 150, 224, 168, 200, 126, 140, 99, 117, 132, 280,
  180, 160, 240, 128, 300, 210, 135, 192, 144, 176, 108, 260, 170, 57, 85, 130,
  81, 220, 216, 288, 165, 147, 270, 256, 264, 320, 162, 196, 110, 65, 55, 98,
  153, 340, 204, 272, 190, 49, 95, 152, 114, 92, 69, 58]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma checkedTrace : checkTrace [1, 2] traceTail = true := by decide +kernel

private def traceList : List ℕ := [1, 2] ++ traceTail

private lemma traceList_correct : History 126 = traceList :=
  checkTrace_correct traceTail 0 checkedTrace

private lemma trace_a_three : a 3 = 3 := by
  rw [← history_getD (by decide) (n := 126) (by decide) (by decide), traceList_correct]
  decide

private lemma trace_a_four : a 4 = 4 := by
  rw [← history_getD (by decide) (n := 126) (by decide) (by decide), traceList_correct]
  decide

private def exceptionPosition (x : ℕ) : Bool :=
  let i := traceList.idxOf x + 1
  decide (x < 600 ∧ i ≤ 126 ∧ i ≤ 2 ^ ((smallPi x + 4) / 2) - 2 ∧
    traceList.getD (i - 1) 0 = x)

set_option maxRecDepth 10000 in
private lemma exceptionPositions_checked : exceptions.all exceptionPosition = true := by
  decide +kernel

private lemma small_composite_seen (n x : ℕ) (hn : 3 ≤ n) (he : x ∈ exceptions)
    (hx : x < Nat.nth Nat.Prime (2 * n - 3)) : x ∈ done n := by
  let i := traceList.idxOf x + 1
  have hi : 0 < i := by dsimp [i]; omega
  have hc := List.all_eq_true.mp exceptionPositions_checked x he
  change decide (x < 600 ∧ i ≤ 126 ∧ i ≤ 2 ^ ((smallPi x + 4) / 2) - 2 ∧
    traceList.getD (i - 1) 0 = x) = true at hc
  obtain ⟨hxs, hi₁, hi₂, hget⟩ := of_decide_eq_true hc
  have hnx : π x ≤ 2 * n - 3 := count_le_iff.mpr hx
  rw [smallPi_correct hxs] at hi₂
  have hexp : (π x + 4) / 2 ≤ n := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have hpow' := pow_four (show 2 ≤ n by omega)
  refine (mem_history_iff (by omega : 2 ≤ 2 ^ n - 2)).2 ⟨i, hi, by omega, ?_⟩
  rwa [← history_getD hi (n := 126) (by decide) hi₁, traceList_correct]

/- Each list supplies distinct primes in the common interval `(u / 2, l]`. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma prime_interval_finite {x : ℕ} (hx : 600 ≤ x) (hx' : x < 24576) :
    π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
  by_cases h1 : x ≤ 613
  · exact covers_checked_interval (l := 600) (u := 613) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h2 : x ≤ 624
  · exact covers_checked_interval (l := 614) (u := 624) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h3 : x ≤ 633
  · exact covers_checked_interval (l := 625) (u := 633) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h4 : x ≤ 661
  · exact covers_checked_interval (l := 634) (u := 661) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h5 : x ≤ 705
  · exact covers_checked_interval (l := 662) (u := 705) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h6 : x ≤ 745
  · exact covers_checked_interval (l := 706) (u := 745) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h7 : x ≤ 793
  · exact covers_checked_interval (l := 746) (u := 793) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h8 : x ≤ 841
  · exact covers_checked_interval (l := 794) (u := 841) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h9 : x ≤ 913
  · exact covers_checked_interval (l := 842) (u := 913) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h10 : x ≤ 1005
  · exact covers_checked_interval (l := 914) (u := 1005) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h11 : x ≤ 1137
  · exact covers_checked_interval (l := 1006) (u := 1137) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h12 : x ≤ 1305
  · exact covers_checked_interval (l := 1138) (u := 1305) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h13 : x ≤ 1545
  · exact covers_checked_interval (l := 1306) (u := 1545) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h14 : x ≤ 1873
  · exact covers_checked_interval (l := 1546) (u := 1873) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h15 : x ≤ 2341
  · exact covers_checked_interval (l := 1874) (u := 2341) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h16 : x ≤ 3024
  · exact covers_checked_interval (l := 2342) (u := 3024) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h17 : x ≤ 4095
  · exact covers_checked_interval (l := 3025) (u := 4095) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h18 : x ≤ 5721
  · exact covers_checked_interval (l := 4096) (u := 5721) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h19 : x ≤ 8317
  · exact covers_checked_interval (l := 5722) (u := 8317) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h20 : x ≤ 12633
  · exact covers_checked_interval (l := 8318) (u := 12633) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  by_cases h21 : x ≤ 19933
  · exact covers_checked_interval (l := 12634) (u := 19933) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
  exact covers_checked_interval (l := 19934) (u := 24575) (by omega) (by omega) (by omega) (by omega) (by decide +kernel)
private lemma composite_count (x : ℕ) (hx : 2 ≤ x) (hp : ¬ x.Prime)
    (he : x ∉ exceptions) : π (x / x.minFac) + (2 * x.minFac - 1) ≤ π x := by
  by_cases hsmall : x < 600
  · exact composite_count_small hx hsmall hp he
  have hinterval : π (x / 2) + (2 * Nat.sqrt x - 1) ≤ π x := by
    by_cases hlarge : 24576 ≤ x
    · exact prime_interval_from_24576 hlarge
    · exact prime_interval_finite (by omega) (by omega)
  have hfac := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have h₁ : π (x / x.minFac) ≤ π (x / 2) :=
    Nat.monotone_primeCounting (Nat.div_le_div_left hfac (by decide))
  have h₂ : x.minFac ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hp)
  omega

lemma complete_proof :
    (∀ n : ℕ, n ≠ 0 → n ≠ 2 → (a (2 ^ n)).Prime) ∧
    (∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) := by
  have hpairs := dyadic_pairs exceptions trace_a_three trace_a_four composite_count small_composite_seen
  refine ⟨?_, hpairs⟩
  intro n h₀ h₂
  by_cases h₁ : n = 1
  · subst n
    exact a_two ▸ Nat.prime_two
  · rw [(hpairs n (by omega)).2]
    exact Nat.prime_nth_prime _
end Proof_S_oeis_a109852

open Set

theorem union_prime (a : ℕ → ℕ)
    (h1 : a 1 = 1) (h2 : a 2 = 2) (h3 : a 3 = 3) (h4 : a 4 = 4)
    (hpair : ∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) :
    ({m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a (2 ^ n - 1) = m} ∪
      {m : ℕ | ∃ n : ℕ, a (2 ^ n) = m}) =
        {m : ℕ | m = 1 ∨ m = 4 ∨ m.Prime} := by
  ext m
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, h⟩)
    · by_cases hs : n < 3
      · interval_cases n <;> norm_num at hn h ⊢ <;> simp_all [Nat.prime_three]
      · right; right; rw [← h, (hpair n (by omega)).1]; exact Nat.prime_nth_prime _
    · by_cases hs : n < 3
      · interval_cases n <;> norm_num at h ⊢ <;> simp_all [Nat.prime_two]
      · right; right; rw [← h, (hpair n (by omega)).2]; exact Nat.prime_nth_prime _
  · rintro (rfl | rfl | hp)
    · right; exact ⟨0, by simpa using h1⟩
    · right; exact ⟨2, by simpa using h4⟩
    · by_cases hp2 : m = 2
      · subst m; right; exact ⟨1, by simpa using h2⟩
      by_cases hp3 : m = 3
      · subst m; left; exact ⟨2, by norm_num [h3]⟩
      have hcount2 : Nat.count Nat.Prime 2 = 0 := by decide
      have hcount3 : Nat.count Nat.Prime 3 = 1 := by decide
      have hzero : Nat.nth Nat.Prime 0 = 2 := by simpa [hcount2] using (Nat.nth_count Nat.prime_two)
      have hone : Nat.nth Nat.Prime 1 = 3 := by simpa [hcount3] using (Nat.nth_count Nat.prime_three)
      let j := Nat.count Nat.Prime m
      have hj : 2 ≤ j := by
        by_contra h; have hsmall : j = 0 ∨ j = 1 := by omega
        rcases hsmall with h | h
        · exact hp2 (by simpa [j,h,hzero] using (Nat.nth_count hp).symm)
        · exact hp3 (by simpa [j,h,hone] using (Nat.nth_count hp).symm)
      rcases Nat.mod_two_eq_zero_or_one j with he | ho
      · left; let n := j / 2 + 2
        have hn : 3 ≤ n := by dsimp [n]; omega
        refine ⟨n, by omega, ?_⟩
        rw [(hpair n hn).1]
        have : 2 * n - 4 = j := by dsimp [n]; omega
        rw [this]; exact Nat.nth_count hp
      · right; let n := j / 2 + 2
        have hn : 3 ≤ n := by dsimp [n]; omega
        refine ⟨n, ?_⟩
        rw [(hpair n hn).2]
        have : 2 * n - 3 = j := by dsimp [n]; omega
        rw [this]; exact Nat.nth_count hp

open OMA.S_oeis_a109853

theorem target_unique (a b : ℕ → ℕ) (ha : IsA109852 a) (hb : IsA109852 b) :
    ∀ i, 1 ≤ i → a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h1 : i = 1
    · subst i; exact ha.1.trans hb.1.symm
    have hi2 : 2 ≤ i := by omega
    let n := Nat.log 2 i
    have hn : 1 ≤ n := by
      dsimp [n]
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      simpa using hi2
    let p := 2 ^ n
    have hp : p ≤ i := Nat.pow_log_le_self 2 (by omega)
    have hupper : i < p + p := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
      dsimp [p, n]
      simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using h
    have hprev : ∀ j, 1 ≤ j → j < i → a j = b j := by
      intro j hj hji
      exact ih j hji hj
    by_cases hpi : i = p
    · have hs : {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j < p → a j ≠ m} =
        {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j < p → b j ≠ m} := by
        ext m; simp only [Set.mem_setOf_eq]
        have he : (∀ j : ℕ, 1 ≤ j → j < p → a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < p → b j ≠ m) := by
          apply forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjp => ?_
          rw [hprev j hj (by omega)]
        exact and_congr_right (fun _ => he)
      have hA := (ha.2 n hn).1
      have hB := (hb.2 n hn).1
      change IsLeast _ (a p) at hA
      change IsLeast _ (b p) at hB
      rw [hs] at hA
      rw [hpi]
      exact IsLeast.unique hA hB
    · let k := i - p
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkp : k < p := by dsimp [k]; omega
      have heq : p + k = i := by dsimp [k]; omega
      have hmirror : 1 ≤ p - k ∧ p - k < i := by omega
      have hs : {m : ℕ | 0 < m ∧ a (p - k) ∣ m ∧ ∀ j : ℕ, 1 ≤ j → j < p + k → a j ≠ m} =
        {m : ℕ | 0 < m ∧ b (p - k) ∣ m ∧ ∀ j : ℕ, 1 ≤ j → j < p + k → b j ≠ m} := by
        ext m; simp only [Set.mem_setOf_eq]
        rw [hprev (p-k) hmirror.1 hmirror.2]
        have he : (∀ j : ℕ, 1 ≤ j → j < p+k → a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < p+k → b j ≠ m) := by
          apply forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjp => ?_
          rw [hprev j hj (by omega)]
        exact and_congr_right (fun _ => and_congr_right (fun _ => he))
      have hA := (ha.2 n hn).2 k hk hkp
      have hB := (hb.2 n hn).2 k hk hkp
      change IsLeast _ (a (p+k)) at hA
      change IsLeast _ (b (p+k)) at hB
      rw [hs] at hA
      rw [← heq]
      exact IsLeast.unique hA hB

open OMA.S_oeis_a109852 Proof_S_oeis_a109852

theorem source_least {N d : ℕ} (hN : 3 ≤ N) (hd : divisor (History (N-1)) = d) :
    IsLeast {m : ℕ | 0 < m ∧ d ∣ m ∧ ∀ j, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m} (OMA.S_oeis_a109852.a N) := by
  have hs := history_next_least (N-1)
  rw [hd] at hs
  have ha : OMA.S_oeis_a109852.a N = next (History (N-1)) := by
    nth_rw 1 [show N = (N-1)+1 by omega]
    exact a_step (by omega)
  rw [ha]
  have he : candidates (History (N-1)) d =
      {m : ℕ | 0 < m ∧ d ∣ m ∧ ∀ j, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m} := by
    ext m
    simp only [candidates, Set.mem_setOf_eq, mem_history_iff (show 2 ≤ N-1 by omega)]
    simp only [not_exists, not_and]
    have hall : (∀ j : ℕ, 0 < j → j ≤ N-1 → OMA.S_oeis_a109852.a j ≠ m) ↔ (∀ j : ℕ, 1 ≤ j → j < N → OMA.S_oeis_a109852.a j ≠ m) := by
      constructor <;> intro h j hj hjN <;> exact h j (by omega) (by omega)
    exact and_congr_right (fun _ => and_congr_right (fun _ => hall))
  rwa [← he]

theorem source_is : OMA.S_oeis_a109853.IsA109852 OMA.S_oeis_a109852.a := by
  refine ⟨a_one, ?_⟩
  intro n hn
  have hp : 2 ≤ 2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  constructor
  · by_cases h : n = 1
    · subst n
      simp only [pow_one, a_two, Set.mem_setOf_eq]
      constructor
      · constructor
        · decide
        · intro j hj hj2
          have : j = 1 := by omega
          subst j
          rw [a_one]
          decide
      · intro m hm
        have hmpos : 0 < m := hm.1
        have := hm.2 1 (by decide) (by decide)
        rw [a_one] at this
        change 2 ≤ m
        omega
    · have hp3 : 3 ≤ 2^n := by
        have hh : 4 ≤ 2^n := by
          have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
          simpa using ht
        omega
      have hs := source_least (N := 2^n) (d := 1) hp3 (divisor_power hp3)
      simpa using hs
  · intro k hk hkp
    have hN : 3 ≤ 2^n + k := by omega
    have hm : 0 < 2^n-k := by omega
    have hmi : 2^n-k < 2^n := by omega
    have hd0 := divisor_mirror (n := n) hm hmi (by omega : 3 ≤ 2 * 2^n - (2^n-k))
    have hd : divisor (History (2^n+k-1)) = OMA.S_oeis_a109852.a (2^n-k) := by
      convert hd0 using 1 <;> congr 2 <;> omega
    exact source_least hN hd

theorem OMA.solution : type_of% @OMA.S_oeis_a109853.main := by
  intro a ha
  have he : ∀ n : ℕ, 1 ≤ n → a n = OMA.S_oeis_a109852.a n :=
    target_unique a OMA.S_oeis_a109852.a ha source_is
  have hpairs : ∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧
      a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3) := by
    intro n hn
    have hp : 2 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega)
    rw [he (2 ^ n - 1) (by omega), he (2 ^ n) (by omega)]
    exact Proof_S_oeis_a109852.complete_proof.2 n hn
  refine ⟨?_, ?_, ?_⟩
  · intro n hn0 hn2
    rw [he (2 ^ n) (Nat.two_pow_pos n)]
    exact Proof_S_oeis_a109852.complete_proof.1 n hn0 hn2
  · intro n hn
    exact (hpairs n (by omega)).2
  · apply union_prime a
    · rw [he 1 (by decide)]; exact Proof_S_oeis_a109852.a_one
    · rw [he 2 (by decide)]; exact Proof_S_oeis_a109852.a_two
    · rw [he 3 (by decide)]; exact Proof_S_oeis_a109852.trace_a_three
    · rw [he 4 (by decide)]; exact Proof_S_oeis_a109852.trace_a_four
    · exact hpairs
