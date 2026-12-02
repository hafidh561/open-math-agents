import OMAStatements.S_oeis_a265108

namespace OMA.A265108Proof

open OMA.S_oeis_a265108
open Filter
open scoped Topology

private def S (k : ℕ) : ℕ := (step^[k] (0, 1)).2

private lemma z00 (k : ℕ) : step^[k] (0, 1) = (b k, S k) :=
  Prod.ext rfl rfl

private lemma z01 : b 0 = 0 := rfl

private lemma z02 : S 0 = 1 := rfl

private lemma z03 (k : ℕ) : b (k + 1) = b k + S k := by
  rw [b, Function.iterate_succ_apply', z00]
  rfl

private lemma z04 (k : ℕ) : S (k + 1) = S k + (Nat.log 10 (b (k + 1)) + 1) := by
  rw [S, Function.iterate_succ_apply', z00, z03]
  rfl

private lemma z05 : ∀ k : ℕ, k + 1 ≤ S k
  | 0 => by simp [z02]
  | k + 1 => by
    have ih := z05 k
    rw [z04]
    omega

private lemma z06 (k : ℕ) : 0 < S k := by
  have := z05 k
  omega

private lemma z07 : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [z03]
  have := z06 k
  omega

private lemma z08 : ∀ k : ℕ, k ^ 2 ≤ 2 * b k
  | 0 => by simp [z01]
  | k + 1 => by
    have ih := z08 k
    have hs := z05 k
    rw [z03]
    nlinarith

private lemma z09 (k : ℕ) : k ≤ b k := by
  have h := z08 k
  rcases k with _ | k
  · simp
  · nlinarith

private noncomputable def K (n : ℕ) : ℕ :=
  Nat.find (⟨10 ^ n, z09 (10 ^ n)⟩ : ∃ k, 10 ^ n ≤ b k)

private lemma z10 (n : ℕ) : 10 ^ n ≤ b (K n) :=
  Nat.find_spec (⟨10 ^ n, z09 (10 ^ n)⟩ : ∃ k, 10 ^ n ≤ b k)

private lemma z11 (n k : ℕ) : b k < 10 ^ n ↔ k < K n := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact absurd (le_trans (z10 n) (z07.monotone hle)) (not_le_of_gt h)
  · intro h
    exact lt_of_not_ge (Nat.find_min (⟨10 ^ n, z09 (10 ^ n)⟩ : ∃ j, 10 ^ n ≤ b j) h)

private lemma z12 (n k : ℕ) : 10 ^ n ≤ b k ↔ K n ≤ k := by
  rw [← not_lt, z11, not_lt]

private lemma z13 (n : ℕ) : 0 < K n := by
  rw [← z11, z01]
  positivity

private lemma z14 {n k : ℕ} (hn : 1 ≤ n) (hk : k < K n) :
    Nat.log 10 (b k) + 1 ≤ n := by
  have hlt : b k < 10 ^ n := (z11 n k).mpr hk
  by_cases hb0 : b k = 0
  · simp [hb0, hn]
  · have hlog : Nat.log 10 (b k) < n :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hb0).mpr hlt
    omega

private lemma z15 {n k : ℕ} (hn : 2 ≤ n)
    (h1 : K (n - 1) ≤ k) (h2 : k < K n) : Nat.log 10 (b k) + 1 = n := by
  have hlo : 10 ^ (n - 1) ≤ b k := (z12 (n - 1) k).mpr h1
  have hhi : b k < 10 ^ n := (z11 n k).mpr h2
  have hb0 : b k ≠ 0 := by
    have hp : 0 < 10 ^ (n - 1) := by positivity
    omega
  have hlog1 : n - 1 ≤ Nat.log 10 (b k) :=
    Nat.le_log_of_pow_le (by decide : 1 < 10) hlo
  have hlog2 : Nat.log 10 (b k) < n :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hb0).mpr hhi
  omega

private lemma z16 {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, k < K n → S k ≤ (k + 1) * n
  | 0, _ => by
    rw [z02]
    nlinarith
  | k + 1, hk => by
    have ih := z16 hn k (Nat.lt_of_succ_lt hk)
    have hd := z14 hn hk
    rw [z04]
    nlinarith

private lemma z17 {n : ℕ} (hn : 1 ≤ n) : (K n) ^ 2 < 5 * 10 ^ n := by
  have hK : 0 < K n := z13 n
  set m := K n - 1
  have hm_succ : K n = m + 1 := by omega
  have hm_lt : m < K n := by omega
  have hbm : b m < 10 ^ n := (z11 n m).mpr hm_lt
  have hsq : m ^ 2 ≤ 2 * b m := z08 m
  have h10 : 10 ≤ 10 ^ n := Nat.le_self_pow (by omega) 10
  rw [hm_succ]
  nlinarith

private lemma z18 : ∀ n : ℕ, 1 ≤ n → 5 * n ^ 2 < 81 * 10 ^ n
  | 0, hn => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := z18 (n + 1) (by omega)
    have hsq : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have hpow : 10 ^ (n + 2) = 10 * 10 ^ (n + 1) := by ring
    omega

private lemma z19 {n : ℕ} (hn : 1 ≤ n) : K n * n < 9 * 10 ^ n := by
  have h1 : (K n) ^ 2 < 5 * 10 ^ n := z17 hn
  have h2 : 5 * n ^ 2 < 81 * 10 ^ n := z18 n hn
  have hsq : (K n * n) ^ 2 < (9 * 10 ^ n) ^ 2 := by
    calc
      (K n * n) ^ 2 = (K n) ^ 2 * n ^ 2 := by ring
      _ ≤ (5 * 10 ^ n) * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (le_of_lt h1)
      _ = (5 * n ^ 2) * 10 ^ n := by ring
      _ < (81 * 10 ^ n) * 10 ^ n := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (9 * 10 ^ n) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma z20 {n : ℕ} (hn : 1 ≤ n) : b (K n) < 10 ^ (n + 1) := by
  have hK : 0 < K n := z13 n
  set m := K n - 1
  have hm_succ : K n = m + 1 := by omega
  have hm_lt : m < K n := by omega
  have hbm : b m < 10 ^ n := (z11 n m).mpr hm_lt
  have hSm : S m ≤ K n * n := by
    have h := z16 hn m hm_lt
    rwa [← hm_succ] at h
  have hKn : K n * n < 9 * 10 ^ n := z19 hn
  have hpow : 10 ^ (n + 1) = 10 ^ n + 9 * 10 ^ n := by ring
  rw [hm_succ, z03, hpow]
  omega

private lemma z21 {n : ℕ} (hn : 1 ≤ n) : K n < K (n + 1) := by
  rw [← z11]
  exact z20 hn

private lemma z22 {n : ℕ} (hn : 2 ≤ n) : a n = K n - K (n - 1) := by
  have hset : {k : ℕ | Nat.log 10 (b k) + 1 = n} = Set.Ico (K (n - 1)) (K n) := by
    ext k
    simp only [Set.mem_Ico]
    constructor
    · intro h
      change Nat.log 10 (b k) + 1 = n at h
      by_cases hb0 : b k = 0
      · simp [hb0] at h
        omega
      · have hlo : 10 ^ (n - 1) ≤ b k := by
          have hlog : Nat.log 10 (b k) = n - 1 := by omega
          rw [← hlog]
          exact Nat.pow_log_le_self 10 hb0
        have hhi : b k < 10 ^ n := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (b k)
          rwa [Nat.succ_eq_add_one, h] at this
        exact ⟨(z12 (n - 1) k).mp hlo, (z11 n k).mp hhi⟩
    · rintro ⟨h1, h2⟩
      exact z15 hn h1 h2
  rw [a, hset, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]

private lemma z23 {n : ℕ} (hn : 2 ≤ n) : 0 < a n := by
  rw [z22 hn]
  have hlt := z21 (show 1 ≤ n - 1 by omega)
  rw [show n - 1 + 1 = n by omega] at hlt
  omega

private lemma z24 {n : ℕ} (hn : 2 ≤ n) : a n ≤ K n := by
  rw [z22 hn]
  omega

private lemma z25 {n : ℕ} (hn : 2 ≤ n) : K (n - 1) + a n = K n := by
  rw [z22 hn]
  have hlt := z21 (show 1 ≤ n - 1 by omega)
  rw [show n - 1 + 1 = n by omega] at hlt
  omega

private lemma z26 {n : ℕ} (hn : 2 ≤ n) :
    ∀ i : ℕ, i < a n → S (K (n - 1) + i) = S (K (n - 1)) + i * n
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := z26 hn i (Nat.lt_of_succ_lt hi)
    have hlt : K (n - 1) + (i + 1) < K n := by
      rw [← z25 hn]
      omega
    have hd : Nat.log 10 (b (K (n - 1) + (i + 1))) + 1 = n :=
      z15 hn (by omega) hlt
    rw [show K (n - 1) + (i + 1) = (K (n - 1) + i) + 1 from rfl, z04]
    rw [show (K (n - 1) + i) + 1 = K (n - 1) + (i + 1) from rfl, hd, ih]
    ring

private lemma z27 {n : ℕ} (hn : 2 ≤ n) :
    S (K n) = S (K (n - 1)) + n * a n + 1 := by
  have ha : 0 < a n := z23 hn
  have hKn : K n = K (n - 1) + (a n - 1) + 1 := by
    rw [← z25 hn]
    omega
  have hS : S (K (n - 1) + (a n - 1)) = S (K (n - 1)) + (a n - 1) * n :=
    z26 hn (a n - 1) (by omega)
  have hb_lo : 10 ^ n ≤ b (K n) := z10 n
  have hb_hi : b (K n) < 10 ^ (n + 1) := z20 (by omega)
  have hb0 : b (K n) ≠ 0 := by
    have hp : 0 < 10 ^ n := by positivity
    omega
  have hd : Nat.log 10 (b (K n)) + 1 = n + 1 := by
    have h1 : n ≤ Nat.log 10 (b (K n)) := Nat.le_log_of_pow_le (by decide : 1 < 10) hb_lo
    have h2 : Nat.log 10 (b (K n)) < n + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hb0).mpr hb_hi
    omega
  conv_lhs => rw [hKn, z04, ← hKn, hd, hS]
  rcases ha_eq : a n with _ | r
  · omega
  · simp only [Nat.add_sub_cancel]
    ring

private lemma z28 {n : ℕ} (hn : 2 ≤ n) :
    ∀ i : ℕ, i ≤ a n →
      2 * b (K (n - 1) + i) = 2 * b (K (n - 1)) + 2 * i * S (K (n - 1)) + n * i * (i - 1)
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := z28 hn i (Nat.le_of_lt hi)
    have hS := z26 hn i hi
    rw [show K (n - 1) + (i + 1) = (K (n - 1) + i) + 1 from rfl, z03]
    rw [Nat.mul_add, ih, hS]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private lemma z29 {n : ℕ} (hn : 2 ≤ n) :
    2 * b (K n) = 2 * b (K (n - 1)) + 2 * a n * S (K (n - 1)) + n * a n * (a n - 1) := by
  have h := z28 hn (a n) le_rfl
  rwa [z25 hn] at h

private lemma z30 : ∀ n : ℕ, n ^ 2 ≤ 3 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := z30 (n + 2)
    have hsq : (n + 3) ^ 2 ≤ 3 * (n + 2) ^ 2 := by
      calc
        (n + 3) ^ 2 = n ^ 2 + 6 * n + 9 := by ring
        _ ≤ 3 * (n ^ 2 + 4 * n + 4) := by omega
        _ = 3 * (n + 2) ^ 2 := by ring
    have hpow : 3 ^ (n + 3) = 3 * 3 ^ (n + 2) := by ring
    omega

private lemma z31 : (3 : ℝ) < Real.sqrt 10 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma z32 : (0 : ℝ) < Real.sqrt 10 := by positivity

private lemma z33 :
    Tendsto (fun n : ℕ => (n : ℝ) / (Real.sqrt 10) ^ n) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h3pow : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n := by exact_mod_cast z30 n
  have hpow : (3 : ℝ) ^ n ≤ (Real.sqrt 10) ^ n :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt z31) n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (n : ℝ) ^ 2 ≤ (Real.sqrt 10) ^ n := le_trans h3pow hpow
  calc
    (n : ℝ) / (Real.sqrt 10) ^ n ≤ (n : ℝ) / (n : ℝ) ^ 2 := by
      gcongr
    _ = 1 / (n : ℝ) := by
      field_simp

private lemma z34 :
    Tendsto (fun n : ℕ => (b (K n) : ℝ) / (10 : ℝ) ^ n) atTop (nhds 1) := by
  have hlim : Tendsto (fun n : ℕ => (b (K n) : ℝ) / (10 : ℝ) ^ n - 1) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using z33.const_mul (Real.sqrt 5))
    · filter_upwards with n
      have hlo : (10 : ℝ) ^ n ≤ (b (K n) : ℝ) := by exact_mod_cast z10 n
      have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
      rw [sub_nonneg, le_div_iff₀ hpos, one_mul]
      exact hlo
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hK : 0 < K n := z13 n
      set m := K n - 1
      have hm_succ : K n = m + 1 := by omega
      have hm_lt : m < K n := by omega
      have hbm : b m < 10 ^ n := (z11 n m).mpr hm_lt
      have hSm : S m ≤ (m + 1) * n := z16 hn m hm_lt
      have hb_lt : b (K n) < 10 ^ n + K n * n := by
        rw [hm_succ, z03]
        omega
      have hb_real : (b (K n) : ℝ) ≤ (10 : ℝ) ^ n + (K n : ℝ) * (n : ℝ) := by
        exact_mod_cast le_of_lt hb_lt
      have hK_sq : (K n : ℝ) ^ 2 ≤ 5 * (10 : ℝ) ^ n := by
        exact_mod_cast le_of_lt (z17 hn)
      have hsq_ten : ((Real.sqrt 10) ^ n) ^ 2 = (10 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      have hK_le : (K n : ℝ) ≤ Real.sqrt 5 * (Real.sqrt 10) ^ n := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (K n))]
        calc
          Real.sqrt ((K n : ℝ) ^ 2) ≤ Real.sqrt (5 * (10 : ℝ) ^ n) := Real.sqrt_le_sqrt hK_sq
          _ = Real.sqrt (5 * ((Real.sqrt 10) ^ n) ^ 2) := by rw [hsq_ten]
          _ = Real.sqrt 5 * (Real.sqrt 10) ^ n := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have h10_pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
      calc
        (b (K n) : ℝ) / (10 : ℝ) ^ n - 1 ≤ ((10 : ℝ) ^ n + (K n : ℝ) * (n : ℝ)) / (10 : ℝ) ^ n - 1 := by
          gcongr
        _ = (K n : ℝ) * (n : ℝ) / (10 : ℝ) ^ n := by
          field_simp
          ring
        _ ≤ (Real.sqrt 5 * (Real.sqrt 10) ^ n) * (n : ℝ) / ((Real.sqrt 10) ^ n) ^ 2 := by
          rw [hsq_ten]
          gcongr
        _ = Real.sqrt 5 * ((n : ℝ) / (Real.sqrt 10) ^ n) := by
          field_simp
  simpa using hlim.add_const (1 : ℝ)

private lemma z35 :
    Tendsto (fun n : ℕ => (n : ℝ) * (a n : ℝ) / (2 * (10 : ℝ) ^ n)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (by simpa using z33.const_mul (Real.sqrt 5 / 2))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have haK : (a n : ℝ) ≤ (K n : ℝ) := by exact_mod_cast z24 hn
  have hK_sq : (K n : ℝ) ^ 2 ≤ 5 * (10 : ℝ) ^ n := by
    exact_mod_cast le_of_lt (z17 (by omega : 1 ≤ n))
  have hsq_ten : ((Real.sqrt 10) ^ n) ^ 2 = (10 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hK_le : (K n : ℝ) ≤ Real.sqrt 5 * (Real.sqrt 10) ^ n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (K n))]
    calc
      Real.sqrt ((K n : ℝ) ^ 2) ≤ Real.sqrt (5 * (10 : ℝ) ^ n) := Real.sqrt_le_sqrt hK_sq
      _ = Real.sqrt (5 * ((Real.sqrt 10) ^ n) ^ 2) := by rw [hsq_ten]
      _ = Real.sqrt 5 * (Real.sqrt 10) ^ n := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  calc
    (n : ℝ) * (a n : ℝ) / (2 * (10 : ℝ) ^ n)
        ≤ (n : ℝ) * (Real.sqrt 5 * (Real.sqrt 10) ^ n) / (2 * ((Real.sqrt 10) ^ n) ^ 2) := by
      rw [hsq_ten]
      gcongr
      exact le_trans haK hK_le
    _ = Real.sqrt 5 / 2 * ((n : ℝ) / (Real.sqrt 10) ^ n) := by
      field_simp

private noncomputable def u (n : ℕ) : ℝ :=
  (a n : ℝ) * Real.sqrt (n : ℝ) / (Real.sqrt 10) ^ n

private noncomputable def v (n : ℕ) : ℝ :=
  (S (K n) : ℝ) / (Real.sqrt (n : ℝ) * (Real.sqrt 10) ^ n)

private noncomputable def w (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) / Real.sqrt 10 * v (n - 1)

private noncomputable def z36 (n : ℕ) : ℝ :=
  1 / (Real.sqrt (n : ℝ) * (Real.sqrt 10) ^ n)

private noncomputable def E (n : ℕ) : ℝ :=
  ((b (K n) : ℝ) - (b (K (n - 1)) : ℝ) + (n : ℝ) * (a n : ℝ) / 2) / (10 : ℝ) ^ n

private lemma z37 (n : ℕ) : 0 ≤ v n := by
  unfold v
  positivity

private lemma z38 {n : ℕ} (hn : 2 ≤ n) : v n = w n + u n + z36 n := by
  have hS : (S (K n) : ℝ) = (S (K (n - 1)) : ℝ) + (n : ℝ) * (a n : ℝ) + 1 := by
    exact_mod_cast z27 hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpow : (Real.sqrt 10) ^ n = (Real.sqrt 10) ^ (n - 1) * Real.sqrt 10 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_div : Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) =
      Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (le_of_lt hn1_pos) (n : ℝ)
  have hsn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn1_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have h10_pos : (0 : ℝ) < Real.sqrt 10 := z32
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
  simp only [v, w, u, z36]
  rw [hS, hcast, hpow, hsqrt_div]
  field_simp
  rw [Real.sq_sqrt (le_of_lt hn_pos)]
  ring

private lemma z39 {n : ℕ} (hn : 2 ≤ n) : u n * w n + u n ^ 2 / 2 = E n := by
  have hrec : (2 : ℝ) * (b (K n) : ℝ) =
      2 * (b (K (n - 1)) : ℝ) + 2 * (a n : ℝ) * (S (K (n - 1)) : ℝ) +
      (n : ℝ) * (a n : ℝ) * ((a n : ℝ) - 1) := by
    have ha : 1 ≤ a n := z23 hn
    have hnat := z29 hn
    have hreal : (2 : ℝ) * (b (K n) : ℝ) =
        2 * (b (K (n - 1)) : ℝ) + 2 * (a n : ℝ) * (S (K (n - 1)) : ℝ) +
        (n : ℝ) * (a n : ℝ) * ((a n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub ha, Nat.cast_one] at hreal
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpow : (Real.sqrt 10) ^ n = (Real.sqrt 10) ^ (n - 1) * Real.sqrt 10 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  have hsq_ten : ((Real.sqrt 10) ^ n) ^ 2 = (10 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_div : Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) =
      Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (le_of_lt hn1_pos) (n : ℝ)
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
  unfold u w v E
  rw [hcast, hsqrt_div]
  have hsub : (b (K n) : ℝ) - (b (K (n - 1)) : ℝ) + (n : ℝ) * (a n : ℝ) / 2 =
      (a n : ℝ) * (S (K (n - 1)) : ℝ) + (n : ℝ) * (a n : ℝ) ^ 2 / 2 := by
    linarith
  rw [hsub]
  have h10_pos : (0 : ℝ) < Real.sqrt 10 := z32
  have hsn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn1_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  rw [← hsq_ten, hpow]
  field_simp
  rw [Real.sq_sqrt (le_of_lt hn_pos)]

private lemma z40 {n : ℕ} (hn : 2 ≤ n) :
    (v n - z36 n) ^ 2 = ((n : ℝ) - 1) / (n : ℝ) / 10 * v (n - 1) ^ 2 + 2 * E n := by
  have hv : v n - z36 n = w n + u n := by
    linarith [z38 hn]
  have hq : u n * w n + u n ^ 2 / 2 = E n := z39 hn
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (by linarith)
  have hw_sq : w n ^ 2 = ((n : ℝ) - 1) / (n : ℝ) / 10 * v (n - 1) ^ 2 := by
    unfold w
    rw [mul_pow, div_pow, Real.sq_sqrt hn1, Real.sq_sqrt (by norm_num)]
  rw [hv]
  linarith [show (w n + u n) ^ 2 = w n ^ 2 + 2 * (u n * w n + u n ^ 2 / 2) by ring]

private lemma z41 : Tendsto E atTop (nhds ((9 : ℝ) / 10)) := by
  have hprev : Tendsto (fun n : ℕ => (b (K (n - 1)) : ℝ) / (10 : ℝ) ^ (n - 1)) atTop (nhds 1) :=
    z34.comp (tendsto_sub_atTop_nat 1)
  have hcomb : Tendsto (fun n : ℕ =>
      (b (K n) : ℝ) / (10 : ℝ) ^ n -
        (1 / 10 : ℝ) * ((b (K (n - 1)) : ℝ) / (10 : ℝ) ^ (n - 1)) +
        (n : ℝ) * (a n : ℝ) / (2 * (10 : ℝ) ^ n)) atTop (nhds (1 - (1 / 10 : ℝ) * 1 + 0)) :=
    (z34.sub (hprev.const_mul (1 / 10 : ℝ))).add z35
  have hlim : (1 - (1 / 10 : ℝ) * 1 + 0) = (9 : ℝ) / 10 := by norm_num
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpow : (10 : ℝ) ^ n = 10 * (10 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    ring
  unfold E
  rw [hpow]
  field_simp

private lemma z42 : Tendsto z36 atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold z36; positivity) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have h3pow : (n : ℝ) ≤ (3 : ℝ) ^ n := by
    have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    exact_mod_cast le_trans hsq (z30 n)
  have hpow : (3 : ℝ) ^ n ≤ (Real.sqrt 10) ^ n :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt z31) n
  have hn_pos : (0 : ℝ) < n := by positivity
  unfold z36
  calc
    1 / (Real.sqrt (n : ℝ) * (Real.sqrt 10) ^ n) ≤ 1 / (1 * (n : ℝ)) := by
      gcongr
      exact le_trans h3pow hpow
    _ = 1 / (n : ℝ) := by ring

private lemma z43 {n : ℕ} (hn : 1 ≤ n) : z36 n ≤ 1 := by
  have hsqrt_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (Real.sqrt 10) ^ n :=
    one_le_pow₀ (le_of_lt (lt_trans (by norm_num) z31))
  unfold z36
  rw [div_le_one (by positivity)]
  exact one_le_mul_of_one_le_of_one_le hsqrt_n hpow

private lemma z44 : ∃ M : ℝ, ∀ᶠ n in atTop, v n ^ 2 ≤ M := by
  have hE : ∀ᶠ n in atTop, E n ≤ 1 :=
    z41.eventually (Iic_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1))
  rw [eventually_atTop] at hE
  obtain ⟨N0, hN0⟩ := hE
  set N := max N0 2
  set M := max (v N ^ 2) 10
  have hM10 : 10 ≤ M := le_max_right _ _
  have hrec : ∀ k : ℕ, v (N + k) ^ 2 ≤ M := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have hn2 : 2 ≤ N + (k + 1) := by omega
      have hN0' : N0 ≤ N + (k + 1) := by omega
      have hEk := hN0 (N + (k + 1)) hN0'
      have hsq := z40 hn2
      rw [show N + (k + 1) - 1 = N + k by omega] at hsq
      have hcoeff : (((N + (k + 1) : ℕ) : ℝ) - 1) / ((N + (k + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hsub_le : (v (N + (k + 1)) - z36 (N + (k + 1))) ^ 2 ≤ (1 / 10 : ℝ) * M + 2 := by
        rw [hsq]
        have hvsq : 0 ≤ v (N + k) ^ 2 := sq_nonneg _
        nlinarith
      have hd1 : z36 (N + (k + 1)) ≤ 1 := z43 (by omega)
      have hd0 : 0 ≤ z36 (N + (k + 1)) := by unfold z36; positivity
      have hsq2 : v (N + (k + 1)) ^ 2 ≤
          2 * (v (N + (k + 1)) - z36 (N + (k + 1))) ^ 2 + 2 * z36 (N + (k + 1)) ^ 2 := by
        nlinarith [sq_nonneg (v (N + (k + 1)) - 2 * z36 (N + (k + 1)))]
      have hd_sq : z36 (N + (k + 1)) ^ 2 ≤ 1 := by nlinarith
      nlinarith
  refine ⟨M, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [show n = N + (n - N) by omega]
  exact hrec (n - N)

private lemma z45 {z eta : ℕ → ℝ}
    (hrec : ∀ᶠ n in atTop, z (n + 1) = (1 / 10 : ℝ) * z n + eta (n + 1))
    (heta : Tendsto eta atTop (nhds 0)) :
    Tendsto z atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have heta_ev : ∀ᶠ n in atTop, |eta (n + 1)| ≤ ε / 4 := by
    have hball := (heta.comp (tendsto_add_atTop_nat 1)).eventually
      (Metric.closedBall_mem_nhds 0 (by linarith : (0 : ℝ) < ε / 4))
    refine hball.mono fun n hn => ?_
    simpa [Real.dist_eq] using hn
  have h1 : ∀ᶠ n in atTop, z (n + 1) = (1 / 10 : ℝ) * z n + eta (n + 1) ∧ |eta (n + 1)| ≤ ε / 4 :=
    hrec.and heta_ev
  rw [eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  have hbound : ∀ k : ℕ, |z (N + k)| ≤ (1 / 10 : ℝ) ^ k * |z N| + (ε / 4) * (10 / 9) := by
    intro k
    induction k with
    | zero =>
      simp
      positivity
    | succ k ih =>
      obtain ⟨hz, he⟩ := hN (N + k) (by omega)
      rw [show N + (k + 1) = (N + k) + 1 by omega, hz]
      calc
        |(1 / 10 : ℝ) * z (N + k) + eta (N + k + 1)|
            ≤ |(1 / 10 : ℝ) * z (N + k)| + |eta (N + k + 1)| := abs_add_le _ _
        _ = (1 / 10 : ℝ) * |z (N + k)| + |eta (N + k + 1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        _ ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ k * |z N| + (ε / 4) * (10 / 9)) + ε / 4 := by
          gcongr
        _ = (1 / 10 : ℝ) ^ (k + 1) * |z N| + (ε / 4) * (10 / 9) := by
          rw [pow_succ']
          ring
  have hpow_lim : Tendsto (fun k : ℕ => (1 / 10 : ℝ) ^ k * |z N|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1)).mul_const |z N|
  have hK : ∀ᶠ k in atTop, (1 / 10 : ℝ) ^ k * |z N| < ε / 2 :=
    hpow_lim.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hK
  obtain ⟨K0, hK0⟩ := hK
  refine ⟨N + K0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hk := hbound (n - N)
  rw [show N + (n - N) = n by omega] at hk
  have hpow_k := hK0 (n - N) (by omega)
  linarith

private lemma z46 : Tendsto (fun n : ℕ => v n ^ 2) atTop (nhds 2) := by
  obtain ⟨M, hM⟩ := z44
  set z : ℕ → ℝ := fun n => v n ^ 2 - 2
  set eta : ℕ → ℝ := fun n =>
    -(1 / (10 * (n : ℝ))) * v (n - 1) ^ 2 + (2 * E n - 9 / 5) + z36 n * (2 * v n - z36 n)
  have hrec : ∀ᶠ n in atTop, z (n + 1) = (1 / 10 : ℝ) * z n + eta (n + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq := z40 (show 2 ≤ n + 1 by omega)
    dsimp only [z, eta]
    rw [Nat.add_sub_cancel] at hsq ⊢
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h1 : (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      field_simp
    rw [h1] at hsq
    have h2 : v (n + 1) ^ 2 = (v (n + 1) - z36 (n + 1)) ^ 2 +
        z36 (n + 1) * (2 * v (n + 1) - z36 (n + 1)) := by ring
    rw [h2, hsq]
    ring
  have hM_prev : ∀ᶠ n in atTop, |v (n - 1) ^ 2| ≤ M :=
    ((tendsto_sub_atTop_nat 1).eventually hM).mono fun n hn => by
      rwa [abs_of_nonneg (sq_nonneg _)]
  have hterm1 : Tendsto (fun n : ℕ => -(1 / (10 * (n : ℝ))) * v (n - 1) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (1 / 10 : ℝ) * (1 / (n : ℝ)) * M) ?_ ?_
    · filter_upwards [hM_prev, eventually_ge_atTop 1] with n hn hn1
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (10 * (n : ℝ)))]
      calc
        1 / (10 * (n : ℝ)) * |v (n - 1) ^ 2| ≤ 1 / (10 * (n : ℝ)) * M :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ = (1 / 10 : ℝ) * (1 / (n : ℝ)) * M := by ring
    · simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 10 : ℝ)).mul_const M
  have hterm2 : Tendsto (fun n : ℕ => 2 * E n - 9 / 5) atTop (nhds 0) := by
    have := (z41.const_mul 2).sub_const (9 / 5 : ℝ)
    simpa [show 2 * ((9 : ℝ) / 10) - 9 / 5 = 0 by norm_num] using this
  have hM_v : ∀ᶠ n in atTop, |2 * v n - z36 n| ≤ 2 * Real.sqrt (max M 0) + 1 := by
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have hv_le : v n ≤ Real.sqrt (max M 0) := by
      rw [← Real.sqrt_sq (z37 n)]
      exact Real.sqrt_le_sqrt (le_trans hn (le_max_left _ _))
    have hd1 : z36 n ≤ 1 := z43 hn1
    have hd0 : 0 ≤ z36 n := by unfold z36; positivity
    have hv0 : 0 ≤ v n := z37 n
    rw [abs_le]
    constructor <;> linarith
  have hterm3 : Tendsto (fun n : ℕ => z36 n * (2 * v n - z36 n)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using z42.mul_const (2 * Real.sqrt (max M 0) + 1))
    filter_upwards [hM_v] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold z36; positivity)]
    exact mul_le_mul_of_nonneg_left hn (by unfold z36; positivity)
  have heta : Tendsto eta atTop (nhds 0) := by
    simpa [eta] using (hterm1.add hterm2).add hterm3
  have hz := z45 hrec heta
  simpa [z] using hz.add_const (2 : ℝ)

private lemma z47 : Tendsto v atTop (nhds (Real.sqrt 2)) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (v n ^ 2)) atTop (nhds (Real.sqrt 2)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp z46
  refine hsqrt.congr fun n => Real.sqrt_sq (z37 n)

private lemma z48 : Tendsto w atTop (nhds (Real.sqrt 2 / Real.sqrt 10)) := by
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    simp only [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    field_simp
  have hsqrt_ratio : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) atTop (nhds 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hratio
    rwa [Real.sqrt_one] at h
  have hv_prev : Tendsto (fun n : ℕ => v (n - 1)) atTop (nhds (Real.sqrt 2)) :=
    z47.comp (tendsto_sub_atTop_nat 1)
  have hprod : Tendsto w atTop (nhds (1 / Real.sqrt 10 * Real.sqrt 2)) :=
    (hsqrt_ratio.div_const (Real.sqrt 10)).mul hv_prev
  simpa [w, mul_comm, div_eq_mul_inv] using hprod

private lemma z49 :
    Tendsto u atTop (nhds (Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10)) := by
  have hcomb := (z47.sub z48).sub z42
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  linarith [z38 hn]

private lemma z50 : 0 < Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10 := by
  have h1 : 1 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

end OMA.A265108Proof

open OMA.A265108Proof OMA.S_oeis_a265108 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a265108.main := by
  have hL_ne : Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10 ≠ 0 := ne_of_gt z50
  have hu_succ : Tendsto (fun n : ℕ => u (n + 1)) atTop
      (nhds (Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10)) :=
    z49.comp (tendsto_add_atTop_nat 1)
  have hu_ratio : Tendsto (fun n : ℕ => u (n + 1) / u n) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ => u (n + 1) / u n) atTop
        (nhds ((Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10) /
          (Real.sqrt 2 - Real.sqrt 2 / Real.sqrt 10))) :=
      hu_succ.div z49 hL_ne
    rwa [div_self hL_ne] at hdiv
  have hratio_n : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp
        push_cast
        rfl
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simp only [sub_zero] at h1
    refine h1.congr fun n => ?_
    push_cast
    field_simp
    ring
  have hsqrt_n : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hratio_n
    simp only [Real.sqrt_one] at h
    refine h.congr fun n => ?_
    exact Real.sqrt_div (Nat.cast_nonneg n) _
  have hprod : Tendsto (fun n : ℕ =>
      (u (n + 1) / u n) * (Real.sqrt (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * Real.sqrt 10)
      atTop (nhds (1 * 1 * Real.sqrt 10)) :=
    ((hu_ratio.mul hsqrt_n).mul_const (Real.sqrt 10))
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha_pos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast z23 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn1_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
  have h10_pos : 0 < Real.sqrt 10 := z32
  unfold u
  rw [pow_succ]
  field_simp
