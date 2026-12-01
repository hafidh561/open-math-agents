import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Per class `n = 2^j q + r`: the first `j` iterates of `T` are linear in `q` with fixed parities,
so `s` is explicit and the inequality is linear in `n`. -/

open Finset

lemma OMA.E1135U.tE (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w) : T v = w := by
  rw [hT, if_pos (by omega)]; omega

lemma OMA.E1135U.tO (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w + 1) : T v = 3 * w + 2 := by
  rw [hT, if_neg (by omega)]; omega


private def nx (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

private lemma par (a b q : ℕ) (ha : 2 ∣ a) : (a * q + b) % 2 = b % 2 := by
  obtain ⟨c, rfl⟩ := ha
  rw [show 2 * c * q + b = b + 2 * (c * q) by ring]
  exact Nat.add_mul_mod_self_left b 2 (c * q)

private lemma tNx (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {q : ℕ} {p : ℕ × ℕ} (ha : 2 ∣ p.1) :
    T (p.1 * q + p.2) = (nx p).1 * q + (nx p).2 := by
  rcases p with ⟨a, b⟩
  obtain ⟨c, rfl⟩ := ha
  simp only [nx]
  have hc : (2 * c) / 2 = c := by
    exact Nat.mul_div_right c (by decide : 0 < 2)
  have h1 : 3 * (2 * c) / 2 = 3 * c := by
    rw [show 3 * (2 * c) = 2 * (3 * c) by ring]
    exact Nat.mul_div_right (3 * c) (by decide : 0 < 2)
  rw [hc, h1]
  split_ifs with h
  · rw [show 2 * c * q = 2 * (c * q) by ring]
    rw [show 2 * (c * q) + b = 2 * (c * q + b / 2) by omega,
      OMA.E1135U.tE T hT (v := 2 * (c * q + b / 2)) (w := c * q + b / 2) (by ring)]
  · have h2 : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
    rw [h2, show 2 * c * q = 2 * (c * q) by ring]
    rw [show 2 * (c * q) + b = 2 * (c * q + b / 2) + 1 by omega,
      OMA.E1135U.tO T hT (v := 2 * (c * q + b / 2) + 1) (w := c * q + b / 2) (by ring)]
    dsimp only
    ring_nf

private def cnt (f : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt f k + if (f k).2 % 2 = 1 then 1 else 0

private lemma card_cnt (f : ℕ → ℕ × ℕ) (k : ℕ) :
    ((range k).filter fun i => (f i).2 % 2 = 1).card = cnt f k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert, cnt]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
    · exact ih

private lemma c3main (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n q r k t A B : ℕ) (f : ℕ → ℕ × ℕ)
    (hn : 2048 < n) (hq : n = 256 * q + r)
    (h0 : f 0 = (256, r)) (hstep : ∀ i < k, f (i + 1) = nx (f i))
    (hev : ∀ i < k, 2 ∣ (f i).1) (hcount : t = cnt f k) (hfin : f k = (A, B)) :
    T^[k] n = A * q + B ∧ ((range k).filter fun i => T^[i] n % 2 = 1).card = t := by
  have hkey : ∀ i ≤ k, T^[i] n = (f i).1 * q + (f i).2 := by
    intro i
    induction i with
    | zero => intro _; rw [Function.iterate_zero, id_eq, hq, h0]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), hstep j (by omega)]
      exact tNx T hT (hev j (by omega))
  have hfilter : ((range k).filter fun i => T^[i] n % 2 = 1)
      = ((range k).filter fun i => (f i).2 % 2 = 1) := by
    apply Finset.filter_congr
    intro i hi
    rw [hkey i (by have := Finset.mem_range.mp hi; omega)]
    rw [par (f i).1 (f i).2 q (hev i (by have := Finset.mem_range.mp hi; omega))]
  have hs : ((range k).filter fun i => T^[i] n % 2 = 1).card = t := by
    rw [hfilter, card_cnt, hcount]
  exact ⟨by rw [hkey k le_rfl, hfin], hs⟩

lemma OMA.E1135U.c3_7 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 7) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 7 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 7 7 4 162 5
    (fun i => match i with | 0 => (256, 7) | 1 => (384, 11) | 2 => (576, 17) | 3 => (864, 26) | 4 => (432, 13) | 5 => (648, 20) | 6 => (324, 10) | 7 => (162, 5) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_15 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 15) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 15 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 15 7 4 162 10
    (fun i => match i with | 0 => (256, 15) | 1 => (384, 23) | 2 => (576, 35) | 3 => (864, 53) | 4 => (1296, 80) | 5 => (648, 40) | 6 => (324, 20) | 7 => (162, 10) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_39 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 39) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 39 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 39 8 5 243 38
    (fun i => match i with | 0 => (256, 39) | 1 => (384, 59) | 2 => (576, 89) | 3 => (864, 134) | 4 => (432, 67) | 5 => (648, 101) | 6 => (972, 152) | 7 => (486, 76) | 8 => (243, 38) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_59 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 59) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 59 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 59 7 4 162 38
    (fun i => match i with | 0 => (256, 59) | 1 => (384, 89) | 2 => (576, 134) | 3 => (288, 67) | 4 => (432, 101) | 5 => (648, 152) | 6 => (324, 76) | 7 => (162, 38) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_79 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 79) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 79 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 79 8 5 243 76
    (fun i => match i with | 0 => (256, 79) | 1 => (384, 119) | 2 => (576, 179) | 3 => (864, 269) | 4 => (1296, 404) | 5 => (648, 202) | 6 => (324, 101) | 7 => (486, 152) | 8 => (243, 76) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_95 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 95) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 95 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 95 8 5 243 91
    (fun i => match i with | 0 => (256, 95) | 1 => (384, 143) | 2 => (576, 215) | 3 => (864, 323) | 4 => (1296, 485) | 5 => (1944, 728) | 6 => (972, 364) | 7 => (486, 182) | 8 => (243, 91) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_123 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 123) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 123 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 123 8 5 243 118
    (fun i => match i with | 0 => (256, 123) | 1 => (384, 185) | 2 => (576, 278) | 3 => (288, 139) | 4 => (432, 209) | 5 => (648, 314) | 6 => (324, 157) | 7 => (486, 236) | 8 => (243, 118) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_135 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 135) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 135 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 135 7 4 162 86
    (fun i => match i with | 0 => (256, 135) | 1 => (384, 203) | 2 => (576, 305) | 3 => (864, 458) | 4 => (432, 229) | 5 => (648, 344) | 6 => (324, 172) | 7 => (162, 86) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_143 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 143) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 143 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 143 7 4 162 91
    (fun i => match i with | 0 => (256, 143) | 1 => (384, 215) | 2 => (576, 323) | 3 => (864, 485) | 4 => (1296, 728) | 5 => (648, 364) | 6 => (324, 182) | 7 => (162, 91) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_175 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 175) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 175 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 175 8 5 243 167
    (fun i => match i with | 0 => (256, 175) | 1 => (384, 263) | 2 => (576, 395) | 3 => (864, 593) | 4 => (1296, 890) | 5 => (648, 445) | 6 => (972, 668) | 7 => (486, 334) | 8 => (243, 167) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_187 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 187) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 187 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 187 7 4 162 119
    (fun i => match i with | 0 => (256, 187) | 1 => (384, 281) | 2 => (576, 422) | 3 => (288, 211) | 4 => (432, 317) | 5 => (648, 476) | 6 => (324, 238) | 7 => (162, 119) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨7, ?_⟩
  intro s
  have hs' : s = 4 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_199 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 199) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 199 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 199 8 5 243 190
    (fun i => match i with | 0 => (256, 199) | 1 => (384, 299) | 2 => (576, 449) | 3 => (864, 674) | 4 => (432, 337) | 5 => (648, 506) | 6 => (324, 253) | 7 => (486, 380) | 8 => (243, 190) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

lemma OMA.E1135U.c3_219 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 219) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 219 := ⟨n / 256, by omega⟩
  obtain ⟨hk, hs⟩ := c3main T hT n q 219 8 5 243 209
    (fun i => match i with | 0 => (256, 219) | 1 => (384, 329) | 2 => (576, 494) | 3 => (288, 247) | 4 => (432, 371) | 5 => (648, 557) | 6 => (972, 836) | 7 => (486, 418) | 8 => (243, 209) | _ => (0, 0))
    hn hq rfl (by intro i hi; interval_cases i <;> decide +kernel)
    (by intro i hi; interval_cases i <;> decide +kernel) (by decide +kernel) rfl
  refine ⟨8, ?_⟩
  intro s
  have hs' : s = 5 := by simpa only [s] using hs
  constructor
  · rw [hk, hq]; omega
  · rw [hs', hk, hq]; omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hn _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.E1135U.c3_7 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_15 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_39 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_59 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_79 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_95 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_123 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_135 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_143 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_175 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_187 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_199 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_219 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
