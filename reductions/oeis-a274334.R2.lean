import OMAStatements.S_oeis_a274334
import Mathlib

/-!
# Reduction oeis-a274334.R2 of A274334: Numbers whose cube is the sum of 4 positive cubes.

Credit: @hafidh561

R1 reduces the conjecture to the prime case H1 (the cube of every prime p ≥ 73 is a sum of four
positive cubes) and two finite checks H2, H3.  Here H2 and H3 are proved inside this file: an
explicit witness table for the 50 terms below 72 and for the products of two exceptional numbers,
and a verified bounded search for the 22 exceptional numbers.  The remaining prime case is split by
`p % 3` (a prime p ≥ 73 is never 0 mod 3) into the two hypotheses below.  So only the prime case
remains, and it is the same prime case as step R1.H1, split into two residue classes.

The witness table and the search are copied from the merged proofs of R1.H2 (credit: @Genbox and
@avk-lab) and R1.H3 (credit: @Raimo33).
-/

namespace OMA.R_oeis_a274334_R2

open OMA.S_oeis_a274334

/-- Primes p ≥ 73 with p ≡ 1 (mod 3) are terms. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 73 ≤ p → p % 3 = 1 → IsTerm p

/-- Primes p ≥ 73 with p ≡ 2 (mod 3) are terms. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 73 ≤ p → p % 3 = 2 → IsTerm p

/-- A prime `p ≥ 73` is not divisible by `3`. -/
lemma prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (h : 73 ≤ p) : p % 3 ≠ 0 := by
  intro h0
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega

/-- Finite: the terms below 72 (witnesses) and the products ≥ 72 of two exceptional numbers. -/
private def P2 : Prop :=
  (∀ k : ℕ, k < 72 → k ∉ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ) → IsTerm k) ∧
  (∀ a ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), ∀ b ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), 72 ≤ a * b → IsTerm (a * b))

/-- Finite: the 22 exceptional numbers below 72 are not terms. -/
private def P3 : Prop := ∀ k ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), ¬ IsTerm k

theorem isTerm_mul {d : ℕ} (h : IsTerm d) {m : ℕ} (hm : 0 < m) : IsTerm (d * m) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, e⟩ := h
  exact ⟨w * m, x * m, y * m, z * m, Nat.mul_pos hw hm, Nat.mul_pos hx hm, Nat.mul_pos hy hm,
    Nat.mul_pos hz hm, by rw [mul_pow, e]; ring⟩

theorem exists_factor {k : ℕ} (hk : 2 ≤ k) (hp : ¬ k.Prime) :
    ∃ p b : ℕ, p.Prime ∧ k = p * b ∧ p ≤ b ∧ b < k :=
  ⟨k.minFac, k / k.minFac, Nat.minFac_prime (by omega),
    (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm, Nat.minFac_le_div (by omega) hp,
    Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt⟩

theorem all_terms (hprime : ∀ p : ℕ, p.Prime → 73 ≤ p → IsTerm p) (h2 : P2) : ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hp : k.Prime
    · refine hprime k hp ?_
      rcases hk.eq_or_lt with rfl | h
      · exact absurd hp (by norm_num)
      · exact h
    · obtain ⟨p, b, hpp, rfl, hpb, hbk⟩ := exists_factor (by omega) hp
      have hp2 := hpp.two_le
      by_cases hb72 : 72 ≤ b
      · rw [mul_comm]; exact isTerm_mul (ih b hbk hb72) hpp.pos
      · by_cases hbE : b ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ)
        · by_cases hpE : p ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ)
          · exact h2.2 p hpE b hbE hk
          · exact isTerm_mul (h2.1 p (by omega) hpE) (by omega)
        · rw [mul_comm]; exact isTerm_mul (h2.1 b (by omega) hbE) hpp.pos



namespace Finite2

open OMA.S_oeis_a274334 (IsTerm)

private structure Witness where
  key : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
deriving Inhabited

private def entries : List Witness := [
  ⟨7, 1, 1, 5, 6⟩,
  ⟨12, 3, 3, 7, 11⟩,
  ⟨13, 1, 5, 7, 12⟩,
  ⟨14, 2, 2, 10, 12⟩,
  ⟨18, 4, 7, 8, 17⟩,
  ⟨20, 11, 12, 13, 14⟩,
  ⟨21, 3, 3, 15, 18⟩,
  ⟨23, 6, 14, 15, 18⟩,
  ⟨24, 6, 6, 14, 22⟩,
  ⟨25, 7, 9, 9, 24⟩,
  ⟨26, 2, 10, 14, 24⟩,
  ⟨28, 4, 4, 20, 24⟩,
  ⟨30, 13, 15, 21, 23⟩,
  ⟨31, 9, 13, 17, 28⟩,
  ⟨32, 7, 8, 17, 30⟩,
  ⟨33, 3, 14, 15, 31⟩,
  ⟨34, 11, 13, 24, 28⟩,
  ⟨35, 5, 5, 25, 30⟩,
  ⟨36, 9, 9, 21, 33⟩,
  ⟨37, 6, 16, 28, 29⟩,
  ⟨38, 3, 5, 28, 32⟩,
  ⟨39, 3, 15, 21, 36⟩,
  ⟨40, 22, 24, 26, 28⟩,
  ⟨41, 5, 6, 21, 39⟩,
  ⟨42, 6, 6, 30, 36⟩,
  ⟨43, 15, 28, 29, 31⟩,
  ⟨44, 16, 24, 29, 35⟩,
  ⟨45, 10, 13, 14, 44⟩,
  ⟨46, 12, 28, 30, 36⟩,
  ⟨48, 12, 12, 28, 44⟩,
  ⟨49, 7, 7, 35, 42⟩,
  ⟨50, 14, 18, 18, 48⟩,
  ⟨51, 7, 16, 29, 47⟩,
  ⟨52, 4, 20, 28, 48⟩,
  ⟨53, 3, 35, 36, 39⟩,
  ⟨54, 12, 21, 24, 51⟩,
  ⟨55, 17, 19, 28, 51⟩,
  ⟨56, 8, 8, 40, 48⟩,
  ⟨57, 13, 23, 28, 53⟩,
  ⟨59, 21, 23, 26, 55⟩,
  ⟨60, 15, 15, 35, 55⟩,
  ⟨62, 18, 26, 34, 56⟩,
  ⟨63, 9, 9, 45, 54⟩,
  ⟨64, 14, 16, 34, 60⟩,
  ⟨65, 5, 25, 35, 60⟩,
  ⟨66, 6, 28, 30, 62⟩,
  ⟨67, 7, 17, 43, 60⟩,
  ⟨68, 22, 26, 48, 56⟩,
  ⟨69, 18, 42, 45, 54⟩,
  ⟨70, 10, 10, 50, 60⟩,
  ⟨72, 18, 18, 42, 66⟩,
  ⟨75, 21, 27, 27, 72⟩,
  ⟨76, 6, 10, 56, 64⟩,
  ⟨80, 44, 48, 52, 56⟩,
  ⟨81, 8, 21, 51, 73⟩,
  ⟨85, 5, 22, 22, 84⟩,
  ⟨87, 14, 39, 54, 76⟩,
  ⟨88, 32, 48, 58, 70⟩,
  ⟨90, 20, 35, 40, 85⟩,
  ⟨94, 5, 28, 43, 90⟩,
  ⟨95, 8, 23, 45, 91⟩,
  ⟨96, 24, 24, 56, 88⟩,
  ⟨99, 9, 42, 45, 93⟩,
  ⟨100, 55, 60, 65, 70⟩,
  ⟨102, 33, 39, 72, 84⟩,
  ⟨108, 27, 27, 63, 99⟩,
  ⟨110, 34, 38, 56, 102⟩,
  ⟨114, 9, 15, 84, 96⟩,
  ⟨116, 21, 48, 60, 107⟩,
  ⟨120, 30, 30, 70, 110⟩,
  ⟨121, 7, 7, 35, 120⟩,
  ⟨122, 27, 29, 94, 98⟩,
  ⟨128, 28, 32, 68, 120⟩,
  ⟨132, 33, 33, 77, 121⟩,
  ⟨135, 30, 39, 42, 132⟩,
  ⟨136, 44, 52, 96, 112⟩,
  ⟨141, 11, 21, 106, 117⟩,
  ⟨142, 7, 16, 66, 137⟩,
  ⟨144, 36, 36, 84, 132⟩,
  ⟨145, 13, 56, 57, 139⟩,
  ⟨150, 42, 54, 54, 144⟩,
  ⟨152, 12, 20, 112, 128⟩,
  ⟨153, 21, 48, 87, 141⟩,
  ⟨160, 88, 96, 104, 112⟩,
  ⟨162, 36, 63, 72, 153⟩,
  ⟨165, 15, 70, 75, 155⟩,
  ⟨170, 55, 65, 120, 140⟩,
  ⟨171, 39, 69, 84, 159⟩,
  ⟨174, 28, 78, 108, 152⟩,
  ⟨176, 64, 96, 116, 140⟩,
  ⟨183, 9, 27, 43, 182⟩,
  ⟨187, 41, 52, 99, 175⟩,
  ⟨188, 10, 56, 86, 180⟩,
  ⟨190, 15, 25, 140, 160⟩,
  ⟨198, 44, 77, 88, 187⟩,
  ⟨209, 21, 35, 145, 182⟩,
  ⟨213, 42, 45, 130, 194⟩,
  ⟨216, 54, 54, 126, 198⟩,
  ⟨220, 121, 132, 143, 154⟩,
  ⟨225, 63, 81, 81, 216⟩,
  ⟨232, 42, 96, 120, 214⟩,
  ⟨235, 2, 10, 147, 214⟩,
  ⟨240, 60, 60, 140, 220⟩,
  ⟨242, 14, 14, 70, 240⟩,
  ⟨243, 24, 63, 153, 219⟩,
  ⟨244, 4, 13, 56, 243⟩,
  ⟨255, 35, 80, 145, 235⟩,
  ⟨256, 56, 64, 136, 240⟩,
  ⟨261, 42, 117, 162, 228⟩,
  ⟨270, 60, 105, 120, 255⟩,
  ⟨272, 88, 104, 192, 224⟩,
  ⟨282, 22, 42, 212, 234⟩,
  ⟨284, 14, 32, 132, 274⟩,
  ⟨285, 65, 115, 140, 265⟩,
  ⟨289, 33, 39, 217, 240⟩,
  ⟨290, 19, 38, 189, 260⟩,
  ⟨297, 27, 126, 135, 279⟩,
  ⟨304, 24, 40, 224, 256⟩,
  ⟨305, 65, 74, 75, 301⟩,
  ⟨319, 14, 34, 127, 312⟩,
  ⟨323, 39, 47, 53, 322⟩,
  ⟨330, 143, 165, 231, 253⟩,
  ⟨348, 87, 87, 203, 319⟩,
  ⟨352, 77, 88, 187, 330⟩,
  ⟨355, 42, 69, 103, 351⟩,
  ⟨361, 44, 55, 109, 357⟩,
  ⟨366, 81, 87, 282, 294⟩,
  ⟨374, 121, 143, 264, 308⟩,
  ⟨376, 19, 21, 244, 338⟩,
  ⟨405, 90, 117, 126, 396⟩,
  ⟨418, 33, 55, 308, 352⟩,
  ⟨423, 33, 63, 318, 351⟩,
  ⟨426, 21, 48, 198, 411⟩,
  ⟨432, 108, 108, 252, 396⟩,
  ⟨435, 70, 195, 270, 380⟩,
  ⟨459, 63, 144, 261, 423⟩,
  ⟨464, 84, 192, 240, 428⟩,
  ⟨470, 4, 20, 294, 428⟩,
  ⟨484, 176, 264, 319, 385⟩,
  ⟨488, 8, 26, 112, 486⟩,
  ⟨493, 19, 79, 188, 483⟩,
  ⟨513, 117, 207, 252, 477⟩,
  ⟨517, 70, 96, 172, 509⟩,
  ⟨522, 116, 203, 232, 493⟩,
  ⟨549, 3, 23, 139, 546⟩,
  ⟨551, 31, 44, 390, 476⟩,
  ⟨568, 28, 64, 264, 548⟩,
  ⟨580, 319, 348, 377, 406⟩,
  ⟨594, 132, 231, 264, 561⟩,
  ⟨610, 135, 145, 470, 490⟩,
  ⟨638, 28, 68, 254, 624⟩,
  ⟨639, 126, 135, 390, 582⟩,
  ⟨671, 6, 28, 482, 575⟩,
  ⟨705, 55, 105, 530, 585⟩,
  ⟨710, 35, 80, 330, 685⟩,
  ⟨729, 72, 189, 459, 657⟩,
  ⟨752, 38, 42, 488, 676⟩,
  ⟨781, 21, 72, 426, 736⟩,
  ⟨783, 126, 351, 486, 684⟩,
  ⟨799, 14, 130, 223, 792⟩,
  ⟨841, 4, 42, 458, 793⟩,
  ⟨870, 377, 435, 609, 667⟩,
  ⟨893, 20, 37, 296, 882⟩,
  ⟨915, 45, 135, 215, 910⟩,
  ⟨928, 203, 232, 493, 870⟩,
  ⟨976, 16, 52, 224, 972⟩,
  ⟨986, 319, 377, 696, 812⟩,
  ⟨1034, 55, 308, 473, 990⟩,
  ⟨1037, 2, 105, 227, 1033⟩,
  ⟨1065, 210, 225, 650, 970⟩,
  ⟨1102, 87, 145, 812, 928⟩,
  ⟨1136, 56, 128, 528, 1096⟩,
  ⟨1159, 39, 84, 558, 1114⟩,
  ⟨1207, 63, 91, 798, 1077⟩,
  ⟨1269, 99, 189, 954, 1053⟩,
  ⟨1276, 464, 696, 841, 1015⟩,
  ⟨1342, 297, 319, 1034, 1078⟩,
  ⟨1349, 4, 77, 906, 1196⟩,
  ⟨1363, 23, 40, 957, 1183⟩,
  ⟨1562, 77, 176, 726, 1507⟩,
  ⟨1566, 348, 609, 696, 1479⟩,
  ⟨1647, 9, 69, 417, 1638⟩,
  ⟨1682, 8, 84, 916, 1586⟩,
  ⟨1769, 6, 58, 1286, 1505⟩,
  ⟨1917, 378, 405, 1170, 1746⟩,
  ⟨2059, 1, 1, 294, 2057⟩,
  ⟨2209, 146, 151, 373, 2205⟩,
  ⟨2726, 145, 812, 1247, 2610⟩,
  ⟨2867, 99, 104, 1086, 2814⟩,
  ⟨3337, 35, 73, 669, 3328⟩,
  ⟨3364, 609, 1392, 1740, 3103⟩,
  ⟨3538, 783, 841, 2726, 2842⟩,
  ⟨3721, 30, 153, 2823, 3073⟩,
  ⟨4118, 203, 464, 1914, 3973⟩,
  ⟨4331, 125, 189, 1000, 4313⟩,
  ⟨5041, 59, 165, 3025, 4648⟩]

private def entry (k : ℕ) : Witness :=
  (entries.find? (fun v => v.key == k)).getD default

private def valid (k : ℕ) : Prop :=
  let v := entry k
  0 < v.w ∧ 0 < v.x ∧ 0 < v.y ∧ 0 < v.z ∧
    k ^ 3 = v.w ^ 3 + v.x ^ 3 + v.y ^ 3 + v.z ^ 3

private instance (k : ℕ) : Decidable (valid k) := by
  unfold valid
  infer_instance

private def exceptions : Finset ℕ :=
  {0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71}

private theorem ofValid {k : ℕ} (h : valid k) : IsTerm k :=
  ⟨(entry k).w, (entry k).x, (entry k).y, (entry k).z, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small : ∀ k : Fin 72, k.val ∉ exceptions → valid k.val := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem products :
    ∀ a ∈ exceptions, ∀ b ∈ exceptions, 72 ≤ a*b → valid (a*b) := by
  decide +kernel

theorem checked : P2 := by
  refine ⟨?_, ?_⟩
  · intro k lower member
    exact ofValid (small ⟨k, lower⟩ member)
  · intro a ha b hb lower
    exact ofValid (products a ha b hb lower)

end Finite2


namespace Finite3

-- Step oeis-a274334.R1.H3: hypothesis H3 of reduction oeis-a274334.R1
-- Credit: @Raimo33

private def icb (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 3 ≤ r then icb r f ((lo + hi) / 2) hi
    else icb r f lo ((lo + hi) / 2)

lemma icb_spec (z : ℕ) : ∀ f lo hi, lo ≤ z → z < hi → hi - lo ≤ f → icb (z ^ 3) f lo hi = z
  | 0, lo, hi, h1, h2, h3 => by omega
  | f + 1, lo, hi, h1, h2, h3 => by
    simp only [icb]
    split_ifs with h4 h5
    · omega
    · have : (lo + hi) / 2 ≤ z := (Nat.pow_le_pow_iff_left (by norm_num)).mp h5
      exact icb_spec z f _ hi this h2 (by omega)
    · have : z < (lo + hi) / 2 := by
        by_contra hc
        exact h5 (Nat.pow_le_pow_left (by omega) 3)
      exact icb_spec z f lo _ h1 this (by omega)

private def cnd (k w x y : ℕ) : Bool :=
  !(decide (w ^ 3 + x ^ 3 + y ^ 3 < k ^ 3)) ||
    decide ((icb (k ^ 3 - (w ^ 3 + x ^ 3 + y ^ 3)) k 0 k) ^ 3 ≠ k ^ 3 - (w ^ 3 + x ^ 3 + y ^ 3))

private def rowOK (k w : ℕ) : Bool :=
  (List.range' w (k - w)).all fun x => (List.range' x (k - x)).all fun y => cnd k w x y

lemma lt_of_cube_lt {a k : ℕ} (h : a ^ 3 < k ^ 3) : a < k :=
  lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h

lemma sort3 (w x y : ℕ) : ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧
    a ^ 3 + b ^ 3 + c ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 ∧
    (a = w ∨ a = x ∨ a = y) ∧ (b = w ∨ b = x ∨ b = y) ∧ (c = w ∨ c = x ∨ c = y) := by
  rcases le_total w x with h1 | h1 <;> rcases le_total x y with h2 | h2 <;>
    rcases le_total w y with h3 | h3 <;>
    first
    | exact ⟨w, x, y, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨w, y, x, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨x, w, y, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨x, y, w, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨y, w, x, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨y, x, w, by omega, by omega, by ring, by simp, by simp, by simp⟩

lemma not_term (k : ℕ) (h : ∀ w, 1 ≤ w → w < k → rowOK k w = true) :
    ¬ OMA.S_oeis_a274334.IsTerm k := by
  rintro ⟨w, x, y, z, hw, hx, hy, hz, e⟩
  obtain ⟨a, b, c, hab, hbc, hs, ha, hb, hc⟩ := sort3 w x y
  have pw : 0 < w ^ 3 := by positivity
  have px : 0 < x ^ 3 := by positivity
  have py : 0 < y ^ 3 := by positivity
  have pz : 0 < z ^ 3 := by positivity
  have hwk : w < k := lt_of_cube_lt (by omega)
  have hxk : x < k := lt_of_cube_lt (by omega)
  have hyk : y < k := lt_of_cube_lt (by omega)
  have hzk : z < k := lt_of_cube_lt (by omega)
  have ha1 : 1 ≤ a := by omega
  have hck : c < k := by omega
  have := h a ha1 (by omega)
  simp only [rowOK, List.all_eq_true, List.mem_range'_1] at this
  have := this b ⟨hab, by omega⟩ c ⟨hbc, by omega⟩
  have hs' : a ^ 3 + b ^ 3 + c ^ 3 < k ^ 3 := by omega
  have hr : k ^ 3 - (a ^ 3 + b ^ 3 + c ^ 3) = z ^ 3 := by omega
  simp only [cnd, hr, icb_spec z k 0 k (Nat.zero_le _) hzk (by omega)] at this
  simp [hs'] at this

lemma okOf {k lo hi : ℕ} (h1 : ∀ w, lo ≤ w → w < hi → rowOK k w = true)
    (h2 : ∀ w, hi ≤ w → w < k → rowOK k w = true) :
    ∀ w, lo ≤ w → w < k → rowOK k w = true := by
  intro w a b
  rcases Nat.lt_or_ge w hi with e | e
  · exact h1 w a e
  · exact h2 w e b

lemma ok0 : ∀ w, 1 ≤ w → w < 0 → rowOK 0 w = true := by
  intro w h1 h2; omega

lemma ok1 : ∀ w, 1 ≤ w → w < 1 → rowOK 1 w = true := by
  intro w h1 h2; omega

lemma ok2 : ∀ w, 1 ≤ w → w < 2 → rowOK 2 w = true := by decide +kernel

lemma ok3 : ∀ w, 1 ≤ w → w < 3 → rowOK 3 w = true := by decide +kernel

lemma ok4 : ∀ w, 1 ≤ w → w < 4 → rowOK 4 w = true := by decide +kernel

lemma ok5 : ∀ w, 1 ≤ w → w < 5 → rowOK 5 w = true := by decide +kernel

lemma ok6 : ∀ w, 1 ≤ w → w < 6 → rowOK 6 w = true := by decide +kernel

lemma ok8 : ∀ w, 1 ≤ w → w < 8 → rowOK 8 w = true := by decide +kernel

lemma ok9 : ∀ w, 1 ≤ w → w < 9 → rowOK 9 w = true := by decide +kernel

lemma ok10 : ∀ w, 1 ≤ w → w < 10 → rowOK 10 w = true := by decide +kernel

lemma ok11 : ∀ w, 1 ≤ w → w < 11 → rowOK 11 w = true := by decide +kernel

lemma ok15 : ∀ w, 1 ≤ w → w < 15 → rowOK 15 w = true := by decide +kernel

lemma ok16 : ∀ w, 1 ≤ w → w < 16 → rowOK 16 w = true := by decide +kernel

lemma ok17 : ∀ w, 1 ≤ w → w < 17 → rowOK 17 w = true := by decide +kernel

lemma ok19 : ∀ w, 1 ≤ w → w < 19 → rowOK 19 w = true := by decide +kernel

lemma ok22 : ∀ w, 1 ≤ w → w < 22 → rowOK 22 w = true := by decide +kernel

lemma ok27 : ∀ w, 1 ≤ w → w < 27 → rowOK 27 w = true := by decide +kernel

lemma ok29 : ∀ w, 1 ≤ w → w < 29 → rowOK 29 w = true := by decide +kernel

lemma c47_1 : ∀ w, 1 ≤ w → w < 7 → rowOK 47 w = true := by decide +kernel

lemma c47_7 : ∀ w, 7 ≤ w → w < 15 → rowOK 47 w = true := by decide +kernel

lemma c47_15 : ∀ w, 15 ≤ w → w < 47 → rowOK 47 w = true := by decide +kernel

lemma ok47 : ∀ w, 1 ≤ w → w < 47 → rowOK 47 w = true :=
  okOf c47_1 (okOf c47_7 c47_15)

lemma c58_1 : ∀ w, 1 ≤ w → w < 4 → rowOK 58 w = true := by decide +kernel

lemma c58_4 : ∀ w, 4 ≤ w → w < 8 → rowOK 58 w = true := by decide +kernel

lemma c58_8 : ∀ w, 8 ≤ w → w < 13 → rowOK 58 w = true := by decide +kernel

lemma c58_13 : ∀ w, 13 ≤ w → w < 19 → rowOK 58 w = true := by decide +kernel

lemma c58_19 : ∀ w, 19 ≤ w → w < 28 → rowOK 58 w = true := by decide +kernel

lemma c58_28 : ∀ w, 28 ≤ w → w < 58 → rowOK 58 w = true := by decide +kernel

lemma ok58 : ∀ w, 1 ≤ w → w < 58 → rowOK 58 w = true :=
  okOf c58_1 (okOf c58_4 (okOf c58_8 (okOf c58_13 (okOf c58_19 c58_28))))

lemma c61_1 : ∀ w, 1 ≤ w → w < 4 → rowOK 61 w = true := by decide +kernel

lemma c61_4 : ∀ w, 4 ≤ w → w < 7 → rowOK 61 w = true := by decide +kernel

lemma c61_7 : ∀ w, 7 ≤ w → w < 11 → rowOK 61 w = true := by decide +kernel

lemma c61_11 : ∀ w, 11 ≤ w → w < 16 → rowOK 61 w = true := by decide +kernel

lemma c61_16 : ∀ w, 16 ≤ w → w < 22 → rowOK 61 w = true := by decide +kernel

lemma c61_22 : ∀ w, 22 ≤ w → w < 31 → rowOK 61 w = true := by decide +kernel

lemma c61_31 : ∀ w, 31 ≤ w → w < 61 → rowOK 61 w = true := by decide +kernel

lemma ok61 : ∀ w, 1 ≤ w → w < 61 → rowOK 61 w = true :=
  okOf c61_1 (okOf c61_4 (okOf c61_7 (okOf c61_11 (okOf c61_16 (okOf c61_22 c61_31)))))

lemma c71_1 : ∀ w, 1 ≤ w → w < 3 → rowOK 71 w = true := by decide +kernel

lemma c71_3 : ∀ w, 3 ≤ w → w < 5 → rowOK 71 w = true := by decide +kernel

lemma c71_5 : ∀ w, 5 ≤ w → w < 7 → rowOK 71 w = true := by decide +kernel

lemma c71_7 : ∀ w, 7 ≤ w → w < 9 → rowOK 71 w = true := by decide +kernel

lemma c71_9 : ∀ w, 9 ≤ w → w < 12 → rowOK 71 w = true := by decide +kernel

lemma c71_12 : ∀ w, 12 ≤ w → w < 15 → rowOK 71 w = true := by decide +kernel

lemma c71_15 : ∀ w, 15 ≤ w → w < 18 → rowOK 71 w = true := by decide +kernel

lemma c71_18 : ∀ w, 18 ≤ w → w < 22 → rowOK 71 w = true := by decide +kernel

lemma c71_22 : ∀ w, 22 ≤ w → w < 27 → rowOK 71 w = true := by decide +kernel

lemma c71_27 : ∀ w, 27 ≤ w → w < 33 → rowOK 71 w = true := by decide +kernel

lemma c71_33 : ∀ w, 33 ≤ w → w < 43 → rowOK 71 w = true := by decide +kernel

lemma c71_43 : ∀ w, 43 ≤ w → w < 71 → rowOK 71 w = true := by decide +kernel

lemma ok71 : ∀ w, 1 ≤ w → w < 71 → rowOK 71 w = true :=
  okOf c71_1 (okOf c71_3 (okOf c71_5 (okOf c71_7 (okOf c71_9 (okOf c71_12
    (okOf c71_15 (okOf c71_18 (okOf c71_22 (okOf c71_27 (okOf c71_33 c71_43))))))))))

theorem checked : P3 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_term _ ok0
  · exact not_term _ ok1
  · exact not_term _ ok2
  · exact not_term _ ok3
  · exact not_term _ ok4
  · exact not_term _ ok5
  · exact not_term _ ok6
  · exact not_term _ ok8
  · exact not_term _ ok9
  · exact not_term _ ok10
  · exact not_term _ ok11
  · exact not_term _ ok15
  · exact not_term _ ok16
  · exact not_term _ ok17
  · exact not_term _ ok19
  · exact not_term _ ok22
  · exact not_term _ ok27
  · exact not_term _ ok29
  · exact not_term _ ok47
  · exact not_term _ ok58
  · exact not_term _ ok61
  · exact not_term _ ok71
end Finite3

theorem all_primes (h1 : H1) (h2 : H2) : ∀ p : ℕ, p.Prime → 73 ≤ p → IsTerm p := by
  intro p hp h73
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hne : p % 3 ≠ 0 := prime_mod_three_ne_zero hp h73
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · exact h1 p hp h73 h
  · exact h2 p hp h73 h

theorem descent (hprime : ∀ p : ℕ, p.Prime → 73 ≤ p → IsTerm p) (h2 : P2) (h3 : P3) :
    ∀ n : ℕ, 50 < n → a n = n + 21 := by
  intro n hn
  classical
  have hall := all_terms hprime h2
  have hfilter : (Finset.range 72).filter IsTerm = Finset.range 72 \ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    exact ⟨fun ⟨hk, ht⟩ => ⟨hk, fun hE => h3 k hE ht⟩, fun ⟨hk, hE⟩ => ⟨hk, h2.1 k hk hE⟩⟩
  have h72 : Nat.count IsTerm 72 = 50 := by
    rw [Nat.count_eq_card_filter_range, hfilter]
    decide
  have hcount : ∀ j : ℕ, Nat.count IsTerm (72 + j) = 50 + j := by
    intro j
    induction j with
    | zero => simpa using h72
    | succ j ih => rw [← add_assoc, Nat.count_succ, ih, if_pos (hall _ (by omega)), add_assoc]
  have key := Nat.nth_count (p := IsTerm) (hall (72 + (n - 51)) (by omega))
  rw [hcount] at key
  rw [a, show n - 1 = 50 + (n - 51) by omega, key]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274334.main := by
  intro h1 h2
  have hprime : ∀ p : ℕ, p.Prime → 73 ≤ p → IsTerm p := all_primes h1 h2
  exact descent hprime Finite2.checked Finite3.checked

end OMA.R_oeis_a274334_R2
