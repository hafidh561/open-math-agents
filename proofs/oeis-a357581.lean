import OMAStatements.S_oeis_a357581
import Mathlib

open OMA.S_oeis_a357581
open List

namespace Z

/-- Sums of the maximal runs of positive entries. -/
def prs (o : ℤ) : List ℤ → List ℤ
  | [] => if 0 < o then [o] else []
  | x :: xs =>
      if 0 < x then prs (o + x) xs
      else (if 0 < o then [o] else []) ++ prs 0 xs

/-- Add `x` to the first entry. -/
def bump (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: A => (y + x) :: A

theorem shift : ∀ (R : List ℤ) (o x : ℤ), 0 < o → 0 ≤ x →
    prs (o + x) R = bump x (prs o R)
  | [], o, x, h, ε => by
    show (if 0 < o + x then [o + x] else []) = bump x (if 0 < o then [o] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, o, x, h, ε => by
    show (if 0 < r then prs (o + x + r) R
        else (if 0 < o + x then [o + x] else []) ++ prs 0 R) =
      bump x (if 0 < r then prs (o + r) R
        else (if 0 < o then [o] else []) ++ prs 0 R)
    by_cases ι : 0 < r
    · rw [if_pos ι, if_pos ι, show o + x + r = o + r + x from by ring]
      exact shift R (o + r) x (by omega) ε
    · rw [if_neg ι, if_neg ι, if_pos (by omega), if_pos h]
      rfl

theorem seg (f : ℕ → ℤ) (p r : ℕ) :
    (range (p + r)).map f = (range p).map f ++ (range r).map (fun t => f (p + t)) := by
  rw [range_add, map_append, map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem P : ∀ (p : ℕ) (f : ℕ → ℤ) (o : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    prs o ((range p).map f ++ R) =
      prs (o + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f o R _; simp
  | succ p ih =>
    intro f o R h
    rw [range_succ_eq_map, map_cons, map_map, cons_append]
    show (if 0 < f 0 then prs (o + f 0) ((range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (o + f 0) R (fun t δ => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem Z : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    prs 0 ((range p).map f ++ R) = prs 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [range_succ_eq_map, map_cons, map_map, cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      prs 0 ((range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), nil_append]
    exact ih (f ∘ Nat.succ) R (fun t δ => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem Zacc (p : ℕ) (f : ℕ → ℤ) (o : ℤ) (R : List ℤ) (ν : 0 < o)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    prs o ((range (p + 1)).map f ++ R) = o :: prs 0 R := by
  rw [range_succ_eq_map, map_cons, map_map, cons_append]
  show (if 0 < f 0 then _ else (if 0 < o then [o] else []) ++
    prs 0 ((range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos ν,
    Z p (f ∘ Nat.succ) R (fun t δ => h (t + 1) (by omega))]
  rfl

theorem Zend (r : ℕ) (f : ℕ → ℤ) (o : ℤ) (ν : 0 < o) (h : ∀ t, t < r → f t ≤ 0) :
    prs o ((range r).map f) = [o] := by
  cases r with
  | zero =>
    show (if 0 < o then [o] else []) = [o]
    rw [if_pos ν]
  | succ r =>
    have := Zacc r f o [] ν h
    rw [append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def cov : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z

/-- Intervals listed with strictly decreasing end points. -/
def Val : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ Val (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def clI : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | o, _, [] => [o]
  | o, bl, q :: r => if q.2 < bl then o :: clI (q.2 - q.1) q.1 r
      else clI (o + (q.2 - q.1)) q.1 r

theorem clIb : ∀ (r : List (ℤ × ℤ)) (o bl x : ℤ),
    clI (o + x) bl r = bump x (clI o bl r)
  | [], o, bl, x => rfl
  | q :: r, o, bl, x => by
    show (if q.2 < bl then (o + x) :: clI (q.2 - q.1) q.1 r
        else clI (o + x + (q.2 - q.1)) q.1 r) =
      bump x (if q.2 < bl then o :: clI (q.2 - q.1) q.1 r
        else clI (o + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show o + x + (q.2 - q.1) = o + (q.2 - q.1) + x from by ring]
      exact clIb r _ _ x

theorem valle : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), Val (q0 :: J) →
    ∀ q ∈ q0 :: J, q.2 ≤ q0.2 ∧ q.1 ≤ q0.1 ∧ q.1 < q.2
  | [], q0, h => by
    intro q β
    rw [mem_singleton] at β
    subst β
    exact ⟨le_rfl, le_rfl, h⟩
  | q1 :: J, q0, h => by
    obtain ⟨C, E, σ, τ⟩ := h
    intro q β
    rcases mem_cons.mp β with rfl | β
    · exact ⟨le_rfl, le_rfl, C⟩
    · have := valle J q1 τ q β
      exact ⟨by omega, by omega, this.2.2⟩

theorem cov0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    cov J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z = 0
    rw [if_neg (by have := h q mem_cons_self; omega),
      ih (fun q' hq' => h q' (mem_cons_of_mem _ hq'))]
    rfl

theorem covnn (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ cov J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `μ, μ - 1, ...`. -/
def sw (I : List (ℤ × ℤ)) (μ : ℤ) (n : ℕ) : List ℤ :=
  (range n).map (fun t : ℕ => cov I (μ - (t : ℤ)))

theorem one (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t δ => h t (Finset.mem_range.mp δ))]
  simp

/-- The parts of a sweep are the cluster sums. -/
theorem AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), Val ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    prs 0 (sw ((b, a) :: I) a n) = clI (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n ξ hn
    have hba : b < a := ξ
    have hn' := hn (b, a) mem_cons_self
    obtain ⟨p, θ⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold sw
    rw [seg, P p _ 0 _ (fun t δ => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      one p _ (fun t δ => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      Zend r _ _ (by omega) (fun t δ => by
        show (if b < a - ((p + t : ℕ) : ℤ) ∧ a - ((p + t : ℕ) : ℤ) ≤ a then (1 : ℤ) else 0) + 0 ≤ 0
        rw [if_neg (by push_cast; omega)]
        norm_num)]
    show [(0 : ℤ) + p] = [a - b]
    rw [θ]
    simp
  | cons q2 I' ih =>
    intro b a n ξ hn
    obtain ⟨b2, K⟩ := q2
    obtain ⟨hba, ha2, hb2, Ω⟩ := ξ
    simp only at hba ha2 hb2
    have π := valle I' (b2, K) Ω
    have hb2a2 : b2 < K := (π (b2, K) mem_cons_self).2.2
    have Ξ : ∀ z : ℤ, K < z → cov ((b2, K) :: I') z = 0 := fun z η =>
      cov0 _ z (fun q β => by have := (π q β).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ K → 0 < cov ((b2, K) :: I') z := by
      intro z C E
      show 0 < (if b2 < z ∧ z ≤ K then (1 : ℤ) else 0) + cov I' z
      rw [if_pos ⟨C, E⟩]
      have := covnn I' z
      omega
    have χ : ∀ z : ℤ, cov ((b, a) :: (b2, K) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + cov ((b2, K) :: I') z := fun z => rfl
    have hn2 := hn (b2, K) (mem_cons_of_mem _ mem_cons_self)
    simp only at hn2
    by_cases hgap : K < b
    · obtain ⟨p, θ⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
      obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - K - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((g + 1) + n'') := ⟨n - p - (g + 1), by omega⟩
      have hih := ih b2 K n'' Ω (fun q β => by
        have := hn q (mem_cons_of_mem _ β)
        push_cast at this
        omega)
      unfold sw at hih ⊢
      rw [seg, seg, P p _ 0 _ (fun t δ => by
          rw [χ, if_pos (by omega), Ξ _ (by omega)]
          norm_num),
        one p _ (fun t δ => by
          rw [χ, if_pos (by omega), Ξ _ (by omega)]
          norm_num),
        Zacc g _ _ _ (by omega) (fun t δ => by
          show cov ((b, a) :: (b2, K) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [χ, if_neg (by push_cast; omega), Ξ _ (by push_cast; omega)]
          norm_num)]
      have Φ : (range n'').map (fun t => cov ((b, a) :: (b2, K) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (range n'').map (fun t : ℕ => cov ((b2, K) :: I') (K - (t : ℤ))) := by
        apply map_congr_left
        intro t _
        rw [χ, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [Φ, hih]
      show (0 + (p : ℤ)) :: _ = (if K < b then (a - b) :: clI (K - b2) b2 I'
        else clI (a - b + (K - b2)) b2 I')
      rw [if_pos hgap, θ, zero_add]
    · obtain ⟨p, θ⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - K by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ K - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((k1 + 1) + n'') := ⟨n - p - (k1 + 1), by omega⟩
      have hih := ih b2 K ((k1 + 1) + n'') Ω (fun q β => by
        have := hn q (mem_cons_of_mem _ β)
        push_cast at this ⊢
        omega)
      unfold sw at hih ⊢
      have hg1pos : ∀ t, t < k1 + 1 → 0 < cov ((b2, K) :: I') (K - (t : ℤ)) :=
        fun t δ => hJ1 _ (by omega) (by omega)
      rw [seg, P (k1 + 1) _ 0 _ hg1pos] at hih
      rw [seg, seg, P p _ 0 _ (fun t δ => by
          rw [χ, if_pos (by omega), Ξ _ (by omega)]
          norm_num),
        one p _ (fun t δ => by
          rw [χ, if_pos (by omega), Ξ _ (by omega)]
          norm_num),
        P (k1 + 1) _ _ _ (fun t δ => by
          show 0 < cov ((b, a) :: (b2, K) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [χ]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have Φ : (range n'').map (fun t => cov ((b, a) :: (b2, K) :: I')
          (a - ((p + (k1 + 1 + t) : ℕ) : ℤ))) =
          (range n'').map (fun t => cov ((b2, K) :: I')
            (K - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply map_congr_left
        intro t _
        rw [χ, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (k1 + 1), cov ((b, a) :: (b2, K) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (k1 + 1), cov ((b2, K) :: I') (K - (t : ℤ)) + k1 := by
        have e : ∀ t ∈ Finset.range (k1 + 1), cov ((b, a) :: (b2, K) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            cov ((b2, K) :: I') (K - (t : ℤ)) + (if t < k1 then 1 else 0) := by
          intro t δ
          rw [Finset.mem_range] at δ
          rw [χ, show a - ((p + t : ℕ) : ℤ) = K - (t : ℤ) from by push_cast; omega]
          by_cases h : t < k1
          · rw [if_pos (by omega), if_pos h]
            ring
          · rw [if_neg (by omega), if_neg h]
            ring
        have hind : ∑ x ∈ Finset.range (k1 + 1), (if x < k1 then (1 : ℤ) else 0) = k1 := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl k1), add_zero,
            one k1 _ (fun t δ => by rw [if_pos δ])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (k1 + 1),
          cov ((b2, K) :: I') (K - (t : ℤ)) :=
        Finset.sum_pos (fun t δ => hg1pos t (Finset.mem_range.mp δ)) ⟨0, by simp⟩
      rw [Φ, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (k1 + 1),
          cov ((b2, K) :: I') (K - (t : ℤ)) + (k1 : ℤ)) =
          (0 + ∑ t ∈ Finset.range (k1 + 1), cov ((b2, K) :: I') (K - (t : ℤ))) +
            (a - b) from by omega,
        shift _ _ _ (by omega) (by omega), hih, ← clIb]
      show _ = (if K < b then (a - b) :: clI (K - b2) b2 I'
        else clI (a - b + (K - b2)) b2 I')
      rw [if_neg hgap, add_comm]

theorem row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have C := Nat.sqrt_le' (8 * j + 1)
  have E := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at C E
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at E
    · exact h
  obtain ⟨r, ι⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← ι]
  have a1 : 2 * r + 1 ≤ s := by omega
  have K : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul K K
  simp only [Nat.succ_eq_add_one] at E
  constructor <;> nlinarith

theorem le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨C, E⟩ := row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra Y
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- Position `q` (counted from the centre) lies in one of the legs `k, k+1, ...`. -/
theorem tail (n k q : ℕ) (α : 1 ≤ k) (β : 1 ≤ q) :
    q ≤ srsLegTail n k ↔ k * (k + 2 * q - 1) ≤ 2 * n := by
  unfold srsLegTail
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e1 : c + 1 + 2 * (p + 1) - 1 = c + 2 * p + 2 := by omega
  rw [e1]
  obtain ⟨t, δ⟩ := Nat.even_mul_succ_self (c + 1)
  have hL : (c + 1) * (c + 2 * p + 2) = (c + 1) * (c + 1 + 1) + 2 * (p * (c + 1)) := by ring
  by_cases h : 1 ≤ c + 1 ∧ (c + 1) * (c + 1 + 1) ≤ 2 * n
  · rw [if_pos h, Nat.le_div_iff_mul_le (by omega : 0 < 2 * (c + 1))]
    have Θ : (p + 1) * (2 * (c + 1)) = 2 * (p * (c + 1)) + 2 * (c + 1) := by ring
    rw [Θ, hL]
    have E := h.2
    generalize (c + 1) * (c + 1 + 1) = R at δ E ⊢
    generalize p * (c + 1) = M
    omega
  · rw [if_neg h]
    constructor
    · intro ρ
      omega
    · intro ρ
      exfalso
      apply h
      refine ⟨by omega, ?_⟩
      rw [hL] at ρ
      omega

theorem anti (n k : ℕ) (α : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have C := (tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (tail n k _ α h).mpr
    refine le_trans ?_ C
    exact Nat.mul_le_mul (by omega) (by omega)

theorem anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m F ih => exact le_trans (anti n m (by omega)) ih

theorem eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with ρ | ρ
    · omega
    · exact (h x ρ).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with ρ | ρ
    · omega
    · exact (h y ρ).mpr le_rfl

theorem T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `o`, have already been read). -/

theorem flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((range r).map fun idx => replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [range_succ, map_append, flatten_append, length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
    ∑ i ∈ Finset.range j, f (i + 1) ≤ t → t < ∑ i ∈ Finset.range (j + 1), f (i + 1) →
    (((range r).map fun idx => replicate (f (idx + 1)) (g (idx + 1))).flatten).getD t 0 =
      g (j + 1) := by
  intro r
  induction r with
  | zero => intro j t W; omega
  | succ r ih =>
    intro j t W C E
    rw [range_succ, map_append, flatten_append]
    simp only [map_cons, map_nil, flatten_cons, flatten_nil, append_nil]
    have hlen := flen f g r
    by_cases hjr : j < r
    · have hmono : ∑ i ∈ Finset.range (j + 1), f (i + 1) ≤ ∑ i ∈ Finset.range r, f (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih j t hjr C E
    · have hjr' : j = r := by omega
      subst hjr'
      rw [Finset.sum_range_succ] at E
      rw [getD_append_right _ _ _ _ (by rw [hlen]; exact C), hlen]
      exact getD_replicate _ (by omega)

/-- For `n = 2^s m` with `m` odd, the width of leg `j` is the number of divisors `d` of `m` with
`d ≤ j < 2^(s+1) d`. -/
theorem width (s m j : ℕ) (F : m % 2 = 1) (W : j ≤ 2 ^ s * m) :
    srsLegWidth (2 ^ s * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 ^ s * m) i else -a237048 (2 ^ s * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 ^ s * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases C : i % 2 = 1
    · have ρ : ¬ (i % 2 = 0) := by omega
      simp [C, ρ]
    · have ρ : i % 2 = 0 := by omega
      simp [C, ρ]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have θ : 0 < 2 ^ s := by positivity
  have O : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]
    ring
  have Δ : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c Y
    by_contra ho
    have ρ : i % 2 = 0 := by omega
    rw [Y, Nat.mul_mod, ρ] at F
    simp at F
  have c1 : (Finset.Icc 1 j).filter (fun i => i % 2 = 1 ∧ i ∣ 2 ^ s * m) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, E⟩, σ, τ⟩
      have Y : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨(Nat.Coprime.pow_right s Y).dvd_of_dvd_mul_left τ, by omega⟩, E⟩
    · rintro ⟨⟨C, _⟩, σ⟩
      obtain ⟨c, Y⟩ := C
      refine ⟨⟨?_, σ⟩, Δ i c Y, Dvd.dvd.mul_left ⟨c, Y⟩ (2 ^ s)⟩
      rcases Nat.eq_zero_or_pos i with ρ | ρ
      · subst ρ
        omega
      · exact ρ
  have c2 : (Finset.Icc 1 j).filter (fun i => i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2)) =
      (m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).image (fun d => 2 ^ (s + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨C, E⟩, σ, τ⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at τ
      obtain ⟨t, δ⟩ := τ
      have e : 2 ^ s * m = 2 * h * t + h := by omega
      have e2 : h * (2 * t + 1) = 2 ^ s * m := by
        rw [e]
        ring
      have hcop : Nat.Coprime (2 ^ s) (2 * t + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      obtain ⟨d, rfl⟩ : 2 ^ s ∣ h := hcop.dvd_of_dvd_mul_right ⟨m, e2⟩
      have e3 : 2 ^ s * (d * (2 * t + 1)) = 2 ^ s * m := by
        rw [← e2]
        ring
      have e4 : d * (2 * t + 1) = m := Nat.eq_of_mul_eq_mul_left θ e3
      refine ⟨d, ⟨⟨⟨2 * t + 1, e4.symm⟩, by omega⟩, ?_⟩, ?_⟩
      · rw [O]
        have : 2 * 2 ^ s * d = 2 * (2 ^ s * d) := by ring
        omega
      · rw [O]
        ring
    · rintro ⟨d, ⟨⟨⟨c, Y⟩, _⟩, σ⟩, rfl⟩
      have hc1 : c % 2 = 1 := Δ c d (by rw [Y]; ring)
      have ψ : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with ρ | ρ
        · subst ρ
          omega
        · exact ρ
      have e : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
        rw [O]
        ring
      have hpd : 1 ≤ 2 ^ s * d := Nat.mul_pos θ ψ
      refine ⟨⟨by omega, σ⟩, by omega, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, c = 2 * u + 1 := ⟨c / 2, by omega⟩
      rw [e, show 2 * (2 ^ s * d) / 2 = 2 ^ s * d from by omega]
      refine ⟨u, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [Y, hu]
      ring
  have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by positivity) hab
  rw [c1, c2, Finset.card_image_of_injective _ hinj]
  have hMd : ∀ d : ℕ, d ≤ 2 ^ (s + 1) * d := fun d => Nat.le_mul_of_pos_left d (by positivity)
  have γ := Finset.card_filter_add_card_filter_not (s := m.divisors.filter (fun d => d ≤ j))
    (fun d => 2 ^ (s + 1) * d ≤ j)
  rw [Finset.filter_filter, Finset.filter_filter] at γ
  have e1 : m.divisors.filter (fun d => d ≤ j ∧ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j) := by
    apply Finset.filter_congr
    intro d _
    have := hMd d
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : m.divisors.filter (fun d => d ≤ j ∧ ¬ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at γ
  have hs' : ((m.divisors.filter (fun d => d ≤ j)).card : ℤ) =
      ((m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).card : ℤ) +
        ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
    exact_mod_cast γ.symm
  linarith

theorem T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply eq
  intro q β
  rw [tail _ _ _ le_rfl β]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem Td (s d c : ℕ) (X : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply eq
  intro q β
  rw [tail _ _ _ X β, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem TMd (s d c : ℕ) (X : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) X
  apply eq
  intro q β
  rw [tail _ _ _ hpos β, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem Hget (n t : ℕ) (δ : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := row n
  have ρ : srsLegTail n (srsRowLen n + 1) = 0 := T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := T1 n
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, zero_add] at this
    omega
  obtain ⟨j, W⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have π := Nat.find_le (h := hex) (show srsLegTail n (srsRowLen n + 1) < n - t by omega)
  rw [W] at hspec π
  refine ⟨j + 1, by omega, π, hspec, by omega, ?_⟩
  have c1 := cum n j
  have c2 := cum n (j + 1)
  exact fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := row n
  have ρ : srsLegTail n (srsRowLen n + 1) = 0 := T0 _ _ hrow.2
  have c := cum n (srsRowLen n)
  have hT1 := T1 n
  have := flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((range (srsRowLen n)).map fun idx => replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem Hval (s m t : ℕ) (F : m % 2 = 1) (δ : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, C, E, hv⟩ := Hget (2 ^ s * m) t δ
  have hjn : j ≤ 2 ^ s * m := by
    have h := (le (2 ^ s * m) j).mp hjr
    by_contra Y
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, width s m j F hjn]
  unfold w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d X
    have ψ : 1 ≤ d := Nat.pos_of_mem_divisors X
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) ψ
    constructor
    · rintro ⟨a1, K⟩
      have b1 := anti' (2 ^ s * m) d ψ j a1
      have b2 := anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, K⟩
      constructor
      · by_contra Y
        have := anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra Y
        have := anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem wle (s m x : ℕ) (h : 0 < w s m x) : x ≤ 2 ^ s * m := by
  unfold w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, X⟩ := h
  rw [Finset.mem_filter] at X
  have := anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors X.1)
  rw [T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem Fval (s m t : ℕ) (F : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases δ : t < 2 ^ s * m
  · rw [if_pos δ, getD_append _ _ _ _ (by rw [hlen]; exact δ)]
    exact Hval s m t F δ
  · rw [if_neg δ, getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, tget]
    by_cases E : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [getD_reverse _ (by rw [hlen]; exact E), hlen,
        Hval s m _ F (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [getD_eq_default _ _ (by rw [length_reverse, hlen]; omega)]
      have η : w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [η]
      rfl

theorem sdmem (n d : ℕ) (hn : 1 ≤ n) : d ∈ sortedDivisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold sortedDivisors
  rw [mem_filter, mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem sdpw (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  Pairwise.filter _ pairwise_lt_range

theorem sdnd (n : ℕ) : (sortedDivisors n).Nodup :=
  Nodup.filter _ nodup_range

theorem sdhead (n : ℕ) (hn : 1 ≤ n) : ∃ tl, sortedDivisors n = 1 :: tl := by
  have C : 1 ∈ sortedDivisors n := (sdmem n 1 hn).mpr ⟨le_rfl, one_dvd n⟩
  have υ := sdpw n
  have Γ := fun x => sdmem n x hn
  generalize sortedDivisors n = D at C υ Γ
  cases D with
  | nil => simp at C
  | cons x tl =>
    have hx1 := ((Γ x).mp mem_cons_self).1
    rcases mem_cons.mp C with h | h
    · exact ⟨tl, by rw [← h]⟩
    · have := (pairwise_cons.mp υ).1 1 h
      omega

theorem sdfin (n : ℕ) (hn : 1 ≤ n) : (sortedDivisors n).toFinset = n.divisors := by
  ext d
  rw [mem_toFinset, sdmem n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem covmap (G : ℕ → ℤ × ℤ) (z : ℤ) : ∀ V : List ℕ, V.Nodup →
    cov (V.map G) z =
      ((V.toFinset.filter (fun d => (G d).1 < z ∧ z ≤ (G d).2)).card : ℤ)
  | [], _ => by simp [cov]
  | d :: V, h => by
    rw [nodup_cons] at h
    show (if (G d).1 < z ∧ z ≤ (G d).2 then 1 else 0) + cov (V.map G) z = _
    rw [covmap G z V h.2, toFinset_cons, Finset.filter_insert]
    by_cases Y : (G d).1 < z ∧ z ≤ (G d).2
    · rw [if_pos Y, if_pos Y, Finset.card_insert_of_notMem (fun F =>
        h.1 (mem_toFinset.mp (Finset.mem_filter.mp F).1))]
      push_cast
      ring
    · rw [if_neg Y, if_neg Y]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with C | C <;>
    rcases Nat.mod_two_eq_zero_or_one c with E | E <;>
    simp [Nat.mul_mod, C, E] at h ⊢

theorem ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem J (s d c d' N : ℕ) (F : (d * c) % 2 = 1) (he : d * c = d' * N) (h : d < d')
    (ψ : 1 ≤ d) :
    Az s (d * c) d' < Az s (d * c) d ∧
      Bz s (d * c) d' < Bz s (d * c) d ∧
      (Az s (d * c) d' < Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have θ := par d c F
  have hp' := par d' N (by rw [← he]; exact F)
  have hc'1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with ρ | ρ
    · rw [ρ] at hp'
      omega
    · exact ρ
  have hcc : N < c := by
    by_contra Y
    have C : d * c ≤ d * N := Nat.mul_le_mul_left d (by omega)
    have E : d * N < d' * N := Nat.mul_lt_mul_of_pos_right h hc'1
    omega
  have O : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c ψ
  have e2 : (d * c) / d' = N := by rw [he]; exact Nat.mul_div_cancel_left N (by omega)
  have m1 : 2 ^ (s + 1) * (N + 1) ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_left _ hcc
  have m2 : 2 ^ (s + 1) * (d + 1) ≤ 2 ^ (s + 1) * d' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  have v1 := ev s c
  have v2 := ev s N
  have v3 := ev s d
  have v4 := ev s d'
  unfold Az Bz
  rw [e1, e2]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hge
    have σ : c * d ≤ N * (2 ^ (s + 1) * d) := by
      calc c * d = d' * N := by rw [← he]; ring
        _ ≤ (2 ^ (s + 1) * d) * N := Nat.mul_le_mul_right N (by omega)
        _ = N * (2 ^ (s + 1) * d) := by ring
    have τ : c ≤ 2 ^ (s + 1) * N := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ ψ
      calc c * d ≤ N * (2 ^ (s + 1) * d) := σ
        _ = 2 ^ (s + 1) * N * d := by ring
    omega
  · intro hlt
    have σ : 2 ^ (s + 1) * N * d < c * d := by
      calc 2 ^ (s + 1) * N * d = N * (2 ^ (s + 1) * d) := by ring
        _ < N * d' := Nat.mul_lt_mul_of_pos_left hlt hc'1
        _ = c * d := by rw [Nat.mul_comm c d, he]; ring
    have τ : 2 ^ (s + 1) * N < c := Nat.lt_of_mul_lt_mul_right σ
    omega

theorem Jpos (s d c : ℕ) (F : (d * c) % 2 = 1) (ψ : 1 ≤ d) :
    Bz s (d * c) d < Az s (d * c) d ∧
      2 * (Az s (d * c) d - Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have θ := par d c F
  have hc1 : 1 ≤ c := by omega
  have O : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c ψ
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c O
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d O
  have v1 := ev s c
  have v3 := ev s d
  unfold Az Bz
  rw [e1]
  constructor
  · omega
  · have hA : (((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - (d : ℤ)) / 2 * 2 = ((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - d := by
      omega
    have hB : (((c : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2 * 2 = (c : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ) := by
      omega
    push_cast at hA hB ⊢
    linear_combination hA - hB

/-- The interval of the divisor `d` of the odd part. -/
def ivJ (s m d : ℕ) : ℤ × ℤ := (Bz s m d, Az s m d)

theorem dir (s d c x : ℕ) (ψ : 1 ≤ d) (ε : 1 ≤ x) (z : ℤ) (η : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) d < z ∧ z ≤ Az s (d * c) d) := by
  rw [TMd s d c ψ, Td s d c ψ]
  unfold Az Bz
  rw [Nat.mul_div_cancel_left c ψ]
  omega

theorem mir (s d c x : ℕ) (F : (d * c) % 2 = 1) (ε : 1 ≤ x) (z : ℤ) (η : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) c < z ∧ z ≤ Az s (d * c) c) := by
  have θ := par d c F
  have ψ : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := ev s c
  have v3 := ev s d
  rw [TMd s d c ψ, Td s d c ψ]
  unfold Az Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem F1 (s m t : ℕ) (F : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      cov ((sortedDivisors m).map (ivJ s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [Fval s m t F, covmap _ _ _ (sdnd m),
    sdfin m hm1]
  unfold w
  congr 1
  by_cases δ : t < 2 ^ s * m
  · rw [if_pos δ]
    congr 1
    apply Finset.filter_congr
    intro d X
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp X).1
    have ψ : 1 ≤ d := Nat.pos_of_mem_divisors X
    exact dir s d c _ ψ (by omega) _ (by push_cast [Nat.cast_sub δ.le]; ring)
  · rw [if_neg δ]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d X
      rw [Finset.mem_coe, Finset.mem_filter] at X ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp X.1).1
      have θ := par d c F
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (mir s d c _ F (by omega) _ (by omega)).mp X.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, κ⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at κ
      subst κ
      have θ := par f e F
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (mir s f e _ F (by omega) _ (by omega)).mpr he.2⟩
    · intro d X
      rw [Finset.mem_coe, Finset.mem_filter] at X
      exact Nat.div_div_self (Nat.mem_divisors.mp X.1).1 (by omega)
    · intro d X
      rw [Finset.mem_coe, Finset.mem_filter] at X
      exact Nat.div_div_self (Nat.mem_divisors.mp X.1).1 (by omega)

theorem full (s m : ℕ) (F : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = sw ((sortedDivisors m).map (ivJ s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := Hlen (2 ^ s * m)
  have α : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold sw
    rw [length_append, length_tail, length_reverse, hlen, length_map,
      length_range]
    omega
  · intro i C E
    rw [← getD_eq_getElem _ 0 C, F1 s m i F]
    simp only [sw, getElem_map, getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def scan (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | o, _, [] => [o]
  | o, v, y :: A => if R v y then o :: scan R g (g y) y A
      else scan R g (o + g y) y A

theorem cls (G : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((G y).2 < (G x).1 ↔ R x y = true)) :
    ∀ (A : List ℕ) (o : ℤ) (v : ℕ), (v :: A).Pairwise (· < ·) →
      (∀ x ∈ v :: A, P x) →
      clI o (G v).1 (A.map G) =
        scan R (fun y => (G y).2 - (G y).1) o v A := by
  intro A
  induction A with
  | nil => intro o v _ _; rfl
  | cons y A ih =>
    intro o v υ Θ
    have hly : v < y := (pairwise_cons.mp υ).1 y mem_cons_self
    have ω := (pairwise_cons.mp υ).2
    have Λ : ∀ x ∈ y :: A, P x := fun x ε => Θ x (mem_cons_of_mem _ ε)
    have hiff := H v y (Θ v mem_cons_self) (Λ y mem_cons_self) hly
    show (if (G y).2 < (G v).1 then o :: clI ((G y).2 - (G y).1) (G y).1 (A.map G)
        else clI (o + ((G y).2 - (G y).1)) (G y).1 (A.map G)) =
      (if R v y then o :: scan R (fun y => (G y).2 - (G y).1) ((G y).2 - (G y).1) y A
        else scan R (fun y => (G y).2 - (G y).1) (o + ((G y).2 - (G y).1)) y A)
    by_cases ι : R v y = true
    · rw [if_pos (hiff.mpr ι), if_pos ι, ih _ _ ω Λ]
    · rw [if_neg (fun h => ι (hiff.mp h)), if_neg ι, ih _ _ ω Λ]

theorem vmap (G : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (G y).2 < (G x).2 ∧ (G y).1 < (G x).1)
    (Hp : ∀ x, P x → (G x).1 < (G x).2) :
    ∀ (A : List ℕ) (v : ℕ), (v :: A).Pairwise (· < ·) → (∀ x ∈ v :: A, P x) →
      Val ((v :: A).map G) := by
  intro A
  induction A with
  | nil =>
    intro v _ Θ
    exact Hp v (Θ v mem_cons_self)
  | cons y A ih =>
    intro v υ Θ
    have hly : v < y := (pairwise_cons.mp υ).1 y mem_cons_self
    have Λ : ∀ x ∈ y :: A, P x := fun x ε => Θ x (mem_cons_of_mem _ ε)
    have F := Hm v y (Θ v mem_cons_self) (Λ y mem_cons_self) hly
    exact ⟨Hp v (Θ v mem_cons_self), F.1, F.2,
      ih y (pairwise_cons.mp υ).2 Λ⟩

theorem Jm (s m d d' : ℕ) (F : m % 2 = 1) (X : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (ψ : 1 ≤ d) :
    Az s m d' < Az s m d ∧
      Bz s m d' < Bz s m d ∧
      (Az s m d' < Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := X
  obtain ⟨N, hc'⟩ := hd'
  exact J s d c d' N F hc' h ψ

theorem Jposm (s m d : ℕ) (F : m % 2 = 1) (X : d ∣ m) (ψ : 1 ≤ d) :
    Bz s m d < Az s m d ∧
      2 * (Az s m d - Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := X
  exact Jpos s d c F ψ

/-- The parts of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem parts (s m : ℕ) (F : m % 2 = 1) (V : List ℕ) (Q : sortedDivisors m = 1 :: V) :
    prs 0 (srsWidthsFull (2 ^ s * m)) = scan (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => Az s m d - Bz s m d)
      (Az s m 1 - Bz s m 1) 1 V := by
  have hm1 : 1 ≤ m := by omega
  have υ := sdpw m
  have Γ : ∀ x ∈ (1 :: V), 1 ≤ x ∧ x ∣ m := fun x ε => by
    rw [← Q] at ε
    exact (sdmem m x hm1).mp ε
  rw [Q] at υ
  have hA1 : Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have ξ := vmap (ivJ s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y ε ζ hxy => by
      have := Jm s m x y F ε.2 ζ.2 hxy ε.1
      exact ⟨this.1, this.2.1⟩)
    (fun x ε => (Jposm s m x F ε.2 ε.1).1) V 1 υ Γ
  have hcl := cls (ivJ s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y ε ζ hxy => by
      have := (Jm s m x y F ε.2 ζ.2 hxy ε.1).2.2
      rw [decide_eq_true_eq]
      exact this) V (Az s m 1 - Bz s m 1) 1 υ Γ
  show prs 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [full s m F, Q, map_cons, ← hA1]
  have hat := AT (V.map (ivJ s m)) (Bz s m 1)
    (Az s m 1) (2 * (2 ^ s * m) - 1) ξ (fun q β => by
      have hq' : q ∈ (1 :: V).map (ivJ s m) := β
      rw [mem_map] at hq'
      obtain ⟨d, X, rfl⟩ := hq'
      have hdm := Γ d X
      have π : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - Bz s m d ≤ _
      unfold Bz
      have α : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl

/-- The interval `(-B e, -e]` attached to `e`. -/
def ivT (B e : ℕ) : ℤ × ℤ := (-((B * e : ℕ) : ℤ), -(e : ℤ))

/-- Sweeping the intervals `(-B e, -e]` of an increasing list gives its `B`-dense cluster sums. -/
theorem TS (B : ℕ) (hB : 2 ≤ B) (x : ℕ) (A : List ℕ) (n : ℕ)
    (υ : (x :: A).Pairwise (· < ·)) (C : ∀ e ∈ x :: A, 1 ≤ e)
    (hn : ∀ e ∈ x :: A, ((B * e : ℕ) : ℤ) - x ≤ n) :
    prs 0 (sw ((x :: A).map (ivT B)) (-(x : ℤ)) n) =
      scan (fun a b => decide (B * a < b)) (fun e => ((B * e : ℕ) : ℤ) - e)
        (((B * x : ℕ) : ℤ) - x) x A := by
  have ξ := vmap (ivT B) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < B)
      show -(b : ℤ) < -(a : ℤ) ∧ -((B * b : ℕ) : ℤ) < -((B * a : ℕ) : ℤ)
      omega)
    (fun a ha => by
      have := Nat.mul_le_mul_right a hB
      show -((B * a : ℕ) : ℤ) < -(a : ℤ)
      omega) A x υ C
  have hcl := cls (ivT B) (fun a b => decide (B * a < b)) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      rw [decide_eq_true_eq]
      show -(b : ℤ) < -((B * a : ℕ) : ℤ) ↔ B * a < b
      omega) A (((B * x : ℕ) : ℤ) - x) x υ C
  have hat := AT (A.map (ivT B)) (-((B * x : ℕ) : ℤ)) (-(x : ℤ)) n ξ
    (fun q β => by
      have hq' : q ∈ (x :: A).map (ivT B) := β
      rw [mem_map] at hq'
      obtain ⟨e, he, rfl⟩ := hq'
      have := hn e he
      show -(x : ℤ) - -((B * e : ℕ) : ℤ) ≤ n
      omega)
  have hw : (fun y => (ivT B y).2 - (ivT B y).1) =
      (fun e : ℕ => ((B * e : ℕ) : ℤ) - e) := by
    funext y
    show -(y : ℤ) - -((B * y : ℕ) : ℤ) = ((B * y : ℕ) : ℤ) - y
    ring
  rw [hw] at hcl
  rw [← hcl]
  refine Eq.trans hat ?_
  show clI (-(x : ℤ) - -((B * x : ℕ) : ℤ)) _ _ = _
  rw [show -(x : ℤ) - -((B * x : ℕ) : ℤ) = ((B * x : ℕ) : ℤ) - x from by ring]
  rfl

theorem dvs (s m : ℕ) (F : m % 2 = 1) :
    (2 ^ (s + 1) * m).divisors = (2 ^ s * m).divisors ∪
      m.divisors.image (fun d => 2 ^ (s + 1) * d) := by
  have hm0 : m ≠ 0 := by omega
  ext e
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨he, _⟩
    obtain ⟨y, z, ζ, η, rfl⟩ := (Nat.dvd_mul).mp he
    obtain ⟨i, μ, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ζ
    by_cases h : i ≤ s
    · left
      exact ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 h) η, Nat.mul_ne_zero (by positivity) hm0⟩
    · right
      have hi' : i = s + 1 := by omega
      subst hi'
      exact ⟨z, ⟨η, hm0⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨d, ⟨X, _⟩, rfl⟩)
    · exact ⟨dvd_trans h (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ s)) m),
        Nat.mul_ne_zero (by positivity) hm0⟩
    · exact ⟨Nat.mul_dvd_mul_left _ X, Nat.mul_ne_zero (by positivity) hm0⟩

/-- Divisors `e` of `2^s m` with `e ≤ j < 2e` correspond to divisors `d` of `m` with
`d ≤ j < 2^(s+1) d` (stated for the intervals `(-B e, -e]`). -/
theorem CNT (m : ℕ) (F : m % 2 = 1) (z : ℤ) : ∀ s : ℕ,
    ((2 ^ s * m).divisors.filter (fun e => (ivT 2 e).1 < z ∧
      z ≤ (ivT 2 e).2)).card =
    (m.divisors.filter (fun d => (ivT (2 ^ (s + 1)) d).1 < z ∧
      z ≤ (ivT (2 ^ (s + 1)) d).2)).card := by
  intro s
  induction s with
  | zero => rw [pow_zero, one_mul, zero_add, pow_one]
  | succ s ih =>
    have hdisj : Disjoint (2 ^ s * m).divisors (m.divisors.image (fun d => 2 ^ (s + 1) * d)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [Finset.mem_image] at he'
      obtain ⟨d, _, rfl⟩ := he'
      have C := (Nat.mem_divisors.mp he).1
      rw [pow_succ, Nat.mul_assoc] at C
      have E : 2 * d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) C
      have σ : 2 ∣ m := dvd_trans (Dvd.intro d rfl) E
      omega
    have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (by positivity) hab
    rw [dvs s m F, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    have hdj : Disjoint
        (m.divisors.filter (fun d => (ivT (2 ^ (s + 1)) d).1 < z ∧
          z ≤ (ivT (2 ^ (s + 1)) d).2))
        (m.divisors.filter (fun d => (ivT 2 (2 ^ (s + 1) * d)).1 < z ∧
          z ≤ (ivT 2 (2 ^ (s + 1) * d)).2)) := by
      rw [Finset.disjoint_filter]
      intro d _ C E
      have a1 : z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ) := E.2
      have K : -((2 ^ (s + 1) * d : ℕ) : ℤ) < z := C.1
      omega
    rw [← Finset.card_union_of_disjoint hdj, ← Finset.filter_or]
    congr 1
    apply Finset.filter_congr
    intro d _
    have e : 2 ^ (s + 1 + 1) * d = 2 * (2 ^ (s + 1) * d) := by
      rw [pow_succ]
      ring
    show (-((2 ^ (s + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ) ∨
      -((2 * (2 ^ (s + 1) * d) : ℕ) : ℤ) < z ∧ z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ)) ↔
      (-((2 ^ (s + 1 + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ))
    rw [e]
    have : d ≤ 2 ^ (s + 1) * d := Nat.le_mul_of_pos_left d (by positivity)
    omega

/-- The 2-dense sublist sums of all divisors are the `2^(s+1)`-dense cluster sums of the odd
divisors, each multiplied by `2^(s+1) - 1`. -/
theorem T2 (s m : ℕ) (F : m % 2 = 1) (U V : List ℕ)
    (S : sortedDivisors (2 ^ s * m) = 1 :: U) (Q : sortedDivisors m = 1 :: V) :
    scan (fun a b => decide (2 * a < b)) (fun e => ((2 * e : ℕ) : ℤ) - e)
      (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 U =
    scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 V := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) hm1
  have O : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
    rw [pow_succ]
    ring
  have hpwK := sdpw (2 ^ s * m)
  have hpwD := sdpw m
  have hmK : ∀ e ∈ (1 :: U), 1 ≤ e ∧ e ∣ 2 ^ s * m := fun e he => by
    rw [← S] at he
    exact (sdmem _ e hk1).mp he
  have φ : ∀ e ∈ (1 :: V), 1 ≤ e ∧ e ∣ m := fun e he => by
    rw [← Q] at he
    exact (sdmem _ e hm1).mp he
  rw [S] at hpwK
  rw [Q] at hpwD
  have t1 := TS 2 le_rfl 1 U (2 * (2 ^ s * m) - 1) hpwK (fun e he => (hmK e he).1)
    (fun e he => by
      have := Nat.le_of_dvd (by omega) (hmK e he).2
      omega)
  have t2 := TS (2 ^ (s + 1)) O 1 V (2 * (2 ^ s * m) - 1) hpwD
    (fun e he => (φ e he).1)
    (fun e he => by
      have := Nat.mul_le_mul_left (2 ^ (s + 1)) (Nat.le_of_dvd (by omega) (φ e he).2)
      omega)
  rw [← t1, ← t2]
  congr 1
  unfold sw
  apply map_congr_left
  intro t _
  rw [← S, ← Q, covmap _ _ _ (sdnd _),
    covmap _ _ _ (sdnd _), sdfin _ hk1, sdfin _ hm1,
    CNT m F _ s]

theorem slen (M : ℕ) (g : ℕ → ℤ) : ∀ (A : List ℕ) (o : ℤ) (v : ℕ),
    (v :: A).Pairwise (· < ·) →
    (scan (fun a b => decide (M * a < b)) g o v A).length ≤ 1 + A.length ∧
    ((scan (fun a b => decide (M * a < b)) g o v A).length = 1 + A.length ↔
      (v :: A).Pairwise (fun a b => M * a < b)) := by
  intro A
  induction A with
  | nil =>
    intro o v _
    refine ⟨Nat.le_refl _, fun _ => pairwise_singleton _ _, fun _ => rfl⟩
  | cons y A ih =>
    intro o v υ
    have ω := (pairwise_cons.mp υ).2
    have ζ : ∀ b ∈ y :: A, y ≤ b := by
      intro b hb
      rcases mem_cons.mp hb with rfl | hb'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((pairwise_cons.mp ω).1 b hb')
    show (if decide (M * v < y) = true then
        o :: scan (fun a b => decide (M * a < b)) g (g y) y A
        else scan (fun a b => decide (M * a < b)) g (o + g y) y A).length ≤
          1 + (A.length + 1) ∧
      ((if decide (M * v < y) = true then
        o :: scan (fun a b => decide (M * a < b)) g (g y) y A
        else scan (fun a b => decide (M * a < b)) g (o + g y) y A).length =
          1 + (A.length + 1) ↔ (v :: y :: A).Pairwise (fun a b => M * a < b))
    by_cases h : M * v < y
    · rw [if_pos (decide_eq_true h), length_cons]
      obtain ⟨i1, i2⟩ := ih (g y) y ω
      refine ⟨by omega, ?_⟩
      rw [pairwise_cons]
      constructor
      · intro hl
        exact ⟨fun b hb => Nat.lt_of_lt_of_le h (ζ b hb), i2.mp (by omega)⟩
      · intro θ
        have := i2.mpr θ.2
        omega
    · rw [if_neg (by simpa using h)]
      obtain ⟨i1, i2⟩ := ih (o + g y) y ω
      refine ⟨by omega, ?_⟩
      constructor
      · intro hl
        omega
      · intro θ
        exact absurd ((pairwise_cons.mp θ).1 y mem_cons_self) h

theorem slg (R : ℕ → ℕ → Bool) (g g' : ℕ → ℤ) : ∀ (A : List ℕ) (o acc' : ℤ) (v : ℕ),
    (scan R g o v A).length = (scan R g' acc' v A).length
  | [], _, _, _ => rfl
  | y :: A, o, acc', v => by
    show (if R v y then o :: scan R g (g y) y A
        else scan R g (o + g y) y A).length =
      (if R v y then acc' :: scan R g' (g' y) y A
        else scan R g' (acc' + g' y) y A).length
    by_cases h : R v y = true
    · rw [if_pos h, if_pos h, length_cons, length_cons,
        slg R g g' A (g y) (g' y) y]
    · rw [if_neg h, if_neg h]
      exact slg R g g' A _ _ y

theorem cdg (g : ℕ → ℤ) : ∀ (A : List ℕ) (o : ℤ) (v : ℕ),
    1 + countDenseGaps (v :: A) =
      (scan (fun a b => decide (2 * a < b)) g o v A).length
  | [], _, _ => rfl
  | y :: A, o, v => by
    show 1 + ((if 2 * v < y then 1 else 0) + countDenseGaps (y :: A)) =
      (if decide (2 * v < y) = true then
        o :: scan (fun a b => decide (2 * a < b)) g (g y) y A
        else scan (fun a b => decide (2 * a < b)) g (o + g y) y A).length
    by_cases h : 2 * v < y
    · rw [if_pos h, if_pos (decide_eq_true h), length_cons,
        ← cdg g A (g y) y]
      omega
    · rw [if_neg h, if_neg (by simpa using h), ← cdg g A (o + g y) y]
      omega

theorem cpr : ∀ (L : List ℤ) (o : ℤ) (inRun : Bool), 0 ≤ o →
    (inRun = true ↔ 0 < o) →
    (prs o L).length = countPosRunsAux inRun L + (if 0 < o then 1 else 0)
  | [], o, inRun, _, _ => by
    show (if 0 < o then [o] else []).length = 0 + (if 0 < o then 1 else 0)
    by_cases h : 0 < o
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  | x :: xs, o, inRun, ρ, ι => by
    show (if 0 < x then prs (o + x) xs
        else (if 0 < o then [o] else []) ++ prs 0 xs).length =
      (if 0 < x then (if inRun then 0 else 1) + countPosRunsAux true xs
        else countPosRunsAux false xs) + (if 0 < o then 1 else 0)
    by_cases ε : 0 < x
    · rw [if_pos ε, if_pos ε, cpr xs (o + x) true (by omega)
        ⟨fun _ => by omega, fun _ => rfl⟩, if_pos (by omega : 0 < o + x)]
      by_cases ha : 0 < o
      · rw [if_pos ha, ι.mpr ha]
        simp <;> omega
      · have : inRun = false := by
          cases inRun
          · rfl
          · exact absurd (ι.mp rfl) ha
        rw [if_neg ha, this]
        simp <;> omega
    · rw [if_neg ε, if_neg ε, length_append,
        cpr xs 0 false (le_refl _) ⟨fun h => by simp at h, fun h => by omega⟩]
      by_cases ha : 0 < o
      · rw [if_pos ha, if_pos ha]
        simp <;> omega
      · rw [if_neg ha, if_neg ha]
        simp

theorem J2 (s m a b : ℕ) (F : m % 2 = 1) (ha : a ∣ m) (hb : b ∣ m) (ha1 : 1 ≤ a)
    (hab : a < b) (Ψ : ¬ 2 ^ (s + 1) * a < b) :
    Bz s m a < Az s m b := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨N, hc'⟩ := hb
  have θ := par a c F
  have hp' := par b N (by rw [← hc']; exact F)
  have e1 : (a * c) / a = c := Nat.mul_div_cancel_left c ha1
  have e2 : (a * c) / b = N := by rw [hc']; exact Nat.mul_div_cancel_left N (by omega)
  have v2 := ev s N
  have v3 := ev s a
  have σ : c * a ≤ (2 ^ (s + 1) * N) * a := by
    calc c * a = b * N := by rw [← hc']; ring
      _ ≤ (2 ^ (s + 1) * a) * N := Nat.mul_le_mul_right N (by omega)
      _ = (2 ^ (s + 1) * N) * a := by ring
  have τ := Nat.le_of_mul_le_mul_right σ ha1
  unfold Az Bz
  rw [e1, e2]
  omega

theorem rng (s m b : ℕ) (F : m % 2 = 1) (hb : b ∣ m) (hb1 : 1 ≤ b) :
    2 - ((2 ^ s * m : ℕ) : ℤ) ≤ Az s m b ∧
      Az s m b ≤ ((2 ^ s * m : ℕ) : ℤ) := by
  obtain ⟨N, rfl⟩ := hb
  have θ := par b N F
  have e1 : (b * N) / b = N := Nat.mul_div_cancel_left N hb1
  have γ : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have k1 : 2 ^ (s + 1) * N ≤ 2 ^ (s + 1) * (b * N) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N hb1)
  have k2 : 2 ^ (s + 1) * (b * N) = 2 * (2 ^ s * (b * N)) := by
    rw [pow_succ]
    ring
  have k3 : 2 * N ≤ 2 ^ (s + 1) * N := by
    rw [pow_succ]
    calc 2 * N = 1 * 2 * N := by ring
      _ ≤ 2 ^ s * 2 * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right 2 γ)
  have k4 : b ≤ 2 ^ s * (b * N) :=
    Nat.le_trans (Nat.le_mul_of_pos_right b (by omega)) (Nat.le_mul_of_pos_left _ γ)
  unfold Az
  rw [e1]
  omega

theorem pwm (R : ℕ → ℕ → Prop) : ∀ l : List ℕ, l.Pairwise (· < ·) → l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a < b → R a b
  | [], _, _, a, ha, _, _, _ => by simp at ha
  | x :: l, C, E, a, ha, b, hb, hab => by
    rw [pairwise_cons] at C E
    rcases mem_cons.mp ha with rfl | ha' <;> rcases mem_cons.mp hb with rfl | hb'
    · exact absurd hab (lt_irrefl _)
    · exact E.1 b hb'
    · exact absurd (C.1 a ha') (by omega)
    · exact pwm R l C.2 E.2 a ha' b hb' hab

theorem aw (s m : ℕ) (F : m % 2 = 1) (V : List ℕ) (Q : sortedDivisors m = 1 :: V) :
    srsAllWidthOne (2 ^ s * m) ↔ (1 :: V).Pairwise (fun a b => 2 ^ (s + 1) * a < b) := by
  have hm1 : 1 ≤ m := by omega
  have hpwD := sdpw m
  have φ : ∀ x ∈ (1 :: V), 1 ≤ x ∧ x ∣ m := fun x ε => by
    rw [← Q] at ε
    exact (sdmem m x hm1).mp ε
  have hnd := sdnd m
  unfold srsAllWidthOne
  rw [full s m F]
  rw [Q] at hpwD
  constructor
  · intro h
    refine Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpwD
    by_contra Ψ
    obtain ⟨ha1, had⟩ := φ a ha
    obtain ⟨hb1, hbd⟩ := φ b hb
    have ι := rng s m b F hbd hb1
    obtain ⟨t, δ⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ ((2 ^ s * m : ℕ) : ℤ) - Az s m b by omega)
    have η : ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) = Az s m b := by omega
    have Γ : cov ((sortedDivisors m).map (ivJ s m))
        (((2 ^ s * m : ℕ) : ℤ) - (t : ℤ)) ∈
        sw ((sortedDivisors m).map (ivJ s m)) ((2 ^ s * m : ℕ) : ℤ)
          (2 * (2 ^ s * m) - 1) := by
      unfold sw
      exact mem_map.mpr ⟨t, mem_range.mpr (by omega), rfl⟩
    have C := h _ Γ
    rw [η, covmap _ _ _ hnd] at C
    have hsub : ({a, b} : Finset ℕ) ⊆ (sortedDivisors m).toFinset.filter
        (fun d => (ivJ s m d).1 < Az s m b ∧
          Az s m b ≤ (ivJ s m d).2) := by
      intro x ε
      rw [Finset.mem_insert, Finset.mem_singleton] at ε
      rw [Finset.mem_filter, mem_toFinset, Q]
      rcases ε with rfl | rfl
      · exact ⟨ha, J2 s m x b F had hbd ha1 hab Ψ,
          le_of_lt (Jm s m x b F had hbd hab ha1).1⟩
      · exact ⟨hb, (Jposm s m x F hbd hb1).1, le_refl _⟩
    have E := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega)] at E
    have σ : (2 : ℤ) ≤ (((sortedDivisors m).toFinset.filter
        (fun d => (ivJ s m d).1 < Az s m b ∧
          Az s m b ≤ (ivJ s m d).2)).card : ℤ) := by
      exact_mod_cast E
    omega
  · intro hPW w hw
    have hT := pwm (fun a b => 2 ^ (s + 1) * a < b) (1 :: V) hpwD hPW
    unfold sw at hw
    obtain ⟨t, _, rfl⟩ := mem_map.mp hw
    rw [covmap _ _ _ hnd]
    have Y : ((sortedDivisors m).toFinset.filter
        (fun d => (ivJ s m d).1 < ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ∧
          ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ≤ (ivJ s m d).2)).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      rw [Finset.mem_filter, mem_toFinset, Q] at ha hb
      have ha2 : Bz s m a < ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ∧
          ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ≤ Az s m a := ha.2
      have hb2 : Bz s m b < ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ∧
          ((2 ^ s * m : ℕ) : ℤ) - (t : ℤ) ≤ Az s m b := hb.2
      rcases Nat.lt_trichotomy a b with hab | hab | hab
      · exfalso
        have hg := hT a ha.1 b hb.1 hab
        have := (Jm s m a b F (φ a ha.1).2 (φ b hb.1).2 hab (φ a ha.1).1).2.2.mpr hg
        omega
      · exact hab
      · exfalso
        have hg := hT b hb.1 a ha.1 hab
        have := (Jm s m b a F (φ b hb.1).2 (φ a ha.1).2 hab (φ b hb.1).1).2.2.mpr hg
        omega
    exact_mod_cast Y

theorem odd (s m : ℕ) (F : m % 2 = 1) (V : List ℕ) (Q : sortedDivisors m = 1 :: V) :
    numOddDivisors (2 ^ s * m) = 1 + V.length := by
  have hm1 : 1 ≤ m := by omega
  have κ : (2 ^ s * m).divisors.filter (fun d => d % 2 = 1) = m.divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨C, _⟩, E⟩
      have Y : Nat.Coprime d (2 ^ s) := Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr E))
      exact ⟨Y.dvd_of_dvd_mul_left C, by omega⟩
    · rintro ⟨C, _⟩
      obtain ⟨c, rfl⟩ := C
      exact ⟨⟨Dvd.dvd.mul_left (Dvd.intro c rfl) _, Nat.mul_ne_zero (by positivity) (by omega)⟩,
        (par d c F).1⟩
  unfold numOddDivisors
  rw [κ, ← sdfin m hm1, toFinset_card_of_nodup (sdnd m), Q,
    length_cons]
  omega

theorem key (j k : ℕ) (W : 1 ≤ j) :
    (srsAllWidthOne j ∧ srsNumParts j = k) ↔ (numOddDivisors j = k ∧ numTwoDenseSublists j = k) := by
  obtain ⟨s, m, Δ, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  have F : m % 2 = 1 := Nat.odd_iff.mp Δ
  have hm1 : 1 ≤ m := by omega
  obtain ⟨V, Q⟩ := sdhead m hm1
  obtain ⟨U, S⟩ := sdhead (2 ^ s * m) W
  have hpwD := sdpw m
  rw [Q] at hpwD
  have hNP : srsNumParts (2 ^ s * m) = (scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 V).length := by
    have C := cpr (srsWidthsFull (2 ^ s * m)) 0 false (le_refl _)
      ⟨fun h => by simp at h, fun h => by omega⟩
    rw [if_neg (lt_irrefl _), Nat.add_zero, parts s m F V Q] at C
    unfold srsNumParts
    rw [← C]
    exact slg _ _ _ V _ _ 1
  have hND : numTwoDenseSublists (2 ^ s * m) = (scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 V).length := by
    unfold numTwoDenseSublists
    rw [if_neg (by omega), S, cdg (fun e => ((2 * e : ℕ) : ℤ) - e)
      U (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1, T2 s m F U V S Q]
  have hL := slen (2 ^ (s + 1)) (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) V
    (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 hpwD
  rw [aw s m F V Q, hNP, hND, odd s m F V Q, ← hL.2]
  constructor
  · rintro ⟨C, E⟩
    exact ⟨by omega, E⟩
  · rintro ⟨C, E⟩
    exact ⟨by omega, E⟩

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a357581.main := by
  intro n k _ _
  unfold T T_dense
  congr 1
  funext j
  exact propext (and_congr_right (fun W => Z.key j k W))
