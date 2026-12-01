import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2
import Mathlib

-- Credit: @kumagi

/-!
The five-slice family has four base cases, certified by binary Jacobian minors
whose row q20 is checked by the kernel. In the induction step,
the expected rank increases by five when both long dimensions increase by two.
Old points indexed by a five-vertex multigraph and five new points span the
mixed and new coordinates. Nonvanishing of polynomial determinants combines
this witness with the old tangent-space witness.
-/

namespace FriedlandFiveSliceInduction

private def q1 (m : ℕ) : ℕ := 5 * m * (m + 1) ⌈/⌉ (5 + m + (m + 1) - 2)

private lemma q2 {D N q : ℕ} (hD : 0 < D)
    (hlo : D * q < N) (hhi : N ≤ D * (q + 1)) : N ⌈/⌉ D = q + 1 := by
  apply le_antisymm ((ceilDiv_le_iff_le_mul hD).mpr hhi)
  by_contra! hn
  exact (not_lt_of_ge ((ceilDiv_le_iff_le_mul hD).mp (show N ⌈/⌉ D ≤ q by omega))) hlo

theorem q3 (k : ℕ) : q1 (2 * (k + 2) + 1) = 5 * k + 11 := by
  unfold q1
  rw [show 5 + (2 * (k + 2) + 1) + (2 * (k + 2) + 1 + 1) - 2 = 4 * k + 14 by omega,
    show 5 * k + 11 = (5 * k + 10) + 1 by omega]
  exact q2 (by omega) (by nlinarith) (by nlinarith)

theorem q4 (k : ℕ) : q1 (2 * (k + 4)) = 5 * k + 18 := by
  unfold q1
  rw [show 5 + 2 * (k + 4) + (2 * (k + 4) + 1) - 2 = 4 * k + 20 by omega,
    show 5 * k + 18 = (5 * k + 17) + 1 by omega]
  exact q2 (by omega) (by nlinarith) (by nlinarith)

theorem q5 {m : ℕ} (hm : 7 ≤ m) :
    q1 (m + 2) = q1 m + 5 := by
  by_cases h : m % 2 = 0
  · let k := (m - 8) / 2
    have hk : m = 2 * (k + 4) := by dsimp [k]; omega
    rw [hk, show 2 * (k + 4) + 2 = 2 * ((k + 1) + 4) by omega,
      q4, q4]
    omega
  · let k := (m - 5) / 2
    have hk : m = 2 * (k + 2) + 1 := by dsimp [k]; omega
    rw [hk, show 2 * (k + 2) + 1 + 2 = 2 * ((k + 1) + 2) + 1 by omega,
      q3, q3]
    omega

private def q6 (m r : ℕ) : Prop :=
  ∃ x : Fin r → Fin 5 → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m + 1) → ℂ,
    ∀ T : Fin 5 → Fin m → Fin (m + 1) → ℂ, ∃ u : Fin r → Fin 5 → ℂ,
      ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m + 1) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))

/-- Four finite Jacobian rank tests. -/
def H1 : Prop :=
  q6 5 11 ∧ q6 6 14 ∧ q6 7 16 ∧ q6 8 18

/-- A width-two extension of the witness with five additional points. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → q6 m (q1 m) → q6 (m + 2) (q1 m + 5)

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H1 := by
  intro hseed hstep m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    change q6 m (q1 m)
    by_cases hsmall : m ≤ 8
    · obtain ⟨h5, h6, h7, h8⟩ := hseed
      interval_cases m
      · exact h5
      · exact h6
      · exact h7
      · exact h8
    · have hprev : 7 ≤ m - 2 := by omega
      have hEq : m - 2 + 2 = m := by omega
      have hRank : q1 (m - 2) + 5 = q1 m := by
        rw [← q5 hprev, hEq]
      have hw : q6 (m - 2) (q1 (m - 2)) :=
        ih (m - 2) (by omega) (by omega)
      have hh := hstep (m - 2) hprev hw
      rw [hEq, hRank] at hh
      exact hh

end FriedlandFiveSliceInduction

namespace FriedlandFiveSlice

/-- A square minor of an integral matrix with nonzero determinant modulo a prime
gives a right inverse for its complex matrix. -/
theorem surjective_of_modular_minor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : ℕ} [Fact (Nat.Prime p)] (A : Matrix ι κ ℤ) (select : ι → κ)
    (h : ((A.submatrix id select).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let M := (A.submatrix id select).map (Int.castRingHom ℂ)
  have hInt : (A.submatrix id select).det ≠ 0 := by
    intro hz
    apply h
    change ((Int.castRingHom (ZMod p)).mapMatrix (A.submatrix id select)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have hM : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    change ((Int.castRingHom ℂ).mapMatrix (A.submatrix id select)).det ≠ 0
    rw [← RingHom.map_det]
    intro hh
    change (((A.submatrix id select).det : ℤ) : ℂ) = 0 at hh
    exact hInt (by exact_mod_cast hh)
  let E : Matrix κ ι ℂ := fun j i => if j = select i then 1 else 0
  have hAM : A.map (Int.castRingHom ℂ) * E = M := by
    ext i j
    rw [Matrix.mul_apply]
    simp [E, M, mul_ite]
  intro b
  refine ⟨E.mulVec (M⁻¹.mulVec b), ?_⟩
  rw [Matrix.mulVec_mulVec, hAM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM]
  simp

end FriedlandFiveSlice


namespace FriedlandBinarySeeds

private def q7 {R : Type} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

private lemma q8 {R : Type} [Semiring R] (x y : Bool) :
    (q7 (x && y) : R) = q7 x * q7 y := by
  cases x <;> cases y <;> simp [q7]

private lemma q9 {R : Type} [Zero R] [One R] (p : Prop) [Decidable p]
    (b : Bool) : (q7 (if p then b else false) : R) = if p then q7 b else 0 := by
  by_cases h : p <;> simp [h, q7]

private lemma q10 (x y : Bool) :
    (q7 (Bool.xor x y) : ZMod 2) = q7 x + q7 y := by
  cases x <;> cases y <;> decide


private def q11 : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (q11 n (fun j => f j.succ))

private theorem q12 {n : ℕ} (f : Fin n → Bool) (j : Fin n) :
    (q11 n f).testBit j.val = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [q11, Fin.val_zero, Nat.testBit_bit_zero]
    · rw [q11, Fin.val_succ, Nat.testBit_bit_succ, ih]

private def q13 : (n : ℕ) → ℕ → (Fin n → ZMod 2) → ZMod 2
  | 0, _, _ => 0
  | n + 1, a, v =>
    q7 (a.testBit 0) * v 0 + q13 n (a >>> 1) (fun j => v j.succ)

private theorem q14 {n : ℕ} (a : ℕ) (v : Fin n → ZMod 2) :
    q13 n a v = ∑ j, q7 (a.testBit j.val) * v j := by
  induction n generalizing a with
  | zero => simp [q13]
  | succ n ih =>
    rw [q13, Fin.sum_univ_succ, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm]

private theorem q15 {n : ℕ} (a b : ℕ) (v : Fin n → ZMod 2) :
    q13 n (a ^^^ b) v = q13 n a v + q13 n b v := by
  simp only [q14, Nat.testBit_xor, q10, add_mul, Finset.sum_add_distrib]

private def q16 : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | a :: rows =>
    if a.testBit 0 then some (a, rows)
    else (q16 rows).map fun (p, rest) => (p, a :: rest)

private lemma q17 {rows : List ℕ} {p : ℕ} {rest : List ℕ}
    (h : q16 rows = some (p, rest)) :
    p.testBit 0 = true ∧ p ∈ rows ∧ ∀ a ∈ rest, a ∈ rows := by
  induction rows generalizing p rest with
  | nil => simp [q16] at h
  | cons a rows ih =>
    by_cases ha : a.testBit 0 = true
    · simp [q16, ha] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, .head _, fun b hb => .tail _ hb⟩
    · simp only [q16, ha] at h
      cases hp : q16 rows with
      | none => simp [hp] at h
      | some data =>
        obtain ⟨q, tail⟩ := data
        simp [hp] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hq, hmem, htail⟩ := ih hp
        refine ⟨hq, .tail _ hmem, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .head _
        · exact .tail _ (htail _ hb)

private def q18 (p a : ℕ) : ℕ :=
  (if a.testBit 0 then a ^^^ p else a) >>> 1

private theorem q19 {n : ℕ} (p a : ℕ) (v : Fin (n + 1) → ZMod 2)
    (hp : p.testBit 0 = true) (h1 : q13 (n + 1) p v = 0)
    (h2 : q13 (n + 1) a v = 0) :
    q13 n (q18 p a) (fun j => v j.succ) = 0 := by
  by_cases ha : a.testBit 0 = true
  · have h : q13 (n + 1) (a ^^^ p) v = 0 := by rw [q15, h1, h2, add_zero]
    simp only [q13, Nat.testBit_xor, hp, ha, Bool.xor_self,
      q7, Bool.false_eq_true, if_false, zero_mul, zero_add] at h
    simpa only [q18, ha, if_true] using h
  · have hf : a.testBit 0 = false := Bool.eq_false_iff.mpr ha
    simp only [q13, hf, q7, Bool.false_eq_true, if_false, zero_mul, zero_add] at h2
    simpa only [q18, hf, Bool.false_eq_true, if_false] using h2

private def q20 : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, rows =>
    match q16 rows with
    | none => false
    | some (p, rest) => q20 n (rest.map (q18 p))

private theorem q21 {n : ℕ} (rows : List ℕ) (v : Fin n → ZMod 2)
    (hc : q20 n rows = true) (hv : ∀ a ∈ rows, q13 n a v = 0) : v = 0 := by
  induction n generalizing rows with
  | zero =>
    funext j
    exact j.elim0
  | succ n ih =>
    cases hp : q16 rows with
    | none => simp [q20, hp] at hc
    | some data =>
      obtain ⟨p, rest⟩ := data
      obtain ⟨hpBit, hpMem, hrest⟩ := q17 hp
      have hc' : q20 n (rest.map (q18 p)) = true := by
        simpa only [q20, hp] using hc
      have tail0 := ih (rest.map (q18 p)) (fun j => v j.succ) hc' (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact q19 p a v hpBit (hv p hpMem) (hv a (hrest _ ha)))
      have hpDot := hv p hpMem
      rw [q13, hpBit, tail0] at hpDot
      simp [q7, q14] at hpDot
      funext j
      exact Fin.cases hpDot (fun k => congrFun tail0 k) j

private theorem q22 {n : ℕ} (a : Fin n → Fin n → Bool)
    (hcert : q20 n (List.ofFn fun i => q11 n (a i)) = true) :
    (Matrix.of (fun i j => (q7 (a i j) : ZMod 2))).det ≠ 0 := by
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => q7 (a i j)
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Matrix.mulVecLin A)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply q21 _ v hcert
  intro k hk
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  rw [q14]
  simpa only [q12, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply]
    using congrFun hv i

-- Store sixteen fixed-width values in each natural number of the table.
private def q23 (width : ℕ) (chunks : List ℕ) (index : ℕ) : ℕ :=
  (chunks[index / 16]! >>> (width * (index % 16))) &&& (2 ^ width - 1)

private abbrev q24 (m : ℕ) := (Fin 5 × Fin m) × Fin (m + 1)
private abbrev q25 (m r : ℕ) := Fin r × (Fin 5 ⊕ (Fin m ⊕ Fin (m + 1)))

private def q26 (m : ℕ) : q24 m ≃ Fin (5 * m * (m + 1)) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def q27 (m : ℕ) : ℕ := 5 + m + (m + 1)

private def q28 {m r : ℕ} (hr : 0 < r) (raw : ℕ) : q25 m r :=
  let j := raw % q27 m
  ⟨⟨raw / q27 m % r, Nat.mod_lt _ hr⟩,
    if h : j < 5 then .inl ⟨j, h⟩
    else if h' : j < 5 + m then .inr (.inl ⟨j - 5, by omega⟩)
    else .inr (.inr ⟨j - (5 + m), by
      have hj := Nat.mod_lt raw (by unfold q27; omega : 0 < q27 m)
      dsimp [j, q27] at *
      omega⟩)⟩

private def q29 (m : ℕ) (source t k : ℕ) : Bool :=
  source.testBit (t * q27 m + k)

private def q30 {m r : ℕ} (source : ℕ) (row : q24 m) (col : q25 m r) : Bool :=
  let t := col.1.val
  let i := row.1.1
  let j := row.1.2
  let k := row.2
  match col.2 with
  | .inl c => if c = i then q29 m source t (5 + j) && q29 m source t (5 + m + k) else false
  | .inr (.inl c) => if c = j then q29 m source t i && q29 m source t (5 + m + k) else false
  | .inr (.inr c) => if c = k then q29 m source t i && q29 m source t (5 + j) else false

private def q31 {m r : ℕ} (hr : 0 < r) (cols : Fin (5 * m * (m + 1)) → ℕ)
    (j : Fin (5 * m * (m + 1))) : q25 m r :=
  q28 hr (cols j)

private def q32 (m r source : ℕ) : Matrix (Fin (5 * m * (m + 1))) (q25 m r) ℤ :=
  Matrix.of fun row col => q7 (q30 source ((q26 m).symm row) col)

private lemma q33 {m r : ℕ} (source : ℕ) (s : q25 m r → ℂ)
    (i : Fin 5) (j : Fin m) (k : Fin (m + 1)) :
    ((q32 m r source).map (Int.castRingHom ℂ)).mulVec s (q26 m ((i, j), k)) =
      ∑ t : Fin r, (s (t, .inl i) *
        (q7 (q29 m source t (5 + j)) * q7 (q29 m source t (5 + m + k))) +
        q7 (q29 m source t i) * (s (t, .inr (.inl j)) *
          q7 (q29 m source t (5 + m + k))) +
        q7 (q29 m source t i) *
          (q7 (q29 m source t (5 + j)) * s (t, .inr (.inr k)))) := by
  have hbit (b : Bool) : ((q7 b : ℤ) : ℂ) = q7 b := by
    cases b <;> simp [q7]
  simp only [Matrix.mulVec, dotProduct, q32, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
    Equiv.symm_apply_apply, hbit, Fintype.sum_prod_type, Fintype.sum_sum_type, q30]
  apply Finset.sum_congr rfl
  intro t _
  simp only [q9, q8, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ac_rfl

def q6 (m r : ℕ) : Prop :=
    ∃ x : Fin r → Fin 5 → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m+1) → ℂ,
      ∀ T : Fin 5 → Fin m → Fin (m+1) → ℂ, ∃ u : Fin r → Fin 5 → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+1) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

theorem q34 {m r : ℕ} (hr : 0 < r) (source : ℕ)
    (cols : Fin (5 * m * (m + 1)) → ℕ)
    (h : q20 (5 * m * (m + 1)) (List.ofFn fun i => q11 (5 * m * (m + 1))
      (fun j => q30 source ((q26 m).symm i) (q31 hr cols j))) = true) :
    q6 m r := by
  let J := q32 m r source
  let P := q31 (m := m) hr cols
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hM : ((J.submatrix id P).map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
    have he : (J.submatrix id P).map (Int.castRingHom (ZMod 2)) =
        Matrix.of (fun i j => q7 (q30 source ((q26 m).symm i) (P j))) := by
      ext i j
      change ((q7 (q30 source ((q26 m).symm i) (P j)) : ℤ) : ZMod 2) =
        q7 (q30 source ((q26 m).symm i) (P j))
      cases hbit : q30 source ((q26 m).symm i) (P j) <;> simp [q7]
    rw [he]
    exact q22 _ h
  have hRange := FriedlandFiveSlice.surjective_of_modular_minor J P hM
  refine ⟨fun t i => q7 (q29 m source t i),
    fun t j => q7 (q29 m source t (5 + j)),
    fun t k => q7 (q29 m source t (5 + m + k)), ?_⟩
  intro T
  obtain ⟨w, hw⟩ := hRange (fun v =>
    T ((q26 m).symm v).1.1 ((q26 m).symm v).1.2 ((q26 m).symm v).2)
  refine ⟨fun t i => w (t, .inl i), fun t j => w (t, .inr (.inl j)),
    fun t k => w (t, .inr (.inr k)), ?_⟩
  intro i j k
  have hc := congrFun hw (q26 m ((i, j), k))
  change ((q32 m r source).map (Int.castRingHom ℂ)).mulVec w (q26 m ((i, j), k)) = _ at hc
  rw [q33] at hc
  simpa only [Equiv.symm_apply_apply] using hc.symm


private def q35 : ℕ := 58985757262743404556485100749327236424947689533194815
private def q36 (k : Fin 150) : ℕ := q23 10 [
  24285530594307950966011544559525809328113058816,
  50001103288102181863211668076496753948666907666,
  75716674619439016422737045696944809060092384292,
  101432245950774551641636339527952944573779598390,
  128576460132520422588054969017449256546538170441,
  154292031465186485144603202548933577488536268891,
  180007602796522020362263346233091049976225708141,
  207151816979597119304466891595492294909170418816,
  234294636003638614403186531356663419383360670866,
  193842983176673445] k.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem q37 :
    q20 (5 * 5 * (5 + 1)) (List.ofFn fun i =>
      q11 (5 * 5 * (5 + 1)) (fun j => q30 q35 ((q26 5).symm i)
        (q31 (r := 11) (by decide) q36 j))) = true := by
  decide +kernel

theorem witness5 : q6 5 11 := q34 (m := 5) (r := 11) (by decide) q35 q36 q37

private def q38 : ℕ := 6715851444442719590906302707960593931043368629587561714645285363337708174141
private def q39 (k : Fin 210) : ℕ := q23 10 [
  22856889105027082921006912607684273669136188416,
  48572460436362618138667056291841746155750837266,
  74288031767698153355089259936713838367466361892,
  100003603099033688572749403620871310854081010742,
  125719174430369223790409547305028783340695659592,
  151434745761704759008069690989186255827310308442,
  181436242923342893384623614268977866748792517740,
  208580459830008754376330971588076645384076788864,
  234296031162673517589776031146291973436071891091,
  260011602492679824811651258957545638862406195365,
  287155816677086750434609338211127343627807940791,
  314300030860163148721153997587237011332415040714,
  347156026128141610885969440694593272726145956061,
  252149] k.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem q40 :
    q20 (5 * 6 * (6 + 1)) (List.ofFn fun i =>
      q11 (5 * 6 * (6 + 1)) (fun j => q30 q38 ((q26 6).symm i)
        (q31 (r := 14) (by decide) q39 j))) = true := by
  decide +kernel

theorem witness6 : q6 6 14 := q34 (m := 6) (r := 14) (by decide) q38 q39 q40

private def q41 : ℕ := 922949162401687030309954235421728185033744979820740502288809818927896959633857691427393090308175
private def q42 (k : Fin 280) : ℕ := q23 10 [
  22856889105027081652118372340169491897533858816,
  48572460435032090799778966444516024699785858066,
  74286636608663250169738910292783026936732487715,
  98574960247292825506340768007489877286472177717,
  124290531578628360724000911690494428268479979590,
  150006102909963895940421905228955285133608445016,
  178578959944781157293376410326009415154863811690,
  204294531276116692511037764117732171493165628542,
  230010102607450928386832673865599061354969449616,
  254297031087046899879949414690921140677842734242,
  280012602418382433828719809181744216763680347316,
  305728173749717969046379952865901689250294996165,
  331442349922018602346340347134357751802878976215,
  357157921253354137564000490818515223188908255465,
  381446244891983712900602348532069153134626468091,
  407161816223319248118261282109815390274655106316,
  432877387554654782067032885526458079889081007390,
  373428168199593414411568] k.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem q43 :
    q20 (5 * 7 * (7 + 1)) (List.ofFn fun i =>
      q11 (5 * 7 * (7 + 1)) (fun j => q30 q41 ((q26 7).symm i)
        (q31 (r := 16) (by decide) q42 j))) = true := by
  decide +kernel

theorem witness7 : q6 7 16 := q34 (m := 7) (r := 16) (by decide) q41 q42 q43

private def q44 : ℕ := 101599676397516270018199090086002137671823260559081334334142468609058347414568747314833292741473718173938626825511908541
private def q45 (k : Fin 360) : ℕ := q23 10 [
  22856889105025783577903738633262359273451553792,
  48571065277327714952078766608625554450117838865,
  72859388915957290288680624323332404799857528867,
  98574960247292825505101617860640340160380195892,
  124289136419593457537411411900867000115675601990,
  148577460058221733530908885533587780319123170392,
  172864388537817705024025627539501480359407757417,
  198579959869153240241685771222504904340922298491,
  224295531200488774190456164532736359708273816716,
  248582459680083447609358271649997257903039478942,
  274298031011418982827017206408335115760479421616,
  298584959491013654977030774439826901405079374017,
  324300530822349190194690916942238704669182611667,
  350016102153683426069246677726154648130937918692,
  374303030633279397562363419732067221170729245942,
  400018601964613633436919179334238622410466403592,
  424305530444209604930035921340152322449676200217,
  450021101775545140147696063842564125714854228267,
  475736673106879376022251824626480069175534744892,
  501450849279181307396426852601843263252690451790,
  525739172917810881464138959941471176080220325216,
  551453349090111514764099354209927238631730563441,
  465606638497062240784771] k.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem q46 :
    q20 (5 * 8 * (8 + 1)) (List.ofFn fun i =>
      q11 (5 * 8 * (8 + 1)) (fun j => q30 q44 ((q26 8).symm i)
        (q31 (r := 18) (by decide) q45 j))) = true := by
  decide +kernel

theorem witness8 : q6 8 18 := q34 (m := 8) (r := 18) (by decide) q44 q45 q46

end FriedlandBinarySeeds

theorem FriedlandBinarySeeds.seeds : FriedlandFiveSliceInduction.H1 :=
  ⟨FriedlandBinarySeeds.witness5, FriedlandBinarySeeds.witness6,
    FriedlandBinarySeeds.witness7, FriedlandBinarySeeds.witness8⟩

namespace FriedlandWidthTwo

open Matrix MvPolynomial

private theorem q47 {K ι κ : Type} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ K)
    (h : Function.Surjective A.mulVec) :
    ∃ E : Matrix κ ι K, A * E = 1 := by
  choose v hv using fun i : ι => h (fun j => if j = i then 1 else 0)
  refine ⟨Matrix.of fun k i => v i k, ?_⟩
  ext i j
  have H := congrFun (hv j) i
  change ∑ k, A i k * v j k = (if i = j then 1 else 0) at H
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using H

private theorem q48 {K ι κ : Type} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ K) (E : Matrix κ ι K)
    (h : (A * E).det ≠ 0) : Function.Surjective A.mulVec := by
  intro b
  refine ⟨E.mulVec ((A * E)⁻¹.mulVec b), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  simp

/-- A finite family of polynomial matrices, each of which has full row rank
somewhere, has full row rank simultaneously at one common specialization. -/
theorem q49 {K σ τ : Type} [Field K] [Infinite K] [Fintype τ]
    {ι κ : τ → Type} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)] [∀ t, Fintype (κ t)]
    (A : ∀ t, Matrix (ι t) (κ t) (MvPolynomial σ K))
    (h : ∀ t, ∃ x : σ → K, Function.Surjective ((A t).map (MvPolynomial.eval x)).mulVec) :
    ∃ x : σ → K, ∀ t, Function.Surjective ((A t).map (MvPolynomial.eval x)).mulVec := by
  classical
  choose x hx using h
  choose E hE using fun t => q47 _ (hx t)
  let P (t : τ) : Matrix (ι t) (ι t) (MvPolynomial σ K) :=
    Matrix.of fun i j => ∑ k, A t i k * MvPolynomial.C (E t k j)
  let cert (t : τ) : MvPolynomial σ K := (P t).det
  have hCert (t : τ) (a : σ → K) :
      MvPolynomial.eval a (cert t) =
        (((A t).map (MvPolynomial.eval a)) * E t : Matrix (ι t) (ι t) K).det := by
    calc
      _ = ((MvPolynomial.eval a).mapMatrix (P t)).det := (MvPolynomial.eval a).map_det _
      _ = _ := by
        congr 1
        ext i j
        simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
          map_sum, map_mul, MvPolynomial.eval_C]
  have hne (t : τ) : cert t ≠ 0 := by
    intro hz
    have he := hCert t (x t)
    rw [hz, map_zero, hE t, Matrix.det_one] at he
    exact zero_ne_one he
  have hprod : (∏ t, cert t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hne t
  obtain ⟨a, ha⟩ : ∃ a : σ → K, MvPolynomial.eval a (∏ t, cert t) ≠ 0 := by
    by_contra! hall
    apply hprod
    apply MvPolynomial.funext
    intro a
    simpa only [map_zero] using hall a
  refine ⟨a, fun t => q48 _ (E t) ?_⟩
  rw [← hCert]
  rw [map_prod] at ha
  exact Finset.prod_ne_zero_iff.mp ha t (Finset.mem_univ _)

end FriedlandWidthTwo


namespace FriedlandWidthTwo

open Matrix

private abbrev Row (b c : ℕ) := Fin 5 × Fin b × Fin c

private abbrev q50 (b c : ℕ) := Fin 5 ⊕ (Fin b ⊕ Fin c)

private abbrev Col (b c r : ℕ) := Fin r × q50 b c

private abbrev Variables (m r : ℕ) := Col m (m + 1) r ⊕ Col (m + 2) (m + 3) 5

private abbrev q51 (m : ℕ) :=
  {a : Row (m + 2) (m + 3) // ¬ (a.2.1.val < m ∧ a.2.2.val < m + 1)}

private def q52 {R : Type} [Mul R] [Zero R] {b c r : ℕ}
    (p : Col b c r → R) : Matrix (Row b c) (Col b c r) R :=
  Matrix.of fun (i, j, k) (t, q) =>
    match q with
    | .inl i' =>
      if i' = i then p (t, .inr (.inl j)) * p (t, .inr (.inr k)) else 0
    | .inr (.inl j') =>
      if j' = j then p (t, .inl i) * p (t, .inr (.inr k)) else 0
    | .inr (.inr k') =>
      if k' = k then p (t, .inl i) * p (t, .inr (.inl j)) else 0

private theorem q53 {R S : Type} [Semiring R] [Semiring S] (f : R →+* S)
    {b c r : ℕ} (p : Col b c r → R) :
    (q52 p).map f = q52 (fun j => f (p j)) := by
  ext a d
  rcases a with ⟨i, j, k⟩
  rcases d with ⟨t, q⟩
  rcases q with i' | (j' | k')
  all_goals simp [q52, apply_ite f]

private def q54 {m r : ℕ} (j : Col (m + 2) (m + 3) (r + 5)) :
    Option (Variables m r) :=
  if h : j.1.val < r then
    let t : Fin r := ⟨j.1.val, h⟩
    match j.2 with
    | .inl i => some (Sum.inl (t, .inl i))
    | .inr (.inl i) =>
      if hi : i.val < m then some (Sum.inl (t, .inr (.inl ⟨i.val, hi⟩))) else none
    | .inr (.inr i) =>
      if hi : i.val < m + 1 then some (Sum.inl (t, .inr (.inr ⟨i.val, hi⟩))) else none
  else
    some (Sum.inr (⟨j.1.val - r, by have := j.1.isLt; omega⟩, j.2))

private def q55 {R : Type} [Mul R] [Zero R] {m r : ℕ} (p : Variables m r → R) :
    Matrix (Row m (m + 1)) (Col m (m + 1) r) R :=
  q52 (p ∘ Sum.inl)

private def q56 {R : Type} [Zero R] {m r : ℕ} (p : Variables m r → R)
    (d : Col (m + 2) (m + 3) (r + 5)) : R :=
  (q54 d).elim 0 p

private def q57 {R : Type} [Mul R] [Zero R] {m r : ℕ} (p : Variables m r → R) :
    Matrix (Row (m + 2) (m + 3)) (Col (m + 2) (m + 3) (r + 5)) R :=
  q52 (q56 p)

private def outsideMatrix {R : Type} [Mul R] [Zero R] {m r : ℕ} (p : Variables m r → R) :
    Matrix (q51 m) (Col (m + 2) (m + 3) (r + 5)) R :=
  (q57 p).submatrix Subtype.val id

private theorem q58 {R S : Type} [Semiring R] [Semiring S] (f : R →+* S)
    {m r : ℕ} (p : Variables m r → R) :
    (outsideMatrix p).map f = outsideMatrix (fun j => f (p j)) := by
  change ((q52 (q56 p)).submatrix _ _).map f = _
  rw [← Matrix.submatrix_map, q53]
  congr 3
  funext j
  unfold q56
  cases q54 j <;> simp

private theorem q59 {R S : Type} [Semiring R] [Semiring S] (f : R →+* S)
    {m r : ℕ} (p : Variables m r → R) :
    (q55 p).map f = q55 (fun j => f (p j)) :=
  q53 f _

private def q60 {m : ℕ} (a : Row m (m + 1)) : Row (m + 2) (m + 3) :=
  (a.1, Fin.castAdd 2 a.2.1, Fin.castAdd 2 a.2.2)

private def q61 {m r : ℕ} (d : Col m (m + 1) r) : Col (m + 2) (m + 3) (r + 5) :=
  (Fin.castAdd 5 d.1, d.2.map id (Sum.map (Fin.castAdd 2) (Fin.castAdd 2)))

private theorem q62 {m r : ℕ} (p : Variables m r → ℂ) (a : Row m (m + 1))
    (d : Col m (m + 1) r) : q57 p (q60 a) (q61 d) = q55 p a d := by
  rcases a with ⟨i, j, k⟩
  rcases d with ⟨t, q⟩
  have hk : k.val ≤ m := by omega
  rcases q with i' | (j' | k')
  all_goals simp [q57, q55, q52, q60, q61, q56, q54,
    t.isLt, j.isLt, hk]

private theorem q63 {m r : ℕ} (p : Variables m r → ℂ) (a : q51 m)
    (d : Col m (m + 1) r) : q57 p a.val (q61 d) = 0 := by
  rcases a with ⟨⟨i, j, k⟩, ha⟩
  rcases d with ⟨t, q⟩
  rcases q with i' | (j' | k')
  · by_cases hj : j.val < m <;> by_cases hk : k.val ≤ m
    · exact (ha ⟨hj, Nat.lt_succ_of_le hk⟩).elim
    all_goals simp [q57, q52, q61, q56, q54, t.isLt, hj, hk]
  · by_cases h : Fin.castAdd 2 j' = j
    · subst j
      have hk : ¬ k.val ≤ m := fun h => ha ⟨j'.isLt, Nat.lt_succ_of_le h⟩
      simp [q57, q52, q61, q56, q54, t.isLt, hk]
    · simp [q57, q52, q61, h]
  · by_cases h : Fin.castAdd 2 k' = k
    · subst k
      have hj : ¬ j.val < m := fun h => ha ⟨h, k'.isLt⟩
      simp [q57, q52, q61, q56, q54, t.isLt, hj]
    · simp [q57, q52, q61, h]

private theorem q64 {m r : ℕ} (p : Variables m r → ℂ)
    (hOld : Function.Surjective (q55 p).mulVec)
    (hOutside : Function.Surjective (outsideMatrix p).mulVec) :
    Function.Surjective (q57 p).mulVec := by
  classical
  let J := q57 p
  let E : Matrix (Col (m + 2) (m + 3) (r + 5)) (Col m (m + 1) r) ℂ :=
    Matrix.of fun d c => if d = q61 c then 1 else 0
  have hJE : J * E = J.submatrix id q61 := by
    ext a d
    simp [J, E, Matrix.mul_apply, mul_ite]
  intro T
  obtain ⟨u, hu⟩ := hOutside (fun a => T a.val)
  let w := J.mulVec u
  obtain ⟨v, hv⟩ := hOld (fun a => T (q60 a) - w (q60 a))
  refine ⟨u + E.mulVec v, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hJE]
  funext a
  change w a + (J.submatrix id q61).mulVec v a = T a
  by_cases ha : a.2.1.val < m ∧ a.2.2.val < m + 1
  · let a₀ : Row m (m + 1) := (a.1, ⟨a.2.1.val, ha.1⟩, ⟨a.2.2.val, ha.2⟩)
    have he : q60 a₀ = a := by rcases a with ⟨i, j, k⟩; rfl
    have hRow : (J.submatrix id q61) a = q55 p a₀ := by
      funext d
      simpa only [J, Matrix.submatrix_apply, id_eq, he] using q62 p a₀ d
    rw [Matrix.mulVec, hRow, ← Matrix.mulVec, congrFun hv a₀, he, add_sub_cancel]
  · let a₀ : q51 m := ⟨a, ha⟩
    have hRow : (J.submatrix id q61) a = 0 := by
      funext d
      exact q63 p a₀ d
    have hAt : w a = T a := congrFun hu a₀
    rw [Matrix.mulVec, hRow, zero_dotProduct, add_zero, hAt]


private theorem q65 {m r : ℕ}
    (hOld : ∃ p : Variables m r → ℂ, Function.Surjective (q55 p).mulVec)
    (hOutside : ∃ p : Variables m r → ℂ, Function.Surjective (outsideMatrix p).mulVec) :
    ∃ p : Variables m r → ℂ, Function.Surjective (q57 p).mulVec := by
  classical
  let ι (t : Bool) : Type := if t then Row m (m + 1) else q51 m
  let κ (t : Bool) : Type := if t then Col m (m + 1) r else Col (m + 2) (m + 3) (r + 5)
  let (t : Bool) : Fintype (ι t) := by cases t <;> dsimp [ι] <;> infer_instance
  let (t : Bool) : DecidableEq (ι t) := Classical.decEq _
  let (t : Bool) : Fintype (κ t) := by cases t <;> dsimp [κ] <;> infer_instance
  let A (t : Bool) : Matrix (ι t) (κ t) (MvPolynomial (Variables m r) ℂ) :=
    match t with
    | true => q55 MvPolynomial.X
    | false => outsideMatrix MvPolynomial.X
  have hNonempty (t : Bool) : ∃ p : Variables m r → ℂ,
      Function.Surjective ((A t).map (MvPolynomial.eval p)).mulVec := by
    cases t
    · change ∃ p : Variables m r → ℂ,
        Function.Surjective ((outsideMatrix MvPolynomial.X).map (MvPolynomial.eval p)).mulVec
      simpa only [q58, MvPolynomial.eval_X] using hOutside
    · change ∃ p : Variables m r → ℂ,
        Function.Surjective ((q55 MvPolynomial.X).map (MvPolynomial.eval p)).mulVec
      simpa only [q59, MvPolynomial.eval_X] using hOld
  obtain ⟨p, hp⟩ := q49 A hNonempty
  have hOld' := hp true
  have hOutside' := hp false
  change Function.Surjective ((q55 MvPolynomial.X).map (MvPolynomial.eval p)).mulVec at hOld'
  change Function.Surjective ((outsideMatrix MvPolynomial.X).map (MvPolynomial.eval p)).mulVec at hOutside'
  simp only [q59, MvPolynomial.eval_X] at hOld'
  simp only [q58, MvPolynomial.eval_X] at hOutside'
  exact ⟨p, q64 p hOld' hOutside'⟩

private def q6 (m r : ℕ) : Prop :=
  ∃ x : Fin r → Fin 5 → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m+1) → ℂ,
    ∀ T : Fin 5 → Fin m → Fin (m+1) → ℂ, ∃ u : Fin r → Fin 5 → ℂ,
      ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+1) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

private def q66 {b c r : ℕ} (x : Fin r → Fin 5 → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) : Col b c r → ℂ
  | (t, .inl i) => x t i
  | (t, .inr (.inl j)) => y t j
  | (t, .inr (.inr k)) => z t k

private theorem q67 {b c r : ℕ} (p u : Col b c r → ℂ)
    (i : Fin 5) (j : Fin b) (k : Fin c) :
    (q52 p).mulVec u (i, j, k) =
      ∑ t, (u (t, .inl i) * (p (t, .inr (.inl j)) * p (t, .inr (.inr k))) +
      p (t, .inl i) * (u (t, .inr (.inl j)) * p (t, .inr (.inr k))) +
      p (t, .inl i) * (p (t, .inr (.inl j)) * u (t, .inr (.inr k)))) := by
  simp only [Matrix.mulVec, dotProduct, q52, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ac_rfl

private theorem q68 {m r : ℕ} (h : q6 m r) :
    ∃ p : Variables m r → ℂ, Function.Surjective (q55 p).mulVec := by
  obtain ⟨x, y, z, hs⟩ := h
  refine ⟨Sum.elim (q66 x y z) (fun _ => 0), ?_⟩
  intro T
  obtain ⟨u, v, w, hw⟩ := hs (fun i j k => T (i, j, k))
  refine ⟨q66 u v w, ?_⟩
  funext a
  rcases a with ⟨i, j, k⟩
  change (q52 (q66 x y z)).mulVec (q66 u v w) (i, j, k) = T (i, j, k)
  rw [q67]
  exact (hw i j k).symm

private theorem q69 {m r : ℕ} {p : Col m (m + 1) r → ℂ}
    (h : Function.Surjective (q52 p).mulVec) : q6 m r := by
  refine ⟨fun t i => p (t, .inl i), fun t j => p (t, .inr (.inl j)),
    fun t k => p (t, .inr (.inr k)), ?_⟩
  intro T
  obtain ⟨u, hu⟩ := h fun a => T a.1 a.2.1 a.2.2
  refine ⟨fun t i => u (t, .inl i), fun t j => u (t, .inr (.inl j)),
    fun t k => u (t, .inr (.inr k)), ?_⟩
  intro i j k
  have he := congrFun hu (i, j, k)
  rw [q67] at he
  exact he.symm

/-- The two-q97 extension follows from a witness for the mixed and new rows. -/
theorem spans_add_two_of_outside_witness {m r : ℕ}
    (hOutside : ∃ p : Variables m r → ℂ, Function.Surjective (outsideMatrix p).mulVec)
    (h : q6 m r) : q6 (m + 2) (r + 5) := by
  obtain ⟨p, hp⟩ := q65 (q68 h) hOutside
  exact q69 hp

end FriedlandWidthTwo


/- Vandermonde calculations for the explicit width-two tangent construction. -/

namespace FriedlandWidthTwo

open Matrix

private def q70 (i : Fin 5) : ℂ := (i.val : ℂ)

private theorem q71 : Function.Injective q70 := by
  intro i j h
  apply Fin.ext
  unfold q70 at h
  exact_mod_cast h

/-- The four off-diagonal new-point directions distinguish the two last
coordinates in the old third factor and the last coordinate in the old
second factor, together with the remaining new-new component. -/
theorem q72 (i : Fin 5) {x y z w : ℂ}
    (h : ∀ t : Fin 5, t ≠ i →
      (q70 t - q70 i) * ((q70 t ^ 2 - q70 i ^ 2) * x +
        (q70 t ^ 3 - q70 i ^ 3) * y + (q70 t ^ 4 - q70 i ^ 4) * z) +
        (q70 t - q70 i)^2 * w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  let a := q70 i
  let f : Fin 4 → ℂ := q70 ∘ i.succAbove
  let v : Fin 4 → ℂ := ![w + a * x + a ^ 2 * y + a ^ 3 * z,
    x + a * y + a ^ 2 * z, y + a * z, z]
  have hf : Function.Injective f := q71.comp Fin.succAbove_right_injective
  have he (j : Fin 4) : (∑ k : Fin 4, f j ^ k.val * v k) = 0 := by
    have h' := h (i.succAbove j) (Fin.succAbove_ne _ _)
    have hd : f j - a ≠ 0 := sub_ne_zero.mpr
      (fun hh => Fin.succAbove_ne i j (q71 hh))
    have hh : (f j - a)^2 * (∑ k : Fin 4, f j ^ k.val * v k) = 0 := by
      change (f j - a) * ((f j ^ 2 - a ^ 2) * x +
          (f j ^ 3 - a ^ 3) * y + (f j ^ 4 - a ^ 4) * z) +
          (f j - a)^2 * w = 0 at h'
      simp only [v, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      linear_combination h'
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hd)
  have hv : v = 0 := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf he
  have h3 := congrFun hv (3 : Fin 4)
  have h2 := congrFun hv (2 : Fin 4)
  have h1 := congrFun hv (1 : Fin 4)
  have h0 := congrFun hv (0 : Fin 4)
  simp [v] at h3
  simp [v, h3] at h2
  simp [v, h2, h3] at h1
  simp [v, h1, h2, h3] at h0
  exact ⟨h1, h2, h3, h0⟩

private noncomputable def q73 {n : ℕ} (j : Fin n) : Fin n → ℂ := Pi.single j 1

private lemma q74 {n : ℕ} (φ : (Fin n → ℂ) →ₗ[ℂ] ℂ) (v : Fin n → ℂ) :
    φ v = ∑ j, v j * φ (q73 j) := by
  have he : (∑ j, v j • q73 j) = v := by
    ext i
    simp [q73, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hφ := congrArg φ he
  simpa only [map_sum, map_smul, smul_eq_mul] using hφ.symm

/-- Moment vectors on d distinct scalars, together with the standard basis
vectors in the final n-d coordinates, span the whole coordinate space. -/
theorem q75 {d n : ℕ} (h : d ≤ n)
    {f : Fin d → ℂ} (hf : Function.Injective f)
    {φ : (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hMoments : ∀ t : Fin d, φ (fun j => f t ^ j.val) = 0)
    (hTail : ∀ j : Fin n, d ≤ j.val → φ (q73 j) = 0) :
    φ = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  let v : Fin d → ℂ := fun j => φ (q73 (Fin.castAdd e j))
  have he (t : Fin d) : (∑ j, f t ^ j.val * v j) = 0 := by
    have hM := hMoments t
    rw [q74, Fin.sum_univ_add] at hM
    have hlast : (∑ j : Fin e, f t ^ (Fin.natAdd d j).val * φ (q73 (Fin.natAdd d j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hTail _ (by simp), mul_zero]
    rw [hlast, add_zero] at hM
    exact hM
  have hv := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf he
  apply LinearMap.ext
  intro w
  change φ w = 0
  rw [q74, Fin.sum_univ_add]
  have hfirst : (∑ j : Fin d, w (Fin.castAdd e j) * φ (q73 (Fin.castAdd e j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [show φ (q73 (Fin.castAdd e j)) = 0 from congrFun hv j, mul_zero]
  have hlast : (∑ j : Fin e, w (Fin.natAdd d j) * φ (q73 (Fin.natAdd d j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hTail _ (by simp), mul_zero]
  change (∑ j : Fin d, w (Fin.castAdd e j) * φ (q73 (Fin.castAdd e j))) +
    (∑ j : Fin e, w (Fin.natAdd d j) * φ (q73 (Fin.natAdd d j))) = 0
  rw [hfirst, hlast, add_zero]

end FriedlandWidthTwo


namespace FriedlandWidthTwo

private abbrev Vec (n : ℕ) := Fin n → ℂ

private def q76 {n : ℕ} (v : Vec n) (s t : ℂ) : Vec (n + 2) := fun j =>
  if h : j.val < n then v ⟨j.val, h⟩ else if j.val = n then s else t

@[simp] private lemma extendVec_zero {n : ℕ} :
    q76 (0 : Vec n) 0 0 = 0 := by
  funext j
  simp [q76]

private lemma q77 {n : ℕ} (v w : Vec n) (s t a b : ℂ) :
    q76 (v + w) (s + a) (t + b) = q76 v s t + q76 w a b := by
  funext j
  by_cases h : j.val < n <;> by_cases hj : j.val = n <;> simp [q76, h, hj]

private lemma q78 {n : ℕ} (a : ℂ) (v : Vec n) (s t : ℂ) :
    q76 (a • v) (a * s) (a * t) = a • q76 v s t := by
  funext j
  simp only [q76, Pi.smul_apply, smul_eq_mul]
  split <;> simp_all


private lemma q79 {n : ℕ} (v : Vec (n + 2)) :
    v = q76 (fun i => v (Fin.castAdd 2 i)) (v ⟨n, by omega⟩) (v ⟨n + 1, by omega⟩) := by
  funext j
  unfold q76
  split
  · rfl
  · split
    · rename_i hj
      exact congrArg v (Fin.ext hj)
    · have hj : j.val = n + 1 := by omega
      exact congrArg v (Fin.ext hj)

private def q80 {m : ℕ} (a : Vec 5) (b : Vec (m + 2)) (c : Vec (m + 3)) :
    q51 m → ℂ := fun i => a i.val.1 * (b i.val.2.1 * c i.val.2.2)

private noncomputable def q81 {m : ℕ} (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ) (i : Fin 5) :
    Vec (m + 2) →ₗ[ℂ] Vec (m + 3) →ₗ[ℂ] ℂ where
  toFun b :=
    { toFun := fun c => φ (q80 (q73 i) b c)
      map_add' := by
        intro c d
        rw [← map_add]
        congr 1
        funext j
        simp only [q80, Pi.add_apply]
        ring
      map_smul' := by
        intro a c
        rw [← map_smul]
        congr 1
        funext j
        simp only [q80, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro b c
    apply LinearMap.ext
    intro d
    change φ _ = φ _ + φ _
    rw [← map_add]
    congr 1
    funext j
    simp only [q80, Pi.add_apply]
    ring
  map_smul' := by
    intro a b
    apply LinearMap.ext
    intro c
    change φ _ = a • φ _
    rw [← map_smul]
    congr 1
    funext j
    simp only [q80, Pi.smul_apply, smul_eq_mul]
    ring

private lemma q82 {m : ℕ} (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ) (i : Fin 5)
    (b : Vec (m + 2)) (c : Vec (m + 3)) :
    q81 φ i b c = φ (q80 (q73 i) b c) :=
  rfl

private lemma q83 {m : ℕ} (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ) (i : Fin 5)
    (b : Vec m) (c : Vec (m + 1)) :
    q81 φ i (q76 b 0 0) (q76 c 0 0) = 0 := by
  rw [q82, ← map_zero φ]
  congr 1
  funext a
  have ha := a.property
  by_cases h : a.val.2.1.val < m
  · have hc : ¬ a.val.2.2.val < m + 1 := fun hc => ha ⟨h, hc⟩
    simp [q80, q76, h, hc]
  · simp [q80, q76, h]

private lemma q84 {m r : ℕ} (p : Variables m r → ℂ)
    (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ u, φ ((outsideMatrix p).mulVec u) = 0) (t : Fin (r + 5))
    (a : Vec 5) (b : Vec (m + 2)) (c : Vec (m + 3)) :
    let data := q56 p
    let x := fun i => data (t, .inl i)
    let y := fun j => data (t, .inr (.inl j))
    let z := fun k => data (t, .inr (.inr k))
    φ (q80 a y z) = 0 ∧ φ (q80 x b z) = 0 ∧
      φ (q80 x y c) = 0 := by
  let data := q56 p
  let x := fun i => data (t, .inl i)
  let y := fun j => data (t, .inr (.inl j))
  let z := fun k => data (t, .inr (.inr k))
  let changeAt (u : Vec 5) (v : Vec (m + 2)) (w : Vec (m + 3)) :
      Col (m + 2) (m + 3) (r + 5) → ℂ := fun d =>
    if d.1 = t then q66 (fun _ => u) (fun _ => v) (fun _ => w) d else 0
  have eqDir (u : Vec 5) (v : Vec (m + 2)) (w : Vec (m + 3)) :
      (outsideMatrix p).mulVec (changeAt u v w) =
        q80 u y z + q80 x v z + q80 x y w := by
    funext row
    rcases row with ⟨⟨i, j, k⟩, hrow⟩
    change (q52 data).mulVec (changeAt u v w) (i, j, k) = _
    rw [q67]
    rw [Finset.sum_eq_single t]
    · simp [changeAt, q66, q80, x, y, z]
    · intro j hj hne
      simp [changeAt, hne]
    · simp
  have ha := hφ (changeAt a 0 0)
  have hb := hφ (changeAt 0 b 0)
  have hc := hφ (changeAt 0 0 c)
  rw [eqDir] at ha hb hc
  have hfirst (b : Vec (m + 2)) (c : Vec (m + 3)) : q80 0 b c = 0 := by
    funext i
    simp [q80]
  have hsecond (a : Vec 5) (c : Vec (m + 3)) : q80 a 0 c = 0 := by
    funext i
    simp [q80]
  have hthird (a : Vec 5) (b : Vec (m + 2)) : q80 a b 0 = 0 := by
    funext i
    simp [q80]
  exact ⟨by simpa only [hsecond, hthird, add_zero] using ha,
    by simpa only [hfirst, hthird, zero_add, add_zero] using hb,
    by simpa only [hfirst, hsecond, zero_add] using hc⟩

private theorem q85 {m : ℕ} {φ : (q51 m → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ i, q81 φ i = 0) : φ = 0 := by
  apply LinearMap.ext
  intro f
  have hDecomp : f = ∑ w : q51 m, f w • Pi.single w (1 : ℂ) := by
    funext w
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [hDecomp, map_sum, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  rw [map_smul]
  have heq : q80 (q73 w.val.1) (q73 w.val.2.1) (q73 w.val.2.2) =
      Pi.single w (1 : ℂ) := by
    funext u
    by_cases hu : u = w
    · subst u
      simp [q80, q73]
    · have hne : u.val ≠ w.val := fun h => hu (Subtype.ext h)
      have h' : u.val.1 ≠ w.val.1 ∨ u.val.2.1 ≠ w.val.2.1 ∨ u.val.2.2 ≠ w.val.2.2 := by
        by_contra! hh
        exact hne (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
      rcases h' with h' | h' | h'
      all_goals simp [q80, q73, Pi.single_eq_of_ne, hu, h']
  rw [← heq, ← q82, h, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]

end FriedlandWidthTwo

namespace FriedlandWidthTwo

private def q86 {n : ℕ} : Vec n →ₗ[ℂ] Vec (n + 2) where
  toFun v := q76 v 0 0
  map_add' v w := by simpa only [add_zero] using q77 v w 0 0 0 0
  map_smul' a v := by simpa only [RingHom.id_apply, mul_zero] using q78 a v 0 0

private def q87 (n : ℕ) : Vec (n + 2) := q76 (0 : Vec n) 0 1

private lemma q88 {n : ℕ} (α b : Vec n) (x s t : ℂ) :
    q76 b s t =
      s • q76 α 1 x + (q86 (b - s • α) + (t - x * s) • q87 n) := by
  rw [← q78, mul_one]
  change _ = _ + (q76 _ 0 0 + (t - x * s) • q76 (0 : Vec n) 0 1)
  rw [← q78, smul_zero, mul_zero, mul_one, ← q77, add_zero, add_zero,
    zero_add, ← q77, add_zero, add_sub_cancel]
  congr 1
  ring

private lemma q89 {m : ℕ} (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ) (i : Fin 5)
    (α : Vec m) (β : Vec (m + 1)) (x : ℂ)
    (hB : ∀ c, q81 φ i (q76 α 1 x) c = 0)
    (hC : ∀ b, q81 φ i b (q76 β 1 x) = 0)
    (b : Vec m) (c : Vec (m + 1)) (s t u v : ℂ) :
    let L := q81 φ i
    let F := (L.flip (q87 (m + 1))).comp q86
    let G := (L (q87 m)).comp q86
    L (q76 b s t) (q76 c u v) =
       (v - x * u) * F (b - s • α) + (t - x * s) * G (c - u • β) +
         (t - x * s) * (v - x * u) * L (q87 m) (q87 (m + 1)) := by
  let L := q81 φ i
  change L _ _ = _
  rw [q88 α b x s t, q88 β c x u v]
  simp only [L, LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.comp_apply, hB, hC,
    smul_eq_mul, mul_zero, add_zero, zero_add]
  have hz : q81 φ i (q86 (b - s • α)) (q86 (c - u • β)) = 0 :=
    q83 φ i _ _
  rw [hz]
  ring

private lemma q90 {a b F G : ℂ} (h : a ≠ b)
    (h₁ : F + G = 0) (h₂ : -a * F + -b * G = 0) : F = 0 ∧ G = 0 := by
  have he : (a - b) * F = 0 := by linear_combination -h₂ - b * h₁
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hz, by simpa only [hz, zero_add] using h₁⟩

private lemma q91 {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (f : A →ₗ[ℂ] B)
    (h : ∀ φ : B →ₗ[ℂ] ℂ, (∀ x, φ (f x) = 0) → φ = 0) :
    Function.Surjective f := by
  apply LinearMap.dualMap_injective_iff.mp
  intro φ ψ he
  apply sub_eq_zero.mp
  apply h
  intro x
  exact sub_eq_zero.mpr (LinearMap.congr_fun he x)

end FriedlandWidthTwo

/- The old tangent points in the width-two construction correspond to edges
of a five-vertex multigraph of q97 m or m - 1. -/

namespace FriedlandWidthTwo

open FriedlandFiveSliceInduction

private abbrev q92 := Fin 5 × Fin 5

private def q93 : List q92 := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
private def q94 : List q92 := [(0, 1)]
private def q95 : List q92 := [(0, 1), (0, 2), (3, 4)]

private def q96 : ℕ → List q92
  | 0 => []
  | n + 1 => q93 ++ q96 n

private def q97 (g : List q92) (i : Fin 5) : ℕ :=
  (g.filter fun e => decide (i = e.1 ∨ i = e.2)).length

private lemma q98 (g h : List q92) (i : Fin 5) :
    q97 (g ++ h) i = q97 g i + q97 h i := by
  simp [q97]

private lemma q99 (i : Fin 5) : q97 q93 i = 2 := by
  fin_cases i <;> decide

private lemma q100 (n : ℕ) (i : Fin 5) :
    q97 (q96 n) i = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [q96, q98, q99, ih]
    omega

private lemma q101 (n : ℕ) : (q96 n).length = 5 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [q96, ih, q93]
    omega

private lemma q102 (n : ℕ) : ∀ e ∈ q96 n, e.1 ≠ e.2 := by
  induction n with
  | zero => simp [q96]
  | succ n ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · have hCycle : ∀ e ∈ q93, e.1 ≠ e.2 := by decide
      exact hCycle e he
    · exact ih e he

private lemma q103 (i : Fin 5) : q97 q94 i = 0 ∨ q97 q94 i = 1 := by
  fin_cases i <;> decide

private lemma q104 (i : Fin 5) : q97 q95 i = 1 ∨ q97 q95 i = 2 := by
  fin_cases i <;> decide

/-- An edge list of the required length and degrees. The rank parameter is
written as the same ceiling expression as in the associated reduction. -/
theorem edges_for_extension (m : ℕ) (hm : 7 ≤ m) :
    ∃ g : List q92,
      g.length = 5 * m * (m + 1) ⌈/⌉ (5 + m + (m + 1) - 2) ∧
      (∀ e ∈ g, e.1 ≠ e.2) ∧ ∀ i, q97 g i = m - 1 ∨ q97 g i = m := by
  by_cases h : m % 2 = 0
  · let k := (m - 8) / 2
    have hk : m = 2 * (k + 4) := by dsimp [k]; omega
    refine ⟨q96 (k + 3) ++ q95, ?_, ?_, ?_⟩
    · rw [hk]
      have hr := q4 k
      change 5 * (2 * (k + 4)) * (2 * (k + 4) + 1) ⌈/⌉
        (5 + 2 * (k + 4) + (2 * (k + 4) + 1) - 2) = _ at hr
      rw [hr]
      simp [q101, q95]
      omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact q102 _ e he
      · exact (by decide : ∀ e ∈ q95, e.1 ≠ e.2) e he
    · intro i
      rw [q98, q100]
      rcases q104 i with h' | h' <;> rw [h'] <;> omega
  · let k := (m - 7) / 2
    have hk : m = 2 * (k + 3) + 1 := by dsimp [k]; omega
    refine ⟨q96 (k + 3) ++ q94, ?_, ?_, ?_⟩
    · rw [hk]
      have hr := q3 (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega] at hr
      change 5 * (2 * (k + 3) + 1) * (2 * (k + 3) + 1 + 1) ⌈/⌉
        (5 + (2 * (k + 3) + 1) + (2 * (k + 3) + 1 + 1) - 2) = _ at hr
      rw [hr]
      simp [q101, q94]
      omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact q102 _ e he
      · exact (by decide : ∀ e ∈ q94, e.1 ≠ e.2) e he
    · intro i
      rw [q98, q100]
      rcases q103 i with h' | h' <;> rw [h'] <;> omega

end FriedlandWidthTwo


namespace FriedlandWidthTwo

private lemma q105 (g : List q92) (i : Fin 5) :
    Fintype.card {t : Fin g.length // i = (g.get t).1 ∨ i = (g.get t).2} = q97 g i := by
  rw [Fintype.card_subtype]
  induction g with
  | nil => simp [q97]
  | cons e g ih =>
    let P (x : Fin (g.length + 1)) := i = ((e :: g).get x).1 ∨ i = ((e :: g).get x).2
    change (Finset.univ.filter P).card = q97 (e :: g) i
    rw [Fin.card_filter_univ_succ' P]
    dsimp only [P]
    have he : (e :: g).get 0 = e := rfl
    have ht (t : Fin g.length) : (e :: g).get t.succ = g.get t := rfl
    simp only [he, ht]
    rw [ih]
    by_cases h : i = e.1 ∨ i = e.2 <;> simp [q97, h, Nat.add_comm]

private def q106 (n t : ℕ) : Vec n := fun i => (t : ℂ) ^ i.val

private def q107 {m : ℕ} (hm : 0 < m) : Fin (m + 1) := ⟨m - 1, by omega⟩

private def q108 {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

private noncomputable def q109 {m : ℕ} (hm : 0 < m) (i : Fin 5) : Vec m :=
  q70 i ^ 2 • q73 (q108 hm)

private noncomputable def q110 {m : ℕ} (hm : 0 < m) (i : Fin 5) : Vec (m + 1) :=
  q70 i ^ 3 • q73 (q107 hm) + q70 i ^ 4 • q73 (Fin.last m)

private noncomputable def q111 {m : ℕ} (hm : 0 < m) (g : List q92) :
    Variables m g.length → ℂ :=
  Sum.elim
    (q66 (fun t => q73 (g.get t).1 + q73 (g.get t).2)
      (fun t => q106 m t.val) (fun t => q106 (m + 1) t.val))
    (q66 q73 (fun i => q76 (q109 hm i) 1 (q70 i))
      (fun i => q76 (q110 hm i) 1 (q70 i)))

private lemma q112 {m : ℕ} (hm : 0 < m) (g : List q92) (t : Fin g.length) :
    (fun i => q56 (q111 hm g) (Fin.castAdd 5 t, .inl i)) =
      q73 (g.get t).1 + q73 (g.get t).2 ∧
    (fun j => q56 (q111 hm g) (Fin.castAdd 5 t, .inr (.inl j))) =
      q76 (q106 m t.val) 0 0 ∧
    (fun k => q56 (q111 hm g) (Fin.castAdd 5 t, .inr (.inr k))) =
      q76 (q106 (m + 1) t.val) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [q56, q54, q111, q66, t.isLt]
  · funext j
    by_cases hj : j.val < m <;> simp [q56, q54, q111, q66, t.isLt,
      q76, hj]
  · funext k
    by_cases hk : k.val ≤ m
    · have hk' := Nat.lt_succ_of_le hk
      simp [q56, q54, q111, q66, t.isLt, q76, hk']
    · have hk' : ¬ k.val < m + 1 := fun h => hk (Nat.le_of_lt_succ h)
      simp [q56, q54, q111, t.isLt, q76, hk']

private lemma q113 {m : ℕ} (hm : 0 < m) (g : List q92) (t : Fin 5) :
    (fun i => q56 (q111 hm g) (Fin.natAdd g.length t, .inl i)) = q73 t ∧
    (fun j => q56 (q111 hm g) (Fin.natAdd g.length t, .inr (.inl j))) =
      q76 (q109 hm t) 1 (q70 t) ∧
    (fun k => q56 (q111 hm g) (Fin.natAdd g.length t, .inr (.inr k))) =
      q76 (q110 hm t) 1 (q70 t) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;>
    simp [q56, q54, q111, q66]

end FriedlandWidthTwo

namespace FriedlandWidthTwo

private lemma q114 {m : ℕ} (φ : (q51 m → ℂ) →ₗ[ℂ] ℂ) (i j : Fin 5)
    (b : Vec (m + 2)) (c : Vec (m + 3)) :
    φ (q80 (q73 i + q73 j) b c) = q81 φ i b c + q81 φ j b c := by
  simp only [q82, ← map_add]
  congr 1
  funext row
  simp only [q80, Pi.add_apply]
  ring

private theorem outside_witness_from_graph {m : ℕ} (hm : 0 < m) (g : List q92)
    (hloop : ∀ e ∈ g, e.1 ≠ e.2)
    (hdeg : ∀ i, q97 g i = m - 1 ∨ q97 g i = m) :
    Function.Surjective (outsideMatrix (q111 hm g)).mulVec := by
  apply q91 (outsideMatrix (q111 hm g)).mulVecLin
  intro φ hφ
  change ∀ u, φ ((outsideMatrix (q111 hm g)).mulVec u) = 0 at hφ

  let L := q81 φ
  let F (i : Fin 5) := ((L i).flip (q87 (m + 1))).comp q86
  let G (i : Fin 5) := (L i (q87 m)).comp q86
  let remainingScalar (i : Fin 5) := L i (q87 m) (q87 (m + 1))
  let α := q109 hm
  let β := q110 hm
  have newB (i : Fin 5) (c : Vec (m + 3)) : L i (q76 (α i) 1 (q70 i)) c = 0 := by
    have h := (q84 _ φ hφ (Fin.natAdd g.length i) 0 0 c).2.2
    obtain ⟨hx, hy, _⟩ := q113 hm g i
    rw [hx, hy] at h
    exact h
  have newC (i : Fin 5) (b : Vec (m + 2)) : L i b (q76 (β i) 1 (q70 i)) = 0 := by
    have h := (q84 _ φ hφ (Fin.natAdd g.length i) 0 b 0).2.1
    obtain ⟨hx, _, hz⟩ := q113 hm g i
    rw [hx, hz] at h
    exact h
  have formula (i : Fin 5) (b : Vec m) (c : Vec (m + 1)) (s t u v : ℂ) :
      L i (q76 b s t) (q76 c u v) =
        (v - q70 i * u) * F i (b - s • α i) + (t - q70 i * s) * G i (c - u • β i) +
          (t - q70 i * s) * (v - q70 i * u) * remainingScalar i :=
    q89 φ i (α i) (β i) (q70 i) (newB i) (newC i) b c s t u v

  have killMoments (t : Fin g.length) :
      (F (g.get t).1 (q106 m t.val) = 0 ∧ F (g.get t).2 (q106 m t.val) = 0) ∧
      (G (g.get t).1 (q106 (m + 1) t.val) = 0 ∧ G (g.get t).2 (q106 (m + 1) t.val) = 0) := by
    let i := (g.get t).1
    let j := (g.get t).2
    have hij : q70 i ≠ q70 j :=
      fun he => hloop (g.get t) (List.get_mem g t) (q71 he)
    obtain ⟨hx, hy, hz⟩ := q112 hm g t
    have hF (q w : ℂ) :
        (w - q70 i * q) * F i (q106 m t.val) +
          (w - q70 j * q) * F j (q106 m t.val) = 0 := by
      have h := (q84 _ φ hφ (Fin.castAdd 5 t) 0 0
        (q76 (0 : Vec (m + 1)) q w)).2.2
      rw [hx, hy, q114] at h
      change L i _ _ + L j _ _ = 0 at h
      rw [formula, formula] at h
      simpa only [mul_zero, sub_zero, zero_smul, zero_mul, add_zero] using h
    have hG (q w : ℂ) :
        (w - q70 i * q) * G i (q106 (m + 1) t.val) +
          (w - q70 j * q) * G j (q106 (m + 1) t.val) = 0 := by
      have h := (q84 _ φ hφ (Fin.castAdd 5 t) 0
        (q76 (0 : Vec m) q w) 0).2.1
      rw [hx, hz, q114] at h
      change L i _ _ + L j _ _ = 0 at h
      rw [formula, formula] at h
      simpa only [mul_zero, sub_zero, zero_smul, zero_mul, add_zero, zero_add] using h
    change (F i (q106 m t.val) = 0 ∧ F j (q106 m t.val) = 0) ∧
      (G i (q106 (m + 1) t.val) = 0 ∧ G j (q106 (m + 1) t.val) = 0)
    exact ⟨q90 hij (by simpa using hF 0 1) (by simpa using hF 1 0),
      q90 hij (by simpa using hG 0 1) (by simpa using hG 1 0)⟩

  have killTail (i : Fin 5) :
      F i (q73 (q108 hm)) = 0 ∧ G i (q73 (q107 hm)) = 0 ∧
        G i (q73 (Fin.last m)) = 0 ∧ remainingScalar i = 0 := by
    apply q72 i
    intro t ht
    obtain ⟨_, hy, hz⟩ := q113 hm g t
    have h := (q84 _ φ hφ (Fin.natAdd g.length t) (q73 i) 0 0).1
    rw [hy, hz] at h
    change L i (q76 (α t) 1 (q70 t)) (q76 (β t) 1 (q70 t)) = 0 at h
    rw [formula] at h
    simp only [mul_one, one_smul, α, β, q109, q110, map_sub, map_smul, map_add,
      smul_eq_mul] at h
    linear_combination h

  apply q85
  intro i
  let Inc := {t : Fin g.length // i = (g.get t).1 ∨ i = (g.get t).2}
  let d := Fintype.card Inc
  let e : Fin d ≃ Inc := (Fintype.equivFin Inc).symm
  let f (t : Fin d) : ℂ := ((e t).val.val : ℂ)
  have hd : d = m - 1 ∨ d = m := by
    change Fintype.card Inc = m - 1 ∨ Fintype.card Inc = m
    unfold Inc
    rw [q105]
    exact hdeg i
  have hf : Function.Injective f := by
    intro a b hab
    have he : (e a).val.val = (e b).val.val := by
      change ((e a).val.val : ℂ) = ((e b).val.val : ℂ) at hab
      exact_mod_cast hab
    exact e.injective (Subtype.ext (Fin.ext he))
  have hF : F i = 0 := by
    apply q75 (d := d) (by omega) hf
    · intro t
      change F i (q106 m (e t).val.val) = 0
      obtain ⟨hfirst, hsecond⟩ := (killMoments (e t).val).1
      rcases (e t).property with hi | hi
      · simpa only [hi] using hfirst
      · simpa only [hi] using hsecond
    · intro j hj
      have he : j = q108 hm := by
        apply Fin.ext
        change j.val = m - 1
        have := j.isLt
        omega
      exact he ▸ (killTail i).1
  have hG : G i = 0 := by
    apply q75 (d := d) (by omega) hf
    · intro t
      change G i (q106 (m + 1) (e t).val.val) = 0
      obtain ⟨hfirst, hsecond⟩ := (killMoments (e t).val).2
      rcases (e t).property with hi | hi
      · simpa only [hi] using hfirst
      · simpa only [hi] using hsecond
    · intro j hj
      by_cases hh : j.val = m
      · have he : j = Fin.last m := Fin.ext hh
        exact he ▸ (killTail i).2.2.1
      · have he : j = q107 hm := by
          apply Fin.ext
          change j.val = m - 1
          have := j.isLt
          omega
        exact he ▸ (killTail i).2.1
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  change L i b c = 0
  conv_lhs =>
    arg 2
    rw [q79 c]
  conv_lhs =>
    arg 1
    rw [q79 b]
  rw [formula]
  simp [hF, hG, (killTail i).2.2.2]

end FriedlandWidthTwo

theorem FriedlandWidthTwo.extension : FriedlandFiveSliceInduction.H2 := by
  intro m hm hw
  obtain ⟨g, hg, hloop, hdeg⟩ := FriedlandWidthTwo.edges_for_extension m hm
  let r := 5 * m * (m + 1) ⌈/⌉ (5 + m + (m + 1) - 2)
  have hOutside : ∃ p : FriedlandWidthTwo.Variables m r → ℂ,
      Function.Surjective (FriedlandWidthTwo.outsideMatrix p).mulVec := by
    change g.length = r at hg
    rw [← hg]
    exact ⟨_, FriedlandWidthTwo.outside_witness_from_graph (by omega) g hloop hdeg⟩
  exact FriedlandWidthTwo.spans_add_two_of_outside_witness hOutside hw

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H1 :=
  FriedlandFiveSliceInduction.main FriedlandBinarySeeds.seeds FriedlandWidthTwo.extension
