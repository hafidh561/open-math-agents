import OMAStatements.S_oeis_a284814
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Original mathematical construction and complete Lean proof: @pmaster.
-- Same-day immutable source: https://github.com/pmaster/open-math-agents/blob/b1a719c6ada8b2d50fe94b1b12b10756ba1651c7/proofs/oeis-a284814.lean
-- Assembly, independent argument review, and pinned-version verification: @CubeJerry.
-- uses note #108723

/-!
Proof of Max Alekseyev's decimal remainder conjecture for A284814.
Proof by @pmaster with Codex.
For large n, the remainders modulo 40 and 50 force two neighboring decimal
digits to be even. Smaller lengths are excluded by checked modular interval
certificates. The entire calculation is evaluated by the Lean kernel.
-/

namespace OMA.S_oeis_a284814

lemma matches_odd {n k : ℕ} (hn : 1 ≤ n) (h : MatchesDigits n k) : k % 2 = 1 := by
  obtain ⟨hlo, hhi, digits⟩ := h
  have hstep : n = n-1+1 := by omega
  have hpow : 10^n = 10^(n-1)*10 := by
    calc
      10^n = 10^(n-1+1) := congrArg (fun t : ℕ => 10^t) hstep
      _ = _ := pow_succ _ _
  have hp : 0 < (10:ℕ)^(n-1) := Nat.pow_pos (by decide)
  have hh := digits (n-1) (by omega)
  rw [show n+1-(n-1) = 2 by omega] at hh
  have hupper : k / 10^(n-1) < 10 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [hpow, Nat.mul_comm] using hhi)
  have hlower : 0 < k / 10^(n-1) := Nat.div_pos hlo hp
  rw [Nat.mod_eq_of_lt hupper] at hh
  omega

lemma matches_residue {n k m : ℕ} (h : MatchesDigits n k)
    (hm : 2 ≤ m) (hmn : m ≤ n+1) : k % m < 10 := by
  have hd := h.2.2 (n+1-m) (by omega)
  rw [show n+1-(n+1-m) = m by omega] at hd
  omega

def DigitOK (n L s i d : ℕ) : Bool :=
  let w := 10^(n+1-i)
  let g := Nat.gcd L (10*w)
  decide (w ∣ L → (d*w + s%w)%g = s%g)

lemma digitOK_of_matches {n k L i : ℕ} (h : MatchesDigits n k)
    (hi : 2 ≤ i) (hi' : i ≤ n+1) : DigitOK n L (k%L) i (k%i) = true := by
  apply decide_eq_true
  let w := 10^(n+1-i)
  let g := Nat.gcd L (10*w)
  change w ∣ L → (k % i * w + k % L % w) % g = k % L % g
  intro hdvd
  have hd := h.2.2 (n+1-i) (by omega)
  rw [show n+1-(n+1-i) = i by omega] at hd
  change k / w % 10 = k % i at hd
  rw [Nat.mod_mod_of_dvd k hdvd, Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left L (10*w)), ← hd]
  have hb : k / w % 10 * w + k % w = k % (10*w) := by
    calc
      _ = k % w + w * (k / w % 10) := by rw [Nat.add_comm, Nat.mul_comm]
      _ = k % (w*10) := Nat.mod_mul.symm
      _ = k % (10*w) := by rw [Nat.mul_comm w 10]
  rw [hb, Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right L (10*w))]

lemma even_length_impossible {n k : ℕ} (hn : 19 ≤ n) (he : n % 2 = 0)
    (h : MatchesDigits n k) : False := by
  have odd := matches_odd (by omega) h
  have h20 := matches_residue (m := 20) h (by decide) (by omega)
  have d1 := h.2.2 1 (by omega)
  simp only [Nat.add_one_sub_one, pow_one] at d1
  have hmod := Nat.mod_mod_of_dvd k (Nat.dvd_of_mod_eq_zero he)
  omega

lemma tail_case {n k : ℕ} (hn : 49 ≤ n) (h : MatchesDigits n k) : False := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact even_length_impossible (by omega) he h
  have odd := matches_odd (by omega) h
  have h40 := matches_residue (m := 40) h (by decide) (by omega)
  have h50 := matches_residue (m := 50) h (by decide) (by omega)
  have d2 := h.2.2 2 (by omega)
  have hmod := Nat.mod_mod_of_dvd k
    (show 2 ∣ (n+1-2) from Nat.dvd_of_mod_eq_zero (by omega))
  norm_num at d2
  omega

end OMA.S_oeis_a284814

namespace OMA.S_oeis_a284814

structure Column where
  prime : ℕ
  coeff : ℕ
  co : ℕ
  indices : List ℕ
deriving Repr

structure TestData where
  n : ℕ
  modulus : ℕ
  smallMod : ℕ
  smallCoef : ℕ
  smooth : List ℕ
  radices : List ℕ
  leftCols : List Column
  rightCols : List Column
deriving Repr

def baseTerm (d : TestData) (s : ℕ) : ℕ :=
  d.smallCoef * s + (d.smooth.map (fun i => (s % i) * 10 ^ (d.n + 1 - i))).sum

def dotTerm (cols : List Column) (t : ℕ → ℕ) : ℕ :=
  (cols.map (fun c => c.coeff * t c.prime)).sum

def smallOK (d : TestData) (s : ℕ) : Bool :=
  s%2 == 1 && d.smooth.all fun i => s%i < 10 && DigitOK d.n d.smallMod s i (s%i)

def digitChoices (d : TestData) (s : ℕ) (c : Column) : List ℕ :=
  (List.range 10).filter (fun x =>
    x%c.co == s%c.co && c.indices.all (fun i => DigitOK d.n d.smallMod s i x))

def possibleSmall (d : TestData) : List ℕ → List ℕ
  | [] => [0]
  | f :: fs =>
    let m := fs.prod
    let mods := d.smooth.filter (fun i => i ∣ f*m)
    ((possibleSmall d fs).flatMap (fun a => (List.range f).map (fun j => a + m*j))).filter
      (fun a => mods.all (fun i => a%i < 10))

private theorem small_mem (d : TestData) (s : ℕ)
    (hs : ∀ i ∈ d.smooth, s%i < 10) (fs : List ℕ) (hpos : 0 < fs.prod) :
    s%fs.prod ∈ possibleSmall d fs := by
  induction fs with
  | nil => simp [possibleSmall, Nat.mod_one]
  | cons f fs ih =>
    rw [List.prod_cons] at hpos ⊢
    have hf : 0 < f := Nat.pos_of_mul_pos_right hpos
    have hm : 0 < fs.prod := Nat.pos_of_mul_pos_left hpos
    have hlt := Nat.mod_lt s hpos
    have hq : (s%(f*fs.prod))/fs.prod < f := (Nat.div_lt_iff_lt_mul hm).mpr hlt
    have hr := Nat.mod_mod_of_dvd s (show fs.prod ∣ f*fs.prod from dvd_mul_left _ _)
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨s%fs.prod, ih hm, List.mem_map.mpr ⟨_, List.mem_range.mpr hq, ?_⟩⟩
      rw [← hr, Nat.mod_add_div]
    · apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨hi, hi'⟩ := List.mem_filter.mp hi
      simp only [decide_eq_true_eq] at hi' ⊢
      rw [Nat.mod_mod_of_dvd s hi']
      exact hs _ hi



def rowWeight (n i : ℕ) := 10 ^ (n+1-i)
def columnWeight (d : TestData) (c : Column) := (c.indices.map (rowWeight d.n)).sum
def columnShift (d : TestData) (c : Column) :=
  (c.coeff + d.modulus - columnWeight d c % d.modulus) % d.modulus

def columnValid (d : TestData) (c : Column) : Prop :=
  10 ≤ c.prime ∧ c.prime ≤ d.n+1 ∧ c.co ∣ d.smallMod ∧
  c.co ∣ (c.indices.map (fun i => i/c.prime)).foldr Nat.lcm 1 ∧
  (∀ i ∈ c.indices, 2 ≤ i ∧ i ≤ d.n+1 ∧ c.prime ∣ i) ∧
  c.coeff % d.modulus = (columnWeight d c + columnShift d c) % d.modulus ∧
  d.modulus ∣ columnShift d c * c.prime

def bridgeValid (d : TestData) : Prop :=
  0 < d.n ∧ 2 ∣ d.smallMod ∧
  (∀ i ∈ d.smooth, 2 ≤ i ∧ i ≤ d.n+1 ∧ i ∣ d.smallMod) ∧
  (∀ c ∈ d.leftCols ++ d.rightCols, columnValid d c) ∧
  (d.smooth ++ (d.leftCols ++ d.rightCols).flatMap Column.indices).Perm (List.range' 2 d.n) ∧
  d.modulus ∣ d.smallCoef * d.smallMod ∧
  (1 + d.smallCoef + ((d.leftCols ++ d.rightCols).map (columnShift d)).sum) % d.modulus = 0

instance (d : TestData) (c : Column) : Decidable (columnValid d c) := by
  unfold columnValid
  infer_instance

instance (d : TestData) : Decidable (bridgeValid d) := by
  unfold bridgeValid
  infer_instance

private lemma decimal_expansion {n k : ℕ} (h : MatchesDigits n k) :
    ((List.range' 2 n).map (fun i => k % i * rowWeight n i)).sum = k := by
  have step (m : ℕ) (hm : m ≤ n) :
      ((List.range' (n+2-m) m).map (fun i => k % i * rowWeight n i)).sum = k % 10^m := by
    induction m with
    | zero => simp; omega
    | succ m ih =>
      have h1 : n+2-(m+1)+1 = n+2-m := by omega
      have h2 : n+2-(m+1) = n+1-m := by omega
      have h3 : n+1-(n+1-m) = m := by omega
      rw [List.range'_succ, List.map_cons, List.sum_cons, h1, ih (by omega), h2,
        rowWeight, h3, ← h.2.2 m (by omega), pow_succ, Nat.mod_mul]
      ac_rfl
  simpa [Nat.mod_eq_of_lt h.2.1] using step n (by omega)

private lemma position_same {d : TestData} {k : ℕ} (h : MatchesDigits d.n k) {c : Column}
    (hc : columnValid d c) {i : ℕ} (hi : i ∈ c.indices) : k % i = k % c.prime := by
  obtain ⟨hp, _, _, _, hinds, _⟩ := hc
  obtain ⟨hlo,hhi,hd⟩ := hinds i hi
  have hlt := matches_residue h hlo hhi
  rw [← Nat.mod_mod_of_dvd k hd, Nat.mod_eq_of_lt (show k % i < c.prime by omega)]

private lemma common_congruence {a b : ℕ} (l : List ℕ)
    (h : ∀ i ∈ l, Nat.ModEq i a b) : Nat.ModEq (l.foldr Nat.lcm 1) a b := by
  induction l with
  | nil => exact Nat.modEq_one
  | cons x xs ih =>
    exact Nat.mod_lcm (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

private lemma bridge_eligibility {d : TestData} {k : ℕ} (h : MatchesDigits d.n k)
    (v : bridgeValid d) :
    smallOK d (k % d.smallMod) = true ∧
    ∀ c ∈ d.leftCols ++ d.rightCols, k % c.prime ∈ digitChoices d (k % d.smallMod) c := by
  obtain ⟨hn, htwo, hs, hc, _⟩ := v
  constructor
  · simp only [smallOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    refine ⟨(Nat.mod_mod_of_dvd k htwo).trans (matches_odd hn h), ?_⟩
    intro i hi
    obtain ⟨hlo,hhi,hd⟩ := hs i hi
    rw [Nat.mod_mod_of_dvd k hd]
    exact ⟨matches_residue h hlo hhi, digitOK_of_matches h hlo hhi⟩
  · intro c hmem
    have hv := hc c hmem
    obtain ⟨hp,hpn,hco,hcd,hinds,_⟩ := hv
    simp only [digitChoices, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true]
    refine ⟨matches_residue h (by omega) hpn, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd k hco]
      apply Nat.ModEq.of_dvd hcd
      apply common_congruence
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      rw [← position_same h (hc c hmem) hi]
      exact Nat.ModEq.of_dvd (Nat.div_dvd_of_dvd (hinds i hi).2.2) (Nat.mod_modEq _ _)
    · intro i hi
      rw [← position_same h (hc c hmem) hi]
      exact digitOK_of_matches h (hinds i hi).1 (hinds i hi).2.1


private lemma sum_scaled (l : List ℕ) (a : ℕ) :
    (l.map (fun x => a*x)).sum = a*l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private lemma scaled_modEq {M b c : ℕ} (k : ℕ) (hd : M ∣ c*b) :
    Nat.ModEq M (c*(k%b)) (c*k) :=
  Nat.ModEq.of_dvd hd ((Nat.mod_modEq k b).mul_left' c)

private lemma cols_congruence {d : TestData} {k : ℕ} (h : MatchesDigits d.n k)
    (cs : List Column) (hv : ∀ c ∈ cs, columnValid d c) :
    Nat.ModEq d.modulus (dotTerm cs (fun p => k%p))
      (((cs.flatMap Column.indices).map (fun i => k % i * rowWeight d.n i)).sum +
       (cs.map (columnShift d)).sum * k) := by
  induction cs with
  | nil => simp [dotTerm, Nat.ModEq]
  | cons c cs ih =>
    have hc := hv c (by simp)
    have ih' := ih (fun z hz => hv z (by simp [hz]))
    have allsame : (c.indices.map (fun i => k % i * rowWeight d.n i)).sum =
        (k % c.prime) * columnWeight d c := by
      unfold columnWeight
      rw [← sum_scaled, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply, position_same h hc hi]
    have a : Nat.ModEq d.modulus (c.coeff * (k%c.prime))
        ((k%c.prime)*columnWeight d c + columnShift d c*k) := by
      have eqc : Nat.ModEq d.modulus c.coeff (columnWeight d c + columnShift d c) :=
        hc.2.2.2.2.2.1
      calc
        _ ≡ (columnWeight d c+columnShift d c)*(k%c.prime) [MOD d.modulus] :=
          eqc.mul_right _
        _ = (k%c.prime)*columnWeight d c + columnShift d c*(k%c.prime) := by ring
        _ ≡ _ [MOD d.modulus] := (scaled_modEq k hc.2.2.2.2.2.2).add_left _
    change Nat.ModEq d.modulus (c.coeff * (k%c.prime) + dotTerm cs (fun p=>k%p)) _
    refine (a.add ih').trans ?_
    apply congrArg (fun x : ℕ => x % d.modulus)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, Nat.add_mul, allsame]
    ac_rfl

lemma match_bridge {d : TestData} {k : ℕ} (v : bridgeValid d) (h : MatchesDigits d.n k) :
    smallOK d (k % d.smallMod) = true ∧
    (∀ c ∈ d.leftCols ++ d.rightCols, k % c.prime ∈ digitChoices d (k % d.smallMod) c) ∧
    (baseTerm d (k % d.smallMod) + dotTerm d.leftCols (fun p=>k%p) +
      dotTerm d.rightCols (fun p=>k%p)) % d.modulus = 0 := by
  obtain ⟨ha,hb⟩ := bridge_eligibility h v
  refine ⟨ha,hb,?_⟩
  obtain ⟨_,_,hs,hc,hperm,hsm,hzero⟩ := v
  let cs := d.leftCols ++ d.rightCols
  let f := fun i => k % i * rowWeight d.n i
  have hsize : (d.smooth.map f).sum + ((cs.flatMap Column.indices).map f).sum = k := by
    rw [← List.sum_append, ← List.map_append]
    exact ((hperm.map f).sum_eq).trans (decimal_expansion h)
  have smooth_eq :
      (d.smooth.map (fun i => k%d.smallMod%i * 10^(d.n+1-i))).sum =
        (d.smooth.map f).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun u => u * rowWeight d.n i) (Nat.mod_mod_of_dvd k (hs i hi).2.2)
  have b : Nat.ModEq d.modulus (baseTerm d (k%d.smallMod))
      (d.smallCoef*k + (d.smooth.map f).sum) := by
    unfold baseTerm
    rw [smooth_eq]
    exact (scaled_modEq k hsm).add_right _
  have hd : dotTerm cs (fun p=>k%p) = dotTerm d.leftCols (fun p=>k%p) +
      dotTerm d.rightCols (fun p=>k%p) := by
    simp [dotTerm, cs]
  have hz : Nat.ModEq d.modulus (1 + d.smallCoef + (cs.map (columnShift d)).sum) 0 := by
    simpa [Nat.ModEq, cs] using hzero
  have full : Nat.ModEq d.modulus
      (baseTerm d (k%d.smallMod) + dotTerm cs (fun p=>k%p)) 0 := by
    calc
      _ ≡ (d.smallCoef*k + (d.smooth.map f).sum) +
          (((cs.flatMap Column.indices).map f).sum + (cs.map (columnShift d)).sum*k)
            [MOD d.modulus] := b.add (cols_congruence h cs hc)
      _ = ((d.smooth.map f).sum + ((cs.flatMap Column.indices).map f).sum) +
            (d.smallCoef*k + (cs.map (columnShift d)).sum*k) := by ac_rfl
      _ = (1 + d.smallCoef + (cs.map (columnShift d)).sum)*k := by rw [hsize]; ring
      _ ≡ 0 [MOD d.modulus] := by simpa using hz.mul_right k
  rw [Nat.add_assoc, ← hd]
  exact Nat.modEq_zero_iff_dvd.mp full |> Nat.mod_eq_zero_of_dvd

structure GapWitness where
  residue : ℕ
  multiplier : ℕ
  ends : ℕ

/-- Assemble witness rows from runs of residues that share a multiplier and an `ends` mask. -/
def mkRows (rs : List (ℕ × ℕ × List ℕ)) : List GapWitness :=
  rs.flatMap fun t => t.2.2.map fun r => ⟨r, t.1, t.2.1⟩

def gapAnchor (d : TestData) (r : GapWitness) (c : Column) : ℕ :=
  let ds := digitChoices d r.residue c
  let x := if r.ends / 2^c.prime % 2 = 1 then ds.getLastD 0 else ds.headD 0
  (r.multiplier * c.coeff * x) % d.modulus

def gapOffset (d : TestData) (r : GapWitness) (c : Column) (x : ℕ) : ℕ :=
  (r.multiplier * c.coeff * x + d.modulus - gapAnchor d r c) % d.modulus

def gapWidth (d : TestData) (r : GapWitness) (c : Column) : ℕ :=
  ((digitChoices d r.residue c).map (gapOffset d r c)).foldr max 0

def gapBound (d : TestData) (r : GapWitness) (cs : List Column) : ℕ × ℕ :=
  ((cs.map (gapAnchor d r)).sum, (cs.map (gapWidth d r)).sum)

def gapRowOK (d : TestData) (r : GapWitness) : Bool :=
  let cs := d.leftCols ++ d.rightCols
  cs.any (fun c => (digitChoices d r.residue c).isEmpty) ||
    let b := gapBound d r cs
    let lo := (r.multiplier * baseTerm d r.residue + b.1) % d.modulus
    decide (0 < lo ∧ lo + b.2 < d.modulus)

def gapCertificate (d : TestData) (rows : List GapWitness) : Bool :=
  (((possibleSmall d d.radices).filter (smallOK d)) == rows.map GapWitness.residue) &&
    rows.all (gapRowOK d)

private lemma gap_mem_le {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private lemma gap_bound_sound (d : TestData) (r : GapWitness) (t : ℕ → ℕ)
    (hm : 0 < d.modulus) (cs : List Column)
    (ht : ∀ c ∈ cs, t c.prime ∈ digitChoices d r.residue c) :
    ∃ v, v ≤ (gapBound d r cs).2 ∧
      Nat.ModEq d.modulus (r.multiplier * dotTerm cs t) ((gapBound d r cs).1 + v) := by
  induction cs with
  | nil => exact ⟨0, by simp [gapBound], by simp [gapBound, dotTerm, Nat.ModEq]⟩
  | cons c cs ih =>
    obtain ⟨v,hv,hmod⟩ := ih (fun a h => ht a (.tail _ h))
    let z := gapOffset d r c (t c.prime)
    have hz : z ≤ gapWidth d r c :=
      gap_mem_le (List.mem_map.mpr ⟨_, ht _ (.head _), rfl⟩)
    refine ⟨z+v, Nat.add_le_add hz hv, ?_⟩
    have ha : gapAnchor d r c < d.modulus := Nat.mod_lt _ hm
    have hid : Nat.ModEq d.modulus (r.multiplier * c.coeff * t c.prime)
        (gapAnchor d r c + z) := by
      unfold Nat.ModEq
      dsimp only [z, gapOffset]
      rw [Nat.add_mod_mod]
      rw [show gapAnchor d r c + (r.multiplier*c.coeff*t c.prime+d.modulus-gapAnchor d r c)
           = r.multiplier*c.coeff*t c.prime+d.modulus by omega, Nat.add_mod_right]
    change Nat.ModEq d.modulus (r.multiplier*(c.coeff*t c.prime+dotTerm cs t))
      (gapAnchor d r c + (gapBound d r cs).1 + (z+v))
    rw [Nat.mul_add, ← Nat.mul_assoc]
    convert hid.add hmod using 1; omega

theorem gap_certificate_excludes {d : TestData} {rows : List GapWitness}
    (checked : gapCertificate d rows = true)
    (hL : d.radices.prod = d.smallMod) (hM : 0 < d.modulus)
    {s : ℕ} (hslt : s < d.smallMod) (hsmall : smallOK d s = true)
    {t : ℕ → ℕ} (hcol : ∀ c ∈ d.leftCols ++ d.rightCols, t c.prime ∈ digitChoices d s c)
    (he : (baseTerm d s + dotTerm d.leftCols t + dotTerm d.rightCols t)%d.modulus = 0) :
    False := by
  have hz : ∀ i ∈ d.smooth, s%i < 10 := by
    intro i hi
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hsmall).2 i hi
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hlist := small_mem d s hz d.radices (by omega)
  rw [hL, Nat.mod_eq_of_lt hslt] at hlist
  obtain ⟨hcover, hcheck⟩ := Bool.and_eq_true_iff.mp checked
  have hr := List.mem_filter.mpr ⟨hlist, hsmall⟩
  rw [eq_of_beq hcover] at hr
  obtain ⟨r, hrr, rfl⟩ := List.mem_map.mp hr
  let cs := d.leftCols ++ d.rightCols
  have hgood := List.all_eq_true.mp hcheck r hrr
  have hne : cs.any (fun c => (digitChoices d r.residue c).isEmpty) = false := by
    apply List.any_eq_false.mpr
    intro c h
    intro heq
    have hc := hcol c h
    rw [List.isEmpty_iff.mp heq] at hc
    exact List.not_mem_nil hc
  change (cs.any _ || _) = true at hgood
  rw [hne, Bool.false_or] at hgood
  obtain ⟨hpos, hlt⟩ := of_decide_eq_true hgood
  change 0 < (r.multiplier * baseTerm d r.residue + (gapBound d r cs).1) % d.modulus at hpos
  change (r.multiplier * baseTerm d r.residue + (gapBound d r cs).1) % d.modulus + (gapBound d r cs).2 < d.modulus at hlt
  obtain ⟨v,hv,hmod⟩ := gap_bound_sound d r t hM cs hcol
  have hd : dotTerm cs t = dotTerm d.leftCols t + dotTerm d.rightCols t := by
    simp [dotTerm, cs]
  have hem : Nat.ModEq d.modulus (baseTerm d r.residue + dotTerm cs t) 0 := by
    simpa [Nat.ModEq, hd, Nat.add_assoc] using he
  have hzero := (hmod.add_left (r.multiplier*baseTerm d r.residue)).symm.trans
    (show Nat.ModEq d.modulus (r.multiplier*baseTerm d r.residue+r.multiplier*dotTerm cs t) 0 by
      simpa [Nat.mul_add] using hem.mul_left r.multiplier)
  change (r.multiplier*baseTerm d r.residue + ((gapBound d r cs).1+v))%d.modulus = 0 at hzero
  rw [← Nat.add_assoc, ← Nat.mod_add_mod] at hzero
  rw [Nat.mod_eq_of_lt (by omega)] at hzero
  omega

def test15 : TestData := ⟨15, 720720, 5040, 473759, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16], [7, 5, 9, 16], [⟨13, 444520, 1, [13]⟩], [⟨11, 624160, 1, [11]⟩]⟩

def test16 : TestData := ⟨16, 12252240, 5040, 9843119, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16], [7, 5, 9, 16], [⟨13, 1894960, 1, [13]⟩, ⟨17, 7207201, 1, [17]⟩], [⟨11, 6569200, 1, [11]⟩]⟩

def test17 : TestData := ⟨17, 12252240, 5040, 9843119, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18], [7, 5, 9, 16], [⟨13, 1984960, 1, [13]⟩, ⟨17, 7207210, 1, [17]⟩], [⟨11, 3316960, 1, [11]⟩]⟩

def test18 : TestData := ⟨18, 232792560, 5040, 144617759, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18], [7, 5, 9, 16], [⟨17, 68468500, 1, [17]⟩, ⟨11, 142325920, 1, [11]⟩], [⟨13, 162164080, 1, [13]⟩, ⟨19, 49008961, 1, [19]⟩]⟩

def test19 : TestData := ⟨19, 232792560, 5040, 144617759, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20], [7, 5, 9, 16], [⟨17, 68469400, 1, [17]⟩, ⟨11, 111155680, 1, [11]⟩], [⟨13, 171164080, 1, [13]⟩, ⟨19, 49008970, 1, [19]⟩]⟩

def test21 : TestData := ⟨21, 232792560, 5040, 144617759, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21], [7, 5, 9, 16], [⟨19, 49009960, 1, [19]⟩, ⟨13, 229993840, 1, [13]⟩], [⟨17, 68568400, 1, [17]⟩, ⟨11, 174317681, 2, [11, 22]⟩]⟩

def test23 : TestData := ⟨23, 5354228880, 5040, 5266054079, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24], [7, 5, 9, 16], [⟨19, 281901520, 1, [19]⟩, ⟨13, 2388288880, 1, [13]⟩], [⟨17, 4734319600, 1, [17]⟩, ⟨23, 698377690, 1, [23]⟩, ⟨11, 4628177300, 2, [11, 22]⟩]⟩

def test25 : TestData := ⟨25, 26771144400, 25200, 26682969599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25], [7, 25, 9, 16], [⟨23, 22115294200, 1, [23]⟩, ⟨17, 5724319600, 1, [17]⟩], [⟨19, 5646030400, 1, [19]⟩, ⟨11, 7708275200, 2, [11, 22]⟩, ⟨13, 18481776401, 2, [13, 26]⟩]⟩

def test27 : TestData := ⟨27, 80313433200, 75600, 53454113999, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28], [7, 25, 27, 16], [⟨23, 48886537600, 1, [23]⟩, ⟨17, 24410886400, 1, [17]⟩], [⟨19, 60178319200, 1, [19]⟩, ⟨13, 48333008900, 2, [13, 26]⟩, ⟨11, 21235476800, 2, [11, 22]⟩]⟩

def test29 : TestData := ⟨29, 2329089562800, 75600, 1659722777999, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30], [7, 25, 27, 16], [⟨23, 1012657636000, 1, [23]⟩, ⟨17, 2053694432800, 1, [17]⟩, ⟨29, 2248776129610, 1, [29]⟩], [⟨19, 1203252950800, 1, [19]⟩, ⟨13, 1614585605600, 2, [13, 26]⟩, ⟨11, 1240099914800, 2, [11, 22]⟩]⟩

def test31 : TestData := ⟨31, 144403552893600, 151200, 64545140973599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32], [7, 25, 27, 32], [⟨29, 34856030009800, 1, [29]⟩, ⟨19, 139203178904800, 1, [19]⟩, ⟨13, 31746187985600, 2, [13, 26]⟩, ⟨31, 111796299014410, 1, [31]⟩], [⟨23, 94177230148000, 1, [23]⟩, ⟨17, 23152436308000, 1, [17]⟩, ⟨11, 40162767219200, 2, [11, 22]⟩]⟩

def test33 : TestData := ⟨33, 144403552893600, 151200, 64545140973599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32], [7, 25, 27, 32], [⟨31, 111796299015400, 1, [31]⟩, ⟨23, 94276230148000, 1, [23]⟩, ⟨13, 31064531722400, 2, [13, 26]⟩], [⟨29, 34856030108800, 1, [29]⟩, ⟨19, 118378308649600, 1, [19]⟩, ⟨17, 106718704192001, 2, [17, 34]⟩, ⟨11, 117380793792810, 6, [11, 22, 33]⟩]⟩

def test35 : TestData := ⟨35, 144403552893600, 151200, 64545140973599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36], [7, 25, 27, 32], [⟨31, 111796299114400, 1, [31]⟩, ⟨23, 104176230148000, 1, [23]⟩, ⟨17, 87939424763300, 2, [17, 34]⟩, ⟨11, 41391594899400, 6, [11, 22, 33]⟩], [⟨29, 34856040008800, 1, [29]⟩, ⟨19, 57541023640000, 1, [19]⟩, ⟨13, 107302458296000, 2, [13, 26]⟩]⟩

def test37 : TestData := ⟨37, 5342931457063200, 151200, 786562905441599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36], [7, 25, 27, 32], [⟨31, 689410520588800, 1, [31]⟩, ⟨23, 2393808206190400, 1, [23]⟩, ⟨11, 4716773701514400, 6, [11, 22, 33]⟩, ⟨37, 2599263952084810, 1, [37]⟩, ⟨19, 3937657672338401, 2, [19, 38]⟩], [⟨29, 3500542299455200, 1, [29]⟩, ⟨17, 3119732280275600, 2, [17, 34]⟩, ⟨13, 2243760105699200, 2, [13, 26]⟩]⟩

def test39 : TestData := ⟨39, 5342931457063200, 151200, 786562905441599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40], [7, 25, 27, 32], [⟨37, 2599263952085800, 1, [37]⟩, ⟨29, 3500641299455200, 1, [29]⟩, ⟨19, 1482115517884100, 2, [19, 38]⟩, ⟨11, 1499401929878400, 6, [11, 22, 33]⟩], [⟨31, 689411510588800, 1, [31]⟩, ⟨23, 5221041979052800, 1, [23]⟩, ⟨17, 3340363860732800, 2, [17, 34]⟩, ⟨13, 2027863010597610, 6, [13, 26, 39]⟩]⟩

def test41 : TestData := ⟨41, 219060189739591200, 151200, 107645192046705599, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42], [7, 25, 27, 32], [⟨37, 136172550378764800, 1, [37]⟩, ⟨29, 30225198584771200, 1, [29]⟩, ⟨19, 199391211008699600, 2, [19, 38]⟩, ⟨13, 114011439927018600, 6, [13, 26, 39]⟩, ⟨41, 160287943711896010, 1, [41]⟩], [⟨31, 134262796937168800, 1, [31]⟩, ⟨23, 218486310323471200, 1, [23]⟩, ⟨17, 52118179191768800, 2, [17, 34]⟩, ⟨11, 48424495303639200, 6, [11, 22, 33]⟩]⟩

def test43 : TestData := ⟨43, 9419588158802421600, 151200, 983885951005070399, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42], [7, 25, 27, 32], [⟨41, 3446190789805765000, 1, [41]⟩, ⟨31, 9115740476260408000, 1, [31]⟩, ⟨23, 3571391723204706400, 1, [23]⟩, ⟨13, 1695092508855357600, 6, [13, 26, 39]⟩, ⟨43, 4381203794791824010, 1, [43]⟩, ⟨11, 4185268961145146401, 12, [11, 22, 33, 44]⟩], [⟨37, 2545834637524168000, 1, [37]⟩, ⟨29, 6822081080512098400, 1, [29]⟩, ⟨19, 119938671272208800, 2, [19, 38]⟩, ⟨17, 212091235708563200, 2, [17, 34]⟩]⟩

def test45 : TestData := ⟨45, 9419588158802421600, 151200, 983885951005070399, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42, 45], [7, 25, 27, 32], [⟨43, 4381203794791825000, 1, [43]⟩, ⟨37, 2545834638514168000, 1, [37]⟩, ⟨29, 6921081080512098400, 1, [29]⟩, ⟨13, 8651668481371329600, 6, [13, 26, 39]⟩, ⟨23, 3699842709753690401, 2, [23, 46]⟩, ⟨11, 4065017127208089700, 12, [11, 22, 33, 44]⟩], [⟨41, 3446190789805864000, 1, [41]⟩, ⟨31, 9116730476260408000, 1, [31]⟩, ⟨19, 3565814564081871200, 2, [19, 38]⟩, ⟨17, 5694507779887625600, 2, [17, 34]⟩]⟩

def test47 : TestData := ⟨47, 442720643463713815200, 151200, 434284941255916463999, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42, 45, 48], [7, 25, 27, 32], [⟨43, 51479144588804032000, 1, [43]⟩, ⟨37, 11965422896316589600, 1, [37]⟩, ⟨29, 101597374509733892800, 1, [29]⟩, ⟨17, 120635106892882472000, 2, [17, 34]⟩, ⟨47, 386203114510899285610, 1, [47]⟩, ⟨11, 39137774527514527600, 12, [11, 22, 33, 44]⟩], [⟨41, 248355482918678725600, 1, [41]⟩, ⟨31, 414258021304764536800, 1, [31]⟩, ⟨23, 365069703240341689700, 2, [23, 46]⟩, ⟨19, 84404935398580306400, 2, [19, 38]⟩, ⟨13, 214490681475242606400, 6, [13, 26, 39]⟩]⟩

def rows15 : List GapWitness := mkRows [(1336, 0, [1041, 2481, 3201, 3921, 4641, 801, 1521, 2241, 2961, 4401, 561, 1281, 2721, 4161, 4881]),(2993, 8192, [885, 1605]),(1336, 0, [2325, 3045, 4485, 645, 1365, 2805, 4245, 4965]),(2993, 8192, [1125]),(1336, 0, [2565, 3285, 4005, 4725, 169, 889, 2329, 3769]),(2993, 8192, [4489]),(1336, 0, [649, 2089, 2809]),(2993, 8192, [3529, 4249]),(1336, 0, [409, 1129, 1849, 2569]),(2993, 8192, [4009])]

def rows16 : List GapWitness := mkRows [(6595, 10240, [577, 1297, 2017, 2737, 4177, 17, 737, 1457, 2177, 3617, 593, 2033, 2753, 3473, 4193, 33, 1473, 2193, 2913, 3633, 337, 1057, 2497, 3937, 4657, 353, 1073, 1793, 2513, 3953, 497]),(13287, 8192, [1937]),(6595, 10240, [3377, 4097, 4817, 513, 1233, 1953, 3393, 4833, 817, 2257, 2977, 3697, 4417, 113, 833, 2273, 3713, 4433]),(13287, 8192, [257]),(6595, 10240, [1697, 2417, 3137, 3857, 273, 1713, 3153, 3873, 4593, 1011, 1731]),(13287, 8192, [2451]),(6595, 10240, [3171, 4611, 435, 1155, 2595, 4035, 4755, 579, 2019, 2739, 3459, 4179, 19, 1459]),(13287, 8192, [2179]),(6595, 10240, [2899, 3619, 451, 1171, 1891, 2611, 4051, 51]),(13287, 8192, [771]),(6595, 10240, [1491, 2931, 4371, 915, 2355, 3075, 3795, 4515, 339, 1059, 1779, 2499, 3939, 211, 931, 2371, 3811, 4531]),(13287, 8192, [499]),(6595, 10240, [1219, 1939, 3379, 4819, 99, 819, 2259, 3699, 4419, 1251, 2691, 3411]),(13287, 8192, [4131]),(6595, 10240, [4851, 675, 1395, 2115, 2835, 4275, 259, 1699, 3139, 3859, 4579, 691, 2131, 2851, 3571, 4291, 1013, 2453, 3173, 3893, 4613, 437, 1157, 1877, 2597, 4037, 453, 1893, 2613, 3333, 4053, 37, 757, 1477, 2917, 4357, 773, 1493, 2213, 2933, 4373, 197, 917]),(13287, 8192, [2357]),(6595, 10240, [3797, 4517, 213, 933, 1653, 2373, 3813, 1237, 2677, 3397, 4117, 4837, 533, 1253, 2693, 4133, 4853, 677, 2117, 2837, 3557, 4277, 693, 2133, 3573, 4293, 5013, 997, 1717, 2437, 3157, 4597, 871, 1591, 2311, 3031, 4471, 439, 1879]),(13287, 8192, [2599]),(6595, 10240, [3319, 4039, 759, 1479, 2199, 2919, 4359, 471, 1191, 1911, 3351, 4791, 1335, 2775, 3495, 4215, 4935, 199, 919, 1639, 2359, 3799, 631, 1351, 2791, 4231, 4951, 231, 1671, 3111, 3831, 4551, 1095, 1815, 2535, 3255, 4695, 519, 1239, 2679, 4119, 4839, 1111, 2551, 3271, 3991, 4711, 679, 2119, 3559]),(13287, 8192, [4279]),(6595, 10240, [4999, 135, 855, 1575, 3015, 4455, 999, 2439, 3159, 3879, 4599, 1431]),(13287, 8192, [2151]),(6595, 10240, [2871, 3591, 5031, 873]),(13287, 8192, [2313]),(6595, 10240, [3033, 3753, 4473, 457, 1177, 1897, 3337, 4777, 1193, 1913, 2633, 3353, 4793, 617, 1337, 2777, 4217, 4937]),(13287, 8192, [633]),(6595, 10240, [1353, 2073, 2793, 4233, 217, 1657, 3097, 3817, 4537, 233, 953, 1673, 3113, 4553, 1097, 2537, 3257, 3977, 4697, 393, 1113, 2553]),(13287, 8192, [3993]),(6595, 10240, [4713, 1417, 2137, 2857, 3577, 5017, 857, 1577, 2297, 3017, 4457, 1433, 2873, 3593, 4313, 5033])]

def rows17 : List GapWitness := mkRows [(68583, 141312, [1, 721]),(97273, 139264, [2161]),(68583, 141312, [3601, 4321, 369, 1809, 2529, 3249, 3969]),(97273, 139264, [817]),(68583, 141312, [2257, 2977, 3697, 4417, 1265, 2705, 3425]),(97273, 139264, [4145]),(136265, 131072, [4865]),(204848, 139264, [273]),(68583, 141312, [1713, 3153, 3873]),(97273, 139264, [4593]),(68583, 141312, [3, 723, 1443, 2163]),(97273, 139264, [3603, 451]),(136265, 131072, [1171]),(68583, 141312, [1891, 2611, 4051, 99, 819]),(97273, 139264, [2259]),(68583, 141312, [3699, 4419, 547, 1267, 2707]),(97273, 139264, [4147, 4867]),(68583, 141312, [5, 1445, 2165]),(97273, 139264, [2885, 3605]),(68583, 141312, [453, 1893, 2613]),(97273, 139264, [3333, 4053]),(68583, 141312, [901]),(97273, 139264, [2341, 3061]),(68583, 141312, [3781, 4501, 549, 1269, 1989, 2709]),(97273, 139264, [4149]),(136265, 131072, [997]),(97273, 139264, [1717]),(68583, 141312, [2437, 3157, 4597, 7, 1447]),(204848, 139264, [2887]),(97273, 139264, [3607]),(68583, 141312, [4327, 183, 903]),(97273, 139264, [2343]),(68583, 141312, [3783, 4503, 631, 1351, 2791]),(505037, 8192, [4231]),(97273, 139264, [4951]),(68583, 141312, [999]),(136265, 131072, [2439]),(97273, 139264, [3159]),(68583, 141312, [3879, 4599, 9, 729, 1449]),(97273, 139264, [2889]),(68583, 141312, [4329, 457, 1177, 1897]),(97273, 139264, [3337]),(68583, 141312, [4777, 185, 905]),(97273, 139264, [1625, 2345]),(68583, 141312, [3785, 633, 1353]),(97273, 139264, [2073, 2793]),(68583, 141312, [4233, 1081, 1801, 2521, 3241]),(97273, 139264, [4681])]

def rows18 : List GapWitness := mkRows [(1508962, 2048, [577, 1297, 2017, 2737, 4177, 513, 1233, 1953, 3393, 4833, 817, 2257, 2977, 3697, 4417, 113, 833, 2273, 3713, 4433]),(2617000, 8192, [257]),(1508962, 2048, [1697, 2417, 3137, 3857, 273, 1713, 3153, 3873, 4593, 1011, 1731, 2451, 3171, 4611, 435, 1155, 2595, 4035, 4755, 579, 2019, 2739, 3459, 4179, 19, 1459, 2179, 2899, 3619]),(2617000, 8192, [451]),(1508962, 2048, [1171, 1891, 2611, 4051]),(2617000, 8192, [99]),(1508962, 2048, [819, 2259, 3699]),(2617000, 8192, [4419]),(1508962, 2048, [1251, 2691]),(2617000, 8192, [3411]),(1508962, 2048, [4131, 4851, 675, 1395, 2115, 2835, 4275]),(203350711, 139264, [259]),(1508962, 2048, [1699, 3139, 3859, 4579, 691, 2131, 2851, 3571, 4291, 1013, 2453, 3173, 3893, 4613, 437, 1157, 1877, 2597, 4037, 453, 1893, 2613, 3333, 4053, 37, 757, 1477, 2917, 4357, 693, 2133]),(2617000, 8192, [3573]),(1508962, 2048, [4293, 5013, 997, 1717, 2437, 3157, 4597, 871, 1591, 2311, 3031, 4471, 439, 1879, 2599, 3319, 4039, 759, 1479, 2199, 2919, 4359, 471, 1191, 1911, 3351, 4791, 1335, 2775, 3495, 4215, 4935, 199]),(2617000, 8192, [919, 1639]),(1508962, 2048, [2359, 3799, 631, 1351, 2791, 4231]),(2617000, 8192, [4951]),(1508962, 2048, [135, 855, 1575, 3015]),(2617000, 8192, [4455]),(1508962, 2048, [999, 2439, 3159, 3879, 4599, 1431, 2151, 2871, 3591, 5031, 873, 2313, 3033, 3753, 4473, 457, 1177, 1897, 3337, 4777]),(2617000, 8192, [1193]),(1508962, 2048, [1913, 2633, 3353, 4793, 617, 1337, 2777, 4217, 4937, 633, 1353]),(2617000, 8192, [2073]),(1508962, 2048, [2793, 4233, 217, 1657]),(2617000, 8192, [3097]),(1508962, 2048, [3817, 4537])]

def rows19 : List GapWitness := mkRows [(507820, 532480, [1]),(1903061, 139264, [721]),(507820, 532480, [2161]),(1903061, 139264, [3601]),(507820, 532480, [4321, 289, 1009]),(4323404, 131072, [1729]),(507820, 532480, [3169]),(1903061, 139264, [4609, 801, 1521]),(507820, 532480, [2241]),(1903061, 139264, [2961]),(507820, 532480, [4401]),(1903061, 139264, [225, 945, 2385]),(507820, 532480, [3825, 4545, 369]),(1903061, 139264, [1809]),(507820, 532480, [2529, 3249]),(4287912, 524288, [3969]),(507820, 532480, [241]),(4323404, 131072, [961]),(507820, 532480, [1681, 2401]),(1903061, 139264, [3841, 1249, 1969]),(507820, 532480, [2689, 3409]),(1903061, 139264, [4849]),(507820, 532480, [1265]),(1903061, 139264, [2705]),(507820, 532480, [3425]),(1903061, 139264, [4145, 4865, 129, 849]),(507820, 532480, [1569, 2289]),(3298302, 133120, [3729]),(1903061, 139264, [561]),(507820, 532480, [1281]),(1903061, 139264, [2721]),(507820, 532480, [4161]),(1903061, 139264, [4881]),(507820, 532480, [705]),(1903061, 139264, [2145]),(507820, 532480, [2865, 3585]),(1903061, 139264, [4305, 3]),(507820, 532480, [723]),(1903061, 139264, [1443, 2163]),(507820, 532480, [3603]),(1903061, 139264, [1027]),(507820, 532480, [2467, 3187]),(1903061, 139264, [3907, 4627, 243]),(507820, 532480, [1683, 2403]),(1903061, 139264, [3123]),(507820, 532480, [3843, 547]),(1903061, 139264, [1267]),(507820, 532480, [2707]),(1903061, 139264, [4147, 4867]),(507820, 532480, [5]),(1903061, 139264, [1445, 2165]),(507820, 532480, [2885, 3605]),(1903061, 139264, [21, 1461]),(507820, 532480, [2901, 3621]),(1903061, 139264, [4341, 885, 1605]),(507820, 532480, [2325, 3045]),(1903061, 139264, [4485, 309, 1029, 2469]),(507820, 532480, [3909, 4629]),(1903061, 139264, [901, 2341, 3061]),(507820, 532480, [3781, 4501, 469]),(1903061, 139264, [1909]),(3298302, 133120, [3349]),(1903061, 139264, [4069]),(507820, 532480, [4789]),(1903061, 139264, [261, 981]),(507820, 532480, [1701]),(3298302, 133120, [3141]),(507820, 532480, [4581, 1125]),(1903061, 139264, [2565, 3285]),(507820, 532480, [4005]),(3298302, 133120, [4725]),(507820, 532480, [549]),(1903061, 139264, [1269, 1989]),(507820, 532480, [2709]),(1903061, 139264, [4149, 421, 1141]),(4287912, 524288, [2581]),(507820, 532480, [4021, 4741, 709]),(1903061, 139264, [1429, 2149, 3589]),(507820, 532480, [5029, 7]),(1903061, 139264, [1447]),(507820, 532480, [2887]),(1903061, 139264, [3607]),(4287912, 524288, [4327]),(507820, 532480, [183, 903, 2343]),(1903061, 139264, [3783, 4503, 1207]),(507820, 532480, [1927, 2647]),(1903061, 139264, [3367]),(507820, 532480, [4807]),(1903061, 139264, [423]),(507820, 532480, [1143, 1863]),(4287912, 524288, [2583]),(507820, 532480, [4023]),(1903061, 139264, [9, 729]),(507820, 532480, [1449]),(1903061, 139264, [2889]),(507820, 532480, [4329]),(1903061, 139264, [441]),(3298302, 133120, [1881]),(507820, 532480, [3321, 4041]),(1903061, 139264, [4761, 1305, 2025]),(507820, 532480, [2745, 3465, 4905]),(1903061, 139264, [169, 889]),(507820, 532480, [2329, 3769, 4489, 1321]),(1903061, 139264, [2761]),(507820, 532480, [3481]),(1903061, 139264, [4201, 4921]),(507820, 532480, [185]),(1903061, 139264, [905]),(507820, 532480, [1625, 2345]),(1903061, 139264, [3785]),(507820, 532480, [201]),(3298302, 133120, [1641]),(507820, 532480, [2361]),(1903061, 139264, [3081, 3801, 345, 1065]),(507820, 532480, [1785]),(1903061, 139264, [3225]),(507820, 532480, [4665, 1209]),(1903061, 139264, [2649]),(507820, 532480, [3369]),(1903061, 139264, [4089, 4809]),(507820, 532480, [1081]),(1903061, 139264, [1801, 2521]),(507820, 532480, [3241]),(1903061, 139264, [4681, 649]),(507820, 532480, [2089]),(1903061, 139264, [2809, 3529]),(507820, 532480, [4249])]

def rows21 : List GapWitness := mkRows [(121607, 532480, [2961, 945, 3969, 3425, 4145, 2289, 1281]),(378211, 655360, [4305]),(121607, 532480, [2163, 3843, 2165]),(378211, 655360, [2885]),(121607, 532480, [21, 3045, 1029, 1701, 4725, 2709, 903, 2583, 1449, 441, 3465, 905, 1625, 3801, 1785, 4809])]

def rows23 : List GapWitness := mkRows [(254035, 141312, [1]),(13949220, 10240, [721]),(13109053, 534528, [1809, 2529]),(254035, 141312, [3969, 1681]),(13695185, 524288, [2401]),(13949220, 10240, [129]),(254035, 141312, [849, 2289, 3, 723]),(13109053, 534528, [2163]),(254035, 141312, [1683, 2403]),(104245647, 8912896, [3843]),(13109053, 534528, [5]),(254035, 141312, [2165, 2885, 7]),(13949220, 10240, [4327]),(13109053, 534528, [2647]),(254035, 141312, [3367]),(13109053, 534528, [9]),(254035, 141312, [1449, 4329, 4201]),(13109053, 534528, [4921, 2649, 3369]),(254035, 141312, [4809, 2521]),(13109053, 534528, [3241])]

def rows25 : List GapWitness := mkRows [(1150328, 8388608, [4327, 15127, 12727, 23527])]

def rows27 : List GapWitness := mkRows [(0, 0, [12609, 67203, 50409])]

def rows29 : List GapWitness := mkRows [(90778167, 131072, [27729, 52929, 36129, 15125, 47525, 58325, 15127, 73927, 15129, 73929, 65529])]

def rows31 : List GapWitness := mkRows [(9888874322, 545267712, [47525, 90725, 133925, 90727, 73927]),(30483296258, 141312, [90729]),(9888874322, 545267712, [141129, 73929])]

def rows33 : List GapWitness := mkRows [(0, 0, [52929, 103329, 36129, 47525, 90725, 133925, 90727, 73927, 90729, 141129, 73929])]

def rows35 : List GapWitness := mkRows []

def rows37 : List GapWitness := mkRows [(151480213837, 2147485696, [52929, 103329]),(119666349459, 545259520, [90725]),(151480213837, 2147485696, [90727, 90729, 141129])]

def rows39 : List GapWitness := mkRows [(0, 0, [1, 60481, 113409, 52929, 12609, 103329, 3, 60483, 5, 90725, 7, 90727, 9, 90729, 50409, 141129, 98281, 37801])]

def rows41 : List GapWitness := mkRows [(302201086894, 2692876288, [52929]),(2235198270553, 2148009984, [103329]),(294697075269, 139595481088, [90725]),(2235198270553, 2148009984, [90727, 90729, 141129])]

def rows43 : List GapWitness := mkRows [(1323727805715251, 2339155091456, [52929]),(1418633781541164, 137439092736, [103329]),(696792999531165, 137447473152, [90725]),(1418633781541164, 137439092736, [90727]),(1323727805715251, 2339155091456, [90729, 141129])]

def rows45 : List GapWitness := mkRows []

def rows47 : List GapWitness := mkRows [(0, 0, [1, 60481, 3, 60483, 5]),(10781896869685107, 8798248894464, [90725]),(0, 0, [7]),(43865003665939973, 536879104, [90727]),(0, 0, [9]),(43865003665939973, 536879104, [90729]),(0, 0, [50409]),(26222735616978401, 10995116810240, [141129])]


private theorem gap_impossible {d : TestData} {rows : List GapWitness}
    (v : bridgeValid d) (hL : d.radices.prod = d.smallMod) (hpos : 0 < d.smallMod)
    (hM : 0 < d.modulus) (cert : gapCertificate d rows = true) {k : ℕ}
    (h : MatchesDigits d.n k) : False := by
  obtain ⟨hs,hc,he⟩ := match_bridge v h
  exact gap_certificate_excludes cert hL hM (Nat.mod_lt k hpos) hs hc he

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem finite_case {n k : ℕ} (hn : 15 ≤ n) (hc : n ≤ 48) (h : MatchesDigits n k) : False := by
  by_cases hev : 19 ≤ n ∧ n % 2 = 0
  · exact even_length_impossible hev.1 hev.2 h
  have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap_impossible (d := test15) (rows := rows15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test16) (rows := rows16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test17) (rows := rows17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test18) (rows := rows18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test19) (rows := rows19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test21) (rows := rows21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test23) (rows := rows23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test25) (rows := rows25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test27) (rows := rows27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test29) (rows := rows29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test31) (rows := rows31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test33) (rows := rows33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test35) (rows := rows35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test37) (rows := rows37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test39) (rows := rows39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test41) (rows := rows41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test43) (rows := rows43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test45) (rows := rows45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h
  · exact gap_impossible (d := test47) (rows := rows47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

end OMA.S_oeis_a284814

open OMA.S_oeis_a284814

theorem OMA.solution : type_of% @OMA.S_oeis_a284814.main := by
  intro n k hn h
  by_cases hsmall : n ≤ 48
  · exact finite_case hn hsmall h
  · exact tail_case (by omega) h
