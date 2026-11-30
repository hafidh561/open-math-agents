import OMAStatements.S_oeis_a227085

namespace OMA.P_oeis_a227085

open OMA.S_oeis_a227085

private def z4 (r : Fin 8) : ℕ :=
  4 * (r.1 % 2) + 2 * ((r.1 / 2) % 2) + (r.1 / 4)

private def colUpd (cc : ℕ) (r : Fin 8) : Option ℕ :=
  let b0 := r.1 % 2
  let b1 := (r.1 / 2) % 2
  let b2 := r.1 / 4
  let c0 := cc % 2
  let c1 := cc / 2
  if (c0 == 1 || b0 ≤ b1) && (c1 == 1 || b1 ≤ b2) then
    let nc0 := if c0 == 1 || b0 < b1 then 1 else 0
    let nc1 := if c1 == 1 || b1 < b2 then 1 else 0
    some (nc0 + 2 * nc1)
  else none

private def symOf (r1 r2 : Fin 8) : ℕ :=
  let a0 := r1.1 % 2; let a1 := (r1.1 / 2) % 2; let a2 := r1.1 / 4
  let b0 := r2.1 % 2; let b1 := (r2.1 / 2) % 2; let b2 := r2.1 / 4
  let s0 := if 2 * a0 + a1 < 2 * b0 + b1 && 2 * a0 + b0 < 2 * a1 + b1 then 1 else 0
  let s1 := if 2 * a1 + a2 < 2 * b1 + b2 && 2 * a1 + b1 < 2 * a2 + b2 then 1 else 0
  s0 + 2 * s1

private def z28 (q : Fin 32) (sym : Fin 4) (r2 : Fin 8) : Option (Fin 32) :=
  let r1 : Fin 8 := ⟨q.1 / 4, by have := q.2; omega⟩
  let cc := q.1 % 4
  if z4 r1 ≤ z4 r2 && symOf r1 r2 == sym.1 then
    match colUpd cc r2 with
    | none => none
    | some ncc =>
      if h : r2.1 * 4 + ncc < 32 then some ⟨r2.1 * 4 + ncc, h⟩ else none
  else none

private def nfaPre (sym : Fin 4) (q : Fin 32) : ℕ :=
  match sym.1 with
  | 0 => (if q.1 < 16 then (if q.1 < 8 then (if q.1 < 4 then (if q.1 < 2 then (if q.1 < 1 then 1 else 2) else (if q.1 < 3 then 4 else 8)) else (if q.1 < 6 then (if q.1 < 5 then 0 else 131106) else (if q.1 < 7 then 0 else 524424))) else (if q.1 < 12 then (if q.1 < 10 then (if q.1 < 9 then 0 else 0) else (if q.1 < 11 then 0 else 3072)) else (if q.1 < 14 then (if q.1 < 13 then 0 else 0) else (if q.1 < 15 then 16452 else 32904)))) else (if q.1 < 24 then (if q.1 < 20 then (if q.1 < 18 then (if q.1 < 17 then 0 else 0) else (if q.1 < 19 then 327680 else 655360)) else (if q.1 < 22 then (if q.1 < 21 then 0 else 0) else (if q.1 < 23 then 0 else 11141120))) else (if q.1 < 28 then (if q.1 < 26 then (if q.1 < 25 then 0 else 50332416) else (if q.1 < 27 then 0 else 201329664)) else (if q.1 < 30 then (if q.1 < 29 then 268439569 else 536879138) else (if q.1 < 31 then 1073758276 else 2147516552)))))
  | 1 => (if q.1 < 16 then (if q.1 < 8 then (if q.1 < 4 then (if q.1 < 2 then (if q.1 < 1 then 0 else 0) else (if q.1 < 3 then 0 else 0)) else (if q.1 < 6 then (if q.1 < 5 then 0 else 33554944) else (if q.1 < 7 then 0 else 134219776))) else (if q.1 < 12 then (if q.1 < 10 then (if q.1 < 9 then 0 else 0) else (if q.1 < 11 then 0 else 12)) else (if q.1 < 14 then (if q.1 < 13 then 0 else 0) else (if q.1 < 15 then 67109888 else 134219776)))) else (if q.1 < 24 then (if q.1 < 20 then (if q.1 < 18 then (if q.1 < 17 then 0 else 0) else (if q.1 < 19 then 0 else 0)) else (if q.1 < 22 then (if q.1 < 21 then 0 else 0) else (if q.1 < 23 then 0 else 167774720))) else (if q.1 < 28 then (if q.1 < 26 then (if q.1 < 25 then 0 else 3) else (if q.1 < 27 then 0 else 12)) else (if q.1 < 30 then (if q.1 < 29 then 16777472 else 33554944) else (if q.1 < 31 then 67109888 else 134219776)))))
  | 2 => (if q.1 < 16 then (if q.1 < 8 then (if q.1 < 4 then (if q.1 < 2 then (if q.1 < 1 then 0 else 0) else (if q.1 < 3 then 0 else 0)) else (if q.1 < 6 then (if q.1 < 5 then 0 else 0) else (if q.1 < 7 then 0 else 0))) else (if q.1 < 12 then (if q.1 < 10 then (if q.1 < 9 then 0 else 0) else (if q.1 < 11 then 0 else 0)) else (if q.1 < 14 then (if q.1 < 13 then 0 else 0) else (if q.1 < 15 then 4456448 else 8912896)))) else (if q.1 < 24 then (if q.1 < 20 then (if q.1 < 18 then (if q.1 < 17 then 0 else 0) else (if q.1 < 19 then 5 else 10)) else (if q.1 < 22 then (if q.1 < 21 then 0 else 0) else (if q.1 < 23 then 0 else 170))) else (if q.1 < 28 then (if q.1 < 26 then (if q.1 < 25 then 0 else 0) else (if q.1 < 27 then 0 else 0)) else (if q.1 < 30 then (if q.1 < 29 then 1114112 else 2228224) else (if q.1 < 31 then 4456448 else 8912896)))))
  | 3 => (if q.1 < 16 then (if q.1 < 8 then (if q.1 < 4 then (if q.1 < 2 then (if q.1 < 1 then 0 else 0) else (if q.1 < 3 then 0 else 0)) else (if q.1 < 6 then (if q.1 < 5 then 0 else 0) else (if q.1 < 7 then 0 else 0))) else (if q.1 < 12 then (if q.1 < 10 then (if q.1 < 9 then 0 else 0) else (if q.1 < 11 then 0 else 786432)) else (if q.1 < 14 then (if q.1 < 13 then 0 else 0) else (if q.1 < 15 then 0 else 0)))) else (if q.1 < 24 then (if q.1 < 20 then (if q.1 < 18 then (if q.1 < 17 then 0 else 0) else (if q.1 < 19 then 0 else 0)) else (if q.1 < 22 then (if q.1 < 21 then 0 else 0) else (if q.1 < 23 then 0 else 0))) else (if q.1 < 28 then (if q.1 < 26 then (if q.1 < 25 then 0 else 196608) else (if q.1 < 27 then 0 else 786432)) else (if q.1 < 30 then (if q.1 < 29 then 0 else 0) else (if q.1 < 31 then 0 else 0)))))
  | _ => 0

private lemma z14 : ∀ sym : Fin 4, ∀ q' q : Fin 32,
    (nfaPre sym q').testBit q.1 = decide (∃ r2 : Fin 8, z28 q sym r2 = some q') := by decide

private def z1 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 302252033 else 578813984) else (if s.1 < 3 then 1074020352 else (if s.1 < 4 then 134219776 else 545259552))) else (if s.1 < 7 then (if s.1 < 6 then 2155905024 else 0) else (if s.1 < 8 then 1073758208 else (if s.1 < 9 then 2155905152 else 2147516416))))

private def z34 (s : Fin 10) (sym : Fin 4) : ℕ :=
  match s.1 with
  | 0 => (if sym.1 < 2 then (if sym.1 < 1 then 0 else 1) else (if sym.1 < 3 then 2 else 3))
  | 1 => (if sym.1 < 2 then (if sym.1 < 1 then 1 else 4) else (if sym.1 < 3 then 5 else 6))
  | 2 => (if sym.1 < 2 then (if sym.1 < 1 then 2 else 6) else (if sym.1 < 3 then 7 else 3))
  | 3 => (if sym.1 < 2 then (if sym.1 < 1 then 3 else 8) else (if sym.1 < 3 then 6 else 6))
  | 4 => (if sym.1 < 2 then (if sym.1 < 1 then 4 else 6) else (if sym.1 < 3 then 5 else 6))
  | 5 => (if sym.1 < 2 then (if sym.1 < 1 then 5 else 6) else (if sym.1 < 3 then 9 else 6))
  | 6 => (if sym.1 < 2 then (if sym.1 < 1 then 6 else 6) else (if sym.1 < 3 then 6 else 6))
  | 7 => (if sym.1 < 2 then (if sym.1 < 1 then 7 else 6) else (if sym.1 < 3 then 6 else 6))
  | 8 => (if sym.1 < 2 then (if sym.1 < 1 then 8 else 6) else (if sym.1 < 3 then 5 else 6))
  | 9 => (if sym.1 < 2 then (if sym.1 < 1 then 9 else 6) else (if sym.1 < 3 then 6 else 6))
  | _ => 0

private lemma z38 : ∀ s : Fin 10, ∀ sym : Fin 4, z34 s sym < 10 := by decide

private def z0 (s : Fin 10) (sym : Fin 4) : Fin 10 :=
  ⟨z34 s sym, z38 s sym⟩

private lemma z39 : ∀ sym : Fin 4, z0 ⟨6, by omega⟩ sym = ⟨6, by omega⟩ := by decide

private lemma z40 : ∀ s : Fin 10, z1 s < 2 ^ 32 := by decide

private lemma z22 : ∀ s : Fin 10, z1 s ≠ 0 ↔ s.1 ≠ 6 := by decide

private lemma z42 : ∀ q : Fin 32,
    (z1 ⟨0, by omega⟩).testBit q.1 = true ↔ colUpd 0 ⟨q.1 / 4, by have := q.2; omega⟩ = some (q.1 % 4) := by decide

private lemma z10 : ∀ i : Fin 10, ∀ q' : Fin 32,
    (z1 (z0 ⟨0 + i.1, by omega⟩ ⟨0, by omega⟩)).testBit q'.1 = ((z1 ⟨0 + i.1, by omega⟩ &&& nfaPre ⟨0, by omega⟩ q') != 0) := by decide
private lemma z23 (s : Fin 10) (q' : Fin 32) :
    (z1 (z0 s ⟨0, by omega⟩)).testBit q'.1 = ((z1 s &&& nfaPre ⟨0, by omega⟩ q') != 0) := by
    have hs : s = ⟨0 + (s.1 - 0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hs]; exact z10 ⟨s.1 - 0, by omega⟩ q'
private lemma z11 : ∀ i : Fin 10, ∀ q' : Fin 32,
    (z1 (z0 ⟨0 + i.1, by omega⟩ ⟨1, by omega⟩)).testBit q'.1 = ((z1 ⟨0 + i.1, by omega⟩ &&& nfaPre ⟨1, by omega⟩ q') != 0) := by decide
private lemma z24 (s : Fin 10) (q' : Fin 32) :
    (z1 (z0 s ⟨1, by omega⟩)).testBit q'.1 = ((z1 s &&& nfaPre ⟨1, by omega⟩ q') != 0) := by
    have hs : s = ⟨0 + (s.1 - 0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hs]; exact z11 ⟨s.1 - 0, by omega⟩ q'
private lemma z12 : ∀ i : Fin 10, ∀ q' : Fin 32,
    (z1 (z0 ⟨0 + i.1, by omega⟩ ⟨2, by omega⟩)).testBit q'.1 = ((z1 ⟨0 + i.1, by omega⟩ &&& nfaPre ⟨2, by omega⟩ q') != 0) := by decide
private lemma z25 (s : Fin 10) (q' : Fin 32) :
    (z1 (z0 s ⟨2, by omega⟩)).testBit q'.1 = ((z1 s &&& nfaPre ⟨2, by omega⟩ q') != 0) := by
    have hs : s = ⟨0 + (s.1 - 0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hs]; exact z12 ⟨s.1 - 0, by omega⟩ q'
private lemma z13 : ∀ i : Fin 10, ∀ q' : Fin 32,
    (z1 (z0 ⟨0 + i.1, by omega⟩ ⟨3, by omega⟩)).testBit q'.1 = ((z1 ⟨0 + i.1, by omega⟩ &&& nfaPre ⟨3, by omega⟩ q') != 0) := by decide
private lemma z26 (s : Fin 10) (q' : Fin 32) :
    (z1 (z0 s ⟨3, by omega⟩)).testBit q'.1 = ((z1 s &&& nfaPre ⟨3, by omega⟩ q') != 0) := by
    have hs : s = ⟨0 + (s.1 - 0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hs]; exact z13 ⟨s.1 - 0, by omega⟩ q'

private lemma z29 (s : Fin 10) (sym : Fin 4) (q' : Fin 32) :
    (z1 (z0 s sym)).testBit q'.1 = ((z1 s &&& nfaPre sym q') != 0) := by
  fin_cases sym
  · exact z23 s q'
  · exact z24 s q'
  · exact z25 s q'
  · exact z26 s q'

private lemma z8 (x y : ℕ) (hx : x < 2 ^ 32) :
    ((x &&& y) != 0) = true ↔ ∃ q : Fin 32, x.testBit q.1 = true ∧ y.testBit q.1 = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 32
    · have := hall ⟨k, hk⟩
      by_cases hx1 : x.testBit k = true
      · have hy1 : y.testBit k = false := by cases h' : y.testBit k <;> simp_all
        simp [hx1, hy1]
      · have hx0 : x.testBit k = false := by cases h' : x.testBit k <;> simp_all
        simp [hx0]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hx0 : x.testBit k = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hpow)
      simp [hx0]
  · rintro ⟨q, hxq, hyq⟩ h0
    have := congrArg (fun z => z.testBit q.1) h0
    rw [Nat.testBit_and, Nat.zero_testBit, hxq, hyq] at this
    exact absurd this (by decide)

private lemma z30 (s : Fin 10) :
    (∃ q : Fin 32, (z1 s).testBit q.1 = true) ↔ s.1 ≠ 6 := by
  rw [← z22 s]
  have h := z8 (z1 s) (z1 s) (z40 s)
  simp only [Nat.and_self, bne_iff_ne, ne_eq, and_self] at h
  exact h.symm

private lemma z43 (s : Fin 10) (sym : Fin 4) (q' : Fin 32) :
    (z1 (z0 s sym)).testBit q'.1 = true ↔
    ∃ q : Fin 32, (z1 s).testBit q.1 = true ∧ ∃ r2 : Fin 8, z28 q sym r2 = some q' := by
  rw [z29, z8 _ _ (z40 s)]
  constructor
  · rintro ⟨q, hq, hpre⟩
    rw [z14, decide_eq_true_eq] at hpre
    exact ⟨q, hq, hpre⟩
  · rintro ⟨q, hq, hr2⟩
    refine ⟨q, hq, ?_⟩
    rw [z14, decide_eq_true_eq]; exact hr2

private def runDFA : (n : ℕ) → (Fin n → Fin 4) → Fin 10
  | 0, _ => ⟨0, by omega⟩
  | n + 1, A => z0 (runDFA n (fun i => A i.castSucc)) (A (Fin.last n))

private def runNFA : (n : ℕ) → (Fin n → Fin 4) → (Fin (n + 1) → Fin 8) → Option (Fin 32)
  | 0, _, M =>
    match colUpd 0 (M 0) with
    | none => none
    | some cc => if h : (M 0).1 * 4 + cc < 32 then some ⟨(M 0).1 * 4 + cc, h⟩ else none
  | n + 1, A, M =>
    match runNFA n (fun i => A i.castSucc) (fun i => M i.castSucc) with
    | none => none
    | some q => z28 q (A (Fin.last n)) (M (Fin.last (n + 1)))

private lemma z31 (n : ℕ) (A : Fin n → Fin 4) (q : Fin 32) :
    (z1 (runDFA n A)).testBit q.1 = true ↔ ∃ M : Fin (n + 1) → Fin 8, runNFA n A M = some q := by
  induction n generalizing q with
  | zero =>
    unfold runDFA; rw [z42]
    constructor
    · intro hcc
      refine ⟨fun _ => ⟨q.1 / 4, by have := q.2; omega⟩, ?_⟩
      unfold runNFA; rw [hcc]; dsimp only
      have hlt : q.1 / 4 * 4 + q.1 % 4 < 32 := by have := q.2; omega
      rw [dif_pos hlt]; congr 1; apply Fin.ext; dsimp; omega
    · rintro ⟨M, hM⟩
      unfold runNFA at hM
      cases hcc : colUpd 0 (M 0) with
      | none => rw [hcc] at hM; simp at hM
      | some cc =>
        rw [hcc] at hM; dsimp only at hM
        split_ifs at hM with hlt
        · injection hM with hq_eq
          have hqval : q.1 = (M 0).1 * 4 + cc := (congrArg Fin.val hq_eq).symm
          have hcc4 : cc < 4 := by
            unfold colUpd at hcc; dsimp only at hcc
            by_cases hcond : ((0 % 2 == 1 || decide ((M 0).1 % 2 ≤ ((M 0).1 / 2) % 2)) && (0 / 2 == 1 || decide (((M 0).1 / 2) % 2 ≤ (M 0).1 / 4))) = true
            · rw [if_pos hcond] at hcc; injection hcc with hc; rw [← hc]; split_ifs <;> omega
            · rw [if_neg hcond] at hcc; simp at hcc
          have hdiv : (⟨q.1 / 4, by have := q.2; omega⟩ : Fin 8) = M 0 := by apply Fin.ext; dsimp; omega
          have hmod : q.1 % 4 = cc := by omega
          rw [hdiv, hmod]; exact hcc
  | succ n ih =>
    unfold runDFA; rw [z43]
    constructor
    · rintro ⟨q0, hq0, rLast, hstep⟩
      obtain ⟨M0, hM0⟩ := (ih (fun i => A i.castSucc) q0).mp hq0
      refine ⟨Fin.snoc M0 rLast, ?_⟩
      unfold runNFA
      have hcast : (fun i : Fin (n + 1) => (Fin.snoc M0 rLast : Fin (n + 2) → Fin 8) i.castSucc) = M0 := by
        funext i; exact Fin.snoc_castSucc _ _ i
      rw [hcast, hM0, Fin.snoc_last]; exact hstep
    · rintro ⟨M, hM⟩
      unfold runNFA at hM
      cases hprev : runNFA n (fun i => A i.castSucc) (fun i => M i.castSucc) with
      | none => rw [hprev] at hM; simp at hM
      | some q0 =>
        rw [hprev] at hM
        exact ⟨q0, (ih (fun i => A i.castSucc) q0).mpr ⟨fun i => M i.castSucc, hprev⟩, M (Fin.last (n + 1)), hM⟩

private def enc3 (r : Fin 3 → Fin 2) : Fin 8 :=
  ⟨(r 0).1 + 2 * (r 1).1 + 4 * (r 2).1, by have := (r 0).2; have := (r 1).2; have := (r 2).2; omega⟩

private def dec3 (x : Fin 8) (c : Fin 3) : Fin 2 :=
  if c.1 = 0 then ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩
  else if c.1 = 1 then ⟨(x.1 / 2) % 2, Nat.mod_lt _ (by omega)⟩
  else ⟨x.1 / 4, by have := x.2; omega⟩

private lemma z63 (r : Fin 3 → Fin 2) : dec3 (enc3 r) = r := by
  funext c; fin_cases c <;> (apply Fin.ext; unfold dec3 enc3; dsimp; have := (r 0).2; have := (r 1).2; have := (r 2).2; omega)

private def encSym (r : Fin 2 → Fin 2) : Fin 4 :=
  ⟨(r 0).1 + 2 * (r 1).1, by have := (r 0).2; have := (r 1).2; omega⟩

private def decSym (x : Fin 4) (c : Fin 2) : Fin 2 :=
  if c.1 = 0 then ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩
  else ⟨x.1 / 2, by have := x.2; omega⟩

private lemma z32 (n : ℕ) (A : Fin n → Fin 4) (M : Fin (n + 1) → Fin 8) (q : Fin 32) (h : runNFA n A M = some q) :
    q.1 / 4 = (M (Fin.last n)).1 ∧
    ((q.1 % 4) % 2 = 0 → ∀ r : Fin (n + 1), (M r).1 % 2 = ((M r).1 / 2) % 2) ∧
    ((q.1 % 4) % 2 = 1 → ∃ r : Fin (n + 1), (∀ j : Fin (n + 1), j.1 < r.1 → (M j).1 % 2 = ((M j).1 / 2) % 2) ∧ (M r).1 % 2 < ((M r).1 / 2) % 2) ∧
    ((q.1 % 4) / 2 = 0 → ∀ r : Fin (n + 1), ((M r).1 / 2) % 2 = (M r).1 / 4) ∧
    ((q.1 % 4) / 2 = 1 → ∃ r : Fin (n + 1), (∀ j : Fin (n + 1), j.1 < r.1 → ((M j).1 / 2) % 2 = (M j).1 / 4) ∧ ((M r).1 / 2) % 2 < (M r).1 / 4) ∧
    (∀ r : Fin n, z4 (M ⟨r.1, by omega⟩) ≤ z4 (M ⟨r.1 + 1, by omega⟩) ∧
                  symOf (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩) = (A r).1) := by
  induction n generalizing q with
  | zero =>
    unfold runNFA at h
    cases hcc : colUpd 0 (M 0) with
    | none => rw [hcc] at h; simp at h
    | some cc =>
      rw [hcc] at h; dsimp only at h
      split_ifs at h with hlt
      · injection h with hq_eq
        have hqval : q.1 = (M 0).1 * 4 + cc := (congrArg Fin.val hq_eq).symm
        unfold colUpd at hcc; dsimp only at hcc
        by_cases hcond : ((0 % 2 == 1 || decide ((M 0).1 % 2 ≤ ((M 0).1 / 2) % 2)) && (0 / 2 == 1 || decide (((M 0).1 / 2) % 2 ≤ (M 0).1 / 4))) = true
        · rw [if_pos hcond] at hcc
          injection hcc with hcc_eq
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          have hcc_val : cc = (if (M 0).1 % 2 < ((M 0).1 / 2) % 2 then 1 else 0) + 2 * (if ((M 0).1 / 2) % 2 < (M 0).1 / 4 then 1 else 0) := by
            rw [← hcc_eq]; simp
          have hl0 : (Fin.last 0 : Fin 1) = 0 := rfl
          refine ⟨by rw [hl0, hqval, hcc_val]; split_ifs <;> omega,
            fun h0 r => by fin_cases r; dsimp; rw [hqval, hcc_val] at h0; split_ifs at h0 <;> omega,
            fun h1 => ⟨0, fun j hj => by fin_cases j; simp at hj, by rw [hqval, hcc_val] at h1; split_ifs at h1 <;> omega⟩,
            fun h0 r => by fin_cases r; dsimp; rw [hqval, hcc_val] at h0; split_ifs at h0 <;> omega,
            fun h1 => ⟨0, fun j hj => by fin_cases j; simp at hj, by rw [hqval, hcc_val] at h1; split_ifs at h1 <;> omega⟩,
            fun r => r.elim0⟩
        · rw [if_neg hcond] at hcc; simp at hcc
  | succ n ih =>
    unfold runNFA at h
    cases hprev : runNFA n (fun i => A i.castSucc) (fun i => M i.castSucc) with
    | none => rw [hprev] at h; simp at h
    | some q0 =>
      rw [hprev] at h
      obtain ⟨hr0, hc00, hc01, hc10, hc11, hrows0⟩ := ih (fun i => A i.castSucc) (fun i => M i.castSucc) q0 hprev
      unfold z28 at h; dsimp only at h
      split_ifs at h with hstep_ok
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep_ok
        cases hcc : colUpd (q0.1 % 4) (M (Fin.last (n + 1))) with
        | none => rw [hcc] at h; simp at h
        | some ncc =>
          rw [hcc] at h; dsimp only at h
          split_ifs at h with hlt
          · injection h with hq_eq
            have hqval : q.1 = (M (Fin.last (n + 1))).1 * 4 + ncc := (congrArg Fin.val hq_eq).symm
            unfold colUpd at hcc; dsimp only at hcc
            by_cases hcond : (((q0.1 % 4) % 2 == 1 || decide ((M (Fin.last (n + 1))).1 % 2 ≤ ((M (Fin.last (n + 1))).1 / 2) % 2)) && ((q0.1 % 4) / 2 == 1 || decide (((M (Fin.last (n + 1))).1 / 2) % 2 ≤ (M (Fin.last (n + 1))).1 / 4))) = true
            swap
            · rw [if_neg hcond] at hcc; simp at hcc
            rw [if_pos hcond] at hcc
            injection hcc with hncc_eq
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            have hncc_val : ncc = (if (q0.1 % 4) % 2 = 1 ∨ (M (Fin.last (n + 1))).1 % 2 < ((M (Fin.last (n + 1))).1 / 2) % 2 then 1 else 0) +
                2 * (if (q0.1 % 4) / 2 = 1 ∨ ((M (Fin.last (n + 1))).1 / 2) % 2 < (M (Fin.last (n + 1))).1 / 4 then 1 else 0) := by
              rw [← hncc_eq]; simp [Bool.or_eq_true]
            refine ⟨by rw [hqval, hncc_val]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_⟩
            · intro h0 r
              rw [hqval, hncc_val] at h0
              have hbit0 : (q0.1 % 4) % 2 = 0 ∧ ¬((M (Fin.last (n + 1))).1 % 2 < ((M (Fin.last (n + 1))).1 / 2) % 2) := by
                split_ifs at h0 with ha hb <;> omega
              refine Fin.lastCases ?_ ?_ r
              · rcases hcond.1 with hc | hle <;> omega
              · intro j; exact hc00 hbit0.1 j
            · intro h1
              by_cases h01 : (q0.1 % 4) % 2 = 1
              · obtain ⟨r, hr1, hr2⟩ := hc01 h01
                refine ⟨r.castSucc, fun j hj => ?_, hr2⟩
                have hjlt : j.1 < n + 1 := by have := r.2; omega
                have hjeq : (⟨j.1, hjlt⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
                rw [← hjeq]; exact hr1 ⟨j.1, hjlt⟩ hj
              · have h00 : (q0.1 % 4) % 2 = 0 := by omega
                rw [hqval, hncc_val] at h1
                have hlt_last : (M (Fin.last (n + 1))).1 % 2 < ((M (Fin.last (n + 1))).1 / 2) % 2 := by
                  split_ifs at h1 with ha hb <;> omega
                refine ⟨Fin.last (n + 1), fun j hj => ?_, hlt_last⟩
                have hjlt : j.1 < n + 1 := by simp [Fin.last] at hj; omega
                have hjeq : (⟨j.1, hjlt⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
                rw [← hjeq]; exact hc00 h00 ⟨j.1, hjlt⟩
            · intro h0 r
              rw [hqval, hncc_val] at h0
              have hbit0 : (q0.1 % 4) / 2 = 0 ∧ ¬(((M (Fin.last (n + 1))).1 / 2) % 2 < (M (Fin.last (n + 1))).1 / 4) := by
                split_ifs at h0 with ha hb <;> omega
              refine Fin.lastCases ?_ ?_ r
              · rcases hcond.2 with hc | hle <;> omega
              · intro j; exact hc10 hbit0.1 j
            · intro h1
              by_cases h01 : (q0.1 % 4) / 2 = 1
              · obtain ⟨r, hr1, hr2⟩ := hc11 h01
                refine ⟨r.castSucc, fun j hj => ?_, hr2⟩
                have hjlt : j.1 < n + 1 := by have := r.2; omega
                have hjeq : (⟨j.1, hjlt⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
                rw [← hjeq]; exact hr1 ⟨j.1, hjlt⟩ hj
              · have h00 : (q0.1 % 4) / 2 = 0 := by omega
                rw [hqval, hncc_val] at h1
                have hlt_last : ((M (Fin.last (n + 1))).1 / 2) % 2 < (M (Fin.last (n + 1))).1 / 4 := by
                  split_ifs at h1 with ha hb <;> omega
                refine ⟨Fin.last (n + 1), fun j hj => ?_, hlt_last⟩
                have hjlt : j.1 < n + 1 := by simp [Fin.last] at hj; omega
                have hjeq : (⟨j.1, hjlt⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
                rw [← hjeq]; exact hc10 h00 ⟨j.1, hjlt⟩
            · intro r
              by_cases hr : r.1 < n
              · exact hrows0 ⟨r.1, hr⟩
              · have hreq : r.1 = n := by omega
                have e1 : (⟨r.1, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by apply Fin.ext; simp [Fin.last, hreq]
                have e2 : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by apply Fin.ext; simp [Fin.last, hreq]
                have eA : r = Fin.last n := Fin.ext (by simp [Fin.last, hreq])
                have hr0' : (⟨q0.1 / 4, by have := q0.2; omega⟩ : Fin 8) = M (Fin.last n).castSucc := Fin.ext hr0
                rw [e1, e2, eA, ← hr0']
                exact hstep_ok

private lemma z36 (n : ℕ) (A : Fin n → Fin 4) (M : Fin (n + 1) → Fin 8)
    (hrow : ∀ r : Fin n, z4 (M ⟨r.1, by omega⟩) ≤ z4 (M ⟨r.1 + 1, by omega⟩) ∧
                         symOf (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩) = (A r).1)
    (hcol0 : lexCol (n + 1) (fun r => dec3 (M r) 0) (fun r => dec3 (M r) 1))
    (hcol1 : lexCol (n + 1) (fun r => dec3 (M r) 1) (fun r => dec3 (M r) 2)) :
    ∃ q : Fin 32, runNFA n A M = some q := by
  induction n with
  | zero =>
    unfold runNFA colUpd; dsimp only
    have hc0 : (M 0).1 % 2 ≤ ((M 0).1 / 2) % 2 := by
      rcases hcol0 with heq | ⟨r, _, hr2⟩
      · have := congrArg Fin.val (congrFun heq 0); unfold dec3 at this; dsimp at this; omega
      · fin_cases r; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
    have hc1 : ((M 0).1 / 2) % 2 ≤ (M 0).1 / 4 := by
      rcases hcol1 with heq | ⟨r, _, hr2⟩
      · have := congrArg Fin.val (congrFun heq 0); unfold dec3 at this; dsimp at this; omega
      · fin_cases r; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
    rw [if_pos (by simp [hc0, hc1])]
    dsimp only
    have hlt : (M 0).1 * 4 + ((if (0 == 1 || decide ((M 0).1 % 2 < ((M 0).1 / 2) % 2)) = true then 1 else 0) +
        2 * if (0 == 1 || decide (((M 0).1 / 2) % 2 < (M 0).1 / 4)) = true then 1 else 0) < 32 := by
      have := (M 0).2; split_ifs <;> omega
    rw [dif_pos hlt]; exact ⟨_, rfl⟩
  | succ n ih =>
    have hcol0_prev : lexCol (n + 1) (fun r => dec3 (M r.castSucc) 0) (fun r => dec3 (M r.castSucc) 1) := by
      rcases hcol0 with heq | ⟨r, hr1, hr2⟩
      · left; funext i; exact congrFun heq i.castSucc
      · by_cases hr : r.1 < n + 1
        · right; refine ⟨⟨r.1, hr⟩, fun j hj => hr1 j.castSucc hj, hr2⟩
        · left; funext i; exact hr1 i.castSucc (by have := i.2; simp [Fin.val_castSucc]; omega)
    have hcol1_prev : lexCol (n + 1) (fun r => dec3 (M r.castSucc) 1) (fun r => dec3 (M r.castSucc) 2) := by
      rcases hcol1 with heq | ⟨r, hr1, hr2⟩
      · left; funext i; exact congrFun heq i.castSucc
      · by_cases hr : r.1 < n + 1
        · right; refine ⟨⟨r.1, hr⟩, fun j hj => hr1 j.castSucc hj, hr2⟩
        · left; funext i; exact hr1 i.castSucc (by have := i.2; simp [Fin.val_castSucc]; omega)
    obtain ⟨q0, hq0⟩ := ih (fun i => A i.castSucc) (fun i => M i.castSucc)
      (fun r => hrow ⟨r.1, by omega⟩) hcol0_prev hcol1_prev
    obtain ⟨hr0, hc00, _, hc10, _, _⟩ := z32 n (fun i => A i.castSucc) (fun i => M i.castSucc) q0 hq0
    unfold runNFA; rw [hq0]; unfold z28; dsimp only
    have hr0' : (⟨q0.1 / 4, by have := q0.2; omega⟩ : Fin 8) = M (Fin.last n).castSucc := Fin.ext hr0
    have hstep := hrow (Fin.last n)
    have e1 : (⟨(Fin.last n).1, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := rfl
    have e2 : (⟨(Fin.last n).1 + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [e1, e2] at hstep
    rw [hr0', if_pos (by simp [hstep.1, hstep.2])]
    unfold colUpd; dsimp only
    have hc0_ok : ((q0.1 % 4) % 2 == 1 || decide ((M (Fin.last (n + 1))).1 % 2 ≤ ((M (Fin.last (n + 1))).1 / 2) % 2)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      by_cases h1 : (q0.1 % 4) % 2 = 1
      · left; exact h1
      · right
        have h0 : (q0.1 % 4) % 2 = 0 := by omega
        rcases hcol0 with heq | ⟨r, _, hr2⟩
        · have := congrArg Fin.val (congrFun heq (Fin.last (n + 1))); unfold dec3 at this; dsimp at this; omega
        · by_cases hr : r.1 < n + 1
          · have h0r := hc00 h0 ⟨r.1, hr⟩
            have hreq : (⟨r.1, hr⟩ : Fin (n + 1)).castSucc = r := Fin.ext rfl
            rw [hreq] at h0r; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
          · have hreq : r = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [hreq] at hr2; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
    have hc1_ok : ((q0.1 % 4) / 2 == 1 || decide (((M (Fin.last (n + 1))).1 / 2) % 2 ≤ (M (Fin.last (n + 1))).1 / 4)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      by_cases h1 : (q0.1 % 4) / 2 = 1
      · left; exact h1
      · right
        have h0 : (q0.1 % 4) / 2 = 0 := by omega
        rcases hcol1 with heq | ⟨r, _, hr2⟩
        · have := congrArg Fin.val (congrFun heq (Fin.last (n + 1))); unfold dec3 at this; dsimp at this; omega
        · by_cases hr : r.1 < n + 1
          · have h0r := hc10 h0 ⟨r.1, hr⟩
            have hreq : (⟨r.1, hr⟩ : Fin (n + 1)).castSucc = r := Fin.ext rfl
            rw [hreq] at h0r; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
          · have hreq : r = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [hreq] at hr2; unfold dec3 at hr2; simp only [Fin.lt_def] at hr2; dsimp at hr2; omega
    rw [if_pos (by rw [hc0_ok, hc1_ok]; rfl)]; dsimp only
    have hlt : (M (Fin.last (n + 1))).1 * 4 + ((if ((q0.1 % 4) % 2 == 1 || decide ((M (Fin.last (n + 1))).1 % 2 < ((M (Fin.last (n + 1))).1 / 2) % 2)) = true then 1 else 0) +
        2 * if ((q0.1 % 4) / 2 == 1 || decide (((M (Fin.last (n + 1))).1 / 2) % 2 < (M (Fin.last (n + 1))).1 / 4)) = true then 1 else 0) < 32 := by
      have := (M (Fin.last (n + 1))).2; split_ifs <;> omega
    rw [dif_pos hlt]; exact ⟨_, rfl⟩

private lemma z5 (r1 r2 : Fin 8) :
    lexRow3 (dec3 r1 0) (dec3 r1 1) (dec3 r1 2) (dec3 r2 0) (dec3 r2 1) (dec3 r2 2) ↔
    z4 r1 ≤ z4 r2 := by
  revert r1 r2; unfold lexRow3 dec3 z4; decide

private lemma z9 (r1 r2 : Fin 8) (s : Fin 4) :
    symOf r1 r2 = s.1 ↔
    (decSym s 0 = subVal (dec3 r1 0) (dec3 r1 1) (dec3 r2 0) (dec3 r2 1) ∧
     decSym s 1 = subVal (dec3 r1 1) (dec3 r1 2) (dec3 r2 1) (dec3 r2 2)) := by
  revert r1 r2 s; decide

private lemma z6 (n : ℕ) (A : Fin n → Fin 4) :
    isValid n (fun r => decSym (A r)) ↔ (runDFA n A).1 ≠ 6 := by
  rw [← z30]
  simp only [z31]
  constructor
  · rintro ⟨M, ⟨hMrow, hMcol0, hMcol1⟩, hMA⟩
    let M' : Fin (n + 1) → Fin 8 := fun r => enc3 (M r)
    have hdec : ∀ r, dec3 (M' r) = M r := fun r => z63 (M r)
    have hrow' : ∀ r : Fin n, z4 (M' ⟨r.1, by omega⟩) ≤ z4 (M' ⟨r.1 + 1, by omega⟩) ∧
                              symOf (M' ⟨r.1, by omega⟩) (M' ⟨r.1 + 1, by omega⟩) = (A r).1 := by
      intro r
      constructor
      · rw [← z5, hdec, hdec]; exact hMrow r
      · rw [z9, hdec, hdec]
        exact ⟨hMA r 0, hMA r 1⟩
    have hcol0' : lexCol (n + 1) (fun r => dec3 (M' r) 0) (fun r => dec3 (M' r) 1) := by
      simp_rw [hdec]; exact hMcol0
    have hcol1' : lexCol (n + 1) (fun r => dec3 (M' r) 1) (fun r => dec3 (M' r) 2) := by
      simp_rw [hdec]; exact hMcol1
    obtain ⟨q, hq⟩ := z36 n A M' hrow' hcol0' hcol1'
    exact ⟨q, M', hq⟩
  · rintro ⟨q, M, hrun⟩
    obtain ⟨_, hc00, hc01, hc10, hc11, hrows⟩ := z32 n A M q hrun
    refine ⟨fun r => dec3 (M r), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro r; rw [z5]; exact (hrows r).1
    · by_cases h0 : (q.1 % 4) % 2 = 0
      · left; funext r; apply Fin.ext; unfold dec3; dsimp; exact hc00 h0 r
      · right; obtain ⟨r, hr1, hr2⟩ := hc01 (by omega)
        refine ⟨r, fun j hj => by apply Fin.ext; unfold dec3; dsimp; exact hr1 j hj, by unfold dec3; simp only [Fin.lt_def]; dsimp; exact hr2⟩
    · by_cases h0 : (q.1 % 4) / 2 = 0
      · left; funext r; apply Fin.ext; unfold dec3; dsimp; exact hc10 h0 r
      · right; obtain ⟨r, hr1, hr2⟩ := hc11 (by omega)
        refine ⟨r, fun j hj => by apply Fin.ext; unfold dec3; dsimp; exact hr1 j hj, by unfold dec3; simp only [Fin.lt_def]; dsimp; exact hr2⟩
    · intro r c
      have hsub := (z9 (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩) (A r)).mp (hrows r).2
      fin_cases c
      · exact hsub.1
      · exact hsub.2

private def dp : ℕ → Fin 10 → ℕ
  | 0, s => if s.1 = 0 then 1 else 0
  | n + 1, s' => ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp n s else 0

private lemma z3 (n : ℕ) (s' : Fin 10) :
    dp (n + 1) s' = ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp n s else 0 := rfl

private def tbl_0 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 0) else (if s.1 < 3 then 0 else (if s.1 < 4 then 0 else 0))) else (if s.1 < 7 then (if s.1 < 6 then 0 else 0) else (if s.1 < 8 then 0 else (if s.1 < 9 then 0 else 0))))
private def tbl_1 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 1) else (if s.1 < 3 then 1 else (if s.1 < 4 then 1 else 0))) else (if s.1 < 7 then (if s.1 < 6 then 0 else 0) else (if s.1 < 8 then 0 else (if s.1 < 9 then 0 else 0))))
private def tbl_2 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 2) else (if s.1 < 3 then 2 else (if s.1 < 4 then 3 else 1))) else (if s.1 < 7 then (if s.1 < 6 then 1 else 4) else (if s.1 < 8 then 1 else (if s.1 < 9 then 1 else 0))))
private def tbl_3 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 3) else (if s.1 < 3 then 3 else (if s.1 < 4 then 6 else 3))) else (if s.1 < 7 then (if s.1 < 6 then 5 else 35) else (if s.1 < 8 then 3 else (if s.1 < 9 then 4 else 1))))
private def tbl_4 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 4) else (if s.1 < 3 then 4 else (if s.1 < 4 then 10 else 6))) else (if s.1 < 7 then (if s.1 < 6 then 15 else 194) else (if s.1 < 8 then 6 else (if s.1 < 9 then 10 else 6))))
private def tbl_5 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 5) else (if s.1 < 3 then 5 else (if s.1 < 4 then 15 else 10))) else (if s.1 < 7 then (if s.1 < 6 then 35 else 902) else (if s.1 < 8 then 10 else (if s.1 < 9 then 20 else 21))))
private def tbl_6 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 6) else (if s.1 < 3 then 6 else (if s.1 < 4 then 21 else 15))) else (if s.1 < 7 then (if s.1 < 6 then 70 else 3871) else (if s.1 < 8 then 15 else (if s.1 < 9 then 35 else 56))))
private def tbl_7 (s : Fin 10) : ℕ :=
  (if s.1 < 5 then (if s.1 < 2 then (if s.1 < 1 then 1 else 7) else (if s.1 < 3 then 7 else (if s.1 < 4 then 28 else 21))) else (if s.1 < 7 then (if s.1 < 6 then 126 else 15991) else (if s.1 < 8 then 21 else (if s.1 < 9 then 56 else 126))))

private lemma z52 (s : Fin 10) : dp 0 s = tbl_0 s := by revert s; decide
private lemma z44 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_0 s else 0) = tbl_1 s' := by decide
private lemma z15 (s' : Fin 10) : dp 1 s' = tbl_1 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 0 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_0 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z52]
  rw [h1]; exact z44 s' 
private lemma z45 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_1 s else 0) = tbl_2 s' := by decide
private lemma z16 (s' : Fin 10) : dp 2 s' = tbl_2 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 1 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_1 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z15]
  rw [h1]; exact z45 s' 
private lemma z46 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_2 s else 0) = tbl_3 s' := by decide
private lemma z17 (s' : Fin 10) : dp 3 s' = tbl_3 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 2 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_2 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z16]
  rw [h1]; exact z46 s' 
private lemma z47 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_3 s else 0) = tbl_4 s' := by decide
private lemma z18 (s' : Fin 10) : dp 4 s' = tbl_4 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 3 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_3 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z17]
  rw [h1]; exact z47 s' 
private lemma z48 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_4 s else 0) = tbl_5 s' := by decide
private lemma z19 (s' : Fin 10) : dp 5 s' = tbl_5 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 4 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_4 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z18]
  rw [h1]; exact z48 s' 
private lemma z49 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_5 s else 0) = tbl_6 s' := by decide
private lemma z20 (s' : Fin 10) : dp 6 s' = tbl_6 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 5 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_5 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z19]
  rw [h1]; exact z49 s' 
private lemma z50 : ∀ s' : Fin 10,
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_6 s else 0) = tbl_7 s' := by decide
private lemma z35 (s' : Fin 10) : dp 7 s' = tbl_7 s' := by
  rw [z3]
  have h1 : (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then dp 6 s else 0) =
      ∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then tbl_6 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro sym _
    rw [z20]
  rw [h1]; exact z50 s' 

private lemma z41 : ∀ s : Fin 10, s.1 ≠ 6 → tbl_7 s + 15 * tbl_5 s + 15 * tbl_3 s + tbl_1 s = 6 * tbl_6 s + 20 * tbl_4 s + 6 * tbl_2 s := by decide

private lemma z53 : ∀ s : Fin 10, s.1 ≠ 6 → dp 7 s + 15 * dp 5 s + 15 * dp 3 s + dp 1 s = 6 * dp 6 s + 20 * dp 4 s + 6 * dp 2 s := by
  intro s hs; rw [z15, z16, z17, z18, z19, z20, z35]; exact z41 s hs

private lemma z64 (f0 f1 f2 f3 f4 f5 f6 : Fin 10 → ℕ) (s' : Fin 10) (hs' : s'.1 ≠ 6)
    (h : ∀ s : Fin 10, s.1 ≠ 6 → f6 s + 15 * f4 s + 15 * f2 s + f0 s = 6 * f5 s + 20 * f3 s + 6 * f1 s) :
    (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f6 s else 0) + 15 * (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f4 s else 0) + 15 * (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f2 s else 0) + (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f0 s else 0) = 6 * (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f5 s else 0) + 20 * (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f3 s else 0) + 6 * (∑ s : Fin 10, ∑ sym : Fin 4, if z0 s sym = s' then f1 s else 0) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro sym _
  by_cases htr : z0 s sym = s'
  · simp only [htr, ↓reduceIte]
    have hs : s.1 ≠ 6 := by
      intro heq
      have h1 : s = ⟨6, by omega⟩ := Fin.ext heq
      have h2 : z0 s sym = ⟨6, by omega⟩ := h1 ▸ z39 sym
      rw [htr] at h2; exact hs' (congrArg Fin.val h2)
    exact h s hs
  · simp [htr]

private lemma dp_rec (m : ℕ) : ∀ s : Fin 10, s.1 ≠ 6 → dp (m + 7) s + 15 * dp (m + 5) s + 15 * dp (m + 3) s + dp (m + 1) s = 6 * dp (m + 6) s + 20 * dp (m + 4) s + 6 * dp (m + 2) s := by
  induction m with
  | zero => exact z53
  | succ m ih =>
    intro s' hs'; rw [z3 (m + 1), z3 (m + 2), z3 (m + 3), z3 (m + 4), z3 (m + 5), z3 (m + 6), z3 (m + 7)]
    exact z64 (dp (m + 1)) (dp (m + 2)) (dp (m + 3)) (dp (m + 4)) (dp (m + 5)) (dp (m + 6)) (dp (m + 7)) s' hs' ih

private lemma z54 (n : ℕ) : ∀ s : Fin 10, Fintype.card {A : Fin n → Fin 4 // runDFA n A = s} = dp n s := by
  induction n with
  | zero =>
    intro s; unfold dp
    by_cases hs : s.1 = 0
    · rw [if_pos hs]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, Fin.ext (by unfold runDFA; dsimp; omega)⟩, ?_⟩
      rintro ⟨A, _⟩; apply Subtype.ext; funext i; exact i.elim0
    · rw [if_neg hs, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, h⟩ => hs (by unfold runDFA at h; exact (congrArg Fin.val h).symm)⟩
  | succ n ih =>
    intro s'; rw [z3]
    let φ : (Σ s : Fin 10, Σ sym : Fin 4, {A : Fin n → Fin 4 // runDFA n A = s ∧ z0 s sym = s'}) →
        {A : Fin (n + 1) → Fin 4 // runDFA (n + 1) A = s'} :=
      fun ⟨s, sym, ⟨A, hA, htr⟩⟩ =>
        ⟨Fin.snoc A sym, by
          unfold runDFA
          have hc : (fun i : Fin n => (Fin.snoc A sym : Fin (n + 1) → Fin 4) i.castSucc) = A := by
            funext i; exact Fin.snoc_castSucc _ _ i
          rw [hc, hA, Fin.snoc_last]; exact htr⟩
    have hbij : Function.Bijective φ := by
      constructor
      · rintro ⟨sa, syma, ⟨Aa, hAa, _⟩⟩ ⟨sb, symb, ⟨Ab, hAb, _⟩⟩ heq
        have hfun : (Fin.snoc Aa syma : Fin (n + 1) → Fin 4) = Fin.snoc Ab symb := congrArg Subtype.val heq
        have hAeq : Aa = Ab := by funext i; simpa using congrFun hfun i.castSucc
        have hsymeq : syma = symb := by simpa using congrFun hfun (Fin.last n)
        subst hAeq; subst hsymeq
        have hseq : sa = sb := hAa.symm.trans hAb
        subst hseq; rfl
      · rintro ⟨A, hA⟩
        let A0 : Fin n → Fin 4 := fun i => A i.castSucc
        let s := runDFA n A0
        let sym := A (Fin.last n)
        refine ⟨⟨s, sym, ⟨A0, rfl, hA⟩⟩, ?_⟩
        apply Subtype.ext; funext i; refine Fin.lastCases ?_ ?_ i
        · dsimp [φ, sym]; rw [Fin.snoc_last]
        · intro j; dsimp [φ, A0]; rw [Fin.snoc_castSucc]
    rw [Fintype.card_congr (Equiv.ofBijective φ hbij).symm, Fintype.card_sigma]
    apply Finset.sum_congr rfl; intro s _
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl; intro sym _
    by_cases htr : z0 s sym = s'
    · rw [if_pos htr, ← ih s]
      refine Fintype.card_congr ⟨fun ⟨A, h1, _⟩ => ⟨A, h1⟩, fun ⟨A, h1⟩ => ⟨A, h1, htr⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    · rw [if_neg htr, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, _, h⟩ => htr h⟩

private lemma z2 (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ s : Fin 10, if s.1 ≠ 6 then dp n s else 0 := by
  unfold a; rw [if_neg (by omega)]
  let φ : (Σ s : Fin 10, {A : Fin n → Fin 4 // runDFA n A = s ∧ s.1 ≠ 6}) →
      {A : Fin n → Fin 2 → Fin 2 // isValid n A} :=
    fun ⟨s, ⟨A, hA, hs⟩⟩ =>
      ⟨fun r => decSym (A r), (z6 n A).mpr (hA.symm ▸ hs)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨sa, ⟨Aa, hAa, _⟩⟩ ⟨sb, ⟨Ab, hAb, _⟩⟩ heq
      have hfun := congrArg Subtype.val heq
      have hAeq : Aa = Ab := by
        funext r
        have h := congrFun hfun r
        have h0 : (decSym (Aa r) 0) = decSym (Ab r) 0 := congrFun h 0
        have h1 : (decSym (Aa r) 1) = decSym (Ab r) 1 := congrFun h 1
        unfold decSym at h0 h1; simp only [Fin.ext_iff] at h0 h1; dsimp at h0 h1
        have ha := (Aa r).2; have hb := (Ab r).2
        apply Fin.ext; omega
      subst hAeq
      have hseq : sa = sb := hAa.symm.trans hAb
      subst hseq; rfl
    · rintro ⟨A, hA⟩
      let A' : Fin n → Fin 4 := fun r => encSym (A r)
      have hdecA : (fun r => decSym (A' r)) = A := by
        funext r c
        fin_cases c <;> (apply Fin.ext; unfold A' encSym decSym; dsimp; have := (A r 0).2; have := (A r 1).2; omega)
      have hs : (runDFA n A').1 ≠ 6 := (z6 n A').mp (hdecA.symm ▸ hA)
      refine ⟨⟨runDFA n A', ⟨A', rfl, hs⟩⟩, ?_⟩
      apply Subtype.ext; exact hdecA
  rw [Fintype.card_congr (Equiv.ofBijective φ hbij).symm, Fintype.card_sigma]
  apply Finset.sum_congr rfl; intro s _
  by_cases hs : s.1 ≠ 6
  · rw [if_pos hs, ← z54 n s]
    refine Fintype.card_congr ⟨fun ⟨A, h1, _⟩ => ⟨A, h1⟩, fun ⟨A, h1⟩ => ⟨A, h1, hs⟩, fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  · rw [if_neg hs, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, _, h⟩ => hs h⟩

private lemma z65 (m : ℕ) : a (m + 7) + 15 * a (m + 5) + 15 * a (m + 3) + a (m + 1) = 6 * a (m + 6) + 20 * a (m + 4) + 6 * a (m + 2) := by
  rw [z2 (m + 1) (by omega), z2 (m + 2) (by omega), z2 (m + 3) (by omega), z2 (m + 4) (by omega), z2 (m + 5) (by omega), z2 (m + 6) (by omega), z2 (m + 7) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _
  by_cases hs : s.1 ≠ 6
  · simp only [if_pos hs]; exact dp_rec m s hs
  · simp only [if_neg hs, mul_zero, add_zero]

private lemma a_zero : a 0 = 0 := by unfold a; simp
private lemma z55 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_1 s else 0) = 4 := by decide
private lemma z21 : a 1 = 4 := by
  rw [z2 1 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 1 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_1 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z15]
  rw [h]; exact z55
private lemma z56 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_2 s else 0) = 12 := by decide
private lemma z33 : a 2 = 12 := by
  rw [z2 2 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 2 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_2 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z16]
  rw [h]; exact z56
private lemma z57 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_3 s else 0) = 29 := by decide
private lemma z37 : a 3 = 29 := by
  rw [z2 3 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 3 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_3 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z17]
  rw [h]; exact z57
private lemma z58 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_4 s else 0) = 62 := by decide
private lemma z51 : a 4 = 62 := by
  rw [z2 4 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 4 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_4 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z18]
  rw [h]; exact z58
private lemma z59 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_5 s else 0) = 122 := by decide
private lemma z62 : a 5 = 122 := by
  rw [z2 5 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 5 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_5 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z19]
  rw [h]; exact z59
private lemma z60 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_6 s else 0) = 225 := by decide
private lemma z66 : a 6 = 225 := by
  rw [z2 6 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 6 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_6 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z20]
  rw [h]; exact z60
private lemma z61 : (∑ s : Fin 10, if s.1 ≠ 6 then tbl_7 s else 0) = 393 := by decide
private lemma a_val_7 : a 7 = 393 := by
  rw [z2 7 (by omega)]
  have h : (∑ s : Fin 10, if s.1 ≠ 6 then dp 7 s else 0) =
      ∑ s : Fin 10, if s.1 ≠ 6 then tbl_7 s else 0 := by
    apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp [z35]
  rw [h]; exact z61

private lemma z27 (f : PowerSeries ℚ) (j n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ j * f) = if j ≤ n then PowerSeries.coeff (n - j) f else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, ih m]
      split_ifs with h1 h2
      · simp [Nat.succ_sub_succ]
      · omega
      · omega
      · rfl

private lemma z7 (f : PowerSeries ℚ) (j n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X ^ j) = if j ≤ n then PowerSeries.coeff (n - j) f else 0 := by
  rw [mul_comm]; exact z27 f j n

theorem solution : type_of% @OMA.S_oeis_a227085.main := by
  have hrec : ∀ n : ℕ, 6 < n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) + 20 * (a (n - 3) : ℤ) - 15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - (a (n - 6) : ℤ) := by
    intro n hn
    have h := z65 (n - 7)
    simp only [show n - 7 + 7 = n by omega, show n - 7 + 6 = n - 1 by omega, show n - 7 + 5 = n - 2 by omega, show n - 7 + 4 = n - 3 by omega, show n - 7 + 3 = n - 4 by omega, show n - 7 + 2 = n - 5 by omega, show n - 7 + 1 = n - 6 by omega] at h
    omega
  refine ⟨?_, hrec⟩
  ext n
  have hexp : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 6 = 1 - PowerSeries.C 6 * PowerSeries.X ^ 1 + PowerSeries.C 15 * PowerSeries.X ^ 2 - PowerSeries.C 20 * PowerSeries.X ^ 3 + PowerSeries.C 15 * PowerSeries.X ^ 4 - PowerSeries.C 6 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hexp]
  have hR : (PowerSeries.X : PowerSeries ℚ) * ((2 - PowerSeries.X) * (2 - 5 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) = PowerSeries.C 4 * PowerSeries.X ^ 1 - PowerSeries.C 12 * PowerSeries.X ^ 2 + PowerSeries.C 17 * PowerSeries.X ^ 3 - PowerSeries.C 12 * PowerSeries.X ^ 4 + PowerSeries.C 5 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hR]
  have hc : ∀ (c : ℚ) (j : ℕ), PowerSeries.coeff n (PowerSeries.mk (fun m => (a m : ℚ)) * (PowerSeries.C c * PowerSeries.X ^ j)) =
      c * if j ≤ n then (a (n - j) : ℚ) else 0 := by
    intro c j
    rw [mul_comm (PowerSeries.C c), ← mul_assoc, mul_comm _ (PowerSeries.C c),
        PowerSeries.coeff_C_mul, z7, PowerSeries.coeff_mk]
  have hX : ∀ (j : ℕ), PowerSeries.coeff n (PowerSeries.mk (fun m => (a m : ℚ)) * PowerSeries.X ^ j) =
      if j ≤ n then (a (n - j) : ℚ) else 0 := by
    intro j; rw [z7, PowerSeries.coeff_mk]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mk, hc, hX,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | m
  · simp [a_zero]
  · simp [a_zero, z21]
  · simp [a_zero, z21, z33]; norm_num
  · simp [a_zero, z21, z33, z37]; norm_num
  · simp [a_zero, z21, z33, z37, z51]; norm_num
  · simp [a_zero, z21, z33, z37, z51, z62]; norm_num
  · simp [a_zero, z21, z33, z37, z51, z62, z66]; norm_num
  · simp only [Nat.add_assoc, Nat.reduceAdd, show 1 ≤ m + 7 by omega, show 2 ≤ m + 7 by omega, show 3 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega, show 5 ≤ m + 7 by omega, show 6 ≤ m + 7 by omega, ↓reduceIte,
      show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show ¬(m + 7 = 1) by omega, show ¬(m + 7 = 2) by omega, show ¬(m + 7 = 3) by omega, show ¬(m + 7 = 4) by omega, show ¬(m + 7 = 5) by omega, show ¬(m + 7 = 6) by omega]
    have hr := hrec (m + 7) (by omega)
    simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega] at hr
    have hrq : (a (m + 7) : ℚ) = 6 * (a (m + 6) : ℚ) - 15 * (a (m + 5) : ℚ) + 20 * (a (m + 4) : ℚ) - 15 * (a (m + 3) : ℚ) + 6 * (a (m + 2) : ℚ) - (a (m + 1) : ℚ) := by exact_mod_cast hr
    linarith

end OMA.P_oeis_a227085

theorem OMA.solution : type_of% @OMA.S_oeis_a227085.main :=
  OMA.P_oeis_a227085.solution
