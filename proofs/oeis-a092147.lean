import OMAStatements.S_oeis_a092147

namespace Q9

open OMA.S_oeis_a092147

/-! Part 1: Basic properties of `euclidCF` and `cfExpansions` -/

private lemma q01 (x : ℕ) : euclidCF x 0 = [] := by
  rw [euclidCF]
  simp

private lemma q02 {x y : ℕ} (hy : y ≠ 0) :
    euclidCF x y = (x / y) :: euclidCF y (x % y) := by
  rw [euclidCF]
  simp [hy]

private lemma q03 {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    euclidCF (d * x) (d * y) = euclidCF x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst hy
      simp [q01]
    · have hdy : d * y ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hd) hy
      rw [q02 hdy, q02 hy]
      rw [Nat.mul_div_mul_left x y hd, Nat.mul_mod_mul_left]
      congr 1
      exact ih (x % y) (Nat.mod_lt x (Nat.pos_of_ne_zero hy)) y

private lemma q04 {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    cfExpansions (d * x) (d * y) = cfExpansions x y := by
  unfold cfExpansions
  rw [q03 hd]

private lemma q05 {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) :
    ∀ q ∈ euclidCF x y, 1 ≤ q := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rw [q02 (Nat.ne_of_gt hy)]
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Nat.div_pos hxy hy
    · by_cases hmod : x % y = 0
      · rw [hmod, q01] at hq
        cases hq
      · have hmod_pos : 0 < x % y := Nat.pos_of_ne_zero hmod
        have hmod_lt : x % y < y := Nat.mod_lt x hy
        exact ih (x % y) hmod_lt hmod_pos (le_of_lt hmod_lt) q hq

private lemma q06 {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    ∃ z rest, (euclidCF x y).reverse = z :: rest ∧ 1 < z := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rw [q02 (Nat.ne_of_gt hy)]
    by_cases hmod : x % y = 0
    · rw [hmod, q01]
      refine ⟨x / y, [], by simp, ?_⟩
      have hdm := Nat.div_add_mod x y
      rw [hmod, add_zero] at hdm
      by_contra hle
      have hle1 : x / y ≤ 1 := Nat.le_of_not_lt hle
      have : x ≤ y := by
        calc x = y * (x / y) := hdm.symm
          _ ≤ y * 1 := Nat.mul_le_mul_left y hle1
          _ = y := Nat.mul_one y
      omega
    · have hmod_pos : 0 < x % y := Nat.pos_of_ne_zero hmod
      have hmod_lt : x % y < y := Nat.mod_lt x hy
      obtain ⟨z, rest, hrev, hz⟩ := ih (x % y) hmod_lt hmod_pos hmod_lt
      refine ⟨z, rest ++ [x / y], ?_, hz⟩
      simp [List.reverse_cons, hrev]

/-! Part 2: 2x2 natural-number matrices for continued fractions -/

private structure Mt where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def Mt.o : Mt := ⟨1, 0, 0, 1⟩
private def Mt.s (q : ℕ) : Mt := ⟨q, 1, 1, 0⟩
private def Mt.m (M N : Mt) : Mt :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩
private def Mt.T (M : Mt) : Mt := ⟨M.a, M.c, M.b, M.d⟩

private lemma Mt.e {M N : Mt} :
    M = N ↔ M.a = N.a ∧ M.b = N.b ∧ M.c = N.c ∧ M.d = N.d := by
  cases M; cases N; simp

private lemma Mt.om (M : Mt) : Mt.m Mt.o M = M := by
  cases M; simp [Mt.m, Mt.o]

private lemma Mt.mo (M : Mt) : Mt.m M Mt.o = M := by
  cases M; simp [Mt.m, Mt.o]

private lemma Mt.ma (L M N : Mt) :
    Mt.m (Mt.m L M) N = Mt.m L (Mt.m M N) := by
  cases L; cases M; cases N
  simp only [Mt.m, Mt.e]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma Mt.Ts (q : ℕ) : (Mt.s q).T = Mt.s q := rfl

private lemma Mt.Tm (M N : Mt) :
    (Mt.m M N).T = Mt.m N.T M.T := by
  cases M; cases N
  simp only [Mt.m, Mt.T, Mt.e]
  refine ⟨by ring, by ring, by ring, by ring⟩

private def cM : List ℕ → Mt
  | [] => Mt.o
  | q :: qs => Mt.m (Mt.s q) (cM qs)

private lemma cMa (l1 l2 : List ℕ) :
    cM (l1 ++ l2) = Mt.m (cM l1) (cM l2) := by
  induction l1 with
  | nil => simp [cM, Mt.om]
  | cons q qs ih =>
    simp only [List.cons_append, cM, ih, Mt.ma]

private lemma cMr (l : List ℕ) : cM l.reverse = (cM l).T := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rw [List.reverse_cons, cMa, ih]
    simp only [cM, Mt.mo, Mt.Tm, Mt.Ts]

private lemma cMd (l : List ℕ) :
    ((cM l).a : ℤ) * (cM l).d - ((cM l).b : ℤ) * (cM l).c =
      (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [cM, Mt.o]
  | cons q qs ih =>
    simp only [cM, Mt.m, Mt.s, List.length_cons, pow_succ]
    push_cast
    linarith


private lemma cMde {l : List ℕ} (heven : l.length % 2 = 0) :
    (cM l).a * (cM l).d = (cM l).b * (cM l).c + 1 := by
  have hd := cMd l
  have hpow : (-1 : ℤ) ^ l.length = 1 := by
    have hmod : l.length = 2 * (l.length / 2) := by omega
    rw [hmod, pow_mul]
    norm_num
  rw [hpow] at hd
  zify
  linarith

private lemma cMe (x y : ℕ) :
    (cM (euclidCF x y)).a * Nat.gcd x y = x ∧
    (cM (euclidCF x y)).c * Nat.gcd x y = y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst hy
      simp [q01, cM, Mt.o]
    · rw [q02 hy]
      have hlt : x % y < y := Nat.mod_lt x (Nat.pos_of_ne_zero hy)
      obtain ⟨ha, hc⟩ := ih (x % y) hlt y
      have hgcd : Nat.gcd y (x % y) = Nat.gcd x y := by
        rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd] at ha hc
      simp only [cM, Mt.m, Mt.s, one_mul, zero_mul, add_zero]
      constructor
      · calc ((x / y) * (cM (euclidCF y (x % y))).a + (cM (euclidCF y (x % y))).c) *
              Nat.gcd x y
            = (x / y) * ((cM (euclidCF y (x % y))).a * Nat.gcd x y) +
              (cM (euclidCF y (x % y))).c * Nat.gcd x y := by ring
          _ = (x / y) * y + x % y := by rw [ha, hc]
          _ = x := Nat.div_add_mod' x y
      · exact ha

private lemma cMn {l : List ℕ} (hne : l ≠ []) (hl : ∀ q ∈ l, 1 ≤ q) :
    1 ≤ (cM l).b ∧ 1 ≤ (cM l).c ∧
    (cM l).c + (cM l).d < (cM l).a + (cM l).b ∧
    (cM l).b ≤ (cM l).a ∧ (cM l).d ≤ (cM l).c := by
  cases l with
  | nil => exact absurd rfl hne
  | cons q qs =>
    have hq : 1 ≤ q := hl q (by simp)
    have hqs : ∀ x ∈ qs, 1 ≤ x := fun x hx => hl x (by simp [hx])
    cases qs with
    | nil =>
      simp only [cM, Mt.m, Mt.s, Mt.o]
      omega
    | cons q' rest =>
      set N := cM (q' :: rest) with hN_def
      have ih := cMn (by simp) hqs
      rw [← hN_def] at ih
      obtain ⟨hb, hc, hlt, hba, hdc⟩ := ih
      have hm_eq : cM (q :: q' :: rest) = Mt.m (Mt.s q) N := by
        rw [cM, hN_def]
      rw [hm_eq]
      simp only [Mt.m, Mt.s, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · omega
      · nlinarith
      · nlinarith
      · exact hba

private lemma cMh {q q' : ℕ} {rest : List ℕ}
    (hl : ∀ x ∈ q :: q' :: rest, 1 ≤ x) :
    ((cM (q :: q' :: rest)).a + (cM (q :: q' :: rest)).b) /
      ((cM (q :: q' :: rest)).c + (cM (q :: q' :: rest)).d) = q := by
  have hqs : ∀ x ∈ q' :: rest, 1 ≤ x := fun x hx => hl x (by simp [hx])
  set N := cM (q' :: rest) with hN_def
  obtain ⟨_, _, hlt, _, _⟩ := cMn (by simp) hqs
  rw [← hN_def] at hlt
  have hm_eq : cM (q :: q' :: rest) = Mt.m (Mt.s q) N := by
    rw [cM, hN_def]
  rw [hm_eq]
  have hnum : (Mt.m (Mt.s q) N).a + (Mt.m (Mt.s q) N).b =
      (N.c + N.d) + (N.a + N.b) * q := by
    simp only [Mt.m, Mt.s, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    ring
  have hden : (Mt.m (Mt.s q) N).c + (Mt.m (Mt.s q) N).d = N.a + N.b := by
    simp only [Mt.m, Mt.s, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [hnum, hden, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

private lemma Mt.si {q : ℕ} {M N : Mt}
    (h : Mt.m (Mt.s q) M = Mt.m (Mt.s q) N) : M = N := by
  cases M; cases N
  simp only [Mt.m, Mt.s, Mt.e, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h3; subst h4
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

private lemma cMi {l1 l2 : List ℕ}
    (h1 : ∀ q ∈ l1, 1 ≤ q) (h2 : ∀ q ∈ l2, 1 ≤ q)
    (heq : cM l1 = cM l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons q2 qs2 =>
      have hc := (cMn (by simp) h2).2.1
      rw [← heq] at hc
      simp [cM, Mt.o] at hc
  | cons q1 qs1 ih =>
    cases l2 with
    | nil =>
      have hc := (cMn (by simp) h1).2.1
      rw [heq] at hc
      simp [cM, Mt.o] at hc
    | cons q2 qs2 =>
      cases qs1 with
      | nil =>
        cases qs2 with
        | nil =>
          have ha : (cM [q1]).a = (cM [q2]).a := congrArg Mt.a heq
          simp [cM, Mt.m, Mt.s, Mt.o] at ha
          rw [ha]
        | cons q2' rest2 =>
          have h2' : ∀ x ∈ q2' :: rest2, 1 ≤ x := fun x hx => h2 x (by simp [hx])
          have hb := (cMn (by simp) h2').1
          have hd : (cM [q1]).d = (cM (q2 :: q2' :: rest2)).d := congrArg Mt.d heq
          change (Mt.m (Mt.s q1) Mt.o).d =
            (Mt.m (Mt.s q2) (cM (q2' :: rest2))).d at hd
          simp only [Mt.m, Mt.s, Mt.o, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hd
          omega
      | cons q1' rest1 =>
        cases qs2 with
        | nil =>
          have h1' : ∀ x ∈ q1' :: rest1, 1 ≤ x := fun x hx => h1 x (by simp [hx])
          have hb := (cMn (by simp) h1').1
          have hd : (cM (q1 :: q1' :: rest1)).d = (cM [q2]).d := congrArg Mt.d heq
          change (Mt.m (Mt.s q1) (cM (q1' :: rest1))).d =
            (Mt.m (Mt.s q2) Mt.o).d at hd
          simp only [Mt.m, Mt.s, Mt.o, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hd
          omega
        | cons q2' rest2 =>
          have hqeq : q1 = q2 := by
            rw [← cMh h1, ← cMh h2, heq]
          subst hqeq
          simp only [cM] at heq
          have htail := Mt.si heq
          have h1' : ∀ x ∈ q1' :: rest1, 1 ≤ x := fun x hx => h1 x (by simp [hx])
          have h2' : ∀ x ∈ q2' :: rest2, 1 ≤ x := fun x hx => h2 x (by simp [hx])
          rw [ih h1' h2' htail]


/-! Part 3: Serret-Smith characterization of even-length palindromes -/

private lemma q07 {m s : ℕ} {u : List ℕ}
    (hs1 : 1 ≤ s) (hsm : s < m)
    (hne : u ≠ []) (hpos : ∀ q ∈ u, 1 ≤ q) (heven : u.length % 2 = 0)
    (ha : (cM u).a = m) (hc : (cM u).c = s) :
    u.reverse = u ↔ m ∣ s * s + 1 := by
  have hdet := cMde heven
  rw [ha, hc] at hdet
  constructor
  · intro hrev
    have hT : (cM u).T = cM u := by
      rw [← cMr, hrev]
    have hbc : (cM u).b = s := by
      have : (cM u).T.b = (cM u).b := congrArg Mt.b hT
      simpa [Mt.T, hc] using this.symm
    rw [hbc] at hdet
    exact ⟨(cM u).d, hdet.symm⟩
  · intro hdvd
    obtain ⟨e, he⟩ := hdvd
    have hba : (cM u).b ≤ m := by
      have := (cMn hne hpos).2.2.2.1
      omega
    have hblt : (cM u).b < m := by
      rcases lt_or_eq_of_le hba with hlt | heq
      · exact hlt
      · rw [heq] at hdet
        have hdvd : m ∣ 1 := by
          have : m * (cM u).d - m * s = 1 := by omega
          rw [← Nat.mul_sub] at this
          exact ⟨(cM u).d - s, this.symm⟩
        have hm1 : m ≤ 1 := Nat.le_of_dvd (by omega) hdvd
        omega
    have hkey : (cM u).b + m * (s * (cM u).d) = s + m * ((cM u).b * e) := by
      have h1 : (cM u).b * (s * s + 1) + s = s * ((cM u).b * s + 1) + (cM u).b := by
        ring
      rw [he, ← hdet] at h1
      linarith [h1]
    have hmod : (cM u).b % m = s % m := by
      have := congrArg (· % m) hkey
      simpa [Nat.add_mul_mod_self_left] using this
    have hbeq : (cM u).b = s := by
      rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hsm] at hmod
      exact hmod
    have hT : (cM u).T = cM u := by
      rw [Mt.e]
      simp [Mt.T, hc, hbeq]
    have hrev_pos : ∀ q ∈ u.reverse, 1 ≤ q := fun q hq => hpos q (List.mem_reverse.mp hq)
    exact cMi hrev_pos hpos (by rw [cMr, hT])

private def q08 (m s : ℕ) : ℕ :=
  ((cfExpansions m s).filter (fun l => l.length % 2 = 0 ∧ l.reverse = l)).length

private lemma q09 {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) (hcop : Nat.Coprime m s) :
    q08 m s = if m ≠ 1 ∧ m ∣ s * s + 1 then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hs : s = 1 := by omega
    subst hs
    have hecf : euclidCF 1 1 = [1] := by
      rw [q02 (by omega)]
      simp [q01]
    simp [q08, cfExpansions, hecf]
  · have hlt : s < m := by
      rcases lt_or_eq_of_le hsm with h | rfl
      · exact h
      · rw [Nat.coprime_self] at hcop
        exact absurd hcop hm1
    set l := euclidCF m s with hl_def
    obtain ⟨z, rest, hrev, hz⟩ := q06 (by omega) hlt
    have hl_eq : l = rest.reverse ++ [z] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse, List.reverse_cons] using this
    set l' := (1 :: (z - 1) :: rest).reverse with hl'_def
    have hl'_eq : l' = rest.reverse ++ [z - 1, 1] := by
      simp [hl'_def, List.reverse_cons, List.append_assoc]
    have hcf : cfExpansions m s = [l, l'] := by
      dsimp only [cfExpansions]
      rw [hrev]
      simp [hz, hl_def, hl'_def]
    have hlen' : l'.length = l.length + 1 := by
      rw [hl_eq, hl'_eq]
      simp
    have hl_pos : ∀ q ∈ l, 1 ≤ q := q05 (by omega) (le_of_lt hlt)
    have hl'_pos : ∀ q ∈ l', 1 ≤ q := by
      intro q hq
      rw [hl'_eq, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hl_pos q (by rw [hl_eq, List.mem_append]; exact Or.inl hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> omega
    have hl_ne : l ≠ [] := by rw [hl_eq]; simp
    have hl'_ne : l' ≠ [] := by rw [hl'_eq]; simp
    have hl_col : (cM l).a = m ∧ (cM l).c = s := by
      have hcol := cMe m s
      rw [hcop.gcd_eq_one, mul_one, mul_one] at hcol
      exact hcol
    have hl'_col : (cM l').a = m ∧ (cM l').c = s := by
      have h1 : cM l = Mt.m (cM rest.reverse) (cM [z]) := by
        rw [hl_eq, cMa]
      have h2 : cM l' = Mt.m (cM rest.reverse) (cM [z - 1, 1]) := by
        rw [hl'_eq, cMa]
      have hstep_a : (cM [z - 1, 1]).a = (cM [z]).a := by
        simp [cM, Mt.m, Mt.s, Mt.o]
        omega
      have hstep_c : (cM [z - 1, 1]).c = (cM [z]).c := by
        simp [cM, Mt.m, Mt.s, Mt.o]
      have ha' : (cM l').a = (cM l).a := by
        rw [h1, h2]
        simp only [Mt.m, hstep_a, hstep_c]
      have hc' : (cM l').c = (cM l).c := by
        rw [h1, h2]
        simp only [Mt.m, hstep_a, hstep_c]
      exact ⟨ha'.trans hl_col.1, hc'.trans hl_col.2⟩
    unfold q08
    rw [hcf]
    by_cases hev : l.length % 2 = 0
    · have hodd' : ¬ (l'.length % 2 = 0) := by omega
      have hiff := q07 hs1 hlt hl_ne hl_pos hev hl_col.1 hl_col.2
      by_cases hsq : m ∣ s * s + 1
      · have hrev_l : l.reverse = l := hiff.mpr hsq
        simp [hev, hodd', hrev_l, hsq, hm1]
      · have hrev_l : ¬ (l.reverse = l) := fun h => hsq (hiff.mp h)
        simp [hev, hodd', hrev_l, hsq]
    · have hev' : l'.length % 2 = 0 := by omega
      have hiff := q07 hs1 hlt hl'_ne hl'_pos hev' hl'_col.1 hl'_col.2
      by_cases hsq : m ∣ s * s + 1
      · have hrev_l' : l'.reverse = l' := hiff.mpr hsq
        simp [hev, hev', hrev_l', hsq, hm1]
      · have hrev_l' : ¬ (l'.reverse = l') := fun h => hsq (hiff.mp h)
        simp [hev, hev', hrev_l', hsq]

private lemma q10 {m s : ℕ} (h : m ∣ s * s + 1) : Nat.Coprime m s := by
  have hd_s : Nat.gcd m s ∣ s * s := dvd_mul_of_dvd_left (Nat.gcd_dvd_right m s) s
  have hd : Nat.gcd m s ∣ s * s + 1 := dvd_trans (Nat.gcd_dvd_left m s) h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd_s).mp hd)

/-! Part 4: Reduction of `a n` to a divisor sum -/

private def h (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun s => m ∣ s * s + 1)).card

private def g (m : ℕ) : ℕ := if m = 1 then 0 else h m

private lemma q13 {m : ℕ} :
    ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m), q08 m s = g m := by
  have h1 : ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m), q08 m s =
      ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m),
        if m ≠ 1 ∧ m ∣ s * s + 1 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    exact q09 hs.1.1 hs.1.2 hs.2
  rw [h1]
  unfold g
  split_ifs with hm1
  · apply Finset.sum_eq_zero
    intro s _
    simp [hm1]
  · rw [Finset.sum_boole, Nat.cast_id]
    unfold h
    congr 1
    ext s
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨⟨hs, _⟩, _, hsq⟩
      exact ⟨hs, hsq⟩
    · intro ⟨hs, hsq⟩
      exact ⟨⟨hs, q10 hsq⟩, hm1, hsq⟩

private lemma q14 {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ m ∈ n.divisors, g m := by
  have h1 : a n = ∑ r ∈ Finset.Icc 1 n, q08 n r := rfl
  rw [h1]
  have h2 : ∑ m ∈ n.divisors, g m =
      ∑ x ∈ n.divisors.sigma (fun m => (Finset.Icc 1 m).filter (Nat.Coprime m)),
        q08 x.1 x.2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m _
    exact q13.symm
  rw [h2]
  symm
  refine Finset.sum_bij (fun x _ => (n / x.1) * x.2) ?_ ?_ ?_ ?_
  · intro ⟨m, s⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hm_dvd, _⟩, ⟨hs1, hsm⟩, _⟩ := hx
    have hd_pos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd)
      (Nat.pos_of_dvd_of_pos hm_dvd (by omega))
    have hmul : (n / m) * m = n := Nat.div_mul_cancel hm_dvd
    simp only [Finset.mem_Icc]
    exact ⟨by nlinarith, by calc (n / m) * s ≤ (n / m) * m := Nat.mul_le_mul_left _ hsm
      _ = n := hmul⟩
  · intro ⟨m1, s1⟩ hx1 ⟨m2, s2⟩ hx2 heq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    obtain ⟨⟨hm1_dvd, _⟩, _, hcop1⟩ := hx1
    obtain ⟨⟨hm2_dvd, _⟩, _, hcop2⟩ := hx2
    have hmul1 : (n / m1) * m1 = n := Nat.div_mul_cancel hm1_dvd
    have hmul2 : (n / m2) * m2 = n := Nat.div_mul_cancel hm2_dvd
    have hd1 : Nat.gcd n ((n / m1) * s1) = n / m1 := by
      calc Nat.gcd n ((n / m1) * s1)
          = Nat.gcd ((n / m1) * m1) ((n / m1) * s1) := by rw [hmul1]
        _ = (n / m1) * Nat.gcd m1 s1 := Nat.gcd_mul_left _ _ _
        _ = n / m1 := by rw [hcop1.gcd_eq_one, mul_one]
    have hd2 : Nat.gcd n ((n / m2) * s2) = n / m2 := by
      calc Nat.gcd n ((n / m2) * s2)
          = Nat.gcd ((n / m2) * m2) ((n / m2) * s2) := by rw [hmul2]
        _ = (n / m2) * Nat.gcd m2 s2 := Nat.gcd_mul_left _ _ _
        _ = n / m2 := by rw [hcop2.gcd_eq_one, mul_one]
    have hdeq : n / m1 = n / m2 := by rw [← hd1, ← hd2, heq]
    have hd1_pos : 0 < n / m1 := Nat.div_pos (Nat.le_of_dvd (by omega) hm1_dvd)
      (Nat.pos_of_dvd_of_pos hm1_dvd (by omega))
    have hmeq : m1 = m2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by
      calc (n / m1) * m1 = n := hmul1
        _ = (n / m2) * m2 := hmul2.symm
        _ = (n / m1) * m2 := by rw [hdeq])
    have hseq : s1 = s2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by
      calc (n / m1) * s1 = (n / m2) * s2 := heq
        _ = (n / m1) * s2 := by rw [hdeq])
    cases hmeq; cases hseq; rfl
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    set d := Nat.gcd n r
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r (by omega)
    have hd_n : d ∣ n := Nat.gcd_dvd_left n r
    have hd_r : d ∣ r := Nat.gcd_dvd_right n r
    set m := n / d
    set s := r / d
    have hdm : d * m = n := Nat.mul_div_cancel' hd_n
    have hds : d * s = r := Nat.mul_div_cancel' hd_r
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd_n) hd_pos
    have hnm : n / m = d := by
      rw [← hdm, Nat.mul_div_cancel _ hm_pos]
    refine ⟨⟨m, s⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨d, by linarith⟩, by omega⟩, ⟨?_, ?_⟩, Nat.coprime_div_gcd_div_gcd hd_pos⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_r) hd_pos
      · exact Nat.div_le_div_right hr.2
    · rw [hnm, hds]
  · intro ⟨m, s⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hm_dvd, _⟩, _, _⟩ := hx
    have hd_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd)
      (Nat.pos_of_dvd_of_pos hm_dvd (by omega))
    have hmul : (n / m) * m = n := Nat.div_mul_cancel hm_dvd
    change q08 m s = q08 n ((n / m) * s)
    unfold q08
    rw [← q04 hd_pos m s, hmul]

private def A (n : ℕ) : ℕ := ∑ m ∈ n.divisors, h m

private lemma q16 : h 1 = 1 := by decide
private lemma q17 : h 2 = 1 := by decide

private lemma q18 : A 1 = 1 := by
  unfold A
  simp [q16]

private lemma q19 {n : ℕ} (hn : 1 ≤ n) : a n + 1 = A n := by
  rw [q14 hn]
  unfold A
  have hsplit : ∀ m, h m = g m + (if m = 1 then 1 else 0) := by
    intro m
    unfold g
    split_ifs with hm
    · subst hm
      rw [q16]
    · rfl
  have hsum : ∑ m ∈ n.divisors, h m = ∑ m ∈ n.divisors, (g m + if m = 1 then 1 else 0) :=
    Finset.sum_congr rfl (fun m _ => hsplit m)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Nat.one_mem_divisors.mpr (by omega))]

/-! Part 5: Multiplicativity of `h` and `A` via CRT -/

private lemma q20 (m : ℕ) [NeZero m] :
    h m = (Finset.univ.filter (fun x : ZMod m => x ^ 2 + 1 = 0)).card := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold h
  refine Finset.card_bij (fun s _ => (s : ZMod m)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((s * s + 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hs.2
    push_cast at hcast
    linear_combination hcast
  · intro s1 hs1 s2 hs2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
    have hmod : s1 ≡ s2 [MOD m] := (ZMod.natCast_eq_natCast_iff s1 s2 m).mp heq
    rcases lt_or_eq_of_le hs1.1.2 with h1 | h1 <;> rcases lt_or_eq_of_le hs2.1.2 with h2 | h2
    · have : s1 % m = s2 % m := hmod
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    · have : s1 % m = s2 % m := hmod
      rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at this
      omega
    · have : s1 % m = s2 % m := hmod
      rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at this
      omega
    · omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hval : x.val = 0
    · have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, hval]; simp
      refine ⟨m, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hm, le_rfl⟩, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        rw [hx0] at hx
        push_cast
        rw [ZMod.natCast_self]
        linear_combination hx
      · simp [hx0]
    · refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero hval, le_of_lt (ZMod.val_lt x)⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination hx

private lemma q21 {m1 m2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hcop : Nat.Coprime m1 m2) :
    h (m1 * m2) = h m1 * h m2 := by
  have : NeZero m1 := ⟨by omega⟩
  have : NeZero m2 := ⟨by omega⟩
  have : NeZero (m1 * m2) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [q20 (m1 * m2), q20 m1, q20 m2, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (e x) ^ 2 + 1 = 0 := by rw [← map_pow, ← map_one e, ← map_add, hx, map_zero]
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_add, map_pow, e.apply_symm_apply, map_one, map_zero]
    exact Prod.ext hp.1 hp.2

private lemma q22 {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (hcop : Nat.Coprime n1 n2) :
    A (n1 * n2) = A n1 * A n2 := by
  unfold A
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    simp only [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.mul_ne_zero (by omega) (by omega)⟩
  · intro ⟨d1, d2⟩ hp1 ⟨e1, e2⟩ hp2 heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp1 hp2
    have hcop_d2 : Nat.Coprime d2 n1 := (hcop.symm).coprime_dvd_left hp1.2.1
    have hcop_e2 : Nat.Coprime e2 n1 := (hcop.symm).coprime_dvd_left hp2.2.1
    have hcop_d1 : Nat.Coprime d1 n2 := hcop.coprime_dvd_left hp1.1.1
    have hcop_e1 : Nat.Coprime e1 n2 := hcop.coprime_dvd_left hp2.1.1
    have hg1 : d1 = e1 := by
      calc d1 = Nat.gcd d1 n1 := (Nat.gcd_eq_left hp1.1.1).symm
        _ = Nat.gcd (d1 * d2) n1 := (Nat.Coprime.gcd_mul_right_cancel d1 hcop_d2).symm
        _ = Nat.gcd (e1 * e2) n1 := by rw [heq]
        _ = Nat.gcd e1 n1 := Nat.Coprime.gcd_mul_right_cancel e1 hcop_e2
        _ = e1 := Nat.gcd_eq_left hp2.1.1
    have hg2 : d2 = e2 := by
      calc d2 = Nat.gcd d2 n2 := (Nat.gcd_eq_left hp1.2.1).symm
        _ = Nat.gcd (d1 * d2) n2 := (Nat.Coprime.gcd_mul_left_cancel d2 hcop_d1).symm
        _ = Nat.gcd (e1 * e2) n2 := by rw [heq]
        _ = Nat.gcd e2 n2 := Nat.Coprime.gcd_mul_left_cancel e2 hcop_e1
        _ = e2 := Nat.gcd_eq_left hp2.2.1
    exact Prod.ext hg1 hg2
  · intro m hm
    simp only [Nat.mem_divisors] at hm
    refine ⟨(Nat.gcd m n1, Nat.gcd m n2), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right m n1, by omega⟩, ⟨Nat.gcd_dvd_right m n2, by omega⟩⟩
    · rw [← hcop.gcd_mul m, Nat.gcd_eq_left hm.1]
  · intro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    have hd1 : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hp.1.1 (by omega)
    have hd2 : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
    have hcopd : Nat.Coprime d1 d2 := (hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
    exact (q21 hd1 hd2 hcopd).symm

/-! Part 6: Evaluation on prime powers -/

private lemma q23 {k : ℕ} (hk : 2 ≤ k) : h (2 ^ k) = 0 := by
  unfold h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hdvd
  have h4 : 4 ∣ s * s + 1 := by
    have h22 : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 hk
    exact dvd_trans (by simpa using h22) hdvd
  have hmod : (s * s + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  obtain ⟨r, hr⟩ : ∃ r, r = s % 4 := ⟨_, rfl⟩
  rw [← hr] at hmod
  have hr4 : r < 4 := hr ▸ Nat.mod_lt _ (by norm_num)
  interval_cases r <;> simp at hmod

private lemma q24 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) {k : ℕ} (hk : 1 ≤ k) :
    h (p ^ k) = 0 := by
  have := Fact.mk hp
  unfold h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hdvd
  have hp_dvd : p ∣ s * s + 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
  have hcast : ((s * s + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
  push_cast at hcast
  have hsq : IsSquare (-1 : ZMod p) := ⟨(s : ZMod p), by linear_combination -hcast⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3

private lemma q25 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p : ℤ) ^ k) ∣ x ^ 2 + 1 := by
  have := Fact.mk hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    refine ⟨(r.val : ℤ), ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hr
  | succ k hk ih =>
    obtain ⟨x, c, hc⟩ := ih
    have hpx : ¬ (p : ℤ) ∣ 2 * x := by
      intro hdvd
      rcases hpZ.dvd_or_dvd hdvd with h2 | hx
      · have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
        have := hp.two_le
        omega
      · have h1 : (p : ℤ) ∣ x ^ 2 + 1 := dvd_trans (dvd_pow_self _ (by omega)) ⟨c, hc⟩
        have h2 : (p : ℤ) ∣ x ^ 2 := dvd_pow hx (by norm_num)
        have h3 : (p : ℤ) ∣ 1 := (dvd_add_right h2).mp h1
        exact hpZ.not_dvd_one h3
    have hcop : IsCoprime (p : ℤ) (2 * x) := (Prime.coprime_iff_not_dvd hpZ).mpr hpx
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨x + (-c * v) * (p : ℤ) ^ (j + 1), c * u + (c * v) ^ 2 * (p : ℤ) ^ j, ?_⟩
    linear_combination hc - (p : ℤ) ^ (j + 1) * c * huv

private lemma q26 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) (x : ZMod (p ^ k)) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  set s := x.val with hs_def
  have hs0 : s ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, ← hs_def, h0]; simp
    rw [hx0] at hx
    have h01 : ((0 : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by simpa using hx
    have hmod : 0 ≡ 1 [MOD p ^ k] := (ZMod.natCast_eq_natCast_iff 0 1 (p ^ k)).mp h01
    have : 0 % p ^ k = 1 % p ^ k := hmod
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at this
    omega
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hdvd : p ^ k ∣ (s - 1) * (s + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (((s - 1) * (s + 1) : ℕ) : ZMod (p ^ k)) = (x - 1) * (x + 1) := by
      push_cast [Nat.cast_sub hs1]
      rw [ZMod.natCast_zmod_val]
    rw [hcast]
    linear_combination hx
  have hnotboth : ¬ (p ∣ s - 1 ∧ p ∣ s + 1) := by
    rintro ⟨h1, h2⟩
    have hsub : p ∣ (s + 1) - (s - 1) := Nat.dvd_sub h2 h1
    have htwo : (s + 1) - (s - 1) = 2 := by omega
    rw [htwo] at hsub
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hsub
    omega
  by_cases h1 : p ∣ s - 1
  · have h2 : ¬ (p ∣ s + 1) := fun h => hnotboth ⟨h1, h⟩
    have hcop : Nat.Coprime (p ^ k) (s + 1) :=
      (hp.coprime_iff_not_dvd.mpr h2).pow_left k
    have hdvd1 : p ^ k ∣ s - 1 := hcop.dvd_of_dvd_mul_right hdvd
    left
    have h0 : ((s - 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
    rw [Nat.cast_sub hs1, ZMod.natCast_zmod_val, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  · have hcop : Nat.Coprime (p ^ k) (s - 1) :=
      (hp.coprime_iff_not_dvd.mpr h1).pow_left k
    have hdvd2 : p ^ k ∣ s + 1 := hcop.dvd_of_dvd_mul_left hdvd
    right
    have h0 : ((s + 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0

private lemma q27 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) {k : ℕ} (hk : 1 ≤ k) :
    h (p ^ k) = 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  rw [q20 (p ^ k)]
  obtain ⟨x, hx⟩ := q25 hp hp1 k hk
  have hy : (x : ZMod (p ^ k)) ^ 2 + 1 = 0 := by
    have h0 : ((x ^ 2 + 1 : ℤ) : ZMod (p ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hx
    push_cast at h0
    exact h0
  set y : ZMod (p ^ k) := (x : ZMod (p ^ k)) with hy_def
  have hset : Finset.univ.filter (fun z : ZMod (p ^ k) => z ^ 2 + 1 = 0) = {y, -y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hz
      have hw : (z * (-y)) ^ 2 = 1 := by linear_combination y ^ 2 * hz - hy
      rcases q26 hp hp2 hk _ hw with h1 | h1
      · left
        linear_combination y * h1 + z * hy
      · right
        linear_combination y * h1 + z * hy
    · rintro (h1 | h1) <;> rw [h1]
      · exact hy
      · linear_combination hy
  rw [hset, Finset.card_pair]
  intro hyy
  have h2zero : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
    push_cast
    linear_combination (-y) * hyy + 2 * hy
  have hdvd2 : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h2zero
  have : p ^ k ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
  omega

private lemma q28 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    A (p ^ k) = ∑ j ∈ Finset.range (k + 1), h (p ^ j) := by
  unfold A
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma q29 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) :
    A (p ^ k) = 2 * k + 1 := by
  rw [q28 hp k]
  induction k with
  | zero => simp [q16]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, q27 hp hp1 (Nat.succ_pos k)]
    omega

private lemma q30 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (k : ℕ) :
    A (p ^ k) = 1 := by
  rw [q28 hp k]
  induction k with
  | zero => simp [q16]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, q24 hp hp3 (Nat.succ_pos k)]

private lemma q31 {r : ℕ} (hr : 1 ≤ r) : A (2 ^ r) = 2 := by
  rw [q28 Nat.prime_two]
  induction r, hr using Nat.le_induction with
  | base => simp [Finset.sum_range_succ, q16, q17]
  | succ r hr ih => rw [Finset.sum_range_succ, ih, q23 (by omega)]

/-! Part 7: Assembly -/

private lemma q32 {r s p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    a (2 ^ r * p ^ s) + 1 = A (2 ^ r) * A (p ^ s) := by
  have hcop : Nat.Coprime (2 ^ r) (p ^ s) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow r s
  have hpos1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hpos2 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  rw [q19 (Nat.mul_pos hpos1 hpos2), q22 hpos1 hpos2 hcop]

theorem q33 :
    (∀ r s p : ℕ, Nat.Prime p → 0 < s → p % 4 = 1 →
      a (2 ^ r * p ^ s) = if r = 0 then 2 * s else 4 * s + 1) ∧
    (∀ r s p : ℕ, Nat.Prime p → 0 < s → p % 4 = 3 →
      a (2 ^ r * p ^ s) = if r = 0 then 0 else 1) ∧
    (∀ r : ℕ, 1 ≤ r → a (2 ^ r) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s p hp _ hp1
    have key := q32 (r := r) (s := s) hp (by omega)
    rw [q29 hp hp1] at key
    split_ifs with hr
    · subst hr
      simp only [pow_zero, one_mul, q18] at key ⊢
      omega
    · rw [q31 (by omega)] at key
      omega
  · intro r s p hp _ hp3
    have key := q32 (r := r) (s := s) hp (by omega)
    rw [q30 hp hp3] at key
    split_ifs with hr
    · subst hr
      simp only [pow_zero, one_mul, q18] at key ⊢
      omega
    · rw [q31 (by omega)] at key
      omega
  · intro r hr
    have key := q19 (Nat.one_le_pow r 2 (by norm_num))
    rw [q31 hr] at key
    omega

end Q9

theorem OMA.solution : type_of% @OMA.S_oeis_a092147.main :=
  Q9.q33
