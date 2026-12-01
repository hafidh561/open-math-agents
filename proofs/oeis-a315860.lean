import OMAStatements.S_oeis_a315860

namespace OMA.S_oeis_a315860






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 7

/-- Field k of the B-bit fields packed in the natural number T. -/
def ae (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def gm (T B off k : ℕ) : ℤ := (ae T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 0x754459bccb
  | 1 => 0x65568abba8
  | 2 => 0x766679aaa9
  | 3 => 0x7899998877
  | 4 => 0x8777889998
  | 5 => 0x7788999987
  | 6 => 0x8888888888
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 10) : ℤ := gm 0x6789aa9876 4 8 i.val

def Bc (i : Fin 10) : ℤ := gm 0x9cddb74335 4 8 i.val

def Cc (s : Fin 7) (i : Fin 10) : ℤ := gm (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def gb (i : ℕ) : ℕ := ae 0x6789aa9876 4 i

def BcN (i : ℕ) : ℕ := ae 0x9cddb74335 4 i

def CcN (s i : ℕ) : ℕ := ae (CcT s) 4 i

theorem Ac_eq (i : Fin 10) : Ac i = (gb i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 10) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 7) (i : Fin 10) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def ab (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (ab v 0) (ab v 1)) (ab v 2)) (ab v 3)) (ab v 4)) (ab v 5)) (ab v 6)) (ab v 7)) (ab v 8)) (ab v 9)

theorem le_F0 (v : V) : ab v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem le_F1 (v : V) : ab v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F2 (v : V) : ab v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F3 (v : V) : ab v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F4 (v : V) : ab v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F5 (v : V) : ab v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F6 (v : V) : ab v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F7 (v : V) : ab v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F8 (v : V) : ab v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F9 (v : V) : ab v 9 ≤ F v := le_max_right _ _

theorem ad (v : V) (i : Fin 10) : ab v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v]

theorem F_le (v : V) (t : ℤ) (h0 : ab v 0 ≤ t) (h1 : ab v 1 ≤ t) (h2 : ab v 2 ≤ t) (h3 : ab v 3 ≤ t) (h4 : ab v 4 ≤ t) (h5 : ab v 5 ≤ t) (h6 : ab v 6 ≤ t) (h7 : ab v 7 ≤ t) (h8 : ab v 8 ≤ t) (h9 : ab v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem aw (v : V) (t : ℤ) (h : ∀ i, ab v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem ah {v : V} {a b : ℤ} (ha : ∃ i, a = ab v i) (hb : ∃ i, b = ab v i) :
    ∃ i, max a b = ab v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem fe (v : V) : ∃ i, F v = ab v i :=
  ah (ah (ah (ah (ah (ah (ah (ah (ah (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 7 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 7 × Fin 7 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem cr : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem bf (e : Fin 7 × Fin 7 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem fo (x y : ℤ) (e : Fin 7 × Fin 7 × ℤ × ℤ) (j : Fin 10) :
    ab (x + e.2.2.1, y + e.2.2.2, e.2.1) j = ab (x, y, e.1) j + dl e j := by
  simp only [ab, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply aw
    intro j
    have hs := (cr e he j).1
    have hu := ad (x, y, e.1) j
    rw [fo x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply aw
    intro j
    have hs := (cr e he j).2
    have hu := ad (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [fo x y e j] at hu
    omega

theorem dq (v w : V) (hadj : G.Adj v w) (h : ∀ j, ab w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := aw w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem dc {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem fm {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem eq {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts ab a_k ≤ ab b_k + t_k and a bound r ≤ ab i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 7) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : ab (x, y, s) a1 ≤ ab (x, y, s) b1 + t1) (h2 : ab (x, y, s) a2 ≤ ab (x, y, s) b2 + t2)
    (h3 : ab (x, y, s) a3 ≤ ab (x, y, s) b3 + t3) (h0 : r ≤ ab (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [ab] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- Certificates of the far facts, the same for every class: for maximal facet i and a facet j not
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 10 + j give the facts ab k1 ≤ ab i,
ab k2 ≤ ab i, 8 ≤ ab i and ab i ≤ ab j + 1 with multipliers m1, m2, m0, mj. -/
def aq (i j f : ℕ) : ℕ := ae 0x3880a4a0e502d283a8084a044001295200748966029214100b480000000000000000000000000000000a1025072900b41ca801d0708800420ec015093a409424e402d092880a3a000000000000000000000002880a398a6028e62a405398aa000e7540053a548028e94940b320a1024c700000000000000000000000e402cc53a409314ec014c5088003196c01cc95a8082a14402ca73880a29800000000000000000000004100b29108028a44300729044000a5110002114801c875980a2190402c8500000000000000000000000e2028833940b20cea020832a00718822000634a40519969024653900b190000000000000000000000028409188a402c622980a1054c014492a8001094c014455200a110a20284300000000000000000000000a2028413900b08169024295c0050a422000215b0070912502c23284090880000000000000000000000000000010402c094200a0250c01c09110000016a020035100b008e202801000000000000000 5 ((i * 10 + j) * 6 + f)

def fd (i j : Fin 10) (f : ℕ) : ℤ := (aq i.val j.val f : ℤ)

def fk1 (i j : Fin 10) : Fin 10 := ⟨aq i.val j.val 0 % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 10) : Fin 10 := ⟨aq i.val j.val 1 % 10, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 10) : ℤ := fd i j 2

def fm2 (i j : Fin 10) : ℤ := fd i j 3

def fm0 (i j : Fin 10) : ℤ := fd i j 4

def fmj (i j : Fin 10) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 10 + j. -/
def du (p : ℕ) : ℕ := ae 0x36db6b6db248db6d2449000 3 p

def gp (p : ℕ) : ℕ := ae 0x2d8d8da47ad5b5021290cd9 3 p

def fj (p : ℕ) : ℕ := ae 0x451995465952650 2 p

def ga (p : ℕ) : ℕ := ae 0x556555555a55501 2 p

def cv (p j : ℕ) : ℕ := ae 0x778899998798877789998777889998789999887799987778898999887778788999877799887777897778999887987777889989998877788999887778789999887799987778897777799999777899988798777788998777889998788999877799887777899999977777777899998798777789997899998777999877778977777999998777889998778899998798877789999999977777 4 (p * 10 + j)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (cv p j.val : ℤ) - 8

theorem gu (p : ℕ) (j : Fin 10) (h : cv p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem fp (p : ℕ) (j : Fin 10) (c : ℕ) (h : cv p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def bj (i : Fin 10) : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by norm_num)⟩

def bi (i : Fin 10) : Fin 10 := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def bz (i j : Fin 10) : Prop := j ≠ i ∧ j ≠ bj i ∧ j ≠ bi i

instance : DecidableRel bz := fun i j => by unfold bz; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = gb - 8). -/
def fk (i j : ℕ) : Bool :=
  (aq i j 2 * gb (aq i j 0 % 10) + aq i j 3 * gb (aq i j 1 % 10) + aq i j 5 * gb i + aq i j 4 * 8 ==
      (aq i j 2 + aq i j 3 + aq i j 4) * gb i + aq i j 5 * gb j) &&
    (aq i j 2 * BcN (aq i j 0 % 10) + aq i j 3 * BcN (aq i j 1 % 10) + aq i j 5 * BcN i + aq i j 4 * 8 ==
      (aq i j 2 + aq i j 3 + aq i j 4) * BcN i + aq i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((aq i j 2 + aq i j 3 + aq i j 4) * CcN s i + aq i j 5 * (CcN s j + 1))
    (aq i j 2 * CcN s (aq i j 0 % 10) + aq i j 3 * CcN s (aq i j 1 % 10) + aq i j 5 * CcN s i +
      aq i j 4 * 16)

/-- j is i or a neighbor of i around the growth polygon. -/
def ba (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

def farOK : Bool := (List.range 10).all fun i => (List.range 10).all fun j => ba i j || fk i j

def ew : Bool :=
  (List.range 7).all fun s => (List.range 10).all fun i => (List.range 10).all fun j => ba i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = gb - 8, dx = fj - 1). -/
def dlOK : Bool :=
  (List.range 30).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = du p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = gp p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (fj p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (ga p : ℤ)) &&
    (List.range 10).all fun j =>
      cv p j + 1 * gb j + 8 * fj p + 1 * BcN j + 8 * ga p + CcN (du p) j ==
        gb j * fj p + BcN j * ga p + 16 + CcN (gp p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def bw (s : Fin 7) (i j : Fin 10) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (8 - Cc s i)

/-- Beyond F = 7, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 7) (i j : Fin 10) (hc : bw s i j) (x y : ℤ)
    (h : F (x, y, s) = ab (x, y, s) i) (hF : 7 < F (x, y, s)) :
    ab (x, y, s) j ≤ ab (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 8 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (dc (ad _ _) h) (dc (ad _ _) h) (eq hc') (fm hF h)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def es (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem fg (d : ℤ) (hd : 0 ≤ d) : ((es d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold es
  split_ifs <;> omega

theorem bq (d : ℤ) (hd : 0 ≤ d) (h1 : (es d).val ≤ 1) : d = (es d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold es at *
  split_ifs at * <;> omega

/-- Descent rules beyond F = 7, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 7 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT (s : ℕ) : ℕ :=
  match s with
  | 0 => 0x8208208a08208208a08208208a08208208a08208208a08208208a08208208a08208208a08208208a08208208a08208208a08208208e08208208a08208208a08208208e08208208a08208208a08229e58218208208e08208208e08208208e08208208e08208208e08208208e08208208e08208208e08208208e08208208608208208608208208608208208608208208608208208608208208e08208208e0822967821820820860820820860820820860820820860820820860820820860820820860820820860820820860820820820820820820820820820820820860820820860824a27821820820860820820860824a278218208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208a08208208a08208208208208208a08208208a08208208208249e88218249e8821
  | 1 => 0x8208209208208209208208209208208209a08208209a0824a278218208209a08208209a0824a278218208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209208208209608208209608208209208208209608208209608208209208249e88218249e88218208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209608208209a08208209608208209608208209a08208209608208209608219658218208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a08208209a0
  | 2 => 0x820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a20820820a208208209e08208209e08208209e08208209e08208209e08208209e0820820a20820820a208219658218208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e08208209e0820820a608208209e08208209e0824a278218208209e08208209e0824a27821820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a60820820a20820820a20820820a20820820a20820820a20820820a20820820a608249e88218249e8821
  | 3 => 0x820820ae0820820ae0820820ba0820820ae0820820ae0820820ba0820820ae0820820ae0820820ba0820820b20820820b20820820b20820820b20820820b20820820b20820820ba0820820ba0820820ba0820820b20820820b20820820b20820820b20820820b20820820b20820820b20820820b20820820b20820820b20820820b20820820b60820820b20820820b20820820b60820820b20820820b20820820b60820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820b60820820b60820820b60820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820aa0820820ae0820820aa0820820aa0820820ae0820820aa0820820aa0821965821820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0820820ae0
  | 4 => 0x820820be0820820be0820820be0820820c60820820c60824a27821820820c60820820c60824a27821820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820be0820820c20820820c20820820be0820820c20820820c20820820be08249e88218249e8821820820c20820820c20820820c20820820c20820820c20820820c20820820c20820820c20820820c20820820c20820820c20820820ca0820820c20820820c20820820ca0820820c20820820c208229e5821820820ca0820820ca0820820ca0820820ca0820820ca0820820ca0820820ca0820820ca0820820ca0820820c60820820c60820820c60820820c60820820c60820820c60820820ca0820820ca0822967821820820c60820820c60820820c60820820c60820820c60820820c60820820c60820820c60820820c60
  | 5 => 0x820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d60820820d20820820d20820820d20820820d20820820d20820820d20820820d60820820d60821965821820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820d20820820da0820820d20820820d20820820da0820820d20820820d20820820da0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820da0820820da0820820da0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820ce0820820de0820820ce0820820ce0820820de0820820ce0820820ce0820820de0820820d60820820d60820820d60820820d60820820d60820820d60820820de0820820de0820820de0
  | 6 => 0x820820ea0820820ea0820820f60820820ea0820820ea0820820f60820820ea0820820ea0820820f60820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820f60820820f608229e5821820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820ee0820820f20820820ee0820820ee0820820f20820820ee0820820ee0822967821820820e60820820e60820820e60820820e60820820e60820820e60820820f20820820f20820820f20820820e60820820e60820820e60820820e60820820e60820820e60820820e60820820e60820820e60820820e20820820e20820820e20820820e20820820e20820820e20820820e60820820e608229e5821820820e20820820e20820820e20820820e20820820e20820820e20820820e20820820e20820820e20820820e20820820e20820820ea0820820e20820820e20820820ea0820820e20820820e20822967821820820ea0820820ea0820820ea0820820ea0820820ea0820820ea0820820ea0820820ea0820820ea0
  | _ => 0

def rd (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  gm (ruleT s.val) 6 32 (((i.val * 3 + c1.val) * 3 + c2.val) * 6 + f)

def rk (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def fq (s : Fin 7) (i : Fin 10) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 30 ∧ du (re s i c1 c2) = s.val ∧ cv (re s i c1 c2) i.val + 1 ≤ 8 ∧
      cv (re s i c1 c2) (bj i).val + 1 ≤ c1.val + 8 ∧ cv (re s i c1 c2) (bi i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (bj i)) + r2 s i c1 c2 * (Ac i - Ac (bi i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (bj i)) + r2 s i c1 c2 * (Bc i - Bc (bi i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (bj i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (bi i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 7)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (bj i) ∧ rg s i c1 c2 ∣ Bc i - Bc (bj i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (bj i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (bi i) ∧ rg s i c1 c2 ∣ Bc i - Bc (bi i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (bi i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules. -/
theorem af : farOK = true ∧ ew = true ∧ dlOK = true ∧ (∀ s i c1 c2, fq s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem fc (s : Fin 7) (i j : Fin 10) (hij : bz i j) : bw s i j := by
  have hn : ba i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 10 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 9) % 10 := fun h => h3 (Fin.ext h)
    simp only [ba, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := af.1
  have hc := af.2.1
  unfold farOK at hxy
  unfold ew at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [fk, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [farCN, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [bw, fm1, fm2, fmj, fm0, fd, Ac_eq, Bc_eq, Cc_eq, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem gn (p : ℕ) (hp : p < 30) :
    du p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := af.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (fj p : ℤ) - 1 := by omega
  have ey : dy = (ga p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem fa (p : ℕ) (hp : p < 30) :
    (E.getD p (0, 0, 0, 0)).1.val = du p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = gp p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (fj p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (ga p : ℤ) := by
  have h := af.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem bv (x y : ℤ) (s : Fin 7) (i : Fin 10) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (bj i)) + u2 * (Ac i - Ac (bi i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (bj i)) + u2 * (Bc i - Bc (bi i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (bj i))) + u2 * (c2 - (Cc s i - Cc s (bi i))) + u0 * Cc s i ≤ u0 * 7)
    (e1 : ab (x, y, s) i - ab (x, y, s) (bj i) = c1) (e2 : ab (x, y, s) i - ab (x, y, s) (bi i) = c2)
    (hF : 7 < ab (x, y, s) i) : False := by
  have m1 : u1 * (ab (x, y, s) i - ab (x, y, s) (bj i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (ab (x, y, s) i - ab (x, y, s) (bi i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (bj i)) + u2 * (Ac i - Ac (bi i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (bj i)) + u2 * (Bc i - Bc (bi i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [ab] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem bb (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 7 every vertex has a neighbor where F is one less. -/
theorem ff (s : Fin 7) (i : Fin 10) (x y : ℤ) (h : F (x, y, s) = ab (x, y, s) i)
    (hF : 7 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ ab (x, y, s) i - ab (x, y, s) (bj i) := by have := ad (x, y, s) (bj i); omega
  have p2 : 0 ≤ ab (x, y, s) i - ab (x, y, s) (bi i) := by have := ad (x, y, s) (bi i); omega
  have hv := af.2.2.2 s i (es (ab (x, y, s) i - ab (x, y, s) (bj i)))
    (es (ab (x, y, s) i - ab (x, y, s) (bi i)))
  have q1 := fg _ p1
  have q2 := fg _ p2
  unfold fq at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    have hdi := gu _ _ hdi
    have hdn := fp _ _ _ hdn
    have hdp := fp _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := gn _ hlen
    have hmem : E.getD (re s i (es (ab (x, y, s) i - ab (x, y, s) (bj i)))
        (es (ab (x, y, s) i - ab (x, y, s) (bi i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize E.getD (re s i (es (ab (x, y, s) i - ab (x, y, s) (bj i)))
        (es (ab (x, y, s) i - ab (x, y, s) (bi i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := bf e hmem x y
    rw [hs] at ha
    refine ⟨_, ha, dq _ _ ha (fun j => ?_)⟩
    have hsh := fo x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (cr e hmem j).1
    have hj := ad (x, y, s) j
    by_cases hji : j = i
    · subst hji
      omega
    by_cases hjn : j = bj i
    · subst hjn
      omega
    by_cases hjp : j = bi i
    · subst hjp
      omega
    have hna : bz i j := ⟨hji, hjn, hjp⟩
    have := far s i j (fc s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 7
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (bv x y s i _ _ _ _ _ hu0 ha hb hc (bq _ p1 hc1) (bq _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := bq _ p1 hc1
    generalize es (ab (x, y, s) i - ab (x, y, s) (bj i)) = c at e1 ha hb hc
    simp only [ab] at e1
    exact (bb x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := bq _ p2 hc2
    generalize es (ab (x, y, s) i - ab (x, y, s) (bi i)) = c at e2 ha hb hc
    simp only [ab] at e2
    exact (bb x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem fz (v : V) (hF : 7 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := fe (x, y, s)
  exact ff s i x y hi hF

/-- Three bounds ab a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem aa (x y : ℤ) (s : Fin 7) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : ab (x, y, s) a1 ≤ t) (h2 : ab (x, y, s) a2 ≤ t) (h3 : ab (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [ab] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

theorem dn (x y : ℤ) (hF : F (x, y, 0) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 0) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 0 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 0 4 8 0 7 4 1 0 (-1) 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 0 3 9 0 7 2 1 0 0 1 3 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 0 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem eg (x y : ℤ) : 0 ≤ F (x, y, 0) := by
  by_contra hc
  have u := fun k => (ad (x, y, 0) k).trans (show F (x, y, 0) ≤ -1 by omega)
  exact aa x y 0 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem eu (x y : ℤ) (hF : F (x, y, 1) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 1) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 1 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 1 4 8 0 7 4 1 0 (-1) 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 1 3 9 0 7 2 1 0 0 1 3 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 1 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem dw (x y : ℤ) : 0 ≤ F (x, y, 1) := by
  by_contra hc
  have u := fun k => (ad (x, y, 1) k).trans (show F (x, y, 1) ≤ -1 by omega)
  exact aa x y 1 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem ea (x y : ℤ) (hF : F (x, y, 2) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 2) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 2 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 2 4 8 0 7 4 1 0 (-1) 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 2 3 9 0 7 2 1 0 0 1 3 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 2 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem ej (x y : ℤ) : 0 ≤ F (x, y, 2) := by
  by_contra hc
  have u := fun k => (ad (x, y, 2) k).trans (show F (x, y, 2) ≤ -1 by omega)
  exact aa x y 2 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem er (x y : ℤ) (hF : F (x, y, 3) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 3) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 3 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 3 4 8 0 7 4 1 0 (-1) 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 3 2 0 0 7 1 0 0 0 1 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 3 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem ed (x y : ℤ) : 0 ≤ F (x, y, 3) := by
  by_contra hc
  have u := fun k => (ad (x, y, 3) k).trans (show F (x, y, 3) ≤ -1 by omega)
  exact aa x y 3 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem dz (x y : ℤ) (hF : F (x, y, 4) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 4) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 4 3 9 0 7 1 4 0 1 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 4 4 7 0 7 5 1 0 (-1) 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 4 3 9 0 7 2 1 0 0 1 3 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 4 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem ds (x y : ℤ) : 0 ≤ F (x, y, 4) := by
  by_contra hc
  have u := fun k => (ad (x, y, 4) k).trans (show F (x, y, 4) ≤ -1 by omega)
  exact aa x y 4 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem ee (x y : ℤ) (hF : F (x, y, 5) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 5) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 5 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 5 4 8 0 7 4 1 0 (-1) 0 5 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 5 3 9 0 7 2 1 0 0 1 3 7 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 5 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem et (x y : ℤ) : 0 ≤ F (x, y, 5) := by
  by_contra hc
  have u := fun k => (ad (x, y, 5) k).trans (show F (x, y, 5) ≤ -1 by omega)
  exact aa x y 5 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem eo (x y : ℤ) (hF : F (x, y, 6) ≤ 7) : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (ad (x, y, 6) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact aa x y 6 2 9 0 7 1 5 0 1 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 6 4 7 0 7 5 1 0 (-1) 0 5 10 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 6 2 0 0 7 1 0 0 0 1 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact aa x y 6 7 0 0 7 1 0 0 0 (-1) 3 5 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem ec (x y : ℤ) : 0 ≤ F (x, y, 6) := by
  by_contra hc
  have u := fun k => (ad (x, y, 6) k).trans (show F (x, y, 6) ≤ -1 by omega)
  exact aa x y 6 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

/-- Every vertex with F at most 7 lies in the cells |x| ≤ 4, |y| ≤ 2. -/
theorem fu (x y : ℤ) (s : Fin 7) (hF : F (x, y, s) ≤ 7) :
    -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 :=
  cls (fun s => F (x, y, s) ≤ 7 → -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2)
    (dn x y) (eu x y) (ea x y) (er x y) (dz x y) (ee x y) (eo x y) s hF

theorem ap (v : V) : 0 ≤ F v :=
  cls (fun s => 0 ≤ F (v.1, v.2.1, s)) (eg v.1 v.2.1) (dw v.1 v.2.1) (ej v.1 v.2.1) (ed v.1 v.2.1) (ds v.1 v.2.1) (et v.1 v.2.1) (ec v.1 v.2.1) v.2.2

/-- For the cell (a - 4, b - 2) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def ar (a b s : ℕ) : ℕ := 0x734828e0064000000000000000000000000380780e40e69051ca0c4e0a000000000000000000000ee8f61c81cd20a494189c94900000000000000000003dd1ec39060b49a928313929200000000000000000107ba3d8820b578b926062715800000000000000000020b757b10416ab15a0c0d4c0b00000000000000000000076af62082d562b4180000000000000000000000000000000001000a816000000000000000000000 >>> (5 * ((a * 5 + b) * 7 + s)) % 2 ^ 5

/-- The near box in natural numbers: at the cell (a - 4, b - 2) and class s, potential i plus
18 + 2 a + 5 b, with non-negative coefficients. -/
def ev (a b s : ℕ) (i : Fin 10) : ℕ :=
  ae 4886639120 4 i.val * a + ae 0x69aa841002 4 i.val * b + ae 0x60e20410c59c8205cd20414d5dd81f60d1c310c5dd8605ce24514d59c7df5cc1820cd61e8a158b14210e65f8a05cb10004d660923 6 (s * 10 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (ev a b s 0) (ev a b s 1)) (ev a b s 2)) (ev a b s 3)) (ev a b s 4)) (ev a b s 5)) (ev a b s 6)) (ev a b s 7)) (ev a b s 8)) (ev a b s 9)

theorem gi : ∀ s : Fin 7, ∀ i : Fin 10, (ae 4886639120 4 i.val : ℤ) = Ac i + 2 ∧
    (ae 0x69aa841002 4 i.val : ℤ) = Bc i + 5 ∧
    (ae 0x60e20410c59c8205cd20414d5dd81f60d1c310c5dd8605ce24514d59c7df5cc1820cd61e8a158b14210e65f8a05cb10004d660923 6 (s.val * 10 + i.val) : ℤ) = Cc s i - Ac i * 4 - Bc i * 2 + 18 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 7) (i : Fin 10) :
    (ev a b s.val i : ℤ) = ab ((a : ℤ) - 4, (b : ℤ) - 2, s) i + (18 + 2 * a + 5 * b) := by
  obtain ⟨h1, h2, h3⟩ := gi s i
  simp only [ev, ab]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 7) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 4, (b : ℤ) - 2, s) + (18 + 2 * a + 5 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 7, other than v0, has a neighbor where F is one less:
the edge at position ar (FN of the neighbor + 1 + (2 + 5) 1 = FN + 2 dx' + 5 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def fh : Bool :=
  (List.range 9).all fun a => (List.range 5).all fun b => (List.range 7).all fun s =>
    Nat.blt (25 + 2 * a + 5 * b) (FN a b s) || (a == 4 && b == 2 && s == 6) ||
      (Nat.blt (ar a b s) 30 && du (ar a b s) == s && Nat.ble 1 (a + fj (ar a b s)) &&
        Nat.ble 1 (b + ga (ar a b s)) &&
        FN (a + fj (ar a b s) - 1) (b + ga (ar a b s) - 1) (gp (ar a b s)) + 1 + 7 ==
          FN a b s + 2 * fj (ar a b s) + 5 * ga (ar a b s))

theorem eh : fh = true := by
  decide +kernel

theorem dp (v : V) (hF : F v ≤ 7) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := fu x y s hF
  have h := eh
  unfold fh at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 4).toNat (by omega) (y + 2).toNat (by omega) s.val s.isLt
  have ex : (((x + 4).toNat : ℕ) : ℤ) - 4 = x := by omega
  have ey : (((y + 2).toNat : ℕ) : ℤ) - 2 = y := by omega
  generalize (x + 4).toNat = a at h' ex
  generalize (y + 2).toNat = b at h' ey
  have fv := FN_eq a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨hlen, hs⟩, hdx⟩, hdy⟩, hfe⟩
  · have c1 := (Nat.cast_lt (α := ℤ)).mpr h1
    push_cast at c1
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 6 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := fa _ hlen
    have he : E.getD (ar a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize E.getD (ar a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := bf _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + fj (ar a b s.val) - 1) (b + ga (ar a b s.val) - 1) s2
    have cw1 : (((a + fj (ar a b s.val) - 1 : ℕ) : ℤ)) - 4 = x + dx := by omega
    have cw2 : (((b + ga (ar a b s.val) - 1 : ℕ) : ℤ)) - 2 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 7
  · exact dp v hF hv
  · exact fz v (by omega)

theorem am {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is the largest facet potential. -/
theorem da (v : V) : G.dist v0 v = (F v).toNat := by
  apply am G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := ap w
    have := ap u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := ap w
    show (F w).toNat + 1 = (F v).toNat
    omega


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = bh s i n, and only when gc i divides
n - Cc s i. That line is cp s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`br`). The previous facet bounds u from above, the next one
from below, and for n ≥ 3 the other facets lie below by Farkas certificates (`gt` .. `gj`: the
gradient part is checked once by `cl`, the constant part for every class by `ci`). So
each piece is an interval of integers (`cn`), the sphere size is a sum of floor quotients
(`ch`), and shifting n by 70 moves every quotient by an integer (`ai`, `dg`).
The tables are fields of natural numbers (`ctab`), which the kernel reads in constant time. The
section lives in the namespace `Count`; `gf`, `recur`, `controls` and `a_step` (and `a_closed` for
a short period) are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T (a table entry plus its offset). -/
def ac (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def gcV (k : ℕ) : ℕ := ac 161780553 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ac 21907080 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 2

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ac 0x696a841402 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ac 287122 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ac 628804 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 10) : ℤ := beN i.val

theorem cq : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

theorem bx : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def cp (s : Fin 7) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem br (s : Fin 7) (i j : Fin 10) (c u : ℤ) :
    ab (cp s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [ab, cp, ka, Dm]
  ring

theorem gd (v : V) (i : Fin 10) :
    v = cp v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (cq i).2.2.2
  simp only [cp, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem cz (v : V) (i : Fin 10) : ab v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := cq i
  simp only [ab]
  rw [h1, h2]
  ring

theorem gk (s : Fin 7) (i : Fin 10) (c : ℤ) : Function.Injective (cp s i c) := by
  intro u u' h
  simp only [cp, Prod.mk.injEq] at h
  have hb := (cq i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem au (v : V) : ∃ k : Fin 10, ab v k = F v := by
  by_contra hne
  have h : ∀ k, ab v k ≤ F v - 1 := fun k => by
    have h1 := ad v k
    have h2 : ab v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => ab v k = F v) (au v)

theorem df (v : V) : ab v (fi v) = F v ∧ ∀ j, j < fi v → ab v j < F v :=
  ⟨Fin.find_spec (au v), fun j hj =>
    lt_of_le_of_ne (ad v j) (Fin.find_min (au v) hj)⟩

theorem fi_iff (v : V) (i : Fin 10) : fi v = i ↔ ab v i = F v ∧ ∀ j, j < i → ab v j < F v := by
  constructor
  · rintro rfl
    exact df v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := df v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem ay (v : V) (i : Fin 10) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (ab v i = n ∧ ∀ j, ab v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := ad v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, ab v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (aw v n h3) (h1 ▸ ad v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-! The Farkas multipliers (gt, cf2, cf3, gj) of the facet pair (i, j): gt times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus gj times (3 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ac 0x47806210000557061100004350412000032504420000557005000004787061100055350410000432504200000b57031000 4 k

def cf1N (k : ℕ) : ℤ := (cf1V k : ℤ)

def gt (i : Fin 10) (j : Fin 10) : ℤ := cf1N (j.val + 10 * i.val)

def cf2V (k : ℕ) : ℕ := ac 0x125073500001240527a000214053590002160787a0001050075b000124405270001214053a000221607590000004089a00 4 k

def cf2N (k : ℕ) : ℤ := (cf2V k : ℤ)

def cf2 (i : Fin 10) (j : Fin 10) : ℤ := cf2N (j.val + 10 * i.val)

def cf3V (k : ℕ) : ℕ := ac 0x23212130000211111450001111111500011111337000343113480002331111400021111115000111111150000844145700 4 k

def cf3N (k : ℕ) : ℤ := (cf3V k : ℤ)

def cf3 (i : Fin 10) (j : Fin 10) : ℤ := cf3N (j.val + 10 * i.val)

def cf0V (k : ℕ) : ℕ := ac 0x108020000040a40004a24100021045000c49290000a08140000944a000042008004914680 3 k

def cf0N (k : ℕ) : ℤ := (cf0V k : ℤ)

def gj (i : Fin 10) (j : Fin 10) : ℤ := cf0N (j.val + 10 * i.val)


/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def fr (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ gt i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ gj i j ∧
    gt i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - gj i j * Ac i = 0 ∧
    gt i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - gj i j * Bc i = 0

/-- The class constants Cc s i, packed for the kernel. -/
def cTV (k : ℕ) : ℕ := ac 0x4444444444334455554343334455543455554433322235666521124677643100157887 4 k

def cTN (k : ℕ) : ℤ := (cTV k : ℤ) - 4

def cT (s : Fin 7) (i : Fin 10) : ℤ := cTN (i.val + 10 * s.val)

theorem bl : ∀ s : Fin 7, ∀ i : Fin 10, cT s i = Cc s i := by
  decide +kernel

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def fx (s : Fin 7) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < gt i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    gj i j * (3 - cT s i)

instance (i j : Fin 10) : Decidable (fr i j) := by
  unfold fr; infer_instance

theorem cl : ∀ i j : Fin 10, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → fr i j := by
  decide +kernel

/-- j is i or a neighbour of i around the growth polygon. -/
def ba (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

/-- fx in natural numbers, for the kernel: Cc = cTV - 4, the negative terms moved across; the
previous facet of i is (i + 9) % 10, the next one (i + 1) % 10. -/
def db (s i j : ℕ) : Bool :=
  Nat.blt ((cf1V (j + 10 * i) + cf2V (j + 10 * i) + cf0V (j + 10 * i)) * cTV (i + 10 * s) +
      cf3V (j + 10 * i) * cTV (j + 10 * s))
    (cf1V (j + 10 * i) * (cTV ((i + 9) % 10 + 10 * s) + (if (i + 9) % 10 < i then 1 else 0)) +
      cf2V (j + 10 * i) * (cTV ((i + 1) % 10 + 10 * s) + (if (i + 1) % 10 < i then 1 else 0)) +
      cf3V (j + 10 * i) * cTV (i + 10 * s) + cf0V (j + 10 * i) * 7)

def fb : Bool :=
  (List.range 7).all fun s => (List.range 10).all fun i => (List.range 10).all fun j =>
    ba i j || db s i j

theorem eb : fb = true := by
  decide +kernel

theorem ft : ∀ i : Fin 10, (i - 1).val = (i.val + 9) % 10 := by decide +kernel

theorem fs : ∀ i : Fin 10, (i + 1).val = (i.val + 1) % 10 := by decide +kernel

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem ci (s : Fin 7) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    fx s i j := by
  have a1 := ft i
  have a2 := fs i
  have hn : ba i.val j.val = false := by
    have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
    have n2 : j.val ≠ (i.val + 1) % 10 := fun h => e3 (Fin.ext (h.trans a2.symm))
    have n3 : j.val ≠ (i.val + 9) % 10 := fun h => e1 (Fin.ext (h.trans a1.symm))
    simp only [ba, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨n1, n2⟩, n3⟩
  have hc := eb
  unfold fb at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hk
  simp only [db, Nat.blt_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  show 0 < gt i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
    cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
    cf3 i j * (cT s i - cT s j) + gj i j * (3 - cT s i)
  simp only [gt, cf2, cf3, gj, cf1N, cf2N, cf3N, cf0N, cT, cTN, Fin.lt_def, a1, a2]
  push_cast at ck ⊢
  ring_nf at ck ⊢
  linarith

theorem gs (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : ab v h ≤ ab v i - e1) (f2 : ab v k ≤ ab v i - e2) (f3 : ab v i ≤ ab v j)
    (f0 : r ≤ ab v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show ab v h - ab v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show ab v k - ab v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show ab v i - ab v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - ab v i ≤ 0 by linarith)
  have e : l1 * (ab v h - ab v i + e1) + l2 * (ab v k - ab v i + e2) +
      l3 * (ab v i - ab v j) + l0 * (r - ab v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [ab]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def bh (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem de (s : Fin 7) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * bh s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 7) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * bh s i n - Cc s j

def hi (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem ag (s : Fin 7) (i j : Fin 10) (n u : ℤ) :
    ab (cp s i (bh s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [br, Rb]
  constructor <;> intro h <;> linarith

theorem bo (s : Fin 7) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (bx i).1, mul_comm]

theorem bp (s : Fin 7) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(bx i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem go (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := cq i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem gh (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := cq i
  rw [Dm, h1, h2]
  ring

theorem ax (s : Fin 7) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    ab (cp s i (bh s i n) u) i = n := by
  rw [br, go, gh, de s i n hd]
  ring

/-- From n = 3 on, the points of the interval [lo, hi] are the piece. -/
theorem dm (s : Fin 7) (i : Fin 10) (n u : ℤ) (hn : 3 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, ab (cp s i (bh s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := ax s i n u hd
  have hh := (ag s i (i - 1) n u).2 ((bo s i n u).1 h2)
  have hk := (ag s i (i + 1) n u).2 ((bp s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := cl i j e1 e2 e3
  have cc := ci s i j e1 e2 e3
  simp only [fx, bl] at cc
  by_contra hne
  have f3 : ab (cp s i (bh s i n) u) i ≤ ab (cp s i (bh s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact gs (cp s i (bh s i n) u) (i - 1) i (i + 1) j _ _ 3 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

theorem aj : ∀ s : Fin 7, ∀ j : Fin 10, -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by decide +kernel

/-- Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/
theorem ek : 3 * Ac 4 + 1 * Ac 5 = 8 ∧ 3 * Bc 4 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 3 * Ac 9 = (-8) ∧ 1 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 5 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-5) := by
  decide +kernel

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem cb (x y : ℤ) (s : Fin 7) :
    8 * x ≤ 4 * F (x, y, s) + 16 ∧
    8 * (-x) ≤ 4 * F (x, y, s) + 16 ∧
    5 * y ≤ 1 * F (x, y, s) + 4 ∧
    5 * (-y) ≤ 1 * F (x, y, s) + 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := ek
  have e0 : 3 * ab (x, y, s) 4 + 1 * ab (x, y, s) 5 =
      8 * x + 3 * Cc s 4 + 1 * Cc s 5 := by
    simp only [ab]; linear_combination x * p1 + y * p2
  have q0 := ad (x, y, s) 4
  have r0 := ad (x, y, s) 5
  have k0 := aj s 4
  have l0 := aj s 5
  have e1 : 1 * ab (x, y, s) 0 + 3 * ab (x, y, s) 9 =
      8 * (-x) + 1 * Cc s 0 + 3 * Cc s 9 := by
    simp only [ab]; linear_combination x * p3 + y * p4
  have q1 := ad (x, y, s) 0
  have r1 := ad (x, y, s) 9
  have k1 := aj s 0
  have l1 := aj s 9
  have e2 : 1 * ab (x, y, s) 7 + 0 * ab (x, y, s) 7 =
      5 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [ab]; linear_combination x * p5 + y * p6
  have q2 := ad (x, y, s) 7
  have r2 := ad (x, y, s) 7
  have k2 := aj s 7
  have l2 := aj s 7
  have e3 : 1 * ab (x, y, s) 2 + 0 * ab (x, y, s) 2 =
      5 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [ab]; linear_combination x * p7 + y * p8
  have q3 := ad (x, y, s) 2
  have r3 := ad (x, y, s) 2
  have k3 := aj s 2
  have l3 := aj s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem fy (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := cb x y s
  have h0 := ap (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 7) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem cn (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 3 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (cp s i (bh s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (ay v i n).1 hv
      have hl : bh s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [bh, ← h1, cz, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (cq i).2.2.1)]
      have hv' := gd v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [bp, ← ag, ← hv']
        exact h2 (i + 1)
      · rw [bo, ← ag, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := dm s i n u hn hd h1 h2
      have hv := (ay (cp s i (bh s i n) u) i n).2 ⟨ax s i n u hd, hp⟩
      exact ⟨fy _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (ay v i n).1 hv
    apply hd
    rw [← hs, ← h1, cz, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def ak (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem co (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 3 ≤ n) :
    (PF s i n).card = (ak s i n).toNat := by
  rw [cn s i n hn, ak]
  split_ifs
  · rw [Finset.card_image_of_injective _ (gk s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cg (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨fy v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cs (n : ℤ) : cnt n = ∑ p : Fin 7 × Fin 10, (PF p.1 p.2 n).card := by
  rw [cg, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 7 × Fin 10, ak p.1 p.2 n

/-! Shifting n by 70 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ac 0x23461d1a3468c3a346 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ac 0x2c3c520805878a41 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 30

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ac 0x209458b004128b1600 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 30

def mk (i : Fin 10) : ℤ := mkN i.val

theorem ez : ∀ i : Fin 10, (70 : ℤ) = gc i * Lq i ∧
    70 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    70 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem ai (s : Fin 7) (i : Fin 10) (n : ℤ) :
    ak s i (n + 70) = ak s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := ez i
  have hg := (cq i).2.2.1
  have hx : n + 70 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 70 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : bh s i (n + 70) = bh s i n + Lq i := by
    rw [bh, bh, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 70) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 70) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [ak, ak, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (bx i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(bx i).2]))]
    ring
  · ring

/-- The growth of S over one period, from the residue of n mod 5 = gc i * lgq i. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 7 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem dg (n : ℤ) : S (n + 70) = S n + Gs n := by
  simp only [S, Gs, ai, Finset.sum_add_distrib]

def lgqV (k : ℕ) : ℕ := ac 758569581 3 k

def lgqN (k : ℕ) : ℤ := (lgqV k : ℤ)

def lgq (i : Fin 10) : ℤ := lgqN i.val

theorem lg_ok : ∀ i : Fin 10, (5 : ℤ) = gc i * lgq i := by
  decide +kernel

theorem cj (x q : ℤ) : Gs (x + 5 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 5 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (lgq r.2 * q) := by
    linear_combination q * lg_ok r.2
  rw [e, Int.add_mul_emod_self_left]

theorem ct : ∀ i : Fin 10, 0 ≤ mh i + mk i := by decide +kernel

/-- The growth of the piece with index c = i + 10 s, read by the kernel from the tables. -/
def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then mhN (c % 10) + mkN (c % 10) else 0

theorem gsN_eq (s : Fin 7) (i : Fin 10) (n : ℤ) :
    gsN (i.val + 10 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [gsN, h, ← bl]
  rfl

def GsN (n : ℤ) : ℤ := ((List.range (7 * 10)).map fun c => gsN c n).sum

/-! The piece length in table form, for the kernel: on a level with points, ak s i n is
(uh i c + vh s i) / dh i + (uk i c + vk s i) / dk i + 1 with c = bh s i n. -/

def uhV (k : ℕ) : ℕ := ac 74156247 3 k

def uhN (k : ℕ) : ℤ := (uhV k : ℤ) - 3

def uh (i : Fin 10) : ℤ := uhN i.val

def dhV (k : ℕ) : ℕ := ac 0x7517875178 4 k

def dhN (k : ℕ) : ℤ := (dhV k : ℤ)

def dh (i : Fin 10) : ℤ := dhN i.val

def ukV (k : ℕ) : ℕ := ac 982545696 3 k

def ukN (k : ℕ) : ℤ := (ukV k : ℤ) - 3

def uk (i : Fin 10) : ℤ := ukN i.val

def dkV (k : ℕ) : ℕ := ac 0x8715787157 4 k

def dkN (k : ℕ) : ℤ := (dkV k : ℤ)

def dk (i : Fin 10) : ℤ := dkN i.val

def vhV (k : ℕ) : ℕ := ac 0x4444444445434344455554434344553344454545544323445754322345676543023459 4 k

def vhN (k : ℕ) : ℤ := (vhV k : ℤ) - 5

def vh (s : Fin 7) (i : Fin 10) : ℤ := vhN (i.val + 10 * s.val)

def vkV (k : ℕ) : ℕ := ac 0x4555555555456565554444556565544665554545245567655424567765430345697654 4 k

def vkN (k : ℕ) : ℤ := (vkV k : ℤ) - 5

def vk (s : Fin 7) (i : Fin 10) : ℤ := vkN (i.val + 10 * s.val)

def gg (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ := (n - cT s i) / gc i

def bg (s : Fin 7) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then
    (uh i * gg s i n + vh s i) / dh i + (uk i * gg s i n + vk s i) / dk i + 1 else 0

theorem ep : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧
    uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) := by
  decide +kernel

theorem dj : ∀ s : Fin 7, ∀ i : Fin 10,
    vh s i = cT s i - cT s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    vk s i = cT s i - cT s (i + 1) - (if i + 1 < i then 1 else 0) := by
  decide +kernel

theorem tab_ok (s : Fin 7) (i : Fin 10) : uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := ep i
  obtain ⟨c1, c2⟩ := dj s i
  simp only [bl] at c1 c2
  exact ⟨f1, c1, f2, f3, c2, f4⟩

theorem cd (s : Fin 7) (i : Fin 10) (n : ℤ) : ak s i n = bg s i n := by
  have hl : gg s i n = bh s i n := by rw [gg, bh, bl]
  rw [ak, bg, bl, hl]
  split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i
    have hc := de s i n hd
    have r1 : Rb s i (i - 1) n = uh i * bh s i n + vh s i := by
      rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * bh s i n + vk s i := by
      rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]
    ring
  · rfl

/-- The closed form in table form. -/
def ST (n : ℤ) : ℤ := ∑ p : Fin 7 × Fin 10, bg p.1 p.2 n

theorem gq (n : ℤ) : S n = ST n := by
  simp only [S, ST, cd]

/-- The piece length with index c = i + 10 s, read by the kernel from the tables directly. -/
def az (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then
    (uhN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vhN c) / dhN (c % 10) +
      (ukN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vkN c) / dkN (c % 10) + 1
  else 0

theorem bk (s : Fin 7) (i : Fin 10) (n : ℤ) :
    az (i.val + 10 * s.val) n = bg s i n := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [az, h]
  rfl

theorem ao (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The closed form over the indices of the pieces. -/
def STN (n : ℤ) : ℤ := ((List.range (7 * 10)).map fun c => az c n).sum

theorem en (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 7 × Fin 10 => bg q.1 q.2 n)
    (fun c : Fin (7 * 10) => az c.val n) (fun q => (bk q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => az c n) (7 * 10), ao]

theorem ei (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 7 × Fin 10 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (7 * 10) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (7 * 10), ao]

/-- The closed form's tables, packed: the steps, the values on one period from 1 and below 1. -/
def dtabV (k : ℕ) : ℕ := ac 23745174 5 k

def cw (k : ℕ) : ℕ := ac 23539974 5 k

def initV (k : ℕ) : ℕ := ac 1 1 k

/-- The step of the closed form at residue t mod 5. -/
def dv (t : ℕ) : ℕ := dtabV (t % 5)

/-- The sequence in closed form: b(n + 5) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 5) + cw ((n - 1) % 5)

theorem bu (n : ℕ) (hn : 1 ≤ n) : b (n + 5) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 5 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 5 - 1 = n - 1 + 5 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 5)]
  ring

theorem ge (n : ℕ) (hn : 1 ≤ n) : b (n + 70) = b n + 14 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 70 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 70 - 1 = n - 1 + 5 * 14 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 5)]
  ring

/-- b on the residue class of 1 + j mod 5. -/
theorem ce (k j : ℕ) (hj : j < 5) : b (5 * k + (1 + j)) = dv j * k + cw j := by
  rw [b, if_neg (show ¬ (5 * k + (1 + j) < 1) by omega),
    show 5 * k + (1 + j) - 1 = j + 5 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 5), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The growth of S over one period at each residue mod 5. -/
def GsT : List ℤ := [308, 308, 280, 280, 280]

theorem Gs_tab : ∀ r : ℕ, r < 5 → GsN (r : ℤ) = GsT.getD r 0 := by
  decide +kernel

/-- The growth of b over 70 terms is that of S, on one period of the residues. -/
theorem em : ∀ t : ℕ, t < 5 → 14 * (dv t : ℤ) = GsT.getD ((1 + t) % 5) 0 := by
  decide +kernel

theorem grow (n : ℕ) (_hn : 1 ≤ n) : 14 * (dv (n - 1) : ℤ) = Gs n := by
  have h1 := em ((n - 1) % 5) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 1) % 5) = dv (n - 1) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 5)]
  have e2 : (1 + (n - 1) % 5) % 5 = n % 5 := by omega
  rw [e1, e2, ← Gs_tab (n % 5) (Nat.mod_lt _ (by norm_num)), ← ei] at h1
  rw [h1]
  have e3 : (((n % 5 : ℕ) : ℤ) + 5 * ((n / 5 : ℕ) : ℤ)) = n := by omega
  rw [← e3, cj]

/-- One kernel pass over n = 3, ..., 72: every piece length is nonnegative and the
closed form agrees with b. -/
theorem bm : ∀ r : ℕ, r < 70 →
    ((List.range (7 * 10)).all fun c => decide (0 ≤ az c (3 + (r : ℤ)))) = true ∧
      STN (3 + (r : ℤ)) = b (3 + r) := by
  decide +kernel

/-- Every piece length is nonnegative from n = 3 on: checked on one period, then shifted. -/
theorem ca (s : Fin 7) (i : Fin 10) (n : ℤ) (hn : 3 ≤ n) : 0 ≤ ak s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 3 + t := ⟨(n - 3).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 70
    · rw [cd, ← bk]
      have hc : i.val + 10 * s.val < 7 * 10 := by
        have := i.isLt
        have := s.isLt
        omega
      exact of_decide_eq_true (List.all_eq_true.1 (bm t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 70) (by omega) (by omega)
      have e : (3 : ℤ) + t = (3 + (t - 70 : ℕ)) + 70 := by
        push_cast [Nat.cast_sub (by omega : 70 ≤ t)]; ring
      rw [e, ai]
      have hpos := ct i
      split_ifs <;> linarith

theorem ch (n : ℤ) (hn : 3 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cs, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [co p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (ca p.1 p.2 n hn)

theorem S_eq_b (n : ℕ) (hn : 3 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 73
    · obtain ⟨r, rfl⟩ : ∃ r, n = 3 + r := ⟨n - 3, by omega⟩
      rw [gq, en]
      push_cast
      exact (bm r (by omega)).2
    · have h1 := ih (n - 70) (by omega) (by omega)
      have h2 := dg ((n - 70 : ℕ) : ℤ)
      have h3 := ge (n - 70) (by omega)
      have h4 := grow (n - 70) (by omega)
      rw [show n - 70 + 70 = n by omega] at h3
      rw [show ((n - 70 : ℕ) : ℤ) + 70 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 2 lie in the box -3 ≤ x ≤ 3, -1 ≤ y ≤ 1 (`bn`), and
the kernel checks that those of the box are the 15 points of `bs` (`bd`). -/

theorem bn (x y : ℤ) (s : Fin 7) (h : F (x, y, s) ≤ 2) :
    -3 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := cb x y s
  omega

/-- The points with F ≤ 2, with their values of F. -/
def bt : List (V × ℤ) :=
  [((0, 0, 6), 0), (((-1), 0, 3), 1), (((-1), 0, 5), 1), ((0, 0, 3), 1), ((0, 0, 4), 1), ((0, 0, 5), 1), ((0, 1, 0), 1), (((-1), 0, 4), 2), (((-1), 0, 6), 2), (((-1), 1, 0), 2), (((-1), 1, 1), 2), ((0, 0, 2), 2), ((1, 0, 4), 2), ((1, 0, 6), 2), ((1, 1, 0), 2)]

def bs : List V := bt.map Prod.fst

theorem ef : (bt.all fun q => decide (F q.1 = q.2)) = true := by
  decide +kernel

/-- The potentials, packed: Ac = ATV - 2, Bc = BTV - 5. -/
def ATV (k : ℕ) : ℕ := ac 21907080 3 k

def ATN (k : ℕ) : ℤ := (ATV k : ℤ) - 2

def AT (i : Fin 10) : ℤ := ATN i.val

def BTV (k : ℕ) : ℕ := ac 0x69aa841002 4 k

def BTN (k : ℕ) : ℤ := (BTV k : ℤ) - 5

def BT (i : Fin 10) : ℤ := BTN i.val

theorem AB_eq : ∀ i : Fin 10, AT i = Ac i ∧ BT i = Bc i := by
  decide +kernel

/-- Some potential exceeds 2 at the box point ((a : ℤ) - 3, (b : ℤ) - 1, s), in natural
numbers: the negative terms moved across. -/
def fl (a b s : ℕ) : Bool :=
  (List.range 10).any fun i =>
    Nat.blt (6 + ATV i * 3 + 2 * a + BTV i * 1 + 5 * b)
      (ATV i * a + 6 + BTV i * b + 5 + cTV (i + 10 * s))

theorem gr (a b : ℕ) (s : Fin 7) (h : fl a b s.val = true) :
    (2 : ℤ) < F ((a : ℤ) - 3, (b : ℤ) - 1, s) := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hi
  have hl := (Nat.cast_lt (α := ℤ)).mpr (Nat.blt_eq.mp hb)
  have hp := ad ((a : ℤ) - 3, (b : ℤ) - 1, s) ⟨i, hi⟩
  obtain ⟨eA, eB⟩ := AB_eq ⟨i, hi⟩
  have e3 := bl s ⟨i, hi⟩
  simp only [ab] at hp
  rw [← eA, ← eB, ← e3] at hp
  simp only [AT, BT, ATN, BTN, cT, cTN] at hp
  push_cast at hl hp
  ring_nf at hl hp ⊢
  linarith

def di : Bool :=
  (List.range 7).all fun a => (List.range 3).all fun b => (List.finRange 7).all fun s =>
    fl a b s.val || decide (((a : ℤ) - 3, (b : ℤ) - 1, s) ∈ bs)

theorem bd : di = true := by
  decide +kernel

theorem dt (v : V) (hF : F v ≤ 2) : v ∈ bs := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := bn x y s hF
  have h := bd
  unfold di at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x + 3).toNat (by omega) (y + 1).toNat (by omega) s
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 1).toNat : ℕ) : ℤ) - 1 = y := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · have := gr _ _ s h1
    rw [ex, ey] at this
    omega
  · rw [ex, ey] at h1
    exact h1

theorem dr (n : ℤ) (hn : n ≤ 2) :
    cnt n = (((bt.filter (fun q => decide (q.2 = n))).map Prod.fst).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  have hv := ef
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (dt v (by omega))
    exact ⟨q, ⟨hq, by rw [← hv q hq]; exact h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    rw [hv q hq]
    exact h2

/-- The small spheres in closed form. -/
theorem fn : ∀ n : ℕ, n < 3 →
    (((bt.filter (fun q => decide (q.2 = (n : ℤ)))).map Prod.fst).toFinset).card = b n := by
  decide +kernel

/-! ## The coordination sequence

`a n` counts the level set F = n (`bc`, from `da`). The terms below 3 are counted in
`bs`, those from 3 on are S(n), and both agree with the closed form b (`av`). The step
from n to n + 5, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f.
follow, their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem bc (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, da]
  have := ap v
  omega

theorem a_eq_S (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = S n := by
  rw [bc]
  exact ch n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem av (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ 3 ≤ n by omega) with h | h
  · rw [bc, dr _ (by omega)]
    exact fn n h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 5) = a(n) + dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 5) = a n + dv (n - 1) := by
  rw [av, av]
  exact bu n hn

/-- The steps and the values on one period, by the kernel. -/
theorem cm : dv 0 = 22 ∧ cw 0 = 6 ∧ dv 1 = 20 ∧ cw 1 = 8 ∧ dv 2 = 20 ∧ cw 2 = 12 ∧ dv 3 = 20 ∧ cw 3 = 14 ∧ dv 4 = 22 ∧ cw 4 = 22 := by
  decide +kernel

/-- The closed form per residue of n mod 5, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (5 * k + 1) = 22 * k + 6 ∧
    a (5 * k + 2) = 20 * k + 8 ∧
    a (5 * k + 3) = 20 * k + 12 ∧
    a (5 * k + 4) = 20 * k + 14 ∧
    a (5 * k + 5) = 22 * k + 22 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cm
  simp only [av]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 5 * k + 1 = 5 * k + (1 + 0) from rfl, ce k 0 (by norm_num), c0, c1]
  · rw [show 5 * k + 2 = 5 * k + (1 + 1) from rfl, ce k 1 (by norm_num), c2, c3]
  · rw [show 5 * k + 3 = 5 * k + (1 + 2) from rfl, ce k 2 (by norm_num), c4, c5]
  · rw [show 5 * k + 4 = 5 * k + (1 + 3) from rfl, ce k 3 (by norm_num), c6, c7]
  · rw [show 5 * k + 5 = 5 * k + (1 + 4) from rfl, ce k 4 (by norm_num), c8, c9]

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 8, 12, 14, 22, 28, 28, 32, 34, 44, 50, 48, 52, 54, 66, 72, 68, 72, 74, 88, 94, 88, 92, 94, 110, 116, 108, 112, 114, 132, 138, 128, 132, 134, 154, 160, 148, 152, 154, 176, 182, 168, 172, 174, 198, 204, 188, 192, 194] := by
  rw [show a = b from funext av]
  decide +kernel

/-- The steps satisfy the recurrence, on one period of the residues. -/
theorem el : ∀ t : ℕ, t < 5 → (dv (t + 10) : ℤ) = 2 * (dv (t + 5) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = 2 * (dv (t + 5) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 5 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 5, e 10]
  exact el (t % 5) (Nat.mod_lt _ (by norm_num))

/-- The recurrence on its first 5 terms, by the kernel. -/
theorem cu : ∀ q : ℕ, q < 5 → (b (q + 11) : ℤ) = 2 * b (q + 6) - b (q + 1) := by
  decide +kernel

theorem dd (q : ℕ) : (b (q + 11) : ℤ) = 2 * b (q + 6) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 5 ∨ 5 ≤ q by omega) with hq | hq
    · exact cu q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 5 := ⟨q - 5, by omega⟩
      have h0 : (b (v + 11) : ℤ) = 2 * b (v + 6) - b (v + 1) := ih (v + 0) (by omega)
      have s1 : b (v + 6) = b (v + 1) + dv (v + 0) := by
        have h := bu (v + 1) (by omega)
        rw [show v + 1 + 5 = v + 6 by omega,
          show v + 1 - 1 = v + 0 by omega] at h
        exact h
      have s6 : b (v + 11) = b (v + 6) + dv (v + 5) := by
        have h := bu (v + 6) (by omega)
        rw [show v + 6 + 5 = v + 11 by omega,
          show v + 6 - 1 = v + 5 by omega] at h
        exact h
      have s11 : b (v + 16) = b (v + 11) + dv (v + 10) := by
        have h := bu (v + 11) (by omega)
        rw [show v + 11 + 5 = v + 16 by omega,
          show v + 11 - 1 = v + 10 by omega] at h
        exact h
      have hd := drec v
      show (b (v + 16) : ℤ) = 2 * b (v + 11) - b (v + 6)
      omega

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  rw [show q + 11 - 5 = q + 6 by omega, show q + 11 - 10 = q + 1 by omega]
  simp only [av]
  exact dd q

/-- The coefficients of the g.f. below 11, by the kernel. -/
theorem gl : ∀ n : ℕ, n < 11 → 1 * (b n : ℤ) - 2 * (if 5 ≤ n then (b (n - 5) : ℤ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 6 + (if n = 2 then (1 : ℤ) else 0) * 8 + (if n = 3 then (1 : ℤ) else 0) * 12 + (if n = 4 then (1 : ℤ) else 0) * 14 + (if n = 5 then (1 : ℤ) else 0) * 20 + (if n = 6 then (1 : ℤ) else 0) * 16 + (if n = 7 then (1 : ℤ) else 0) * 12 + (if n = 8 then (1 : ℤ) else 0) * 8 + (if n = 9 then (1 : ℤ) else 0) * 6 + (if n = 10 then (1 : ℤ) else 0) * 1 := by
  decide +kernel

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 6 * X ^ 9 + 8 * X ^ 8 + 12 * X ^ 7 + 16 * X ^ 6 + 20 * X ^ 5 + 14 * X ^ 4 + 12 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 10 - 2 * X ^ 5 + 1) = C 1 * A - C 2 * (A * X ^ 5) + C 1 * (A * X ^ 10) := by
    simp only [map_ofNat, map_one]
    ring
  have e2 : (X ^ 10 + 6 * X ^ 9 + 8 * X ^ 8 + 12 * X ^ 7 + 16 * X ^ 6 + 20 * X ^ 5 + 14 * X ^ 4 + 12 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 6 + X ^ 2 * C 8 + X ^ 3 * C 12 + X ^ 4 * C 14 + X ^ 5 * C 20 + X ^ 6 * C 16 + X ^ 7 * C 12 + X ^ 8 * C 8 + X ^ 9 * C 6 + X ^ 10 * C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, av]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (gl n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
    have h : (b (q + 11) : ℤ) = 2 * b (q + 6) - b (q + 1) := dd (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 11 - 5 = q + 6 by omega, show q + 11 - 10 = q + 1 by omega, show 5 ≤ q + 11 by omega, show 10 ≤ q + 11 by omega, show ¬ q + 11 = 0 by omega, show ¬ q + 11 = 1 by omega, show ¬ q + 11 = 2 by omega, show ¬ q + 11 = 3 by omega, show ¬ q + 11 = 4 by omega, show ¬ q + 11 = 5 by omega, show ¬ q + 11 = 6 by omega, show ¬ q + 11 = 7 by omega, show ¬ q + 11 = 8 by omega, show ¬ q + 11 = 9 by omega, show ¬ q + 11 = 10 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 6 * X ^ 9 + 8 * X ^ 8 + 12 * X ^ 7 + 16 * X ^ 6 + 20 * X ^ 5 + 14 * X ^ 4 + 12 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 8, 12, 14, 22, 28, 28, 32, 34, 44, 50, 48, 52, 54, 66, 72, 68, 72, 74, 88, 94, 88, 92, 94, 110, 116, 108, 112, 114, 132, 138, 128, 132, 134, 154, 160, 148, 152, 154, 176, 182, 168, 172, 174, 198, 204, 188, 192, 194] := Count.controls

/-- The step a(n + 5) = a(n) + Count.dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 5) = a n + Count.dv (n - 1) := Count.a_step n hn

/-- The closed form per residue of n mod 5, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (5 * k + 1) = 22 * k + 6 ∧
    a (5 * k + 2) = 20 * k + 8 ∧
    a (5 * k + 3) = 20 * k + 12 ∧
    a (5 * k + 4) = 20 * k + 14 ∧
    a (5 * k + 5) = 22 * k + 22 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 6 * X ^ 9 + 8 * X ^ 8 + 12 * X ^ 7 + 16 * X ^ 6 + 20 * X ^ 5 + 14 * X ^ 4 + 12 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a315860

theorem OMA.solution : type_of% @OMA.S_oeis_a315860.main :=
  OMA.S_oeis_a315860.conjecture
