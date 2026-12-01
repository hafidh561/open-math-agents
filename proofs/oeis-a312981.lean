import OMAStatements.S_oeis_a312981

namespace OMA.S_oeis_a312981






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 19

/-- Field k of the B-bit fields packed in the natural number T. -/
def ad (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def ik (T B off k : ℕ) : ℤ := (ad T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 12285273
  | 1 => 12354888
  | 2 => 11310663
  | 3 => 10196823
  | 4 => 10127208
  | 5 => 11171433
  | 6 => 7829913
  | 7 => 7903623
  | 8 => 12428598
  | 9 => 10266438
  | 10 => 9087078
  | 11 => 9017463
  | 12 => 10057593
  | 13 => 12498213
  | 14 => 8042853
  | 15 => 8947848
  | 16 => 9156693
  | 17 => 7973238
  | 18 => 11384373
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 6) : ℤ := ik 3378648 4 8 i.val

def Bc (i : Fin 6) : ℤ := ik 9295923 4 8 i.val

def Cc (s : Fin 19) (i : Fin 6) : ℤ := ik (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def gs (i : ℕ) : ℕ := ad 3378648 4 i

def BcN (i : ℕ) : ℕ := ad 9295923 4 i

def CcN (s i : ℕ) : ℕ := ad (CcT s) 4 i

theorem Ac_eq (i : Fin 6) : Ac i = (gs i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 6) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 19) (i : Fin 6) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def aa (v : V) (i : Fin 6) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (aa v 0) (aa v 1)) (aa v 2)) (aa v 3)) (aa v 4)) (aa v 5)

theorem le_F0 (v : V) : aa v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))
theorem le_F1 (v : V) : aa v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F2 (v : V) : aa v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F3 (v : V) : aa v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F4 (v : V) : aa v 4 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F5 (v : V) : aa v 5 ≤ F v := le_max_right _ _

theorem ae (v : V) (i : Fin 6) : aa v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v]

theorem F_le (v : V) (t : ℤ) (h0 : aa v 0 ≤ t) (h1 : aa v 1 ≤ t) (h2 : aa v 2 ≤ t) (h3 : aa v 3 ≤ t) (h4 : aa v 4 ≤ t) (h5 : aa v 5 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5

theorem bd (v : V) (t : ℤ) (h : ∀ i, aa v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)

theorem bu {v : V} {a b : ℤ} (ha : ∃ i, a = aa v i) (hb : ∃ i, b = aa v i) :
    ∃ i, max a b = aa v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem ft (v : V) : ∃ i, F v = aa v i :=
  bu (bu (bu (bu (bu (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 19 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 19 × Fin 19 × ℤ × ℤ) (j : Fin 6) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem du : ∀ e ∈ E, ∀ j : Fin 6, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem bx (e : Fin 19 × Fin 19 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem fo (x y : ℤ) (e : Fin 19 × Fin 19 × ℤ × ℤ) (j : Fin 6) :
    aa (x + e.2.2.1, y + e.2.2.2, e.2.1) j = aa (x, y, e.1) j + dl e j := by
  simp only [aa, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply bd
    intro j
    have hs := (du e he j).1
    have hu := ae (x, y, e.1) j
    rw [fo x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply bd
    intro j
    have hs := (du e he j).2
    have hu := ae (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [fo x y e j] at hu
    omega

theorem fc (v w : V) (hadj : G.Adj v w) (h : ∀ j, aa w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := bd w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem eo {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem fy {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem fl {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts aa a_k ≤ aa b_k + t_k and a bound r ≤ aa i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 19) (a1 b1 a2 b2 a3 b3 i0 : Fin 6) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : aa (x, y, s) a1 ≤ aa (x, y, s) b1 + t1) (h2 : aa (x, y, s) a2 ≤ aa (x, y, s) b2 + t2)
    (h3 : aa (x, y, s) a3 ≤ aa (x, y, s) b3 + t3) (h0 : r ≤ aa (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [aa] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- Certificates of the far facts, the same for every class: for maximal facet i and a facet j not
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 6 + j give the facts aa k1 ≤ aa i,
aa k2 ≤ aa i, 3 ≤ aa i and aa i ≤ aa j + 1 with multipliers m1, m2, m0, mj. -/
def au (i j f : ℕ) : ℕ := ad 0xce419290aa000a5ce41928000000000000000000000000000000339064832a8002133906485ce4191900000000000000000000000ce419188aa000632a80010b3906443000000000000000000000033906441ce419080aa00021ce41908800000000000000000000000000000339064052a8000033906401000000000000000 5 ((i * 6 + j) * 6 + f)

def fd (i j : Fin 6) (f : ℕ) : ℤ := (au i.val j.val f : ℤ)

def fk1 (i j : Fin 6) : Fin 6 := ⟨au i.val j.val 0 % 6, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 6) : Fin 6 := ⟨au i.val j.val 1 % 6, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 6) : ℤ := fd i j 2

def fm2 (i j : Fin 6) : ℤ := fd i j 3

def fm0 (i j : Fin 6) : ℤ := fd i j 4

def fmj (i j : Fin 6) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 6 + j. -/
def ev (p : ℕ) : ℕ := ad 0x94a528c6318c610841ef7bdce739cd6b5ad6318c5ad6b5a94a529294a5084210739ce7318c6294a52108418c63108420842100000 5 p

def iw (p : ℕ) : ℕ := ad 0x6b1287356a41dca4998b39a306a8128b90593ca48bd472460e58e5018a5169c517ad0183c206b08062ca3524824a06139840718a1 5 p

def gl (p : ℕ) : ℕ := ad 0x556595555599055555555554455a5a555555550505 2 p

def gt (p : ℕ) : ℕ := ad 0x655555655559561555555555555515155555555515 2 p

def eb (p j : ℕ) : ℕ := ad 0x998778799977777999987789899877789987987789998778778998877899778998877899997779799977997779899877789987777999877899998778778998987789799977778998987789998778877899799977977799779997998778899877789987877899899877778998997779778998899877789987877899997779999777779997877899987789789987998778899877987789777999899877987789998778789987777999977799999777789987778998977799778998789987998778877899779997987789899877779997899877877899998778789987999777778998987789999777987789789987877899977799998778778998899877 4 (p * 6 + j)

def dlv (p : ℕ) (j : Fin 6) : ℤ := (eb p j.val : ℤ) - 8

theorem ie (p : ℕ) (j : Fin 6) (h : eb p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem fp (p : ℕ) (j : Fin 6) (c : ℕ) (h : eb p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def ca (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩

def cb (i : Fin 6) : Fin 6 := ⟨(i.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def cq (i j : Fin 6) : Prop := j ≠ i ∧ j ≠ ca i ∧ j ≠ cb i

instance : DecidableRel cq := fun i j => by unfold cq; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = gs - 8). -/
def gb (i j : ℕ) : Bool :=
  (au i j 2 * gs (au i j 0 % 6) + au i j 3 * gs (au i j 1 % 6) + au i j 5 * gs i + au i j 4 * 8 ==
      (au i j 2 + au i j 3 + au i j 4) * gs i + au i j 5 * gs j) &&
    (au i j 2 * BcN (au i j 0 % 6) + au i j 3 * BcN (au i j 1 % 6) + au i j 5 * BcN i + au i j 4 * 8 ==
      (au i j 2 + au i j 3 + au i j 4) * BcN i + au i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((au i j 2 + au i j 3 + au i j 4) * CcN s i + au i j 5 * (CcN s j + 1))
    (au i j 2 * CcN s (au i j 0 % 6) + au i j 3 * CcN s (au i j 1 % 6) + au i j 5 * CcN s i +
      au i j 4 * 11)

/-- j is i or a neighbor of i around the growth polygon. -/
def bf (i j : ℕ) : Bool := j == i || j == (i + 1) % 6 || j == (i + 5) % 6

def farOK : Bool := (List.range 6).all fun i => (List.range 6).all fun j => bf i j || gb i j

def fn : Bool :=
  (List.range 19).all fun s => (List.range 6).all fun i => (List.range 6).all fun j => bf i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = gs - 8, dx = gl - 1). -/
def dlOK : Bool :=
  (List.range 84).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = ev p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = iw p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (gl p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (gt p : ℤ)) &&
    (List.range 6).all fun j =>
      eb p j + 1 * gs j + 8 * gl p + 1 * BcN j + 8 * gt p + CcN (ev p) j ==
        gs j * gl p + BcN j * gt p + 16 + CcN (iw p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def cp (s : Fin 19) (i j : Fin 6) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (3 - Cc s i)

/-- Beyond F = 2, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 19) (i j : Fin 6) (hc : cp s i j) (x y : ℤ)
    (h : F (x, y, s) = aa (x, y, s) i) (hF : 2 < F (x, y, s)) :
    aa (x, y, s) j ≤ aa (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 3 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (eo (ae _ _) h) (eo (ae _ _) h) (fl hc') (fy hF h)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def fm (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem fx (d : ℤ) (hd : 0 ≤ d) : ((fm d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold fm
  split_ifs <;> omega

theorem cm (d : ℤ) (hd : 0 ≤ d) (h1 : (fm d).val ≤ 1) : d = (fm d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold fm at *
  split_ifs at * <;> omega

/-- Descent rules beyond F = 2, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 2 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT (s : ℕ) : ℕ :=
  match s with
  | 0 => 0x808080808180808080808180808080808180808080808180808080808180808080808180858080808082809999998081809999998081808080808180808080808180808080808380808080808180808080808180809999998081808080808180808080808180809999998081808080808380808080808380808080808380808080808380808080808380808080808380808080808380808080808380808080808380808080808280808080808280808080808280808080808280808080808280808080808280808080808380809999998081809999998081808080808080808080808080808080808080808080808080808080808080808080808080808080808280808080808280809999998081808080808080808080808080858080808083808080808080808080808080809999998081808080808080808080808080809999998081
  | 1 => 0x808080808580808080808580858080808083808080808580808080808580809999998081808080808580808080808580809999998081808080808480808080808480808080808480808080808480808080808480808080808480858080808082809999998081809999998081808080808480808080808480808080808680808080808480808080808480808080808680808080808480808080808480809999998081808080808680808080808680808080808780808080808680808080808680809999998081808080808680808080808680809999998081808080808780808080808780808080808780808080808780808080808780808080808780808080808780808080808780808080808780808080808580808080808580808080808580808080808580808080808580808080808580808080808780809999998081809999998081
  | 2 => 0x808080808980808080808980808080808980808080808980808080808980808080808980808080808b80808080808b80809999998081808080808980808080808980858080808083808080808980808080808980809999998081808080808980808080808980809999998081808080808880808080808880808080808880808080808880808080808880808080808880858080808082809999998081809999998081808080808880808080808880808080808a80808080808880808080808880809999998081808080808880808080808880809999998081808080808a80808080808a80808080808a80808080808a80808080808a80808080808a80808080808a80808080808a80808080808a80808080808a80808080808b80808080808b80808080808a80808080808b80808080808b80808080808a80809999998081809999998081
  | 3 => 0x808080808f80808080808f80808080808f80808080808f80808080808f80808080808f80808080808f80808080808f80808080808f80808080808d80808080808d80808080808d80808080808d80808080808d80808080808d80808080808f80809999998081809999998081808080808d80808080808d80858080808083808080808d80808080808d80809999998081808080808d80808080808d80809999998081808080808c80808080808c80808080808c80808080808c80808080808c80808080808c80858080808082809999998081809999998081808080808c80808080808c80808080808e80808080808c80808080808c80808080808e80808080808c80808080808c80809999998081808080808e80808080808e80808080808f80808080808e80808080808e80809999998081808080808e80808080808e80809999998081
  | 4 => 0x808080809280808080809280808080809280808080809280808080809280808080809280808080809280808080809280808080809280808080809280808080809380808080809380808080809280808080809380808080809380808080809280809999998081809999998081808080809180808080809180808080809180808080809180808080809180808080809180808080809380808080809380809999998081808080809180808080809180858080808083808080809180808080809180809999998081808080809180808080809180809999998081808080809080808080809080808080809080808080809080808080809080808080809080858080808082809999998081809999998081808080809080808080809080808080809280808080809080808080809080809999998081808080809080808080809080809999998081
  | 5 => 0x808080809580808080809580808080809680808080809580808080809580808080809680808080809580808080809580809999998081808080809680808080809680808080809780808080809680808080809680809999998081808080809680808080809680809999998081808080809780808080809780808080809780808080809780808080809780808080809780808080809780808080809780808080809780808080809480808080809480808080809480808080809480808080809480808080809480808080809780809999998081809999998081808080809480808080809480858080808083808080809480808080809480809999998081808080809480808080809480809999998081808080809580808080809580808080809580808080809580808080809580808080809580858080808082809999998081809999998081
  | 6 => 0x808080809880808080809880808080809880808080809880808080809880808080809880808080809980808080809980809999998081808080809880808080809880808080809b80808080809880808080809880809999998081808080809880808080809880809999998081808080809b80808080809b80808080809b80808080809b80808080809b80808080809b80808080809b80808080809b80808080809b80808080809a80808080809a80808080809a80808080809b80809999998081809999998081808080809b80809999998081809999998081808080809a80808080809a80808080809a80808080809a80808080809a80808080809a80808080809a80808080809a80808080809a80808080809980808080809980808080809980808080809980808080809980808080809980808080809a80809999998081809999998081
  | 7 => 0x808080809c80808080809c80808080809c80808080809d80808080809d80809999998081808080809d80808080809d80809999998081808080809c80808080809c80808080809c80808080809c80808080809c80808080809c80808080809c80808080809c80808080809c80808080809c80808080809f80808080809f80808080809c80808080809f80808080809f80808080809c80809999998081809999998081808080809e80808080809e80808080809e80808080809e80808080809e80808080809e80808080809f80808080809f80809999998081808080809e80808080809e8080808080a080808080809e80808080809e8080808080a080808080809e80808080809e80809999998081808080809d80808080809d80808080809d80808080809d80808080809d80808080809d8080808080a08080808080a080809999998081
  | 8 => 0x80808080a18080808080a18080808080a18080808080a58080808080a58080999999808180808080a58080808080a58080999999808180808080a18080808080a18080808080a18080808080a18080808080a18080808080a18080808080a18080808080a18080808080a18080808080a18080808080a28080808080a28080808080a18080808080a28080808080a28080808080a18080999999808180999999808180808080a28080808080a28080808080a48080808080a28080808080a28080808080a48080808080a28080808080a28080999999808180808080a38080808080a38080808080a38080808080a38080808080a38080808080a38080808080a48080808080a48080999999808180808080a38080808080a38080808080a58080808080a38080808080a38080808080a58080808080a38080808080a380809999998081
  | 9 => 0x80808080a88080808080a88080808080a88080808080a88080808080a88080808080a88080808080a88080808080a88080808080a88080808080a78080808080a78080808080a78080808080a78080808080a78080808080a78080808080a88080999999808180999999808180808080a68080808080a68080808080a68080808080a68080808080a68080808080a68080808080a78080808080a78080999999808180808080a68080808080a68080808080a98080808080a68080808080a68080999999808180808080a68080808080a68080999999808180808080a98080808080a98080808080a98080808080a98080808080a98080808080a98080808080a98080808080a98080808080a98080808080a88080808080a88080808080a88080808080a98080999999808180999999808180808080a980809999998081809999998081
  | 10 => 0x80808080ac8080808080ac8080808080ae8080808080ac8080808080ac8080808080ae8080808080ac8080808080ac8080999999808180808080ab8080808080ab8080808080ab8080808080ab8080808080ab8080808080ab8080808080ae8080808080ae8080999999808180808080aa8080808080aa8080808080aa8080808080ab8080808080ab8080999999808180808080ab8080808080ab8080999999808180808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080aa8080808080ad8080808080ad8080808080aa8080808080ad8080808080ad8080808080aa8080999999808180999999808180808080ac8080808080ac8080808080ac8080808080ac8080808080ac8080808080ac8080808080ad8080808080ad80809999998081
  | 11 => 0x80808080b08080808080b08080808080b08080808080b08080808080b08080808080b08080808080b38080808080b38080999999808180808080b08080808080b08080808080b28080808080b08080808080b08080808080b28080808080b08080808080b08080999999808180808080af8080808080af8080808080af8080808080b28080808080b28080999999808180808080b28080808080b28080999999808180808080af8080808080af8080808080af8080808080af8080808080af8080808080af8080808080af8080808080af8080808080af8080808080af8080808080b18080808080b18080808080af8080808080b18080808080b18080808080af8080999999808180999999808180808080b18080808080b18080808080b38080808080b18080808080b18080808080b38080808080b18080808080b180809999998081
  | 12 => 0x80808080b68080808080b68080808080b68080808080b68080808080b68080808080b68080808080b68080808080b68080808080b68080808080b68080808080b78080808080b78080808080b68080999999808180999999808180808080b68080999999808180999999808180808080b78080808080b78080808080b78080808080b78080808080b78080808080b78080808080b78080808080b78080808080b78080808080b58080808080b58080808080b58080808080b58080808080b58080808080b58080808080b78080999999808180999999808180808080b48080808080b48080808080b48080808080b48080808080b48080808080b48080808080b58080808080b58080999999808180808080b48080808080b48080808080b68080808080b48080808080b48080999999808180808080b48080808080b480809999998081
  | 13 => 0x80808080b88080808080bc8080808080bc8080808080b88080808080bc8080808080bc8080808080b88080999999808180999999808180808080b98080808080b98080808080b98080808080b98080808080b98080808080b98080808080bc8080808080bc8080999999808180808080b98080808080b98080808080bb8080808080b98080808080b98080808080bb8080808080b98080808080b98080999999808180808080ba8080808080ba8080808080ba8080808080ba8080808080ba8080808080ba8080808080bb8080808080bb8080999999808180808080b88080808080b88080808080b88080808080ba8080808080ba8080999999808180808080ba8080808080ba8080999999808180808080b88080808080b88080808080b88080808080b88080808080b88080808080b88080808080b88080808080b88080808080b880
  | 14 => 0x80808080bd8080808080bf8080808080bf8080808080bd8080808080bf8080808080bf8080808080bd8080999999808180999999808180808080bf8080808080bf8080808080c18080808080bf8080808080bf8080808080c18080808080bf8080808080bf8080999999808180808080be8080808080be8080808080be8080808080be8080808080be8080808080be8080808080c18080808080c18080999999808180808080be8080808080be8080808080c08080808080be8080808080be8080808080c08080808080be8080808080be8080999999808180808080bd8080808080bd8080808080bd8080808080c08080808080c08080999999808180808080c08080808080c08080999999808180808080bd8080808080bd8080808080bd8080808080bd8080808080bd8080808080bd8080808080bd8080808080bd8080808080bd80
  | 15 => 0x80808080c28080808080c28080808080c28080808080c38080808080c38080999999808180808080c38080808080c38080999999808180808080c28080808080c28080808080c28080808080c28080808080c28080808080c28080808080c28080808080c28080808080c28080808080c28080808080c58080808080c58080808080c28080999999808180999999808180808080c28080999999808180999999808180808080c58080808080c58080808080c58080808080c58080808080c58080808080c58080808080c58080808080c58080808080c58080808080c48080808080c48080808080c48080808080c48080808080c48080808080c48080808080c58080999999808180999999808180808080c38080808080c38080808080c38080808080c38080808080c38080808080c38080808080c48080808080c480809999998081
  | 16 => 0x80808080c68080808080c98080808080c98080808080c68080808080c98080808080c98080808080c68080999999808180999999808180808080c88080808080c88080808080c88080808080c88080808080c88080808080c88080808080c98080808080c98080999999808180808080c78080808080c78080808080c78080808080c88080808080c88080999999808180808080c88080808080c88080999999808180808080c78080808080c78080808080c78080808080c78080808080c78080808080c78080808080c78080808080c78080808080c78080808080c68080808080c68080808080c68080808080c78080999999808180999999808180808080c78080999999808180999999808180808080c68080808080c68080808080c68080808080c68080808080c68080808080c68080808080c68080808080c68080808080c680
  | 17 => 0x80808080cb8080808080cb8080808080cb8080808080cb8080808080cb8080808080cb8080808080ce8080808080ce8080999999808180808080ca8080808080ca8080808080ca8080808080ca8080808080ca8080808080ca8080808080cb8080808080cb8080999999808180808080ca8080808080ca8080808080cd8080808080ca8080808080ca8080808080cd8080808080ca8080808080ca8080999999808180808080cc8080808080cc8080808080cc8080808080cc8080808080cc8080808080cc8080808080cd8080808080cd8080999999808180808080cc8080808080cc8080808080cf8080808080cc8080808080cc8080808080cf8080808080cc8080808080cc8080999999808180808080ce8080808080ce8080808080ce8080808080ce8080808080ce8080808080ce8080808080cf8080808080cf80809999998081
  | 18 => 0x80808080d18080808080d18080808080d18080808080d28080999999808180999999808180808080d28080999999808180999999808180808080d18080808080d18080808080d18080808080d18080808080d18080808080d18080808080d18080808080d18080808080d18080808080d08080808080d08080808080d08080808080d08080808080d08080808080d08080808080d18080999999808180999999808180808080d08080808080d08080808080d38080808080d08080808080d08080808080d38080808080d08080808080d08080999999808180808080d28080808080d28080808080d28080808080d38080808080d38080999999808180808080d38080808080d38080999999808180808080d28080808080d28080808080d28080808080d28080808080d28080808080d28080808080d28080808080d28080808080d280
  | _ => 0

def rd (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  ik (ruleT s.val) 8 128 (((i.val * 3 + c1.val) * 3 + c2.val) * 6 + f)

def rk (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ge (s : Fin 19) (i : Fin 6) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 84 ∧ ev (re s i c1 c2) = s.val ∧ eb (re s i c1 c2) i.val + 1 ≤ 8 ∧
      eb (re s i c1 c2) (ca i).val + 1 ≤ c1.val + 8 ∧ eb (re s i c1 c2) (cb i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (ca i)) + r2 s i c1 c2 * (Ac i - Ac (cb i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (ca i)) + r2 s i c1 c2 * (Bc i - Bc (cb i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (ca i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (cb i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 2)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (ca i) ∧ rg s i c1 c2 ∣ Bc i - Bc (ca i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (ca i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (cb i) ∧ rg s i c1 c2 ∣ Bc i - Bc (cb i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (cb i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules. -/
theorem ah : farOK = true ∧ fn = true ∧ dlOK = true ∧ (∀ s i c1 c2, ge s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem gi (s : Fin 19) (i j : Fin 6) (hij : cq i j) : cp s i j := by
  have hn : bf i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 6 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 5) % 6 := fun h => h3 (Fin.ext h)
    simp only [bf, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := ah.1
  have hc := ah.2.1
  unfold farOK at hxy
  unfold fn at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [gb, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [farCN, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [cp, fm1, fm2, fmj, fm0, fd, Ac_eq, Bc_eq, Cc_eq, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem iv (p : ℕ) (hp : p < 84) :
    ev p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := ah.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (gl p : ℤ) - 1 := by omega
  have ey : dy = (gt p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem gh (p : ℕ) (hp : p < 84) :
    (E.getD p (0, 0, 0, 0)).1.val = ev p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = iw p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (gl p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (gt p : ℤ) := by
  have h := ah.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem cw (x y : ℤ) (s : Fin 19) (i : Fin 6) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (ca i)) + u2 * (Ac i - Ac (cb i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (ca i)) + u2 * (Bc i - Bc (cb i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (ca i))) + u2 * (c2 - (Cc s i - Cc s (cb i))) + u0 * Cc s i ≤ u0 * 2)
    (e1 : aa (x, y, s) i - aa (x, y, s) (ca i) = c1) (e2 : aa (x, y, s) i - aa (x, y, s) (cb i) = c2)
    (hF : 2 < aa (x, y, s) i) : False := by
  have m1 : u1 * (aa (x, y, s) i - aa (x, y, s) (ca i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (aa (x, y, s) i - aa (x, y, s) (cb i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (ca i)) + u2 * (Ac i - Ac (cb i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (ca i)) + u2 * (Bc i - Bc (cb i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [aa] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem bw (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 2 every vertex has a neighbor where F is one less. -/
theorem gj (s : Fin 19) (i : Fin 6) (x y : ℤ) (h : F (x, y, s) = aa (x, y, s) i)
    (hF : 2 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ aa (x, y, s) i - aa (x, y, s) (ca i) := by have := ae (x, y, s) (ca i); omega
  have p2 : 0 ≤ aa (x, y, s) i - aa (x, y, s) (cb i) := by have := ae (x, y, s) (cb i); omega
  have hv := ah.2.2.2 s i (fm (aa (x, y, s) i - aa (x, y, s) (ca i)))
    (fm (aa (x, y, s) i - aa (x, y, s) (cb i)))
  have q1 := fx _ p1
  have q2 := fx _ p2
  unfold ge at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    have hdi := ie _ _ hdi
    have hdn := fp _ _ _ hdn
    have hdp := fp _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := iv _ hlen
    have hmem : E.getD (re s i (fm (aa (x, y, s) i - aa (x, y, s) (ca i)))
        (fm (aa (x, y, s) i - aa (x, y, s) (cb i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize E.getD (re s i (fm (aa (x, y, s) i - aa (x, y, s) (ca i)))
        (fm (aa (x, y, s) i - aa (x, y, s) (cb i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := bx e hmem x y
    rw [hs] at ha
    refine ⟨_, ha, fc _ _ ha (fun j => ?_)⟩
    have hsh := fo x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (du e hmem j).1
    have hj := ae (x, y, s) j
    by_cases hji : j = i
    · subst hji
      omega
    by_cases hjn : j = ca i
    · subst hjn
      omega
    by_cases hjp : j = cb i
    · subst hjp
      omega
    have hna : cq i j := ⟨hji, hjn, hjp⟩
    have := far s i j (gi s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 2
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (cw x y s i _ _ _ _ _ hu0 ha hb hc (cm _ p1 hc1) (cm _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := cm _ p1 hc1
    generalize fm (aa (x, y, s) i - aa (x, y, s) (ca i)) = c at e1 ha hb hc
    simp only [aa] at e1
    exact (bw x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := cm _ p2 hc2
    generalize fm (aa (x, y, s) i - aa (x, y, s) (cb i)) = c at e2 ha hb hc
    simp only [aa] at e2
    exact (bw x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem fr (v : V) (hF : 2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := ft (x, y, s)
  exact gj s i x y hi hF

/-- Three bounds aa a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem ag (x y : ℤ) (s : Fin 19) (a1 a2 a3 : Fin 6) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : aa (x, y, s) a1 ≤ t) (h2 : aa (x, y, s) a2 ≤ t) (h3 : aa (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [aa] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

theorem box_c0 : ∀ s : Fin 19, 0 < 1 * (Cc s 5 - 2) + 0 * (Cc s 0 - 2) + 0 * (Cc s 0 - 2) + 5 * 2 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 19, 0 < 1 * (Cc s 2 - 2) + 0 * (Cc s 0 - 2) + 0 * (Cc s 0 - 2) + 5 * 2 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 19, 0 < 5 * (Cc s 1 - 2) + 5 * (Cc s 5 - 2) + 0 * (Cc s 0 - 2) + 25 * 2 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 19, 0 < 1 * (Cc s 3 - 2) + 0 * (Cc s 0 - 2) + 0 * (Cc s 0 - 2) + 5 * 2 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 19, 0 < 5 * (Cc s 2 - (-1)) + 5 * (Cc s 5 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 2 lies in the cells |x| ≤ 1, |y| ≤ 1 (one certificate per
direction for all classes). -/
theorem ga (x y : ℤ) (s : Fin 19) (hF : F (x, y, s) ≤ 2) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (ae (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact ag x y s 5 0 0 2 1 0 0 1 0 2 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact ag x y s 2 0 0 2 1 0 0 (-1) 0 2 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact ag x y s 1 5 0 2 5 5 0 0 1 2 25 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact ag x y s 3 0 0 2 1 0 0 0 (-1) 2 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem af (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (ae (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact ag x y s 2 5 0 (-1) 5 5 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 1, b - 1) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def av (a b s : ℕ) : ℕ := 0x1100000000000181000000000000000000000000000000000000000000000000000000000000000000002500000003664ac0003e68b120000000a402300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (7 * ((a * 3 + b) * 19 + s)) % 2 ^ 7

/-- The near box in natural numbers: at the cell (a - 1, b - 1) and class s, potential i plus
8 + 5 a + 5 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 6) : ℕ :=
  ad 23205 4 i.val * a + ad 5940480 4 i.val * b + ad 0x1ed3046a624a43adab30caa6a0634358a310ca838c0129c9108ee6a4833b1aa28ccb730a222e0d2806b62084431871112e7a841339ca188cd72c822b1ec2048c830602360b100ae 5 (s * 6 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)

theorem ij : ∀ s : Fin 19, ∀ i : Fin 6, (ad 23205 4 i.val : ℤ) = Ac i + 5 ∧
    (ad 5940480 4 i.val : ℤ) = Bc i + 5 ∧
    (ad 0x1ed3046a624a43adab30caa6a0634358a310ca838c0129c9108ee6a4833b1aa28ccb730a222e0d2806b62084431871112e7a841339ca188cd72c822b1ec2048c830602360b100ae 5 (s.val * 6 + i.val) : ℤ) = Cc s i - Ac i * 1 - Bc i * 1 + 8 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 19) (i : Fin 6) :
    (fnt a b s.val i : ℤ) = aa ((a : ℤ) - 1, (b : ℤ) - 1, s) i + (8 + 5 * a + 5 * b) := by
  obtain ⟨h1, h2, h3⟩ := ij s i
  simp only [fnt, aa]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 19) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 1, (b : ℤ) - 1, s) + (8 + 5 * a + 5 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 2, other than v0, has a neighbor where F is one less:
the edge at position av (FN of the neighbor + 1 + (5 + 5) 1 = FN + 5 dx' + 5 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def gk : Bool :=
  (List.range 3).all fun a => (List.range 3).all fun b => (List.range 19).all fun s =>
    Nat.blt (10 + 5 * a + 5 * b) (FN a b s) || (a == 1 && b == 1 && s == 15) ||
      (Nat.blt (av a b s) 84 && ev (av a b s) == s && Nat.ble 1 (a + gl (av a b s)) &&
        Nat.ble 1 (b + gt (av a b s)) &&
        FN (a + gl (av a b s) - 1) (b + gt (av a b s) - 1) (iw (av a b s)) + 1 + 10 ==
          FN a b s + 5 * gl (av a b s) + 5 * gt (av a b s))

theorem ez : gk = true := by
  decide +kernel

theorem ff (v : V) (hF : F v ≤ 2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := ga x y s hF
  have h := ez
  unfold gk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 1).toNat (by omega) (y + 1).toNat (by omega) s.val s.isLt
  have ex : (((x + 1).toNat : ℕ) : ℤ) - 1 = x := by omega
  have ey : (((y + 1).toNat : ℕ) : ℤ) - 1 = y := by omega
  generalize (x + 1).toNat = a at h' ex
  generalize (y + 1).toNat = b at h' ey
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
    have hs0 : s = 15 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := gh _ hlen
    have he : E.getD (av a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize E.getD (av a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := bx _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + gl (av a b s.val) - 1) (b + gt (av a b s.val) - 1) s2
    have cw1 : (((a + gl (av a b s.val) - 1 : ℕ) : ℤ)) - 1 = x + dx := by omega
    have cw2 : (((b + gt (av a b s.val) - 1 : ℕ) : ℤ)) - 1 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 2
  · exact ff v hF hv
  · exact fr v (by omega)

theorem ap {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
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
theorem ek (v : V) : G.dist v0 v = (F v).toNat := by
  apply ap G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := af w
    have := af u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := af w
    show (F w).toNat + 1 = (F v).toNat
    omega


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = cl s i n, and only when gc i divides
n - Cc s i. That line is ds s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`cu`). The previous facet bounds u from above, the next one
from below, and for n ≥ 2 the other facets lie below by Farkas certificates (`di`,
`db`). So each piece is an interval of integers (`dc`), the sphere size is a sum of floor
quotients (`dj`), and shifting n by 5 moves every quotient by an integer (`aq`,
`el`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`ay`,
`ar`, `bz`), on tables packed into natural numbers (`ab`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ab (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def ay (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem ac (n : ℕ) (f : ℕ → Bool) : ay n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && ay n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def ar (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem bc (n : ℕ) (f : ℕ → ℕ) : ar n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (ar n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def bz (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem ce (n : ℕ) (f : ℕ → ℕ) : bz (n + 1) f = max (f n) (bz n f) := by
  show cond (Nat.ble (f n) (bz n f)) (bz n f) (f n) = _
  cases hb : Nat.ble (f n) (bz n f)
  · have h : ¬ f n ≤ bz n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem im (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : bz n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [ce]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem ig (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ bz n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [ce]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def ho (a w : ℕ) (f : ℕ → Bool) : Bool := ay w fun t => f (Nat.add a t)

theorem bq (a w : ℕ) (f : ℕ → Bool) (h : ho a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (ac _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := ad 3378648 4 i

def BW (i : ℕ) : ℕ := ad 9295923 4 i

def CW (s i : ℕ) : ℕ := ad (CcT s) 4 i

theorem A_W (i : Fin 6) : Ac i = (AW i.val : ℤ) - 8 := rfl

theorem B_W (i : Fin 6) : Bc i = (BW i.val : ℤ) - 8 := rfl

theorem C_W (s : Fin 19) (i : Fin 6) : Cc s i = (CW s.val i.val : ℤ) - 8 := rfl

def dt (k : ℕ) : ℕ := ab 187245 3 k

def gcN (k : ℕ) : ℤ := (dt k : ℤ)

def gc (i : Fin 6) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ab 105 2 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 1

def Ap (i : Fin 6) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ab 1680 2 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 1

def Bp (i : Fin 6) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ab 357 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 6) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ab 1680 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 6) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 6, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem ct : ∀ i : Fin 6, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 6) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 6) : ℤ := Ac j * al i + Bc j * be i

def io : PLift (∀ i : Fin 6, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem bt : ∀ i : Fin 6, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := io.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def ds (s : Fin 19) (i : Fin 6) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem cu (s : Fin 19) (i j : Fin 6) (c u : ℤ) :
    aa (ds s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [aa, ds, ka, Dm]
  ring

theorem gy (v : V) (i : Fin 6) :
    v = ds v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (ct i).2.2.2
  simp only [ds, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem em (v : V) (i : Fin 6) : aa v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := ct i
  simp only [aa]
  rw [h1, h2]
  ring

theorem gu (s : Fin 19) (i : Fin 6) (c : ℤ) : Function.Injective (ds s i c) := by
  intro u u' h
  simp only [ds, Prod.mk.injEq] at h
  have hb := (ct i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem ai (v : V) : ∃ k : Fin 6, aa v k = F v := by
  by_contra hne
  have h : ∀ k, aa v k ≤ F v - 1 := fun k => by
    have h1 := ae v k
    have h2 : aa v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 6 := Fin.find (fun k => aa v k = F v) (ai v)

theorem ep (v : V) : aa v (fi v) = F v ∧ ∀ j, j < fi v → aa v j < F v :=
  ⟨Fin.find_spec (ai v), fun j hj =>
    lt_of_le_of_ne (ae v j) (Fin.find_min (ai v) hj)⟩

theorem fi_iff (v : V) (i : Fin 6) : fi v = i ↔ aa v i = F v ∧ ∀ j, j < i → aa v j < F v := by
  constructor
  · rintro rfl
    exact ep v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := ep v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem bj (v : V) (i : Fin 6) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (aa v i = n ∧ ∀ j, aa v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := ae v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, aa v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (bd v n h3) (h1 ▸ ae v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def bm (i : ℕ) : ℕ := Nat.mod (Nat.add i 5) 6

def bl (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 6

def ehV (k : ℕ) : ℕ := ab 62 1 k

def ekV (k : ℕ) : ℕ := ab 32 1 k

def fe : PLift (∀ i : Fin 6, (i - 1).val = bm i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem bb : ∀ i : Fin 6, (i - 1).val = bm i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fe.down

def fh : PLift (∀ i : Fin 6, (i + 1).val = bl i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem bg : ∀ i : Fin 6, (i + 1).val = bl i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fh.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (2 ≤ pot_i) is a contradiction, for every class. -/

def ei (k : ℕ) : ℕ := ab 12961193488 1 k

def ec (k : ℕ) : ℕ := ab 0x14001801100180010 2 k

def dn (k : ℕ) : ℕ := ab 15159205404 1 k

def dm (k : ℕ) : ℕ := ab 0x54019005901500190 2 k

def cf1 (i j : Fin 6) : ℤ := (ei (j.val + 6 * i.val) : ℤ)

def cf2 (i j : Fin 6) : ℤ := (ec (j.val + 6 * i.val) : ℤ)

def cf3 (i j : Fin 6) : ℤ := (dn (j.val + 6 * i.val) : ℤ)

def cf0 (i j : Fin 6) : ℤ := (dm (j.val + 6 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def fq (i j : Fin 6) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def er (s : Fin 19) (i j : Fin 6) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (2 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def bf (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (bl i) || Nat.beq j (bm i)

/-- fq in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def gg (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (ei (Nat.add j (Nat.mul 6 i))) (AW (bm i))) (Nat.mul (ec (Nat.add j (Nat.mul 6 i))) (AW (bl i)))) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (AW i))) (Nat.mul (dm (Nat.add j (Nat.mul 6 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (ei (Nat.add j (Nat.mul 6 i))) (ec (Nat.add j (Nat.mul 6 i)))) (dm (Nat.add j (Nat.mul 6 i)))) (AW i)) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (ei (Nat.add j (Nat.mul 6 i))) (BW (bm i))) (Nat.mul (ec (Nat.add j (Nat.mul 6 i))) (BW (bl i)))) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (BW i))) (Nat.mul (dm (Nat.add j (Nat.mul 6 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (ei (Nat.add j (Nat.mul 6 i))) (ec (Nat.add j (Nat.mul 6 i)))) (dm (Nat.add j (Nat.mul 6 i)))) (BW i)) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (BW j)))

/-- er in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def gd (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (ei (Nat.add j (Nat.mul 6 i))) (ec (Nat.add j (Nat.mul 6 i)))) (dm (Nat.add j (Nat.mul 6 i)))) (CW s i)) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (ei (Nat.add j (Nat.mul 6 i))) (Nat.add (CW s (bm i)) (ehV i))) (Nat.mul (ec (Nat.add j (Nat.mul 6 i))) (Nat.add (CW s (bl i)) (ekV i)))) (Nat.mul (dn (Nat.add j (Nat.mul 6 i))) (CW s i))) (Nat.mul (dm (Nat.add j (Nat.mul 6 i))) 10))

def certGK : PLift ((ay 6 fun i => ay 6 fun j => bf i j || gg i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := ay 6 fun i => ay 6 fun j => bf i j || gd s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def gw : PLift (ho 0 19 certS = true) :=
  ⟨by decide +kernel⟩

theorem gx (s : ℕ) (hs : s < 19) : certS s = true := by
  exact bq _ _ _ gw.down s (by omega) (by omega)

theorem cs (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem bv (i j : Fin 6) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    bf i.val j.val = false := by
  obtain ⟨a1, -⟩ := bb i
  obtain ⟨b1, -⟩ := bg i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ bl i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ bm i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [bf, cs _ _ n1, cs _ _ n2, cs _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem di (i j : Fin 6) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : fq i j := by
  obtain ⟨a1, -⟩ := bb i
  obtain ⟨b1, -⟩ := bg i
  have hk := (ac _ _).1 ((ac _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [bv i j e1 e2 e3, Bool.false_or] at hk
  simp only [gg, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [fq, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem db (s : Fin 19) (i j : Fin 6) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    er s i j := by
  obtain ⟨a1, a2⟩ := bb i
  obtain ⟨b1, b2⟩ := bg i
  have hk := (ac _ _).1 ((ac _ _).1 (gx s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [bv i j e1 e2 e3, Bool.false_or] at hk
  simp only [gd, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [er, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem iz (v : V) (h i k j : Fin 6) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : aa v h ≤ aa v i - e1) (f2 : aa v k ≤ aa v i - e2) (f3 : aa v i ≤ aa v j)
    (f0 : r ≤ aa v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show aa v h - aa v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show aa v k - aa v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show aa v i - aa v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - aa v i ≤ 0 by linarith)
  have e : l1 * (aa v h - aa v i + e1) + l2 * (aa v k - aa v i + e2) +
      l3 * (aa v i - aa v j) + l0 * (r - aa v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [aa]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def cl (s : Fin 19) (i : Fin 6) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem il (s : Fin 19) (i : Fin 6) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * cl s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 19) (i j : Fin 6) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * cl s i n - Cc s j

def hi (s : Fin 19) (i : Fin 6) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 19) (i : Fin 6) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem ak (s : Fin 19) (i j : Fin 6) (n u : ℤ) :
    aa (ds s i (cl s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [cu, Rb]
  constructor <;> intro h <;> linarith

theorem ch (s : Fin 19) (i : Fin 6) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (bt i).1, mul_comm]

theorem ci (s : Fin 19) (i : Fin 6) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(bt i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem hz (i : Fin 6) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := ct i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem gz (i : Fin 6) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := ct i
  rw [Dm, h1, h2]
  ring

theorem az (s : Fin 19) (i : Fin 6) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    aa (ds s i (cl s i n) u) i = n := by
  rw [cu, hz, gz, il s i n hd]
  ring

/-- From n = 2 on, the points of the interval [lo, hi] are the piece. -/
theorem es (s : Fin 19) (i : Fin 6) (n u : ℤ) (hn : 2 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, aa (ds s i (cl s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := az s i n u hd
  have hh := (ak s i (i - 1) n u).2 ((ch s i n u).1 h2)
  have hk := (ak s i (i + 1) n u).2 ((ci s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := di i j e1 e2 e3
  have cc := db s i j e1 e2 e3
  simp only [er] at cc
  by_contra hne
  have f3 : aa (ds s i (cl s i n) u) i ≤ aa (ds s i (cl s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact iz (ds s i (cl s i n) u) (i - 1) i (i + 1) j _ _ 2 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-6, 6]: a natural-number check. -/
def cbK : PLift ((ay 19 fun s => ay 6 fun i => Nat.ble (CW s i) 14 && Nat.ble 8 (Nat.add (CW s i) 6)) = true) :=
  ⟨by decide +kernel⟩

theorem am (s : Fin 19) (j : Fin 6) : -6 ≤ Cc s j ∧ Cc s j ≤ 6 := by
  have h := (ac _ _).1 ((ac _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ
    (Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def eh : PLift (1 * Ac 2 + 0 * Ac 2 = 5 ∧ 1 * Bc 2 + 0 * Bc 2 = 0 ∧
    1 * Ac 5 + 0 * Ac 5 = (-5) ∧ 1 * Bc 5 + 0 * Bc 5 = 0 ∧
    1 * Ac 3 + 0 * Ac 3 = 0 ∧ 1 * Bc 3 + 0 * Bc 3 = 5 ∧
    1 * Ac 0 + 0 * Ac 0 = 0 ∧ 1 * Bc 0 + 0 * Bc 0 = (-5)) :=
  ⟨by decide +kernel⟩

theorem fk : 1 * Ac 2 + 0 * Ac 2 = 5 ∧ 1 * Bc 2 + 0 * Bc 2 = 0 ∧
    1 * Ac 5 + 0 * Ac 5 = (-5) ∧ 1 * Bc 5 + 0 * Bc 5 = 0 ∧
    1 * Ac 3 + 0 * Ac 3 = 0 ∧ 1 * Bc 3 + 0 * Bc 3 = 5 ∧
    1 * Ac 0 + 0 * Ac 0 = 0 ∧ 1 * Bc 0 + 0 * Bc 0 = (-5) := eh.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem cz (x y : ℤ) (s : Fin 19) :
    5 * x ≤ 1 * F (x, y, s) + 6 ∧
    5 * (-x) ≤ 1 * F (x, y, s) + 6 ∧
    5 * y ≤ 1 * F (x, y, s) + 6 ∧
    5 * (-y) ≤ 1 * F (x, y, s) + 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := fk
  have e0 : 1 * aa (x, y, s) 2 + 0 * aa (x, y, s) 2 =
      5 * x + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [aa]; linear_combination x * p1 + y * p2
  have q0 := ae (x, y, s) 2
  have r0 := ae (x, y, s) 2
  have k0 := am s 2
  have l0 := am s 2
  have e1 : 1 * aa (x, y, s) 5 + 0 * aa (x, y, s) 5 =
      5 * (-x) + 1 * Cc s 5 + 0 * Cc s 5 := by
    simp only [aa]; linear_combination x * p3 + y * p4
  have q1 := ae (x, y, s) 5
  have r1 := ae (x, y, s) 5
  have k1 := am s 5
  have l1 := am s 5
  have e2 : 1 * aa (x, y, s) 3 + 0 * aa (x, y, s) 3 =
      5 * y + 1 * Cc s 3 + 0 * Cc s 3 := by
    simp only [aa]; linear_combination x * p5 + y * p6
  have q2 := ae (x, y, s) 3
  have r2 := ae (x, y, s) 3
  have k2 := am s 3
  have l2 := am s 3
  have e3 : 1 * aa (x, y, s) 0 + 0 * aa (x, y, s) 0 =
      5 * (-y) + 1 * Cc s 0 + 0 * Cc s 0 := by
    simp only [aa]; linear_combination x * p7 + y * p8
  have q3 := ae (x, y, s) 0
  have r3 := ae (x, y, s) 0
  have k3 := am s 0
  have l3 := am s 0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem gq (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := cz x y s
  have h0 := af (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 19) (i : Fin 6) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem dc (s : Fin 19) (i : Fin 6) (n : ℤ) (hn : 2 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (ds s i (cl s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (bj v i n).1 hv
      have hl : cl s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [cl, ← h1, em, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (ct i).2.2.1)]
      have hv' := gy v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [ci, ← ak, ← hv']
        exact h2 (i + 1)
      · rw [ch, ← ak, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := es s i n u hn hd h1 h2
      have hv := (bj (ds s i (cl s i n) u) i n).2 ⟨az s i n u hd, hp⟩
      exact ⟨gq _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (bj v i n).1 hv
    apply hd
    rw [← hs, ← h1, em, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def aw (s : Fin 19) (i : Fin 6) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem ef (s : Fin 19) (i : Fin 6) (n : ℤ) (hn : 2 ≤ n) :
    (PF s i n).card = (aw s i n).toNat := by
  rw [dc s i n hn, aw]
  split_ifs
  · rw [Finset.card_image_of_injective _ (gu s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem dg (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨gq v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem dw (n : ℤ) : cnt n = ∑ p : Fin 19 × Fin 6, (PF p.1 p.2 n).card := by
  rw [dg, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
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
def S (n : ℤ) : ℤ := ∑ p : Fin 19 × Fin 6, aw p.1 p.2 n

/-! Shifting n by 5 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def gr (k : ℕ) : ℕ := ab 63 1 k

def LqN (k : ℕ) : ℤ := (gr k : ℤ)

def Lq (i : Fin 6) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ab 9 1 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ)

def mh (i : Fin 6) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ab 54 1 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ)

def mk (i : Fin 6) : ℤ := mkN i.val

def ew : PLift (∀ i : Fin 6, (5 : ℤ) = gc i * Lq i ∧ 5 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 5 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem br : ∀ i : Fin 6, (5 : ℤ) = gc i * Lq i ∧ 5 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 5 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := ew.down

theorem aq (s : Fin 19) (i : Fin 6) (n : ℤ) :
    aw s i (n + 5) = aw s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := br i
  have hg := (ct i).2.2.1
  have hx : n + 5 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 5 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : cl s i (n + 5) = cl s i n + Lq i := by
    rw [cl, cl, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 5) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 5) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [aw, aw, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (bt i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(bt i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 19 × Fin 6, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem el (n : ℤ) : S (n + 5) = S n + Gs n := by
  simp only [S, Gs, aq, Finset.sum_add_distrib]

theorem dd (x q : ℤ) : Gs (x + 5 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 5 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (br r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 2 + r with r < 5: the level is QQ - 1 + bn with bn = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
iu, ia (`ao`, `bh`). -/

def fz (k : ℕ) : ℕ := ab 2565 3 k

def ee (k : ℕ) : ℕ := ab 0 1 k

def fs (k : ℕ) : ℕ := ab 184680 3 k

def eg (k : ℕ) : ℕ := ab 0 1 k

def iy (k : ℕ) : ℕ := ab 187245 3 k

def ip (k : ℕ) : ℕ := ab 187245 3 k

def ix (k : ℕ) : ℕ := ab 63 1 k

def uh (i : Fin 6) : ℤ := (fz i.val : ℤ) - ee i.val

def uk (i : Fin 6) : ℤ := (fs i.val : ℤ) - eg i.val

def dh (i : Fin 6) : ℤ := iy i.val

def dk (i : Fin 6) : ℤ := ip i.val

def dr : PLift (∀ i : Fin 6, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (ix i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem bi : ∀ i : Fin 6, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (ix i.val : ℤ) = mh i + mk i := dr.down

def PP (s i : ℕ) : ℕ := ab 0x29106417148804924988608606096d944a6d00a42c33220146894db64901c8484e230b0c330b8d02a4601 3 (Nat.add i (Nat.mul 6 s))

def QQ (s i : ℕ) : ℕ := ab 0x41a55541a55551602a555555555459069555555555555459459069069 2 (Nat.add i (Nat.mul 6 s))

def AH (s i : ℕ) : ℕ := ab 0x98904c110c4a292480b2832823219107009142632524928486e00245228843190144494d244a6d00a3303 3 (Nat.add i (Nat.mul 6 s))

def AK (s i : ℕ) : ℕ := ab 0x2361208c71309080000b2d40d44e060204480a0d84da4a241b8489100800140c172229b69249b44a9082ec 3 (Nat.add i (Nat.mul 6 s))

def WH (s i : ℕ) : ℕ := ab 0x2ac7afb88eecf38e3e3e9e38e38e7 1 (Nat.add i (Nat.mul 6 s))

def WK (s i : ℕ) : ℕ := ab 0x1c1d48077281867388e030e71ce38 1 (Nat.add i (Nat.mul 6 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def en : Bool :=
  ay 19 fun s => ay 6 fun i =>
    Nat.blt (PP s i) (dt i) &&
    Nat.beq (Nat.add 10 (dt i)) (Nat.add (Nat.add (Nat.mul (dt i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (ee i) (QQ s i))) (fz i)) (CW s (bm i))) (ehV i)) (Nat.mul (ee i) (gr i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (fz i) (QQ s i)) (ee i)) (CW s i)) (Nat.mul (iy i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (eg i) (QQ s i))) (fs i)) (CW s (bl i))) (ekV i)) (Nat.mul (eg i) (gr i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (fs i) (QQ s i)) (eg i)) (CW s i)) (Nat.mul (ip i) (WK s i)))

def de : PLift (en = true) :=
  ⟨by decide +kernel⟩

theorem dq : en = true := de.down

theorem ao (s : Fin 19) (i : Fin 6) :
    PP s.val i.val < dt i.val ∧
    (2 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 1) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 1) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (ee i.val : ℤ) * gr i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 1) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (eg i.val : ℤ) * gr i.val := by
  have h := (ac _ _).1 ((ac _ _).1 dq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := bb i
  obtain ⟨b1, b2⟩ := bg i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((dt i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (fz i.val : ℤ) - ee i.val from rfl,
      show dh i = ((iy i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (fs i.val : ℤ) - eg i.val from rfl,
      show dk i = ((ip i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 2 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def bn (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (dt i)

def ba (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (dt i)) 0

def iu (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (fz i) (bn s i r))) (Nat.mul (ee i) (Nat.sub (gr i) (bn s i r)))

def ia (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (fs i) (bn s i r))) (Nat.mul (eg i) (Nat.sub (gr i) (bn s i r)))

def dz (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (iu s i r) (iy i)) (Nat.div (ia s i r) (ip i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 2 + r from its natural-number form. -/
def cn (s i r : ℕ) : ℤ := if ba s i r = true then (dz s i r : ℤ) - (wN s i : ℤ) else 0

theorem bp (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem bo (s : Fin 19) (i : Fin 6) (r : ℕ) :
    ((2 : ℤ) + r - Cc s i) % gc i = 0 ↔ ba s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := ao s i
  rw [show (2 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 1) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [ba, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((dt i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem bh (s : Fin 19) (i : Fin 6) (r : ℕ) (hr : r < 5) :
    aw s i ((2 : ℤ) + r) = cn s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := ao s i
  obtain ⟨f1, f2, f3, f4, -⟩ := bi i
  obtain ⟨o1, o2⟩ := bt i
  have hL : (5 : ℤ) = gc i * Lq i := (br i).1
  rw [aw, cn]
  by_cases hd : ba s.val i.val r = true
  · rw [if_pos ((bo s i r).2 hd), if_pos hd]
    have hg0 : 0 < dt i.val := by
      have := (ct i).2.2.1
      rw [show gc i = ((dt i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % dt i.val = 0 := by
      simpa only [ba, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : bn s.val i.val r ≤ gr i.val := by
      have h2 : 5 = dt i.val * gr i.val := by
        rw [show gc i = ((dt i.val : ℕ) : ℤ) from rfl, show Lq i = ((gr i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [bn, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (bn s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [bn, Nat.add_eq, ndiv]
      rw [show gc i = ((dt i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : cl s i ((2 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 1) + bn s.val i.val r := by
      rw [cl, show (2 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 1) + bn s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (ct i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((2 : ℤ) + r) + (iy i.val : ℤ) * (WH s.val i.val : ℤ) =
        (iu s.val i.val r : ℤ) := by
      simp only [iu, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((2 : ℤ) + r) + (ip i.val : ℤ) * (WK s.val i.val : ℤ) =
        (ia s.val i.val r : ℤ) := by
      simp only [ia, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < iy i.val := by
      have : (0 : ℤ) < iy i.val := by rw [show ((iy i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < ip i.val := by
      have : (0 : ℤ) < ip i.val := by rw [show ((ip i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((iy i.val : ℕ) : ℤ) from rfl,
      show dk i = ((ip i.val : ℕ) : ℤ) from rfl, bp _ _ _ _ dh0 kh, bp _ _ _ _ dk0 kk]
    simp only [dz, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((bo s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ab 23878360 5 k

def ed (k : ℕ) : ℕ := ab 23737636 5 k

def initV (k : ℕ) : ℕ := ab 1 1 k

/-- The step of the closed form at residue t mod 5. -/
def dv (t : ℕ) : ℕ := dtabV (t % 5)

/-- The sequence in closed form: b(n + 5) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 5) + ed ((n - 1) % 5)

theorem cj (n : ℕ) (hn : 1 ≤ n) : b (n + 5) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 5 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 5 - 1 = n - 1 + 5 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 5)]
  ring

theorem iq (n : ℕ) (hn : 1 ≤ n) : b (n + 5) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 5 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 5 - 1 = n - 1 + 5 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 5)]
  ring

/-- b on the residue class of 1 + j mod 5. -/
theorem df (k j : ℕ) (hj : j < 5) : b (5 * k + (1 + j)) = dv j * k + ed j := by
  rw [b, if_neg (show ¬ (5 * k + (1 + j) < 1) by omega),
    show 5 * k + (1 + j) - 1 = j + 5 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 5), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 2 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 5 terms agrees with the steps. -/
noncomputable def cv (r : ℕ) : Bool :=
  (ay 19 fun s => ay 6 fun i => !ba s i r || Nat.ble (wN s i) (dz s i r)) &&
    Nat.beq (ar 19 fun s => ar 6 fun i => cond (ba s i r) (Nat.sub (dz s i r) (wN s i)) 0)
      (b (Nat.add 2 r)) &&
    Nat.beq (ar 19 fun s => ar 6 fun i => cond (ba s i r) (ix i) 0)
      (Nat.mul 1 (dv (Nat.add 1 r)))

/-! The window n = 2, ..., 6, checked by the kernel in pieces of consecutive levels. -/

def gm : PLift (ho 0 5 cv = true) :=
  ⟨by decide +kernel⟩

theorem aj (r : ℕ) (hr : r < 5) :
    (∀ s, s < 19 → ∀ i, i < 6 → ba s i r = true → wN s i ≤ dz s i r) ∧
    (ar 19 fun s => ar 6 fun i => cond (ba s i r) (dz s i r - wN s i) 0) = b (2 + r) ∧
    (ar 19 fun s => ar 6 fun i => cond (ba s i r) (ix i) 0) = 1 * dv (1 + r) := by
  have h : cv r = true := by
    exact bq _ _ _ gm.down r (by omega) (by omega)
  simp only [cv, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (ac _ _).1 ((ac _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem cg (s i r : ℕ) (hs : s < 19) (hi : i < 6) (hr : r < 5) :
    cn s i r = ((cond (ba s i r) (dz s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [cn]
  cases hd : ba s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((aj r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((ar 19 fun s => ar 6 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 19 × Fin 6, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, bc, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((ar 6 fun i => f s i : ℕ) : ℤ)) 19]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [bc, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 6]

theorem fu (r : ℕ) (hr : r < 5) : S ((2 : ℤ) + r) = b (2 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (aj r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [bh q.1 q.2 r hr, cg _ _ _ q.1.isLt q.2.isLt hr]

theorem fg (r : ℕ) (hr : r < 5) : Gs ((2 : ℤ) + r) = ((1 * dv (1 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (aj r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (ba q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((bo q.1 q.2 r).2 hd), hd, cond_true, (bi q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (bo q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 2 on: checked on one period, then shifted. -/
theorem co (s : Fin 19) (i : Fin 6) (n : ℤ) (hn : 2 ≤ n) : 0 ≤ aw s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2 + t := ⟨(n - 2).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 5
    · rw [bh s i t ht, cg _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 5) (by omega) (by omega)
      have e : (2 : ℤ) + t = (2 + (t - 5 : ℕ)) + 5 := by
        push_cast [Nat.cast_sub (by omega : 5 ≤ t)]; ring
      rw [e, aq]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (bi i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem dj (n : ℤ) (hn : 2 ≤ n) : (cnt n : ℤ) = S n := by
  rw [dw, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [ef p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (co p.1 p.2 n hn)

/-- The growth of b over 5 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 2 ≤ n) : (1 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((2 : ℤ) + (((n - 2) % 5 : ℕ) : ℤ)) + 5 * (((n - 2) / 5 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (1 + (n - 2) % 5) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, dd, fg _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 2 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 7
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 + r := ⟨n - 2, by omega⟩
      push_cast
      exact fu r (by omega)
    · have h1 := ih (n - 5) (by omega) (by omega)
      have h2 := el ((n - 5 : ℕ) : ℤ)
      have h3 := iq (n - 5) (by omega)
      have h4 := grow (n - 5) (by omega)
      rw [show n - 5 + 5 = n by omega] at h3
      rw [show ((n - 5 : ℕ) : ℤ) + 5 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 1 lie in the box -1 ≤ x ≤ 1, -1 ≤ y ≤ 1 (`cd`). In natural-number
coordinates a = x + 1, b = y + 1 every potential is PtN - NtN (`cr`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem cd (x y : ℤ) (s : Fin 19) (h : F (x, y, s) ≤ 1) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := cz x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 1, (b : ℤ) - 1, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 16) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (AW i) (BW i)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem cr (a b : ℕ) (s : Fin 19) (i : Fin 6) :
    aa ((a : ℤ) - 1, (b : ℤ) - 1, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [aa, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := bz 6 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 19) : F ((a : ℤ) - 1, (b : ℤ) - 1, s) = (FN a b s.val : ℤ) := by
  have h0 := af ((a : ℤ) - 1, (b : ℤ) - 1, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := ai ((a : ℤ) - 1, (b : ℤ) - 1, s)
    have h1 := cr a b s k
    have h2 := ig 6 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (bz 6 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 1, (b : ℤ) - 1, s)).toNat := by
      apply im
      intro k hk
      have h1 : aa ((a : ℤ) - 1, (b : ℤ) - 1, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        cr a b s ⟨k, hk⟩
      have h2 := ae ((a : ℤ) - 1, (b : ℤ) - 1, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def ii (f : ℕ) : ℕ :=
  ar 3 fun a => ar 3 fun b => ar 19 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def ej (f : ℕ) : Bool := Nat.beq (ii f) (b f)

/-! The small spheres 0 .. 1, checked by the kernel in pieces of consecutive levels. -/

def ir : PLift (ho 0 2 ej = true) :=
  ⟨by decide +kernel⟩

theorem gn (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 2) : ii n = b n := by
  have h : ej n = true := by
    exact bq _ _ _ ir.down n (by omega) (by omega)
  simpa only [ej, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 19) : V := ((q.1 : ℤ) - 1, (q.2.1 : ℤ) - 1, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem eu (f : ℕ) (hf : f ≤ 1) : cnt f = ii f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 3 ×ˢ (Finset.range 3 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 19 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := cd x y s (by omega)
      refine ⟨(x + 1).toNat, (y + 1).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 1).toNat (y + 1).toNat s
        rw [show (((x + 1).toNat : ℕ) : ℤ) - 1 = x by omega,
          show (((y + 1).toNat : ℕ) : ℤ) - 1 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, ii, bc]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, bc]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [bc, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 19]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`bs`, from `ek`). The terms below 2 are counted in the
box, those from 2 on are S(n), and both agree with the closed form b (`ax`). The step from n to
n + 5, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem bs (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, ek]
  have := af v
  omega

theorem a_eq_S (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = S n := by
  rw [bs]
  exact dj n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem ax (n : ℕ) : a n = b n := by
  rcases (show n < 2 ∨ 2 ≤ n by omega) with h | h
  · rw [bs, eu _ (by omega)]
    exact gn n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 5) = a(n) + dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 5) = a n + dv (n - 1) := by
  rw [ax, ax]
  exact cj n hn

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def gp : PLift (dv 0 = 24 ∧ ed 0 = 4 ∧ dv 1 = 22 ∧ ed 1 = 9 ∧ dv 2 = 22 ∧ ed 2 = 13 ∧ dv 3 = 24 ∧ ed 3 = 20 ∧ dv 4 = 22 ∧ ed 4 = 22) :=
  ⟨by decide +kernel⟩

theorem fj (k : ℕ) :
    a (5 * k + 1) = 24 * k + 4 ∧
    a (5 * k + 2) = 22 * k + 9 ∧
    a (5 * k + 3) = 22 * k + 13 ∧
    a (5 * k + 4) = 24 * k + 20 ∧
    a (5 * k + 5) = 22 * k + 22 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := gp.down
  simp only [ax]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 5 * k + 1 = 5 * k + (1 + 0) from rfl, df k 0 (by decide), c0, c1]
  · rw [show 5 * k + 2 = 5 * k + (1 + 1) from rfl, df k 1 (by decide), c2, c3]
  · rw [show 5 * k + 3 = 5 * k + (1 + 2) from rfl, df k 2 (by decide), c4, c5]
  · rw [show 5 * k + 4 = 5 * k + (1 + 3) from rfl, df k 3 (by decide), c6, c7]
  · rw [show 5 * k + 5 = 5 * k + (1 + 4) from rfl, df k 4 (by decide), c8, c9]

/-- The closed form per residue of n mod 5, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (5 * k + 1) = 24 * k + 4 ∧
    a (5 * k + 2) = 22 * k + 9 ∧
    a (5 * k + 3) = 22 * k + 13 ∧
    a (5 * k + 4) = 24 * k + 20 ∧
    a (5 * k + 5) = 22 * k + 22 := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := fj k
  exact ⟨x0, x1, x2, x3, x4⟩

def et : PLift ((List.range 50).map b = [1, 4, 9, 13, 20, 22, 28, 31, 35, 44, 44, 52, 53, 57, 68, 66, 76, 75, 79, 92, 88, 100, 97, 101, 116, 110, 124, 119, 123, 140, 132, 148, 141, 145, 164, 154, 172, 163, 167, 188, 176, 196, 185, 189, 212, 198, 220, 207, 211, 236]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 13, 20, 22, 28, 31, 35, 44, 44, 52, 53, 57, 68, 66, 76, 75, 79, 92, 88, 100, 97, 101, 116, 110, 124, 119, 123, 140, 132, 148, 141, 145, 164, 154, 172, 163, 167, 188, 176, 196, 185, 189, 212, 198, 220, 207, 211, 236] := by
  rw [show a = b from funext ax]
  exact et.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def dp : PLift (∀ t : ℕ, t < 5 → dv (t + 10) + dv (t + 0) = 2 * dv (t + 5)) :=
  ⟨by decide +kernel⟩

theorem fa : ∀ t : ℕ, t < 5 → dv (t + 10) + dv (t + 0) = 2 * dv (t + 5) := dp.down

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = 2 * (dv (t + 5) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 5 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 5, e 10]
  have h := congrArg (Nat.cast : ℕ → ℤ) (fa (t % 5) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 5 terms, by the kernel (negative terms moved across). -/

def da : PLift (∀ q : ℕ, q < 5 → b (q + 11) + b (q + 1) = 2 * b (q + 6)) :=
  ⟨by decide +kernel⟩

theorem ea : ∀ q : ℕ, q < 5 → b (q + 11) + b (q + 1) = 2 * b (q + 6) := da.down

theorem eq (q : ℕ) : (b (q + 11) : ℤ) = 2 * b (q + 6) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 5 ∨ 5 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (ea q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 5 := ⟨q - 5, by omega⟩
      have h0 : (b (v + 11) : ℤ) = 2 * b (v + 6) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 6) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := cj (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 5 = v + 6 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s6 : (b (v + 11) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := cj (v + 6) (le_trans (by decide : 1 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 5 = v + 11 from Nat.add_assoc _ _ _,
          show v + 6 - 1 = v + 5 from Nat.add_sub_assoc (by decide : 1 ≤ 6) v] at h
        exact_mod_cast h
      have s11 : (b (v + 16) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := cj (v + 11) (le_trans (by decide : 1 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 5 = v + 16 from Nat.add_assoc _ _ _,
          show v + 11 - 1 = v + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) v] at h
        exact_mod_cast h
      show (b (v + 16) : ℤ) = 2 * b (v + 11) - b (v + 6)
      linear_combination s11 - (2) * s6 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  rw [show q + 11 - 5 = q + 6 from Nat.add_sub_assoc (by decide : 5 ≤ 11) q, show q + 11 - 10 = q + 1 from Nat.add_sub_assoc (by decide : 10 ≤ 11) q]
  simp only [ax]
  exact eq q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def fb (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem ic (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem go (n j : ℕ) : ((fb n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [fb]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, cs _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 11, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (b n) (bk n 10)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 5)) (fb n 0)) (Nat.mul 4 (fb n 1))) (Nat.mul 9 (fb n 2))) (Nat.mul 13 (fb n 3))) (Nat.mul 20 (fb n 4))) (Nat.mul 20 (fb n 5))) (Nat.mul 20 (fb n 6))) (Nat.mul 13 (fb n 7))) (Nat.mul 9 (fb n 8))) (Nat.mul 4 (fb n 9))) (fb n 10)

def gfK : PLift ((ay 11 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 11, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 11) :
    1 * (b (n) : ℚ) - 2 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 4 + (if n = 2 then (1 : ℚ) else 0) * 9 + (if n = 3 then (1 : ℚ) else 0) * 13 + (if n = 4 then (1 : ℚ) else 0) * 20 + (if n = 5 then (1 : ℚ) else 0) * 20 + (if n = 6 then (1 : ℚ) else 0) * 20 + (if n = 7 then (1 : ℚ) else 0) * 13 + (if n = 8 then (1 : ℚ) else 0) * 9 + (if n = 9 then (1 : ℚ) else 0) * 4 + (if n = 10 then (1 : ℚ) else 0) * 1 := by
  have h := (ac _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, ic, go] at hq
  linarith

/-- The coefficient identity of the g.f. from 11 on, from the recurrence. -/
theorem gv (q : ℕ) :
    1 * (b (q + 11) : ℚ) - 2 * (if 5 ≤ q + 11 then (b (q + 11 - 5) : ℚ) else 0) + 1 * (if 10 ≤ q + 11 then (b (q + 11 - 10) : ℚ) else 0) =
      (if q + 11 = 0 then (1 : ℚ) else 0) * 1 + (if q + 11 = 1 then (1 : ℚ) else 0) * 4 + (if q + 11 = 2 then (1 : ℚ) else 0) * 9 + (if q + 11 = 3 then (1 : ℚ) else 0) * 13 + (if q + 11 = 4 then (1 : ℚ) else 0) * 20 + (if q + 11 = 5 then (1 : ℚ) else 0) * 20 + (if q + 11 = 6 then (1 : ℚ) else 0) * 20 + (if q + 11 = 7 then (1 : ℚ) else 0) * 13 + (if q + 11 = 8 then (1 : ℚ) else 0) * 9 + (if q + 11 = 9 then (1 : ℚ) else 0) * 4 + (if q + 11 = 10 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 11) : ℤ) = 2 * b (q + 6) - b (q + 1) := eq (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 11 - 5 = q + 6 from Nat.add_sub_assoc (by decide : 5 ≤ 11) q, show q + 11 - 10 = q + 1 from Nat.add_sub_assoc (by decide : 10 ≤ 11) q, show 5 ≤ q + 11 from le_trans (by decide : 5 ≤ 11) (Nat.le_add_left 11 q), show 10 ≤ q + 11 from le_trans (by decide : 10 ≤ 11) (Nat.le_add_left 11 q), show ¬ q + 11 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 11) (Nat.le_add_left 11 q)), show ¬ q + 11 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 11) (Nat.le_add_left 11 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 10 - 2 * X ^ 5 + 1) = C 1 * A - C 2 * (A * X ^ 5) + C 1 * (A * X ^ 10) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 10 + 4 * X ^ 9 + 9 * X ^ 8 + 13 * X ^ 7 + 20 * X ^ 6 + 20 * X ^ 5 + 20 * X ^ 4 + 13 * X ^ 3 + 9 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 4 + X ^ 2 * C 9 + X ^ 3 * C 13 + X ^ 4 * C 20 + X ^ 5 * C 20 + X ^ 6 * C 20 + X ^ 7 * C 13 + X ^ 8 * C 9 + X ^ 9 * C 4 + X ^ 10 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 4 * X ^ 9 + 9 * X ^ 8 + 13 * X ^ 7 + 20 * X ^ 6 + 20 * X ^ 5 + 20 * X ^ 4 + 13 * X ^ 3 + 9 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, ax]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
    linarith [gv q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 4 * X ^ 9 + 9 * X ^ 8 + 13 * X ^ 7 + 20 * X ^ 6 + 20 * X ^ 5 + 20 * X ^ 4 + 13 * X ^ 3 + 9 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 13, 20, 22, 28, 31, 35, 44, 44, 52, 53, 57, 68, 66, 76, 75, 79, 92, 88, 100, 97, 101, 116, 110, 124, 119, 123, 140, 132, 148, 141, 145, 164, 154, 172, 163, 167, 188, 176, 196, 185, 189, 212, 198, 220, 207, 211, 236] := Count.controls

/-- The step a(n + 5) = a(n) + Count.dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 5) = a n + Count.dv (n - 1) := Count.a_step n hn

/-- The closed form per residue of n mod 5, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (5 * k + 1) = 24 * k + 4 ∧
    a (5 * k + 2) = 22 * k + 9 ∧
    a (5 * k + 3) = 22 * k + 13 ∧
    a (5 * k + 4) = 24 * k + 20 ∧
    a (5 * k + 5) = 22 * k + 22 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) =
      X ^ 10 + 4 * X ^ 9 + 9 * X ^ 8 + 13 * X ^ 7 + 20 * X ^ 6 + 20 * X ^ 5 + 20 * X ^ 4 + 13 * X ^ 3 + 9 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a312981

theorem OMA.solution : type_of% @OMA.S_oeis_a312981.main :=
  OMA.S_oeis_a312981.conjecture
