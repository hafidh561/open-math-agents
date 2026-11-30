import FormalConjectures.Wikipedia.SnakeInTheBox
import Mathlib
/-!
# Zémor's q146 bound on the longest induced cycle in the hypercube

Formalization of Theorem 1.1 of Gilles Zémor, An q146 bound on the size of the
snake-in-the-box, Combinatorica 17 (1997), 287–298, doi:10.1007/BF01200911.

An edge count reduces the result to a q144 bound on the sum of the degrees in
the complement of the cycle. Short segments produce q10 witnesses. Pairs
with a common witness give further contributions by translating the two
segments. The proof uses fixed blocks of 18 vertices to pack marked segments,
and accounts for the leftover vertices in the additive constant.
-/

namespace CoilBound

open SimpleGraph
open scoped symmDiff BigOperators

abbrev q36 (n : ℕ) := Finset (Fin n)

def q2 {n : ℕ} (v : q36 n) (a : Fin n) : q36 n := v ∆ {a}

@[simp] lemma q14 {n : ℕ} (v : q36 n) (a : Fin n) :
    q2 (q2 v a) a = v := by simp [q2, symmDiff_symmDiff_cancel_right]

lemma q24 {n : ℕ} (v : q36 n) (a b : Fin n) :
    q2 (q2 v a) b = q2 (q2 v b) a := by rw [q2, q2, q2, q2, symmDiff_right_comm]

lemma q47 {n : ℕ} {v w : q36 n} {a : Fin n} :
    q2 v a = q2 w a ↔ v = w := symmDiff_left_inj

lemma q32 {n : ℕ} {v : q36 n} {a b : Fin n} :
    q2 v a = q2 v b ↔ a = b := by simp [q2, symmDiff_right_inj]

lemma q143 {n : ℕ} (v : q36 n) (a : Fin n) : q2 v a ≠ v := by
  simp [q2, symmDiff_eq_left]

lemma q21 {n : ℕ} {v w : q36 n} :
    (SnakeInBox.Hypercube n).Adj v w ↔ ∃ a : Fin n, q2 v a = w := by
  rw [SnakeInBox.Hypercube, fromRel_adj]
  simp only [symmDiff_comm w v, or_self]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    refine ⟨a, ?_⟩
    rw [q2, ← ha, symmDiff_symmDiff_cancel_left]
  · rintro ⟨a, rfl⟩
    refine ⟨(q143 v a).symm, ?_⟩
    simp [q2, symmDiff_symmDiff_cancel_left]

lemma q66 {n : ℕ} {v w : q36 n} (a : Fin n) :
    (SnakeInBox.Hypercube n).Adj (q2 v a) (q2 w a) ↔
      (SnakeInBox.Hypercube n).Adj v w := by
  simp only [q21, q24 v a, q47]

structure q11 (n L : ℕ) where
  q44 : 3 ≤ L
  q147 : Fin L ↪ q36 n
  adj : ∀ i j : Fin L, (SnakeInBox.Hypercube n).Adj (q147 i) (q147 j) ↔
    (j.val = (i.val + 1) % L ∨ i.val = (j.val + 1) % L)

lemma q65 {n : ℕ} {u : q36 n}
    (p : (SnakeInBox.Hypercube n).Walk u u) (hc : p.IsCycle) (hi : p.toSubgraph.IsInduced) :
    Nonempty (q11 n p.length) := by
  let v : Fin p.length ↪ q36 n := ⟨fun i => p.getVert i.val, by
    intro a b hab
    apply Fin.ext
    exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hab⟩
  have hmod (i : ℕ) (h : i < p.length) :
      p.getVert (i+1) = p.getVert ((i+1) % p.length) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
    · change i+1 = p.length at heq
      rw [heq, Nat.mod_self, p.getVert_length, p.getVert_zero]
    · rw [Nat.mod_eq_of_lt hlt]
  refine ⟨⟨hc.three_le_length, v, fun a b => ?_⟩⟩
  change (SnakeInBox.Hypercube n).Adj (p.getVert a) (p.getVert b) ↔ _
  have hl : 0 < p.length := by have := hc.three_le_length; omega
  constructor
  · intro h
    have ha := p.mem_verts_toSubgraph.mpr (p.getVert_mem_support a)
    have hb := p.mem_verts_toSubgraph.mpr (p.getVert_mem_support b)
    obtain ⟨i, he, hit⟩ := (p.toSubgraph_adj_iff).mp (hi ha hb h)
    rw [hmod i hit] at he
    rcases Sym2.eq_iff.mp he with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · have h₁ : i = a.val := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) ha'
      have h₂ : (i+1) % p.length = b.val :=
        hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := Nat.mod_lt (i+1) hl; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hb'
      exact Or.inl (h₂.symm.trans (by rw [h₁]))
    · have h₁ : i = b.val := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hb'
      have h₂ : (i+1) % p.length = a.val :=
        hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := Nat.mod_lt (i+1) hl; omega) (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega) ha'
      exact Or.inr (h₂.symm.trans (by rw [h₁]))
  · rintro (h | h)
    · rw [h, ← hmod a a.isLt]
      exact p.adj_getVert_succ a.isLt
    · rw [h, ← hmod b b.isLt]
      exact (p.adj_getVert_succ b.isLt).symm

variable {n L : ℕ} (C : q11 n L)

def q11.q115 (i : ℤ) : Fin L :=
  ⟨(i % (L : ℤ)).toNat, by
    have hL : (0 : ℤ) < L := by have := C.q44; omega
    have h₁ := Int.emod_nonneg i (ne_of_gt hL)
    have h₂ := Int.emod_lt_of_pos i hL
    omega⟩

def q11.q5 (i : ℤ) : q36 n := C.q147 (C.q115 i)

def q11.q20 : Finset (q36 n) := Finset.univ.map C.q147

lemma q11.q30 (v : q36 n) : v ∈ C.q20 ↔ ∃ i : Fin L, C.q147 i = v := by
  simp [q11.q20]

@[simp] lemma q11.q110 (i : ℤ) : C.q5 i ∈ C.q20 :=
  (C.q30 _).mpr ⟨C.q115 i, rfl⟩

lemma q11.q89 (i : Fin L) : C.q115 i.val = i := by
  apply Fin.ext
  have h := i.isLt
  simp [q11.q115, Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : ℤ)) (by omega : (i.val : ℤ) < L)]

lemma q11.q131 {i j : ℤ} : C.q115 i = C.q115 j ↔ i ≡ j [ZMOD (L : ℤ)] := by
  have hL : (0 : ℤ) < L := by have := C.q44; omega
  have hi := Int.emod_nonneg i (ne_of_gt hL)
  have hj := Int.emod_nonneg j (ne_of_gt hL)
  change _ ↔ i % (L : ℤ) = j % (L : ℤ)
  rw [← Fin.val_inj]
  change (i % (L : ℤ)).toNat = (j % (L : ℤ)).toNat ↔ _
  omega

lemma q11.q103 {i j : ℤ} : C.q5 i = C.q5 j ↔ i ≡ j [ZMOD (L : ℤ)] := by
  rw [q11.q5, q11.q5, C.q147.injective.eq_iff, C.q131]

lemma q11.q101 (i : ℤ) : (C.q115 (i+1)).val = ((C.q115 i).val+1) % L := by
  have hL : (0 : ℤ) < L := by have := C.q44; omega
  have hi : 0 ≤ i % (L : ℤ) := Int.emod_nonneg i (ne_of_gt hL)
  have hconv : (((i % (L : ℤ)).toNat + 1 : ℕ) : ℤ) = i % (L : ℤ) + 1 := by omega
  change ((i+1) % (L : ℤ)).toNat = ((i % (L : ℤ)).toNat+1) % L
  rw [← Int.toNat_natCast (((i % (L : ℤ)).toNat+1) % L), Int.natCast_emod, hconv]
  congr 1
  rw [Int.add_emod i 1, Int.add_emod (i % (L : ℤ)) 1, Int.emod_emod]

lemma q11.q85 {i j : ℤ} :
    (SnakeInBox.Hypercube n).Adj (C.q5 i) (C.q5 j) ↔
      (j ≡ i+1 [ZMOD (L : ℤ)] ∨ i ≡ j+1 [ZMOD (L : ℤ)]) := by
  rw [q11.q5, q11.q5, C.adj, ← C.q101, ← C.q101]
  simp only [Fin.val_inj, C.q131]

lemma q11.q83 (i : ℤ) :
    (SnakeInBox.Hypercube n).Adj (C.q5 i) (C.q5 (i+1)) :=
  C.q85.mpr (Or.inl (Int.ModEq.refl _))

lemma q11.q28 (i : ℤ) (a : Fin n) :
    q2 (C.q5 i) a ∈ C.q20 ↔
      q2 (C.q5 i) a = C.q5 (i-1) ∨ q2 (C.q5 i) a = C.q5 (i+1) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (C.q30 _).mp h
    have he : C.q5 (j.val : ℤ) = q2 (C.q5 i) a := by
      simpa [q11.q5, C.q89] using hj
    have ha : (SnakeInBox.Hypercube n).Adj (C.q5 i) (C.q5 (j.val : ℤ)) :=
      q21.mpr ⟨a, he.symm⟩
    rcases C.q85.mp ha with hsucc | hprev
    · exact Or.inr (he.symm.trans (C.q103.mpr hsucc))
    · apply Or.inl
      rw [← he]
      apply C.q103.mpr
      have h := hprev.symm.sub (Int.ModEq.refl (1 : ℤ))
      convert h using 1 <;> ring
  · rintro (h | h) <;> rw [h] <;> exact C.q110 _

def q11.q3 : Finset (q36 n) := Finset.univ \ C.q20

def q11.q10 (v : q36 n) : ℕ :=
  (Finset.univ.filter fun a : Fin n => q2 v a ∈ C.q3).card

def q11.q15 : ℕ := ∑ v ∈ C.q3, C.q10 v

@[simp] lemma q11.q91 {v : q36 n} : v ∈ C.q3 ↔ v ∉ C.q20 := by
  simp [q11.q3]

lemma q11.q137 (v : q36 n) : C.q10 v ≤ n := by
  simpa [q11.q10] using
     (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
          (p := fun a => q2 v a ∈ C.q3))

end CoilBound


/- Edge counting on an induced cycle and its complement. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q11 n L)

lemma q73 {a b m : ℤ} (ha : a < b) (hb : b-a < m) : ¬ a ≡ b [ZMOD m] := by
  intro he
  have h0 := Int.emod_eq_zero_of_dvd he.dvd
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ b-a) hb] at h0
  omega

lemma q11.q139 {a b : ℤ} (ha : a < b) (hb : b-a < L) : C.q5 a ≠ C.q5 b :=
  fun he => q73 ha hb (C.q103.mp he)

lemma q11.q38 {a b : ℤ} (ha : a+2 ≤ b) (hb : b-a ≤ (L : ℤ)-2) :
    ¬ (SnakeInBox.Hypercube n).Adj (C.q5 a) (C.q5 b) := by
  intro h
  rcases C.q85.mp h with he | he
  · exact q73 (a := a+1) (b := b) (by omega) (by omega) he.symm
  · exact q73 (a := a) (b := b+1) (by omega) (by omega) he

noncomputable def q11.q17 (i : ℤ) : Fin n :=
  Classical.choose (q21.mp (C.q83 i))

lemma q11.q18 (i : ℤ) : q2 (C.q5 i) (C.q17 i) = C.q5 (i+1) :=
  Classical.choose_spec (q21.mp (C.q83 i))

lemma q11.q56 (i : ℤ) : q2 (C.q5 i) (C.q17 (i-1)) = C.q5 (i-1) := by
  have h := congrArg (fun v => q2 v (C.q17 (i-1))) (C.q18 (i-1))
  simp only [sub_add_cancel, q14] at h
  exact h.symm

lemma q11.q25 (i : ℤ) (a : Fin n) :
    q2 (C.q5 i) a ∈ C.q3 ↔ a ≠ C.q17 (i-1) ∧ a ≠ C.q17 i := by
  rw [C.q91, C.q28, ← C.q56 i, ← C.q18 i]
  simp [q32]

lemma q11.q23 (i : ℤ) : C.q17 i ≠ C.q17 (i+1) := by
  intro he
  have h := (C.q18 (i+1)).symm
  rw [← he, ← C.q18 i, q14] at h
  exact C.q139 (a := i) (b := i+1+1) (by omega)
    (by have := C.q44; omega) h.symm

lemma q11.q68 (hL : 5 ≤ L) (i : ℤ) : C.q17 i ≠ C.q17 (i+1+1) := by
  intro he
  have h := (C.q18 (i+1+1)).symm
  rw [← he, ← C.q18 (i+1), ← C.q18 i, q24 (q2 _ _) (C.q17 (i+1)) (C.q17 i),
    q14] at h
  exact C.q38 (a := i) (b := i+1+1+1) (by omega) (by omega)
    (q21.mpr ⟨C.q17 (i+1), h.symm⟩)

lemma q11.q92 {u v w x : q36 n} (hu : u ∈ C.q20)
    (hv : v ∈ C.q20) (hw : w ∈ C.q20) (hx : x ∈ C.q20)
    (ha : (SnakeInBox.Hypercube n).Adj u v) (hb : (SnakeInBox.Hypercube n).Adj u w)
    (hc : (SnakeInBox.Hypercube n).Adj u x) (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) : False := by
  obtain ⟨i, rfl⟩ := (C.q30 u).mp hu
  have hi : C.q5 (i.val : ℤ) = C.q147 i := by simp [q11.q5, C.q89]
  rw [← hi] at ha hb hc
  obtain ⟨a, rfl⟩ := q21.mp ha
  obtain ⟨b, rfl⟩ := q21.mp hb
  obtain ⟨c, rfl⟩ := q21.mp hc
  rcases (C.q28 _ _).mp hv with hv | hv <;>
    rcases (C.q28 _ _).mp hw with hw | hw <;>
    rcases (C.q28 _ _).mp hx with hx | hx <;> aesop

lemma q11.q94 {u v w x : q36 n}
    (ha : (SnakeInBox.Hypercube n).Adj u v) (hb : (SnakeInBox.Hypercube n).Adj u w)
    (hc : (SnakeInBox.Hypercube n).Adj u x)
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) :
    n ≤ C.q10 u + C.q10 v + C.q10 w + C.q10 x := by
  let T (z : q36 n) := (univ : Finset (Fin n)).filter fun a => q2 z a ∈ C.q3
  have hcover : univ ⊆ T u ∪ T v ∪ T w ∪ T x := by
    intro a _
    by_contra hn
    simp only [mem_union, T, mem_filter, mem_univ, true_and, C.q91, not_or,
      not_not] at hn
    exact C.q92 hn.1.1.1 hn.1.1.2 hn.1.2 hn.2
      ((q66 a).mpr ha) ((q66 a).mpr hb) ((q66 a).mpr hc)
      (fun h => hvw (q47.mp h)) (fun h => hvx (q47.mp h))
      (fun h => hwx (q47.mp h))
  have h0 := card_le_card hcover
  have h1 := card_union_le (T u ∪ T v ∪ T w) (T x)
  have h2 := card_union_le (T u ∪ T v) (T w)
  have h3 := card_union_le (T u) (T v)
  simp only [card_univ, Fintype.card_fin] at h0
  change n ≤ (T u).card + (T v).card + (T w).card + (T x).card
  omega

lemma q11.q45 {u : q36 n} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n ≤ 4 * C.q10 u ∨ n ≤ 4 * C.q10 (q2 u a) ∨
      n ≤ 4 * C.q10 (q2 u b) ∨ n ≤ 4 * C.q10 (q2 u c) := by
  have h := C.q94 (u := u) (q21.mpr ⟨a, rfl⟩) (q21.mpr ⟨b, rfl⟩)
    (q21.mpr ⟨c, rfl⟩) (fun h => hab (q32.mp h))
    (fun h => hac (q32.mp h)) (fun h => hbc (q32.mp h))
  omega

lemma q11.q106 (i : ℤ) : C.q10 (C.q5 i) = n - 2 := by
  have hne : C.q17 (i-1) ≠ C.q17 i := by
    simpa only [sub_add_cancel] using C.q23 (i-1)
  let t : Finset (Fin n) := {C.q17 (i-1), C.q17 i}
  have ht : t.card = 2 := by simp [t, hne]
  have h : univ.filter (fun a : Fin n => q2 (C.q5 i) a ∈ C.q3) = univ \ t := by
    ext a
    simp [t, C.q25, not_or]
  rw [q11.q10, h, card_sdiff_of_subset (subset_univ _), ht, card_univ, Fintype.card_fin]

lemma q11.q64 : C.q20.card = L := by
  simp [q11.q20]

lemma q11.q112 : C.q3.card = 2 ^ n - L := by
  rw [q11.q3, card_sdiff_of_subset (subset_univ _), C.q64, card_univ,
    Fintype.card_finset, Fintype.card_fin]

def q11.q59 : Finset (q36 n × Fin n) :=
  (C.q3 ×ˢ univ).filter fun q => q2 q.1 q.2 ∈ C.q20

def q11.q72 : Finset (q36 n × Fin n) :=
  (C.q20 ×ˢ univ).filter fun q => q2 q.1 q.2 ∈ C.q3

lemma q11.q104 : C.q59.card = C.q72.card := by
  let f (q : q36 n × Fin n) : q36 n × Fin n := (q2 q.1 q.2, q.2)
  have hff (q : q36 n × Fin n) : f (f q) = q := by
    rcases q with ⟨v,a⟩
    simp [f]
  refine card_nbij' (s := C.q59) (t := C.q72) f f ?_ ?_ (fun q _ => hff q)
    (fun q _ => hff q)
  · intro q h
    simp only [Finset.mem_coe, q11.q59, mem_filter, mem_product, mem_univ, and_true] at h
    simpa only [Finset.mem_coe, q11.q72, mem_filter, mem_product, mem_univ, and_true, f,
      q14] using h.symm
  · intro q h
    simp only [Finset.mem_coe, q11.q72, mem_filter, mem_product, mem_univ, and_true] at h
    simpa only [Finset.mem_coe, q11.q59, mem_filter, mem_product, mem_univ, and_true, f,
      q14] using h.symm

lemma q12 {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    ((s ×ˢ t).filter fun q => P q.1 q.2).card = ∑ a ∈ s, (t.filter (P a)).card := by
  classical
  rw [card_eq_sum_ones]
  simp only [sum_filter, sum_product, card_eq_sum_ones]

lemma q11.q62 :
    L * (n - 2) + C.q15 + L * n = 2 ^ n * n := by
  have hIn : C.q72.card = L * (n-2) := by
    rw [q11.q72, q12 C.q20 univ (fun v (a : Fin n) => q2 v a ∈ C.q3)]
    change (∑ v ∈ C.q20, C.q10 v) = _
    have hdeg (v : q36 n) (hv : v ∈ C.q20) : C.q10 v = n - 2 := by
      obtain ⟨i, rfl⟩ := (C.q30 v).mp hv
      simpa [q11.q5, C.q89] using C.q106 (i.val : ℤ)
    rw [sum_congr rfl hdeg]
    simp [C.q64]
  have hOut : C.q59.card + C.q15 = (2^n-L)*n := by
    rw [q11.q59, q12 C.q3 univ (fun v (a : Fin n) => q2 v a ∈ C.q20),
      q11.q15, ← sum_add_distrib]
    calc
      (∑ x ∈ C.q3, ((univ.filter fun a : Fin n => q2 x a ∈ C.q20).card + C.q10 x))
          = ∑ _x ∈ C.q3, n := by
            apply sum_congr rfl
            intro x hx
            simpa [q11.q10] using
              (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
                (p := fun a => q2 x a ∈ C.q20))
      _ = _ := by simp [C.q112]
  have hL : L ≤ 2^n := by simpa [C.q64, Fintype.card_finset] using
    (card_le_univ C.q20 : C.q20.card ≤ Fintype.card (q36 n))
  rw [C.q104, hIn] at hOut
  rw [hOut, ← Nat.add_mul, Nat.sub_add_cancel hL]

end CoilBound

/- Local q130 stars in short segments of a coil. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q11 n L)

lemma q11.q8 (hL : 5 ≤ L) {i j : ℤ} (h1 : i+1 ≤ j) (h2 : j ≤ i+2) :
    C.q17 i ≠ C.q17 j := by
  by_cases h : j = i+1
  · rw [h]
    exact C.q23 i
  · have h' : j = i+1+1 := by omega
    rw [h']
    exact C.q68 hL i

def q11.q79 (i j : ℤ) : Prop :=
  q2 (C.q5 i) (C.q17 j) ∈ C.q3 ∧
    n ≤ 4 * C.q10 (q2 (C.q5 i) (C.q17 j))

def q11.q76 (p q : ℤ) : Prop :=
  ∃ i j : ℤ, p ≤ i ∧ i ≤ q ∧ p ≤ j ∧ j < q ∧ i-6 ≤ j ∧ j ≤ i+5 ∧ C.q79 i j

lemma q11.q48 {p q p' q' : ℤ} (hp : p' ≤ p) (hq : q ≤ q')
    (h : C.q76 p q) : C.q76 p' q' := by
  obtain ⟨i,j,hi,hii,hj,hjj,hl,hr,hm⟩ := h
  exact ⟨i,j,by omega,by omega,by omega,by omega,hl,hr,hm⟩

lemma q11.q118 {p q i j : ℤ} (hp : p ≤ i) (hq : i ≤ q)
    (hp' : p ≤ j) (hq' : j < q) (hnear : i-6 ≤ j ∧ j ≤ i+5)
    (ho : q2 (C.q5 i) (C.q17 j) ∈ C.q3)
    (hh : n ≤ 4 * C.q10 (q2 (C.q5 i) (C.q17 j))) : C.q76 p q :=
  ⟨i,j,hp,hq,hp',hq',hnear.1,hnear.2,ho,hh⟩

lemma q11.q19 (p k : ℤ) :
    C.q5 (p+(k+1)) = q2 (C.q5 (p+k)) (C.q17 (p+k)) := by
  rw [← add_assoc, C.q18]

lemma q11.q6 (p i : ℤ) (a : Fin n) :
    q2 (C.q5 (p+i)) a ∈ C.q3 ↔
      a ≠ C.q17 (p+(i-1)) ∧ a ≠ C.q17 (p+i) := by
  rw [C.q25]
  have h : p+i-1 = p+(i-1) := by ring
  rw [h]

set_option maxHeartbeats 400000 in
lemma q11.q63 (hL : 9 ≤ L) (p : ℤ) (had : C.q17 p ≠ C.q17 (p+3)) :
    C.q76 p (p+4) ∨
      (C.q17 (p-1) = C.q17 (p+3) ∧ C.q17 (p+4) = C.q17 p) ∨
      (C.q17 (p-1) = C.q17 (p+2) ∧ C.q17 (p+4) = C.q17 (p+1)) := by
  let v (i : ℤ) := C.q5 (p+i)
  let e (i : ℤ) := C.q17 (p+i)
  let x := e (-1)
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  let y := e 4
  have hab : a ≠ b := C.q8 (i := p+0) (j := p+1) (by omega) (by omega) (by omega)
  have hbc : b ≠ c := C.q8 (i := p+1) (j := p+2) (by omega) (by omega) (by omega)
  have hcd : c ≠ d := C.q8 (i := p+2) (j := p+3) (by omega) (by omega) (by omega)
  have hac : a ≠ c := C.q8 (i := p+0) (j := p+2) (by omega) (by omega) (by omega)
  have hbd : b ≠ d := C.q8 (i := p+1) (j := p+3) (by omega) (by omega) (by omega)
  have had' : a ≠ d := by simpa only [a,d,e,add_zero] using had
  have hxb : x ≠ b := C.q8 (i := p+(-1)) (j := p+1) (by omega) (by omega) (by omega)
  have hyc : y ≠ c := (C.q8 (i := p+2) (j := p+4) (by omega) (by omega) (by omega)).symm
  have h1 : v 1 = q2 (v 0) a := C.q19 p 0
  have h2 : v 2 = q2 (v 1) b := C.q19 p 1
  have h3 : v 3 = q2 (v 2) c := C.q19 p 2
  have h4 : v 4 = q2 (v 3) d := C.q19 p 3
  have q79 (i j : ℤ) (hi : 0 ≤ i ∧ i ≤ 4) (hj : 0 ≤ j ∧ j < 4)
      (ho : q2 (v i) (e j) ∈ C.q3)
      (hh : n ≤ 4 * C.q10 (q2 (v i) (e j))) : C.q76 p (p+4) :=
    C.q118 (i := p+i) (j := p+j) (by omega) (by omega) (by omega) (by omega)
      (by omega) ho hh
  by_cases hxd : x = d
  · by_cases hya : y = a
    · right
      left
      simpa only [x,d,y,a,e,add_zero,sub_eq_add_neg] using And.intro hxd hya
    · left
      have hout0 : q2 (v 0) b ∈ C.q3 := (C.q6 p 0 b).mpr ⟨hxb.symm, hab.symm⟩
      have hout1 : q2 (v 0) c ∈ C.q3 := by
        apply (C.q6 p 0 c).mpr
        refine ⟨?_, hac.symm⟩
        change c ≠ x
        rw [hxd]
        exact hcd
      have hout3 : q2 (v 3) a ∈ C.q3 := (C.q6 p 3 a).mpr ⟨hac, had'⟩
      have hout4 : q2 (v 4) a ∈ C.q3 := (C.q6 p 4 a).mpr ⟨had', (Ne.symm hya)⟩
      have hfa : q2 (q2 (v 3) a) d = q2 (v 4) a := by rw [h4, q24]
      have hfb : q2 (q2 (v 3) a) b = q2 (v 0) c := by
        rw [h3,h2,h1]
        calc
          _ = q2 (q2 (q2 (q2 (q2 (v 0) a) a) b) b) c := by unfold q2; ac_rfl
          _ = _ := by simp
      have hfc : q2 (q2 (v 3) a) c = q2 (v 0) b := by
        rw [h3,h2,h1]
        calc
          _ = q2 (q2 (q2 (q2 (q2 (v 0) a) a) c) c) b := by unfold q2; ac_rfl
          _ = _ := by simp
      rcases C.q45 (u := q2 (v 3) a) hbd.symm hcd.symm hbc with h | h | h | h
      · exact q79 3 0 (by norm_num) (by norm_num) hout3 h
      · exact q79 4 0 (by norm_num) (by norm_num) hout4 (hfa ▸ h)
      · exact q79 0 2 (by norm_num) (by norm_num) hout1 (hfb ▸ h)
      · exact q79 0 1 (by norm_num) (by norm_num) hout0 (hfc ▸ h)
  · by_cases hyb : y = b
    · by_cases hxc : x = c
      · right
        right
        simpa only [x,c,y,b,e,sub_eq_add_neg] using And.intro hxc hyb
      · left
        have hout0 : q2 (v 0) b ∈ C.q3 := (C.q6 p 0 b).mpr ⟨hxb.symm, hab.symm⟩
        have hout1 : q2 (v 0) c ∈ C.q3 := (C.q6 p 0 c).mpr ⟨(Ne.symm hxc), hac.symm⟩
        have hout3 : q2 (v 3) a ∈ C.q3 := (C.q6 p 3 a).mpr ⟨hac, had'⟩
        have hout4 : q2 (v 4) a ∈ C.q3 := by
          apply (C.q6 p 4 a).mpr
          refine ⟨had', ?_⟩
          change a ≠ y
          rwa [hyb]
        have hfa : q2 (q2 (v 3) a) d = q2 (v 4) a := by rw [h4, q24]
        have hfb : q2 (q2 (v 3) a) b = q2 (v 0) c := by
          rw [h3,h2,h1]
          calc
            _ = q2 (q2 (q2 (q2 (q2 (v 0) a) a) b) b) c := by unfold q2; ac_rfl
            _ = _ := by simp
        have hfc : q2 (q2 (v 3) a) c = q2 (v 0) b := by
          rw [h3,h2,h1]
          calc
            _ = q2 (q2 (q2 (q2 (q2 (v 0) a) a) c) c) b := by unfold q2; ac_rfl
            _ = _ := by simp
        rcases C.q45 (u := q2 (v 3) a) hbd.symm hcd.symm hbc with h | h | h | h
        · exact q79 3 0 (by norm_num) (by norm_num) hout3 h
        · exact q79 4 0 (by norm_num) (by norm_num) hout4 (hfa ▸ h)
        · exact q79 0 2 (by norm_num) (by norm_num) hout1 (hfb ▸ h)
        · exact q79 0 1 (by norm_num) (by norm_num) hout0 (hfc ▸ h)
    · left
      have hout0 : q2 (v 0) d ∈ C.q3 := (C.q6 p 0 d).mpr ⟨(Ne.symm hxd), had'.symm⟩
      have hout1 : q2 (v 1) d ∈ C.q3 := (C.q6 p 1 d).mpr ⟨had'.symm, hbd.symm⟩
      have houtb : q2 (v 4) b ∈ C.q3 := (C.q6 p 4 b).mpr ⟨hbd, (Ne.symm hyb)⟩
      have houtc : q2 (v 4) c ∈ C.q3 := (C.q6 p 4 c).mpr ⟨hcd, hyc.symm⟩
      have hf0 : q2 (q2 (v 1) d) a = q2 (v 0) d := by
        rw [q24 (v 1), h1, q14]
      have hfb : q2 (q2 (v 1) d) c = q2 (v 4) b := by
        rw [h4,h3,h2]
        symm
        calc
          _ = q2 (q2 (q2 (q2 (v 1) b) b) d) c := by unfold q2; ac_rfl
          _ = _ := by simp
      have hfc : q2 (q2 (v 1) d) b = q2 (v 4) c := by
        rw [h4,h3,h2]
        symm
        calc
          _ = q2 (q2 (q2 (q2 (v 1) c) c) d) b := by unfold q2; ac_rfl
          _ = _ := by simp
      rcases C.q45 (u := q2 (v 1) d) hac hab hbc.symm with h | h | h | h
      · exact q79 1 3 (by norm_num) (by norm_num) hout1 h
      · exact q79 0 3 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q79 4 1 (by norm_num) (by norm_num) houtb (hfb ▸ h)
      · exact q79 4 2 (by norm_num) (by norm_num) houtc (hfc ▸ h)

set_option maxHeartbeats 600000 in
lemma q11.q69 (hL : 9 ≤ L) (p : ℤ) (had : C.q17 p ≠ C.q17 (p+3)) :
    C.q76 p (p+6) := by
  let v (i : ℤ) := C.q5 (p+i)
  let e (i : ℤ) := C.q17 (p+i)
  let x := e (-1)
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  let y := e 4
  let z := e 5
  have h1 : v 1 = q2 (v 0) a := C.q19 p 0
  have h2 : v 2 = q2 (v 1) b := C.q19 p 1
  have h3 : v 3 = q2 (v 2) c := C.q19 p 2
  have h4 : v 4 = q2 (v 3) d := C.q19 p 3
  have h5 : v 5 = q2 (v 4) y := C.q19 p 4
  have h6 : v 6 = q2 (v 5) z := C.q19 p 5
  have h0 : v 0 = q2 (v (-1)) x := by simpa [v,x,e] using C.q19 p (-1)
  have noEnd (r : Fin n) : v 6 ≠ q2 (v (-1)) r := by
    intro he
    apply C.q38 (a := p-1) (b := p+6) (by omega) (by omega)
    exact q21.mpr ⟨r, by simpa only [v, sub_eq_add_neg] using he.symm⟩
  have noMiddle (r : Fin n) : v 6 ≠ q2 (v 1) r := by
    intro he
    apply C.q38 (a := p+1) (b := p+6) (by omega) (by omega)
    exact q21.mpr ⟨r, he.symm⟩
  rcases C.q63 hL p had with hm | ⟨hxold, hyold⟩ | ⟨hxold,hyold⟩
  · exact C.q48 le_rfl (by omega) hm
  · have hx : x = d := by simpa only [x,d,e,sub_eq_add_neg] using hxold
    have hy : y = a := by simpa only [y,a,e,add_zero] using hyold
    have hshift : C.q17 (p+1) ≠ C.q17 (p+1+3) := by
      have h : b ≠ a := by simpa [a,b,e] using (C.q23 p).symm
      have h' : b ≠ y := by simpa only [hy] using h
      change C.q17 (p+1) ≠ C.q17 (p+1+3)
      convert h' using 2 <;> ring
    have hzb : z ≠ b := by
      intro hz
      apply noEnd c
      rw [h6,h5,h4,h3,h2,h1,h0,hx,hy,hz]
      calc
        _ = q2 (q2 (q2 (q2 (q2 (q2 (q2 (v (-1)) a) a) b) b) d) d) c := by
          unfold q2
          ac_rfl
        _ = _ := by simp
    rcases C.q63 hL (p+1) hshift with hm | ⟨_,hh⟩ | ⟨hh,_⟩
    · exact C.q48 (by omega) (by omega) hm
    · exfalso
      apply hzb
      convert hh using 2 <;> ring
    · exfalso
      apply had
      convert hh using 2 <;> ring
  · have hx : x = c := by simpa only [x,c,e,sub_eq_add_neg] using hxold
    have hy : y = b := by simpa only [y,b,e] using hyold
    have hza : z ≠ a := by
      intro hz
      apply noEnd d
      rw [h6,h5,h4,h3,h2,h1,h0,hx,hy,hz]
      calc
        _ = q2 (q2 (q2 (q2 (q2 (q2 (q2 (v (-1)) a) a) b) b) c) c) d := by
          unfold q2
          ac_rfl
        _ = _ := by simp
    have hzc : z ≠ c := by
      intro hz
      apply noMiddle d
      rw [h6,h5,h4,h3,h2,hy,hz]
      calc
        _ = q2 (q2 (q2 (q2 (q2 (v 1) b) b) c) c) d := by unfold q2; ac_rfl
        _ = _ := by simp
    have hzb : z ≠ b := by
      have h : z ≠ y := (C.q8 (i := p+4) (j := p+5) (by omega) (by omega) (by omega)).symm
      exact hy ▸ h
    have hzd : z ≠ d := (C.q8 (i := p+3) (j := p+5) (by omega) (by omega) (by omega)).symm
    have hab : a ≠ b := by simpa [a,b,e] using C.q23 p
    have hac : a ≠ c := C.q8 (i := p+0) (j := p+2) (by omega) (by omega) (by omega)
    have hbc : b ≠ c := C.q8 (i := p+1) (j := p+2) (by omega) (by omega) (by omega)
    have hbd : b ≠ d := C.q8 (i := p+1) (j := p+3) (by omega) (by omega) (by omega)
    have hcd : c ≠ d := C.q8 (i := p+2) (j := p+3) (by omega) (by omega) (by omega)
    have had' : a ≠ d := by simpa only [a,d,e,add_zero] using had
    have hf0 : q2 (q2 (v 1) z) a = q2 (v 0) z := by
      rw [q24 (v 1), h1, q14]
    have hf2 : q2 (q2 (v 1) z) b = q2 (v 2) z := by rw [h2, q24]
    have hfc : q2 (q2 (v 1) z) c = q2 (v 6) d := by
      rw [h6,h5,h4,h3,h2,hy]
      symm
      calc
        _ = q2 (q2 (q2 (q2 (q2 (q2 (v 1) b) b) d) d) z) c := by
          unfold q2
          ac_rfl
        _ = _ := by simp
    have hfd : q2 (q2 (v 1) z) d = q2 (v 6) c := by
      rw [h6,h5,h4,h3,h2,hy]
      symm
      calc
        _ = q2 (q2 (q2 (q2 (q2 (q2 (v 1) b) b) c) c) z) d := by
          unfold q2
          ac_rfl
        _ = _ := by simp
    have hout0 : q2 (v 0) z ∈ C.q3 := by
      apply (C.q6 p 0 z).mpr
      change z ≠ x ∧ z ≠ a
      exact ⟨fun h => hzc (h.trans hx),hza⟩
    have hout1 : q2 (v 1) z ∈ C.q3 := (C.q6 p 1 z).mpr ⟨hza,hzb⟩
    have hout2 : q2 (v 2) z ∈ C.q3 := (C.q6 p 2 z).mpr ⟨hzb,hzc⟩
    have q79 (i j : ℤ) (hi : 0 ≤ i ∧ i ≤ 6) (hj : 0 ≤ j ∧ j < 6)
        (ho : q2 (v i) (e j) ∈ C.q3)
        (hh : n ≤ 4 * C.q10 (q2 (v i) (e j))) : C.q76 p (p+6) :=
      C.q118 (i := p+i) (j := p+j) (by omega) (by omega) (by omega) (by omega)
        (by omega) ho hh
    by_cases hw : c = e 6
    · have hout6 : q2 (v 6) d ∈ C.q3 := (C.q6 p 6 d).mpr
        ⟨hzd.symm, fun hh => hcd (hw.trans hh.symm)⟩
      rcases C.q45 (u := q2 (v 1) z) hab hac hbc with h | h | h | h
      · exact q79 1 5 (by norm_num) (by norm_num) hout1 h
      · exact q79 0 5 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q79 2 5 (by norm_num) (by norm_num) hout2 (hf2 ▸ h)
      · exact q79 6 3 (by norm_num) (by norm_num) hout6 (hfc ▸ h)
    · have hout6 : q2 (v 6) c ∈ C.q3 := (C.q6 p 6 c).mpr ⟨hzc.symm,hw⟩
      rcases C.q45 (u := q2 (v 1) z) hab had' hbd with h | h | h | h
      · exact q79 1 5 (by norm_num) (by norm_num) hout1 h
      · exact q79 0 5 (by norm_num) (by norm_num) hout0 (hf0 ▸ h)
      · exact q79 2 5 (by norm_num) (by norm_num) hout2 (hf2 ▸ h)
      · exact q79 6 2 (by norm_num) (by norm_num) hout6 (hfd ▸ h)

lemma q11.q93 (hL : 9 ≤ L) (p : ℤ) : C.q76 p (p+7) := by
  by_cases hac : C.q17 p = C.q17 (p+3)
  · have hne : C.q17 (p+1) ≠ C.q17 (p+4) := by
      intro hb
      have e (k : ℤ) : C.q5 (p+(k+1)) = q2 (C.q5 (p+k)) (C.q17 (p+k)) :=
        C.q19 p k
      have he : C.q5 (p+5) = q2 (C.q5 p) (C.q17 (p+2)) := by
        have e' (k : ℤ) : C.q5 (p+(k+1)) = q2 (C.q5 (p+k)) (C.q17 (p+k)) := e k
        have e4 := e' 4
        have e3 := e' 3
        have e2 := e' 2
        have e1 := e' 1
        have e0 := e' 0
        norm_num at e4 e3 e2 e1 e0
        rw [e4, e3, e2, e1, e0, ← hac, ← hb]
        calc
          _ = q2 (q2 (q2 (q2 (q2 (C.q5 p) (C.q17 p)) (C.q17 p))
              (C.q17 (p+1))) (C.q17 (p+1))) (C.q17 (p+2)) := by unfold q2; ac_rfl
          _ = _ := by simp
      exact C.q38 (a := p) (b := p+5) (by omega) (by omega) (q21.mpr ⟨_, he.symm⟩)
    have hm := C.q69 hL (p+1) (by convert hne using 2 <;> ring)
    exact C.q48 (by omega) (by omega) hm
  · exact C.q48 le_rfl (by omega) (C.q69 hL p hac)
end CoilBound

/- Vertex-disjoint marked sections and the orientation of their marked edges. -/

namespace CoilBound

open SimpleGraph Finset
open scoped symmDiff BigOperators

variable {n L : ℕ} (C : q11 n L)

structure q1 (k : ℕ) where
  q149 : 18*k ≤ L
  mid : Fin k → ℤ
  q144 : ∀ i, (18 : ℤ) * i.val + 5 ≤ mid i
  q146 : ∀ i, mid i ≤ (18 : ℤ) * i.val + 12
  q9 : Fin k → Fin n
  q130 : ∀ i, q2 (C.q5 (mid i)) (q9 i) ∈ C.q3
  q150 : ∀ i, n ≤ 4 * C.q10 (q2 (C.q5 (mid i)) (q9 i))
  dir : Fin k → ℤ
  q75 : ∀ i, dir i = 1 ∨ dir i = -1
  q53 : Fin k → ℕ
  q31 : ∀ i, 1 ≤ q53 i ∧ q53 i ≤ 5
  hit : ∀ i, q2 (C.q5 (mid i + dir i * (q53 i : ℤ))) (q9 i) =
    C.q5 (mid i + dir i * ((q53 i : ℤ)+1))

lemma q11.q126 {i j : ℤ} (hm : C.q79 i j) (h₁ : i-6 ≤ j) (h₂ : j ≤ i+5) :
    ∃ s : ℤ, ∃ d : ℕ, (s = 1 ∨ s = -1) ∧ 1 ≤ d ∧ d ≤ 5 ∧
      q2 (C.q5 (i+s*(d : ℤ))) (C.q17 j) = C.q5 (i+s*((d : ℤ)+1)) := by
  have he := (C.q25 i (C.q17 j)).mp hm.1
  have hp : j ≠ i-1 := fun hj => he.1 (congrArg C.q17 hj)
  have hq : j ≠ i := fun hj => he.2 (congrArg C.q17 hj)
  by_cases hh : i < j
  · refine ⟨1,(j-i).toNat,Or.inl rfl,by omega,by omega,?_⟩
    simp only [one_mul]
    have harith : i + (↑(j-i).toNat : ℤ) = j := by omega
    rw [harith, show i + ((↑(j-i).toNat : ℤ)+1) = j+1 by omega, C.q18]
  · refine ⟨-1,(i-j-1).toNat,Or.inr rfl,by omega,by omega,?_⟩
    simp only [neg_mul, one_mul]
    rw [show i + -(↑(i-j-1).toNat : ℤ) = j+1 by omega,
      show i + -((↑(i-j-1).toNat : ℤ)+1) = j by omega]
    simpa only [add_sub_cancel_right] using C.q56 (j+1)

lemma q11.q116 (hL : 9 ≤ L) : Nonempty (q1 C (L/18)) := by
  classical
  have hex (t : Fin (L/18)) :
      ∃ i j : ℤ, (18 : ℤ)*t.val+5 ≤ i ∧ i ≤ (18 : ℤ)*t.val+12 ∧
        i-6 ≤ j ∧ j ≤ i+5 ∧ C.q79 i j := by
    obtain ⟨i,j,h1,h2,_,_,h3,h4,hm⟩ := C.q93 hL (18*(t.val : ℤ)+5)
    exact ⟨i,j,h1,by omega,h3,h4,hm⟩
  choose i j hi hi' hj hj' hm using hex
  have hor (t : Fin (L/18)) := C.q126 (hm t) (hj t) (hj' t)
  choose s d hs hdp hdb hhit using hor
  exact ⟨⟨by omega,i,hi,hi',fun t => C.q17 (j t),fun t => (hm t).1,
    fun t => (hm t).2,s,hs,d,fun t => ⟨hdp t,hdb t⟩,hhit⟩⟩

variable {C} {k : ℕ} (P : q1 C k)

def q1.N (i : Fin k) : q36 n := q2 (C.q5 (P.mid i)) (P.q9 i)

def q1.q102 (i : Fin k) : ℤ := P.mid i + P.dir i * (P.q53 i : ℤ)

def q1.seg (i : Fin k) : Finset ℤ := Icc (P.mid i-5) (P.mid i+5)

def q1.arc (i : Fin k) : Finset ℤ := Icc (min (P.mid i) (P.q102 i)) (max (P.mid i) (P.q102 i))

def q1.Far (i j : Fin k) : Prop :=
  (P.mid i + 13 ≤ P.mid j ∧ P.mid j + 13 ≤ P.mid i + (L : ℤ)) ∨
  (P.mid j + 13 ≤ P.mid i ∧ P.mid i + 13 ≤ P.mid j + (L : ℤ))

instance q1.decFar (i j : Fin k) : Decidable (P.Far i j) := by unfold q1.Far; infer_instance

lemma q1.q41 {i j : Fin k} (hij : i.val < j.val) :
    P.mid i + 11 ≤ P.mid j ∧ P.mid j + 11 ≤ P.mid i + (L : ℤ) := by
  have hloi := P.q144 i
  have hloj := P.q144 j
  have hupi := P.q146 i
  have hupj := P.q146 j
  have hL := P.q149
  have hj := j.isLt
  omega

lemma q1.q120 {i : Fin k} {a : ℤ} (ha : a ∈ P.seg i) :
    0 ≤ a ∧ a < (L : ℤ) := by
  have hi := i.isLt
  have hL := P.q149
  have h0 := P.q144 i
  have h1 := P.q146 i
  simp only [q1.seg, mem_Icc] at ha
  omega

lemma q1.q138 (i : Fin k) : P.mid i ∈ P.seg i := by
  simp [q1.seg]

lemma q1.q70 (i : Fin k) : P.arc i ⊆ P.seg i := by
  have hb := (P.q31 i).2
  rcases P.q75 i with hs | hs <;>
    intro a ha <;> simp only [q1.arc, q1.q102, hs, one_mul, neg_mul, mem_Icc,
      le_min_iff, min_le_iff, le_max_iff, max_le_iff, q1.seg] at ha ⊢ <;> omega

lemma q1.q51 {i j : Fin k} {a b : ℤ}
    (ha : a ∈ P.seg i) (hb : b ∈ P.seg j) (he : C.q5 a = C.q5 b) : i = j ∧ a = b := by
  have hra := P.q120 ha
  have hrb := P.q120 hb
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (C.q139 h (by omega) he)
    · exact h
    · exact False.elim (C.q139 h (by omega) he.symm)
  refine ⟨?_,hab⟩
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs := (P.q41 h).1
    simp only [q1.seg, mem_Icc] at ha hb
    omega
  · exact Fin.ext h
  · have hs := (P.q41 h).1
    simp only [q1.seg, mem_Icc] at ha hb
    omega

lemma q1.q40 {i j : Fin k} (he : P.N i = P.N j)
    (hf : P.q9 i = P.q9 j) : i = j := by
  dsimp only [q1.N] at he
  rw [hf, q47] at he
  exact (P.q51 (P.q138 i) (P.q138 j) he).1

lemma q1.q80 {i j : Fin k} (h : P.Far i j)
    {a b : ℤ} (ha : P.mid i-5 ≤ a ∧ a ≤ P.mid i+5)
    (hb : P.mid j-6 ≤ b ∧ b ≤ P.mid j+6) :
    ¬ (SnakeInBox.Hypercube n).Adj (C.q5 a) (C.q5 b) := by
  rcases h with h | h
  · exact C.q38 (by omega) (by omega)
  · intro he
    exact C.q38 (a := b) (b := a) (by omega) (by omega) he.symm

lemma q1.q113 {i j : Fin k} (hne : i ≠ j) (hN : P.N i = P.N j) :
    P.q9 j ≠ P.q9 i ∧
      P.q9 j ≠ C.q17 (P.mid i-1) ∧ P.q9 j ≠ C.q17 (P.mid i) := by
  refine ⟨fun he => hne (P.q40 hN he.symm), ?_⟩
  have hflip : q2 (q2 (C.q5 (P.mid i)) (P.q9 j)) (P.q9 i) =
      C.q5 (P.mid j) := by
    rw [q24, ← q1.N, hN, q1.N, q14]
  have hn (a : ℤ) (ha : P.mid i - 1 ≤ a ∧ a ≤ P.mid i+1) :
      ¬ (SnakeInBox.Hypercube n).Adj (C.q5 a) (C.q5 (P.mid j)) := by
    rcases lt_or_gt_of_ne (fun h : i.val=j.val => hne (Fin.ext h)) with h | h
    · have hs := P.q41 h
      exact C.q38 (by omega) (by omega)
    · have hs := P.q41 h
      intro hh
      exact C.q38 (a := P.mid j) (b := a) (by omega) (by omega) hh.symm
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · exact hn (P.mid i-1) (by omega) (q21.mpr ⟨P.q9 i, by simpa only [hl, C.q56] using hflip⟩)
  · exact hn (P.mid i+1) (by omega) (q21.mpr ⟨P.q9 i, by simpa only [hl, C.q18] using hflip⟩)

end CoilBound

/- Counting same-neighbor pairs whose two short translations remain q3 the cycle. -/

namespace CoilBound

open Finset
open scoped BigOperators

variable {n L k : ℕ} {C : q11 n L} (P : q1 C k)

abbrev q7 (k : ℕ) := Fin k × Fin k

noncomputable def q1.q29 (i : Fin k) : Finset (Fin n) :=
  {P.q9 i, C.q17 (P.mid i-1), C.q17 (P.mid i)}

lemma q1.q67 (i : Fin k) : (P.q29 i).card = 3 := by
  have hh := (C.q25 (P.mid i) (P.q9 i)).mp (P.q130 i)
  have hne : C.q17 (P.mid i-1) ≠ C.q17 (P.mid i) := by
    simpa only [sub_add_cancel] using C.q23 (P.mid i-1)
  simp [q1.q29, hh.1, hh.2, hne]

noncomputable def q1.q90 (i : Fin k) : Finset (Fin n) :=
  (Icc (P.mid i-6) (P.mid i+5)).image C.q17

noncomputable def q1.q74 (i : Fin k) : Finset (Fin n) :=
  (Icc (min (P.mid i) (P.q102 i)-1) (max (P.mid i) (P.q102 i))).image C.q17

lemma q1.q107 (i : Fin k) : P.q29 i ⊆ P.q90 i := by
  have hd := P.q31 i
  rcases P.q75 i with hs | hs <;>
    intro a ha <;> simp only [q1.q29, mem_insert, mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl
  · have he := P.hit i
    simp only [hs,one_mul] at he
    have hh : P.q9 i = C.q17 (P.mid i + (P.q53 i : ℤ)) := by
      apply q32.mp
      rw [C.q18, he]
      congr 1
      ring
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),hh.symm⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · have he := P.hit i
    simp only [hs,neg_mul,one_mul] at he
    have hh : P.q9 i = C.q17 (P.mid i - (P.q53 i : ℤ) - 1) := by
      have hidx : P.mid i - (P.q53 i : ℤ) = P.mid i + -(P.q53 i : ℤ) := by ring
      rw [hidx]
      apply q32.mp
      rw [C.q56, he]
      congr 1
      ring
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),hh.symm⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),rfl⟩

lemma q1.q95 (i : Fin k) : P.q29 i ⊆ P.q74 i := by
  have hd := P.q31 i
  rcases P.q75 i with hs | hs <;>
    intro a ha <;> simp only [q1.q29, mem_insert, mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl
  · have he := P.hit i
    simp only [hs,one_mul] at he
    have hh : P.q9 i = C.q17 (P.mid i + (P.q53 i : ℤ)) := by
      apply q32.mp
      rw [C.q18, he]
      congr 1
      ring
    refine mem_image.mpr ⟨_,?_,hh.symm⟩
    simp only [mem_Icc, q1.q102, hs, one_mul, min_le_iff, le_max_iff]
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q1.q102, hs, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + (P.q53 i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q1.q102, hs, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + (P.q53 i : ℤ))
    omega
  · have he := P.hit i
    simp only [hs,neg_mul,one_mul] at he
    have hh : P.q9 i = C.q17 (P.mid i + -(P.q53 i : ℤ) - 1) := by
      apply q32.mp
      rw [C.q56, he]
      congr 1
      ring
    refine mem_image.mpr ⟨_,?_,hh.symm⟩
    simp only [mem_Icc, q1.q102, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_right (P.mid i) (P.mid i + -(P.q53 i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q1.q102, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + -(P.q53 i : ℤ))
    omega
  · refine mem_image.mpr ⟨_,?_,rfl⟩
    simp only [mem_Icc, q1.q102, hs, neg_mul, one_mul, le_max_iff]
    have hm := min_le_left (P.mid i) (P.mid i + -(P.q53 i : ℤ))
    omega

noncomputable def q1.q71 (i : Fin k) : Finset (Fin n) := P.q90 i \ P.q29 i

noncomputable def q1.q60 (i : Fin k) : Finset (Fin n) := P.q74 i \ P.q29 i

lemma q1.q111 (i : Fin k) : (P.q71 i).card ≤ 9 := by
  rw [q1.q71, card_sdiff_of_subset (P.q107 i), P.q67]
  have hh := card_image_le (s := Icc (P.mid i-6) (P.mid i+5)) (f := C.q17)
  rw [Int.card_Icc] at hh
  change (P.q90 i).card ≤ _ at hh
  omega

lemma q1.q105 (i : Fin k) : (P.q60 i).card ≤ 4 := by
  rw [q1.q60, card_sdiff_of_subset (P.q95 i), P.q67]
  have hh := card_image_le
    (s := Icc (min (P.mid i) (P.q102 i)-1) (max (P.mid i) (P.q102 i))) (f := C.q17)
  change (P.q74 i).card ≤ _ at hh
  rw [Int.card_Icc] at hh
  have hd := (P.q31 i).2
  rcases P.q75 i with hs | hs
  · have hle : P.mid i ≤ P.q102 i := by simp [q1.q102,hs]
    rw [min_eq_left hle, max_eq_right hle,q1.q102,hs,one_mul] at hh
    omega
  · have hle : P.q102 i ≤ P.mid i := by simp [q1.q102,hs]
    rw [min_eq_right hle, max_eq_left hle,q1.q102,hs,neg_mul,one_mul] at hh
    omega

lemma q1.q37 {i j : Fin k} (hne : i ≠ j) (hN : P.N i = P.N j) :
    P.q9 j ∉ P.q29 i := by
  obtain ⟨h1,h2,h3⟩ := P.q113 hne hN
  simp [q1.q29,h1,h2,h3]

def q1.q140 (i j : Fin k) : Prop :=
  P.N i = P.N j ∧ i ≠ j ∧ P.Far i j ∧ P.q9 j ∉ P.q71 i ∧ P.q9 i ∉ P.q60 j

noncomputable instance q1.decGood (i j : Fin k) : Decidable (P.q140 i j) := by unfold q1.q140; infer_instance

noncomputable def q1.q22 : Finset (q7 k) :=
  (univ ×ˢ univ).filter fun q => P.q140 q.1 q.2

def q1.q35 : Finset (q7 k) :=
  (univ ×ˢ univ).filter fun q => P.N q.1 = P.N q.2

def q1.q4 : Finset (q36 n) := univ.image P.N

lemma q1.q55 {i j : Fin k} (h : P.q140 i j) {a : ℤ}
    (ha : a ∈ P.seg i) : q2 (C.q5 a) (P.q9 j) ∈ C.q3 := by
  rcases h with ⟨hN,hne,_,hb,_⟩
  by_contra hh
  apply hb
  refine mem_sdiff.mpr ⟨?_,P.q37 hne hN⟩
  simp only [q1.seg,mem_Icc] at ha
  by_cases he : P.q9 j = C.q17 (a-1)
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he.symm⟩
  · have he' : P.q9 j = C.q17 a := by
      by_contra hh'
      exact hh ((C.q25 a (P.q9 j)).mpr ⟨he,hh'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he'.symm⟩

lemma q1.q50 {i j : Fin k} (h : P.q140 i j) {a : ℤ}
    (ha : a ∈ P.arc j) : q2 (C.q5 a) (P.q9 i) ∈ C.q3 := by
  rcases h with ⟨hN,hne,_,_,hb⟩
  by_contra hh
  apply hb
  refine mem_sdiff.mpr ⟨?_,P.q37 hne.symm hN.symm⟩
  simp only [q1.arc,mem_Icc] at ha
  by_cases he : P.q9 i = C.q17 (a-1)
  · exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he.symm⟩
  · have he' : P.q9 i = C.q17 a := by
      by_contra hh'
      exact hh ((C.q25 a (P.q9 i)).mpr ⟨he,hh'⟩)
    exact mem_image.mpr ⟨_,mem_Icc.mpr (by omega),he'.symm⟩

lemma q1.q134 : n * P.q4.card ≤ 4 * C.q15 := by
  have hm : P.q4 ⊆ C.q3 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact P.q130 i
  calc
    n * P.q4.card = ∑ _v ∈ P.q4, n := by simp [mul_comm]
    _ ≤ ∑ v ∈ P.q4, 4*C.q10 v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact P.q150 i
    _ ≤ ∑ v ∈ C.q3, 4*C.q10 v := sum_le_sum_of_subset hm
    _ = _ := by rw [q11.q15, mul_sum]

lemma q1.q81 : k*k ≤ P.q4.card * P.q35.card := by
  let f (v : q36 n) := ((univ : Finset (Fin k)).filter fun i => P.N i = v).card
  have hf : ∀ i ∈ (univ : Finset (Fin k)), P.N i ∈ P.q4 :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have hc : (∑ v ∈ P.q4, f v) = k := by
    rw [show (∑ v ∈ P.q4, f v) = _ from
      sum_card_fiberwise_eq_card_filter univ P.q4 P.N]
    simp [hf]
  have hsq : (∑ v ∈ P.q4, f v ^ 2) = P.q35.card := by
    rw [q1.q35, q12 (univ : Finset (Fin k)) univ
      (fun i j => P.N i = P.N j)]
    have hr : (∑ i : Fin k, ({j : Fin k | P.N i = P.N j} : Finset (Fin k)).card) =
        ∑ i : Fin k, f (P.N i) := by simp [f,eq_comm]
    rw [hr, ← sum_fiberwise_of_maps_to hf (fun i => f (P.N i))]
    apply sum_congr rfl
    intro v hv
    rw [pow_two, ← sum_const_nat]
    intro i hi
    rw [(mem_filter.mp hi).2]
  have h := sq_sum_le_card_mul_sum_sq (s := P.q4) (f := f)
  rw [hc,hsq] at h
  simpa only [Nat.cast_id,pow_two] using h

def q1.cw (i j : Fin k) : ℤ := (P.mid j-P.mid i) % (L : ℤ)

lemma q1.q88 {i j : Fin k} (h : i.val < j.val) :
    P.cw i j = P.mid j-P.mid i := by
  have hs := P.q41 h
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma q1.q87 {i j : Fin k} (h : j.val < i.val) :
    P.cw i j = (L : ℤ)+ (P.mid j-P.mid i) := by
  have hs := P.q41 h
  unfold q1.cw
  rw [← Int.add_emod_left (L : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]

lemma q1.q86 {i j : Fin k} (h : i ≠ j) :
    11 ≤ P.cw i j ∧ P.cw i j ≤ (L : ℤ)-11 := by
  rcases lt_or_gt_of_ne (fun e : i.val=j.val => h (Fin.ext e)) with hl | hl
  · rw [P.q88 hl]
    have hs := P.q41 hl
    omega
  · rw [P.q87 hl]
    have hs := P.q41 hl
    omega

lemma q1.q100 {i j : Fin k} (h : i ≠ j) :
    P.Far i j ↔ 13 ≤ P.cw i j ∧ P.cw i j ≤ (L : ℤ)-13 := by
  unfold q1.Far
  rcases lt_or_gt_of_ne (fun e : i.val=j.val => h (Fin.ext e)) with hl | hl
  · rw [P.q88 hl]
    have hs := P.q41 hl
    omega
  · rw [P.q87 hl]
    have hs := P.q41 hl
    omega

lemma q1.q132 (i j l : Fin k) :
    P.cw i l - P.cw i j ≡ P.mid l - P.mid j [ZMOD (L : ℤ)] := by
  have h := (Int.mod_modEq (P.mid l-P.mid i) (L : ℤ)).sub
    (Int.mod_modEq (P.mid j-P.mid i) (L : ℤ))
  unfold q1.cw
  rw [show P.mid l - P.mid j = (P.mid l - P.mid i) - (P.mid j - P.mid i) by ring]
  exact h

lemma q1.q121 {i j l : Fin k} (hjl : j ≠ l) :
    ¬ (P.cw i j-1 ≤ P.cw i l ∧ P.cw i l ≤ P.cw i j+1) := by
  intro hh
  have hL : (3 : ℤ) ≤ L := by have := C.q44; omega
  have hb := P.q86 hjl
  have he : (P.cw i l - P.cw i j) % (L : ℤ) = P.cw j l := P.q132 i j l
  by_cases hp : 0 ≤ P.cw i l - P.cw i j
  · rw [Int.emod_eq_of_lt hp (by omega)] at he
    omega
  · rw [← Int.add_emod_left (L : ℤ), Int.emod_eq_of_lt (by omega) (by omega)] at he
    omega

lemma q1.q136 (i : Fin k) :
    ((univ : Finset (Fin k)).filter fun j => i ≠ j ∧ ¬ P.Far i j).card ≤ 2 := by
  let F (j : Fin k) : Fin 2 := if P.cw i j ≤ 12 then 0 else 1
  suffices h : ((univ : Finset (Fin k)).filter fun j => i ≠ j ∧ ¬ P.Far i j).card ≤
      (univ : Finset (Fin 2)).card by simpa using h
  apply card_le_card_of_injOn F (fun _ _ => by simp)
  intro j hj l hl he
  simp only [mem_coe,mem_filter,mem_univ,true_and] at hj hl
  have hb := P.q86 hj.1
  have hb' := P.q86 hl.1
  have hf := hj.2
  have hf' := hl.2
  rw [P.q100 hj.1] at hf
  rw [P.q100 hl.1] at hf'
  by_contra hn
  apply P.q121 (i := i) hn
  dsimp only [F] at he
  split at he <;> split at he <;> first | contradiction | omega

lemma q1.q129 (t : Fin k → Finset (Fin n)) (c : ℕ)
    (hc : ∀ i, (t i).card ≤ c) :
    ((univ ×ˢ univ : Finset (q7 k)).filter fun q =>
      P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.q9 q.2 ∈ t q.1).card ≤ k*c := by
  rw [q12 (univ : Finset (Fin k)) univ
    (fun i j => P.N i = P.N j ∧ i ≠ j ∧ P.q9 j ∈ t i)]
  calc
    _ ≤ ∑ _i : Fin k, c := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (hc i)
      apply card_le_card_of_injOn P.q9
      · intro j hj
        exact (mem_filter.mp hj).2.2.2
      · intro j hj l hl he
        exact P.q40 ((mem_filter.mp hj).2.1.symm.trans (mem_filter.mp hl).2.1) he
    _ = k*c := by simp

lemma q1.q124 (t : Fin k → Finset (Fin n)) (c : ℕ)
    (hc : ∀ i, (t i).card ≤ c) :
    ((univ ×ˢ univ : Finset (q7 k)).filter fun q =>
      P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.q9 q.1 ∈ t q.2).card ≤ k*c := by
  refine le_trans ?_ (P.q129 t c hc)
  apply card_le_card_of_injOn Prod.swap
  · intro q hq
    simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,Prod.fst_swap,Prod.snd_swap] at hq ⊢
    exact ⟨hq.1.symm,hq.2.1.symm,hq.2.2⟩
  · exact Prod.swap_injective.injOn

lemma q1.q133 :
    P.q35.card ≤ P.q22.card + 16*k := by
  let J : Finset (q7 k) := univ.image fun i : Fin k => (i,i)
  let K : Finset (q7 k) := (univ ×ˢ univ).filter fun q => q.1 ≠ q.2 ∧ ¬ P.Far q.1 q.2
  let A : Finset (q7 k) := (univ ×ˢ univ).filter fun q =>
    P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.q9 q.2 ∈ P.q71 q.1
  let B : Finset (q7 k) := (univ ×ˢ univ).filter fun q =>
    P.N q.1 = P.N q.2 ∧ q.1 ≠ q.2 ∧ P.q9 q.1 ∈ P.q60 q.2
  have hJ : J.card ≤ k := by
    unfold J
    simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := fun i => (i,i)))
  have hK : K.card ≤ k*2 := by
    unfold K
    rw [q12 (univ : Finset (Fin k)) univ (fun i j => i ≠ j ∧ ¬ P.Far i j)]
    calc
      _ ≤ ∑ _i : Fin k, 2 := sum_le_sum (fun i _ => P.q136 i)
      _ = _ := by simp
  have hA : A.card ≤ k*9 := P.q129 P.q71 9 P.q111
  have hB : B.card ≤ k*4 := P.q124 P.q60 4 P.q105
  have hcover : P.q35 ⊆ P.q22 ∪ J ∪ K ∪ A ∪ B := by
    rintro ⟨i,j⟩ hm
    have hN : P.N i = P.N j := (mem_filter.mp hm).2
    by_cases he : i = j
    · subst j
      exact mem_union_left B (mem_union_left A (mem_union_left K
        (mem_union_right P.q22 (mem_image.mpr ⟨i,mem_univ _,rfl⟩))))
    · by_cases hf : P.Far i j
      · by_cases ha : P.q9 j ∈ P.q71 i
        · exact mem_union_left B (mem_union_right _ (mem_filter.mpr ⟨by simp,⟨hN,he,ha⟩⟩))
        · by_cases hb : P.q9 i ∈ P.q60 j
          · exact mem_union_right _ (mem_filter.mpr ⟨by simp,⟨hN,he,hb⟩⟩)
          · exact mem_union_left B (mem_union_left A (mem_union_left K (mem_union_left J
              (mem_filter.mpr ⟨by simp,⟨hN,he,hf,ha,hb⟩⟩))))
      · exact mem_union_left B (mem_union_left A (mem_union_right _
          (mem_filter.mpr ⟨by simp,⟨he,hf⟩⟩)))
  have h0 := card_le_card hcover
  have h1 := card_union_le (P.q22 ∪ J ∪ K ∪ A) B
  have h2 := card_union_le (P.q22 ∪ J ∪ K) A
  have h3 := card_union_le (P.q22 ∪ J) K
  have h4 := card_union_le P.q22 J
  omega
end CoilBound

/- Two translated paths with the same origin yield a q145 after they diverge. -/

namespace CoilBound

open Finset SimpleGraph
open scoped BigOperators

variable {n L k : ℕ} {C : q11 n L} (P : q1 C k)

structure q82 (s : Finset (q36 n)) where
  q57 : Fin 4 ↪ q36 n
  q141 : ∀ a, q57 a ∈ s
  adj : ∀ a : Fin 3, (SnakeInBox.Hypercube n).Adj (q57 0) (q57 a.succ)

lemma q117 {s : Finset (q36 n)} {u v w x : q36 n}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (hx : x ∈ s)
    (h₁ : (SnakeInBox.Hypercube n).Adj u v) (h₂ : (SnakeInBox.Hypercube n).Adj u w)
    (h₃ : (SnakeInBox.Hypercube n).Adj u x)
    (hvw : v ≠ w) (hvx : v ≠ x) (hwx : w ≠ x) : Nonempty (q82 s) := by
  let f : Fin 4 → q36 n := ![u,v,w,x]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f,h₁.ne,h₂.ne,h₃.ne,
      h₁.ne.symm,h₂.ne.symm,h₃.ne.symm,hvw,hvx,hwx,hvw.symm,hvx.symm,hwx.symm]
  refine ⟨⟨⟨f,hinj⟩,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp_all [f]
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

def q1.q148 (i j : Fin k) : Finset (q36 n) :=
  ((P.seg i).image fun a => q2 (C.q5 a) (P.q9 j)) ∪
  ((P.arc j).image fun a => q2 (C.q5 a) (P.q9 i))

lemma q1.q119 {i j : Fin k} (h : P.q140 i j) :
    P.q148 i j ⊆ C.q3 := by
  intro v hv
  rcases mem_union.mp hv with hleft | hright
  · obtain ⟨a,ha,he⟩ := mem_image.mp hleft
    rw [← he]
    exact P.q55 h ha
  · obtain ⟨b,hb,he⟩ := mem_image.mp hright
    rw [← he]
    exact P.q50 h hb

lemma q1.q42 (i : Fin k) {r : ℤ} (h : -5 ≤ r ∧ r ≤ 5) :
    P.mid i + r ∈ P.seg i := by
  simp only [q1.seg,mem_Icc]
  omega

lemma q1.q33 (i : Fin k) {r : ℕ} (hr : r ≤ P.q53 i) :
    P.mid i + P.dir i*(r:ℤ) ∈ P.arc i := by
  rcases P.q75 i with hs | hs <;>
    simp only [q1.arc,q1.q102,hs,one_mul,neg_mul,mem_Icc,min_le_iff,le_max_iff]
  all_goals omega

lemma q11.q128 (x y s : ℤ) (hs : s = 1 ∨ s = -1) (he : y = x+s) :
    (SnakeInBox.Hypercube n).Adj (C.q5 x) (C.q5 y) := by
  subst y
  rcases hs with rfl | rfl
  · exact C.q83 x
  · have h := (C.q83 (x + -1)).symm
    simpa using h

set_option maxHeartbeats 800000 in
lemma q1.q122 {i j : Fin k} (h : P.q140 i j) :
    Nonempty (q82 (P.q148 i j)) := by
  let A (r : ℤ) := q2 (C.q5 (P.mid i+r)) (P.q9 j)
  let B (r : ℕ) := q2 (C.q5 (P.mid j+P.dir j*(r:ℤ))) (P.q9 i)
  let d := P.q53 j
  have hd : 1 ≤ d ∧ d ≤ 5 := P.q31 j
  have aMem (r : ℤ) (hr : -5 ≤ r ∧ r ≤ 5) : A r ∈ P.q148 i j :=
    mem_union_left _ (mem_image.mpr ⟨_,P.q42 i hr,rfl⟩)
  have bMem (r : ℕ) (hr : r ≤ d) : B r ∈ P.q148 i j :=
    mem_union_right _ (mem_image.mpr ⟨_,P.q33 j hr,rfl⟩)
  have aInj {r s : ℤ} (hr : -5 ≤ r ∧ r ≤ 5) (hs : -5 ≤ s ∧ s ≤ 5)
      (he : A r = A s) : r = s := by
    change q2 (C.q5 (P.mid i+r)) (P.q9 j) =
      q2 (C.q5 (P.mid i+s)) (P.q9 j) at he
    have ht := (P.q51 (P.q42 i hr) (P.q42 i hs) (q47.mp he)).2
    omega
  have bInj {r t : ℕ} (hr : r ≤ d) (ht : t ≤ d) (he : B r = B t) : r=t := by
    change q2 (C.q5 (P.mid j+P.dir j*(r:ℤ))) (P.q9 i) =
      q2 (C.q5 (P.mid j+P.dir j*(t:ℤ))) (P.q9 i) at he
    have hup := (P.q51 (P.q70 j (P.q33 j hr))
      (P.q70 j (P.q33 j ht)) (q47.mp he)).2
    rcases P.q75 j with hs | hs <;> simp only [hs,one_mul,neg_mul] at hup <;> omega
  have aAdj (r s : ℤ) (hs : s = 1 ∨ s = -1) :
      (SnakeInBox.Hypercube n).Adj (A r) (A (r+s)) :=
    (q66 (P.q9 j)).mpr (C.q128 _ _ _ hs (by ring))
  have bAdj (r : ℕ) : (SnakeInBox.Hypercube n).Adj (B r) (B (r+1)) := by
    apply (q66 (P.q9 i)).mpr
    apply C.q128 _ _ _ (P.q75 j)
    push_cast
    ring
  have hcenter : B 0 = A 0 := by
    have hN := h.1
    simp only [A,B,Nat.cast_zero,mul_zero,add_zero]
    have e := congrArg (fun v => q2 (q2 v (P.q9 j)) (P.q9 i)) hN
    dsimp only [q1.N] at e
    rw [q24 (q2 (C.q5 (P.mid i)) (P.q9 i)) (P.q9 j) (P.q9 i),
      q14, q14] at e
    exact e.symm
  have hEnds (s : ℤ) (hs : s = 1 ∨ s = -1) : B d ≠ A (s * (d:ℤ)) := by
    intro he
    have hA : P.mid i-5 ≤ P.mid i+s*(d:ℤ) ∧ P.mid i+s*(d:ℤ) ≤ P.mid i+5 := by
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    have hB : P.mid j-6 ≤ P.mid j+P.dir j*((d:ℤ)+1) ∧
        P.mid j+P.dir j*((d:ℤ)+1) ≤ P.mid j+6 := by
      rcases P.q75 j with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    apply P.q80 h.2.2.1 hA hB
    apply q21.mpr
    refine ⟨P.q9 i,?_⟩
    have hp := congrArg (fun v => q2 (q2 v (P.q9 j)) (P.q9 i)) he
    simp only [A,B] at hp
    rw [q24 (q2 (C.q5 (P.mid j + P.dir j * (d : ℤ))) (P.q9 i))
      (P.q9 j) (P.q9 i), q14, q14] at hp
    exact hp.symm.trans (P.hit j)
  have branch (s : ℤ) (hs : s = 1 ∨ s = -1) (hfirst : B 1 = A s) :
      Nonempty (q82 (P.q148 i j)) := by
    let Q (r : ℕ) := A (s*(r:ℤ))
    have hex : ∃ r : ℕ, r ≤ d ∧ B r ≠ Q r := ⟨d,le_rfl,hEnds s hs⟩
    let r := Nat.find hex
    have hbound : r ≤ d := (Nat.find_spec hex).1
    have hsplit : B r ≠ Q r := (Nat.find_spec hex).2
    have hmin (t : ℕ) (ht : t < r) : B t = Q t := by
      by_contra he
      exact (not_lt_of_ge (Nat.find_min' hex ⟨le_trans ht.le hbound,he⟩)) ht
    have htwo : 2 ≤ r := by
      by_contra! ht
      have hcases : r=0 ∨ r=1 := by omega
      rcases hcases with he | he
      · rw [he] at hsplit
        exact hsplit (by simpa [Q] using hcenter)
      · rw [he] at hsplit
        exact hsplit (by simpa [Q] using hfirst)
    have hsmall (t : ℕ) (ht : t ≤ d) : -5 ≤ s*(t:ℤ) ∧ s*(t:ℤ) ≤ 5 := by
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] <;> omega
    have hQAdj (t : ℕ) :
        (SnakeInBox.Hypercube n).Adj (Q t) (Q (t+1)) := by
      unfold Q
      rw [show s * (↑(t+1) : ℤ) = s * (t:ℤ) + s by push_cast; ring]
      exact aAdj _ _ hs
    have hr1 : r-1+1=r := by omega
    have hr2 : r-2+1=r-1 := by omega
    have hQ₁ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (Q (r-2)) := by
      have e := hQAdj (r-2)
      rw [hr2] at e
      exact e.symm
    have hQ₂ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (Q r) := by
      have e := hQAdj (r-1)
      rwa [hr1] at e
    have hQ₃ : (SnakeInBox.Hypercube n).Adj (Q (r-1)) (B r) := by
      have e := bAdj (r-1)
      rwa [hr1,hmin (r-1) (by omega)] at e
    refine q117 (aMem _ (hsmall _ (by omega))) (aMem _ (hsmall _ (by omega)))
      (aMem _ (hsmall _ hbound)) (bMem _ hbound) hQ₁ hQ₂ hQ₃ ?_ ?_ (Ne.symm hsplit)
    · intro e
      have eq := aInj (hsmall (r-2) (by omega)) (hsmall r hbound) e
      rcases hs with hs | hs <;> simp only [hs,neg_mul,one_mul] at eq <;> omega
    · intro e
      have h := bInj (r := r-2) (t := r) (by omega) hbound
        ((hmin (r-2) (by omega)).trans e)
      omega
  by_cases he : B 1 = A 1
  · exact branch 1 (Or.inl rfl) he
  by_cases hf : B 1 = A (-1)
  · exact branch (-1) (Or.inr rfl) hf
  have hB₁ : (SnakeInBox.Hypercube n).Adj (A 0) (B 1) := by
    rw [← hcenter]
    exact bAdj 0
  exact q117 (aMem 0 (by norm_num)) (aMem 1 (by norm_num))
    (aMem (-1) (by norm_num)) (bMem 1 hd.1) (aAdj 0 1 (Or.inl rfl))
    (aAdj 0 (-1) (Or.inr rfl)) hB₁
    (fun e => by have h := aInj (r := 1) (s := -1) (by norm_num) (by norm_num) e; omega)
    (Ne.symm he) (Ne.symm hf)

end CoilBound

/- The scalar inequalities converting the exterior q10 estimate to the coil bound. -/

namespace CoilBound

open Filter SimpleGraph
open scoped BigOperators

lemma q39 {n k m D : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hm : 0 < m)
    (hD : 0 ≤ D) (h₁ : n*m ≤ 4*D) (h₂ : (2/3:ℝ)*(k*k-16*k*m) ≤ D*m) :
    k * (Real.sqrt n / Real.sqrt 6 - 6) ≤ D := by
  let a := k/m
  let t := D/k
  have ha : 0 < a := div_pos hk hm
  have ht : 0 ≤ t := div_nonneg hD hk.le
  have ham : a*m = k := div_mul_cancel₀ k hm.ne'
  have htk : t*k = D := div_mul_cancel₀ D hk.ne'
  have h₃ : n ≤ 4*a*t := by
    apply le_of_mul_le_mul_right _ hm
    calc
      n*m ≤ 4*D := h₁
      _ = (4*a*t)*m := by linear_combination -4*t*ham - 4*htk
  have h₄ : a ≤ (3/2:ℝ)*t+16 := by
    apply le_of_mul_le_mul_right _ (mul_pos hk hm)
    nlinarith only [h₂, congrArg (k * ·) ham, congrArg (m * ·) htk]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*t by positivity)
  have h₆ : n ≤ 6*(t+6)^2 := by nlinarith only [h₃,h₅,ht]
  have hsix : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt n / Real.sqrt 6)^2 = n/6 := by
    rw [div_pow, Real.sq_sqrt hn, Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have hf : Real.sqrt n / Real.sqrt 6 ≤ t+6 := by
    by_contra! h
    have hz : 0 < (Real.sqrt n / Real.sqrt 6 - (t+6)) *
        (Real.sqrt n / Real.sqrt 6 + (t+6)) := mul_pos (sub_pos.mpr h) (by positivity)
    nlinarith only [h₆,hsq,hz]
  calc
    k * (Real.sqrt n / Real.sqrt 6 - 6) ≤ k*t := by gcongr <;> linarith
    _ = D := by simpa only [mul_comm] using htk

variable {n L : ℕ} (C : q11 n L)

lemma q11.q61 (hn : 2 ≤ n) :
    (L : ℝ)*((n : ℝ)-1) + (C.q15 : ℝ)/2 = 2^(n-1)*(n : ℝ) := by
  have hp : 2^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [pow_succ]
  have he := C.q62
  rw [hp] at he
  have heR := congrArg (fun a : ℕ => (a : ℝ)) he
  push_cast [Nat.cast_sub hn] at heR
  linarith only [heR]

noncomputable def q16 (n : ℕ) : ℝ :=
  1 + 2 ^ (n-1) * (6*(n:ℝ)) / (6*n + 1/(6*Real.sqrt 6)*Real.sqrt n - 7)

lemma q54 {n L D : ℕ} (hn : 2 ≤ n)
    (hidentity : (L : ℝ)*((n : ℝ)-1) + (D : ℝ)/2 = 2^(n-1)*(n : ℝ))
    (hdeficit : 0 ≤ Real.sqrt (n : ℝ)/Real.sqrt 6 - 6 →
      ((L/18 : ℕ) : ℝ)*(Real.sqrt (n : ℝ)/Real.sqrt 6 - 6) ≤ D) : (L : ℝ) ≤ q16 n := by
  let α := (Real.sqrt (n : ℝ) / Real.sqrt 6 - 6)/36
  let b := (n : ℝ) - 1 + α
  have hsix : 0 < Real.sqrt 6 := by positivity
  have hsix₂ : 1 ≤ Real.sqrt 6 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
    nlinarith
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : Real.sqrt (n : ℝ) ≤ n := by
    have ht := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)
    have h₂ : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hN, sq_nonneg ((n:ℝ)-1)]
    by_contra! h
    have hz := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (n : ℝ) + (n : ℝ) by positivity)
    nlinarith only [ht, h₂, hz]
  have hab : 16*α ≤ (n : ℝ)-1 := by
    have hdiv : Real.sqrt (n : ℝ) / Real.sqrt 6 ≤ n := by
      calc
        Real.sqrt (n : ℝ) / Real.sqrt 6 ≤ Real.sqrt (n : ℝ) :=
          div_le_self (by positivity) hsix₂
        _ ≤ _ := hsn
    dsimp [α]
    linarith
  have hb : 0 < b := by
    have hd : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt 6 := by positivity
    dsimp [b,α]
    linarith
  have hlarge : (L : ℝ)*b ≤ 2^(n-1)*(n : ℝ) + b := by
    by_cases hα : 0 ≤ α
    · have hk : (L : ℝ) ≤ (18 : ℝ)*(↑(L/18) : ℝ)+17 := by
        exact_mod_cast (show L ≤ 18*(L/18)+17 by omega)
      have ha := mul_le_mul_of_nonneg_right hk hα
      have hd := hdeficit (by dsimp [α] at hα; linarith)
      have h17 : 17*α ≤ b := by dsimp [b]; linarith
      have hαeq : 36 * α = Real.sqrt (n : ℝ) / Real.sqrt 6 - 6 := by dsimp [α]; ring
      rw [← hαeq] at hd
      dsimp [b] at *
      nlinarith only [hidentity, ha, hd, h17]
    · have he : (L : ℝ)*α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hα)
      have hD : (0 : ℝ) ≤ (D : ℝ) := by positivity
      dsimp [b] at *
      nlinarith only [hidentity, he, hD, hb]
  have kout : (L : ℝ) ≤ 1 + 2^(n-1)*(n : ℝ)/b := by
    have hdiv : (L : ℝ)-1 ≤ 2^(n-1)*(n : ℝ)/b := (le_div_iff₀ hb).mpr (by linarith only [hlarge])
    linarith
  unfold q16
  have he : 6*n + 1/(6*Real.sqrt 6)*Real.sqrt n - 7 = 6*b := by
    dsimp [b, α]
    field_simp [hsix.ne']
    <;> ring
  rw [he]
  convert kout using 1
  field_simp [hb.ne']

lemma q96 (hn : 2 ≤ n) (h : ∀ {L : ℕ}, q11 n L → (L : ℝ) ≤ q16 n) :
    (SnakeInBox.LongestCoilInTheBox n : ℝ) ≤ q16 n := by
  unfold SnakeInBox.LongestCoilInTheBox SnakeInBox.LongestCoilInGraph
  let s := {k | ∃ S : (SnakeInBox.Hypercube n).Subgraph,
    SnakeInBox.IsCoilInGraphOfLength _ S k}
  change ((sSup s : ℕ) : ℝ) ≤ q16 n
  have hs0 : 0 ≤ q16 n := by
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 ≤ (1 / (6*Real.sqrt 6))*Real.sqrt n := by positivity
    have hh : 0 < 6*(n:ℝ) + 1/(6*Real.sqrt 6)*Real.sqrt n - 7 := by linarith
    unfold q16
    positivity
  have hbound : ∀ k ∈ s, (k : ℝ) ≤ q16 n := by
    rintro k ⟨S,hi,u,p,hc,rfl,rfl⟩
    obtain ⟨c⟩ := q65 p hc hi
    exact h c
  have hB : BddAbove s := ⟨⌊q16 n⌋₊,fun k hk => (Nat.le_floor_iff hs0).2 (hbound k hk)⟩
  by_cases he : s.Nonempty
  · exact hbound _ (Nat.sSup_mem he hB)
  · have hz : s = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    rw [hz, csSup_empty]
    change ((0 : ℕ) : ℝ) ≤ q16 n
    simpa only [Nat.cast_zero] using hs0

end CoilBound

/- Bounding the multiplicity of each translated q57 and summing its contribution. -/

namespace CoilBound

open Finset SimpleGraph
open scoped BigOperators

variable {n L k : ℕ} {C : q11 n L} (P : q1 C k)

abbrev q1.q109 := {q : q7 k // q ∈ P.q22}

abbrev q1.q13 := P.q109 × Fin 4

lemma q1.q46 (q : P.q109) : P.q140 q.1.1 q.1.2 :=
  (mem_filter.mp q.2).2

noncomputable def q1.q145 (q : P.q109) : q82 (P.q148 q.1.1 q.1.2) :=
  Classical.choice (P.q122 (P.q46 q))

noncomputable def q1.q27 (r : P.q13) : q36 n :=
  (P.q145 r.1).q57 r.2

lemma q1.q98 (r : P.q13) : P.q27 r ∈ C.q3 :=
  P.q119 (P.q46 r.1) ((P.q145 r.1).q141 r.2)

def q7.q78 (q : q7 k) (b : Bool) : Fin k := if b then q.1 else q.2

def q7.q97 (q : q7 k) (b : Bool) : Fin k := if b then q.2 else q.1

lemma q1.q34 (r : P.q13) :
    ∃ b : Bool, ∃ a ∈ P.seg (q7.q78 r.1.1 b),
      q2 (P.q27 r) (P.q9 (q7.q97 r.1.1 b)) = C.q5 a := by
  have hv := (P.q145 r.1).q141 r.2
  rcases mem_union.mp hv with h | h
  · obtain ⟨a, ha, he⟩ := mem_image.mp h
    refine ⟨true,a,ha,?_⟩
    change q2 (P.q27 r) (P.q9 r.1.1.2) = C.q5 a
    rw [← show q2 (C.q5 a) (P.q9 r.1.1.2) = P.q27 r from he, q14]
  · obtain ⟨a, ha, he⟩ := mem_image.mp h
    refine ⟨false,a,P.q70 _ ha,?_⟩
    change q2 (P.q27 r) (P.q9 r.1.1.1) = C.q5 a
    rw [← show q2 (C.q5 a) (P.q9 r.1.1.1) = P.q27 r from he, q14]

noncomputable def q1.q135 (r : P.q13) : Bool :=
  Classical.choose (P.q34 r)

noncomputable def q1.q84 (r : P.q13) : ℤ :=
  Classical.choose (Classical.choose_spec (P.q34 r))

noncomputable def q1.q108 (r : P.q13) : Fin n :=
  P.q9 (q7.q97 r.1.1 (P.q135 r))

lemma q1.q77 (r : P.q13) :
    P.q84 r ∈ P.seg (q7.q78 r.1.1 (P.q135 r)) :=
  (Classical.choose_spec (Classical.choose_spec (P.q34 r))).1

lemma q1.q49 (r : P.q13) :
    q2 (P.q27 r) (P.q108 r) = C.q5 (P.q84 r) :=
  (Classical.choose_spec (Classical.choose_spec (P.q34 r))).2

def q11.q26 (C : q11 n L) (v : q36 n) : Finset (Fin n) :=
  univ.filter fun a => q2 v a ∈ C.q20

lemma q11.q43 (C : q11 n L) (v : q36 n) :
    (C.q26 v).card = n - C.q10 v := by
  have h : (C.q26 v).card + C.q10 v = n := by
    simpa [q11.q26,q11.q10] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun a => q2 v a ∈ C.q20))
  omega

lemma q1.q52 (r : P.q13) :
    P.q108 r ∈ C.q26 (P.q27 r) := by
  simp only [q11.q26,mem_filter,mem_univ,true_and,P.q49,C.q110]

noncomputable def q1.q114 (v : q36 n) : Finset P.q13 := by
  classical
  exact univ.filter fun r => P.q27 r = v

lemma q1.q125 (v : q36 n) :
    (P.q114 v).card ≤ 2 * (n - C.q10 v) := by
  classical
  have h : (P.q114 v).card ≤ ((univ : Finset Bool) ×ˢ C.q26 v).card := by
    apply card_le_card_of_injOn (fun r => (P.q135 r,P.q108 r))
    · intro r hr
      have he : P.q27 r = v := (mem_filter.mp hr).2
      have hx := P.q52 r
      rw [he] at hx
      exact mem_product.mpr ⟨mem_univ _,hx⟩
    · rintro ⟨q,r⟩ hx ⟨q',r'⟩ hy he
      have ev : P.q27 (q,r) = P.q27 (q',r') :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      obtain ⟨eb,el⟩ := Prod.mk.inj he
      have ht : C.q5 (P.q84 (q,r)) = C.q5 (P.q84 (q',r')) := by
        rw [← P.q49,← P.q49,ev,el]
      have hs := (P.q51 (P.q77 (q,r)) (P.q77 (q',r')) ht).1
      have hN₁ : P.N (q7.q78 q.1 (P.q135 (q,r))) =
          P.N (q7.q97 q.1 (P.q135 (q,r))) := by
        cases P.q135 (q,r) <;> simp [q7.q78,q7.q97,(P.q46 q).1]
      have hN₂ : P.N (q7.q78 q'.1 (P.q135 (q',r'))) =
          P.N (q7.q97 q'.1 (P.q135 (q',r'))) := by
        cases P.q135 (q',r') <;> simp [q7.q78,q7.q97,(P.q46 q').1]
      have ho : q7.q97 q.1 (P.q135 (q,r)) = q7.q97 q'.1 (P.q135 (q',r')) :=
        P.q40 (hN₁.symm.trans ((congrArg P.N hs).trans hN₂)) el
      have hq : q = q' := by
        apply Subtype.ext
        rw [← eb] at hs ho
        cases hb : P.q135 (q,r)
        · simp [q7.q78,q7.q97,hb] at hs ho
          exact Prod.ext ho hs
        · simp [q7.q78,q7.q97,hb] at hs ho
          exact Prod.ext hs ho
      subst q'
      change (P.q145 q).q57 r = (P.q145 q).q57 r' at ev
      exact Prod.ext rfl ((P.q145 q).q57.injective ev)
  simpa only [card_product,card_univ,Fintype.card_bool,C.q43] using h

noncomputable def q11.q58 (C : q11 n L) (v : q36 n) : ℝ :=
  (C.q10 v : ℝ) / (2 * ((n : ℝ) - (C.q10 v : ℝ)))

lemma q99 {n d : ℝ} (hn : 0 < n) (hd : d < n) :
    (8 : ℝ)/(9*n)*d - 1/18 ≤ d/(2*(n-d)) := by
  have hnd : 0 < n-d := sub_pos.mpr hd
  have hpos : 0 < 18*n*(n-d) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  field_simp
  nlinarith only [sq_nonneg (4*d-n)]

lemma q1.q127 (hn : 0 < n) (q : P.q109) :
    (2/3 : ℝ) ≤ ∑ r : Fin 4, C.q58 (P.q27 (q,r)) := by
  let s := P.q145 q
  let v (i : Fin 4) := s.q57 i
  have hd (r : Fin 4) : C.q10 (v r) < n := by
    have hm := P.q52 (q,r)
    have hpos := card_pos.mpr ⟨_,hm⟩
    rw [C.q43] at hpos
    change C.q10 (P.q27 (q,r)) < n
    omega
  have hsum : (n : ℝ) ≤ ∑ r : Fin 4, (C.q10 (v r) : ℝ) := by
    have he := C.q94 (s.adj 0) (s.adj 1) (s.adj 2)
      (fun h => by have := s.q57.injective h; contradiction)
      (fun h => by have := s.q57.injective h; contradiction)
      (fun h => by have := s.q57.injective h; contradiction)
    norm_cast
    simpa only [v,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc,
      show (0:Fin 2).succ.succ = (1:Fin 3).succ from rfl,
      show (0:Fin 1).succ.succ.succ = (2:Fin 3).succ from rfl] using he
  let c : ℝ := (8:ℝ)/(9*(n:ℝ))
  calc
    (2/3 : ℝ) = c*(n:ℝ) - 4*(1/18) := by dsimp [c]; field_simp; norm_num
    _ ≤ c * (∑ r : Fin 4, (C.q10 (v r) : ℝ)) - 4*(1/18) := by
      gcongr
    _ = ∑ r : Fin 4, (c*(C.q10 (v r) : ℝ) - 1/18) := by
      rw [sum_sub_distrib,← mul_sum]
      simp
    _ ≤ ∑ r : Fin 4, C.q58 (P.q27 (q,r)) := by
      apply sum_le_sum
      intro r _
      exact q99 (by exact_mod_cast hn) (by have := hd r; exact_mod_cast this)

lemma q1.q123 (hn : 0 < n) :
    (2/3 : ℝ) * (P.q22.card : ℝ) ≤ (C.q15 : ℝ) := by
  classical
  have h₁ : (2/3 : ℝ) * (P.q22.card : ℝ) ≤
      ∑ r : P.q13, C.q58 (P.q27 r) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _q : P.q109, (2/3 : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun q _ => P.q127 hn q)
  refine h₁.trans ?_
  have hm : ∀ r ∈ (univ : Finset P.q13), P.q27 r ∈ C.q3 :=
    fun r _ => P.q98 r
  rw [← sum_fiberwise_of_maps_to hm (fun r => C.q58 (P.q27 r)), q11.q15, Nat.cast_sum]
  apply sum_le_sum
  intro v hv
  change (∑ r ∈ P.q114 v, C.q58 (P.q27 r)) ≤ _
  have he : (∑ r ∈ P.q114 v, C.q58 (P.q27 r)) =
      (P.q114 v).card * C.q58 v := by
    calc
      _ = (∑ _r ∈ P.q114 v, C.q58 v) := by
        apply sum_congr rfl
        intro r hr
        rw [(mem_filter.mp hr).2]
      _ = _ := by simp
  rw [he]
  have hd := C.q137 v
  have hcard : ((P.q114 v).card : ℝ) ≤ 2 * ((n : ℝ) - (C.q10 v : ℝ)) := by
    have hcast : ((P.q114 v).card : ℝ) ≤ 2 * (↑(n - C.q10 v) : ℝ) := by
      exact_mod_cast P.q125 v
    rwa [Nat.cast_sub hd] at hcast
  have hnn : 0 ≤ C.q58 v := by
    unfold q11.q58
    exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hd)))
  refine (mul_le_mul_of_nonneg_right hcard hnn).trans ?_
  unfold q11.q58
  by_cases h0 : (2 : ℝ)*((n:ℝ)-(C.q10 v:ℝ)) = 0
  · simp [h0]
  · rw [mul_div_cancel₀ _ h0]

lemma q11.q142 (C : q11 n L) (hn : 0 < n) :
    ((L/18 : ℕ) : ℝ)*(Real.sqrt (n : ℝ)/Real.sqrt 6 - 6) ≤ C.q15 := by
  by_cases hL : 18 ≤ L
  · obtain ⟨P⟩ := C.q116 (by omega : 9 ≤ L)
    have hk : 0 < L/18 := by omega
    have hm : 0 < P.q4.card := by
      let i : Fin (L/18) := ⟨0,hk⟩
      exact card_pos.mpr ⟨P.N i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hhigh : (n : ℝ)*(P.q4.card : ℝ) ≤ 4*(C.q15 : ℝ) := by
      exact_mod_cast P.q134
    have hpair : ((L/18 : ℕ) : ℝ)*((L/18 : ℕ) : ℝ) ≤
        (P.q4.card : ℝ)*(P.q35.card : ℝ) := by
      exact_mod_cast P.q81
    have hgood : (P.q35.card : ℝ) ≤ (P.q22.card : ℝ) + 16*((L/18 : ℕ) : ℝ) := by
      exact_mod_cast P.q133
    have hw := P.q123 hn
    have hh := mul_le_mul_of_nonneg_left hgood (show 0 ≤ (P.q4.card : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_right hw (show 0 ≤ (P.q4.card : ℝ) by positivity)
    apply q39 (by positivity) (by exact_mod_cast hk) (by exact_mod_cast hm)
      (by positivity) hhigh
    nlinarith only [hpair,hh,hh']
  · have hdiv : L/18=0 := by omega
    simp [hdiv]

end CoilBound

theorem OMA.solution : type_of% @SnakeInBox.coil_upper_bound := by
  intro n hn
  change (SnakeInBox.LongestCoilInTheBox n : ℝ) ≤ CoilBound.q16 n
  apply CoilBound.q96 hn
  intro L C
  exact CoilBound.q54 hn (C.q61 hn) (fun _ => C.q142 (by omega))
