import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1
import Mathlib

/-! A dense nb eleven-vertex core has a five-cycle with two singleton classes, providing a cut of cost at most fourteen. -/

namespace D

open Finset

def cp (i : Fin 5) : Finset (Fin 5) := {i - 1, i + 1}

private theorem oif : ∀ i j : Fin 5, Disjoint (cp i) (cp j) ↔
    j = i - 1 ∨ j = i + 1 := by decide +kernel

private theorem norect : ∀ i j k l : Fin 5, i ≠ j → k ≠ l →
    Disjoint (cp i) (cp k) → Disjoint (cp i) (cp l) →
    Disjoint (cp j) (cp k) → Disjoint (cp j) (cp l) → False := by
  decide +kernel

/-- In the equality case of Mantel on the six xt nv, pairwise
attachment compatibility makes one of the two classes use a single type. -/
theorem otc (left right : Fin 3 → Fin 5)
    (compat : ∀ i j, Disjoint (cp (left i)) (cp (right j))) :
    ((∀ i, left i = left 0) ∧ (∀ j, right j = left 0 - 1 ∨ right j = left 0 + 1)) ∨
      ((∀ j, right j = right 0) ∧ (∀ i, left i = right 0 - 1 ∨ left i = right 0 + 1)) := by
  by_cases constant : ∀ i, left i = left 0
  · exact Or.inl ⟨constant, fun j => (oif _ _).mp (compat 0 j)⟩
  · push Not at constant
    obtain ⟨i, hi⟩ := constant
    refine Or.inr ⟨?_, fun j => (oif _ _).mp (compat j 0).symm⟩
    intro j
    by_contra hj
    exact norect _ _ _ _ hi hj (compat i j) (compat i 0)
      (compat 0 j) (compat 0 0)

section RootedGraph

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

def rc (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (insert v (G.neighborFinset v))ᶜ

theorem rcc (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (v : Fin 25)
    (d13 : G.degree v = 13) : (rc G v).card = 11 := by
  rw [rc, Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem
    (by simp), card_neighborFinset_eq_degree, d13]

open scoped Classical in
/-- The monochromatic edges of a neighborhood cut are exactly those in the
induced graph outs the root and its neighbors. -/
theorem rce (G : SimpleGraph V) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v : V)
    [DecidablePred (fun e : Sym2 V => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))] :
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card =
    (G.induce (rc G v : Set V)).edgeFinset.card := by
  let W : Set V := rc G v
  let edgeEmbedding : Sym2 W ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have equal : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v)) =
      (G.induce W).edgeFinset.map edgeEmbedding := by
    ext e
    constructor
    · induction e using Sym2.ind with
      | h x y =>
        intro he
        rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
        have follow := he.2 x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
        have hxN : x ∉ G.neighborFinset v := by
          intro hx
          have hy := follow.mp hx
          rw [mem_neighborFinset] at hx hy
          exact tf {v, x, y} (is3Clique_triple_iff.2 ⟨hx, hy, he.1⟩)
        have hyN : y ∉ G.neighborFinset v := fun hy => hxN (follow.mpr hy)
        have hxv : x ≠ v := by
          intro h
          subst x
          exact hyN ((mem_neighborFinset _ _ _).2 he.1)
        have hyv : y ≠ v := by
          intro h
          subst y
          exact hxN ((mem_neighborFinset _ _ _).2 he.1.symm)
        have hx : x ∈ W := by
          change x ∈ rc G v
          rw [rc, Finset.mem_compl, Finset.mem_insert, not_or]
          exact ⟨hxv, hxN⟩
        have hy : y ∈ W := by
          change y ∈ rc G v
          rw [rc, Finset.mem_compl, Finset.mem_insert, not_or]
          exact ⟨hyv, hyN⟩
        rw [Finset.mem_map]
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet, comap_adj]
        exact he.1
    · intro he
      obtain ⟨original, horiginal, rfl⟩ := Finset.mem_map.mp he
      induction original using Sym2.ind with
      | h x y =>
        rw [mem_edgeFinset, mem_edgeSet, comap_adj] at horiginal
        change s((x : V), (y : V)) ∈ G.edgeFinset.filter _
        rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        refine ⟨horiginal, ?_⟩
        have hxW : (x : V) ∈ W := x.property
        have hyW : (y : V) ∈ W := y.property
        change (x : V) ∈ rc G v at hxW
        change (y : V) ∈ rc G v at hyW
        rw [rc, Finset.mem_compl, Finset.mem_insert, not_or] at hxW hyW
        have hxN := hxW.2
        have hyN := hyW.2
        simp only [Sym2.mem_iff]
        rintro a (rfl | rfl) b (rfl | rfl) <;> simp [hxN, hyN]
  rw [equal, Finset.card_map]


open scoped Classical in
theorem rcb (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v : Fin 25) (d13 : G.degree v = 13)
    (residual : 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) :
    26 ≤ (G.induce (rc G v : Set (Fin 25))).edgeFinset.card ∧
      (G.induce (rc G v : Set (Fin 25))).edgeFinset.card ≤ 30 := by
  rw [rce G tf v] at residual
  refine ⟨residual, ?_⟩
  have coreFree : (G.induce (rc G v : Set (Fin 25))).CliqueFree 3 :=
    tf.comap (Embedding.induce _).isContained
  have bound := CliqueFree.card_edgeFinset_le (r := 2) coreFree
  have card : Fintype.card ↑(↑(rc G v) : Set (Fin 25)) = 11 := by
    have h : Fintype.card ↑(↑(rc G v) : Set (Fin 25)) = (rc G v).card := by simp
    exact h.trans (rcc G v d13)
  dsimp only at bound
  rw [card] at bound
  norm_num at bound
  exact bound


open scoped Classical in
omit [DecidableEq V] in
/-- A six-vertex triangle-free core with nine edges is K3,3, represented
by the parity bipartition of the canonical Turán graph. -/
theorem sixm (H : SimpleGraph V) (nv : Fintype.card V = 6)
    (tf : H.CliqueFree 3) (edges : H.edgeFinset.card = 9) :
    Nonempty (H ≃g turanGraph 6 2) := by
  have maximal : H.IsTuranMaximal 2 := by
    refine ⟨tf, ?_⟩
    intro G _ free
    have bound := CliqueFree.card_edgeFinset_le (r := 2) free
    dsimp only at bound
    rw [nv] at bound
    rw [edges]
    norm_num at bound
    exact bound
  have iso := maximal.nonempty_iso_turanGraph
  rwa [nv] at iso

end RootedGraph

end D

namespace RC

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def nr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V) : Finset V :=
  S.filter (G.Adj a)

def inc (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V) :
    Finset (Sym2 V) :=
  (nr G a S).map ⟨fun x => s(a, x), by
    intro x y hp
    rcases Sym2.eq_iff.mp hp with h | h
    · exact h.2
    · exact h.2.trans h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem icc (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V) :
    (inc G a S).card = (nr G a S).card :=
  Finset.card_map _

omit [Fintype V] [DecidableEq V] in
theorem mInc (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} {S : Finset V}
    (hadj : G.Adj a b) (hb : b ∈ S) : s(a, b) ∈ inc G a S := by
  exact Finset.mem_map.2 ⟨b, Finset.mem_filter.2 ⟨hb, hadj⟩, rfl⟩

def mo (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))

theorem mMo (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} {S : Finset V} :
    s(a, b) ∈ mo G S ↔ G.Adj a b ∧ (a ∈ S ↔ b ∈ S) := by
  simp only [mo, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
  rw [OMA.R_Erdos23_erdos_23_variants_n5_R1.same_mk]

theorem mmat (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidablePred (fun e : Sym2 V => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))] :
    mo G S = G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
  ext e
  simp only [mo, Finset.mem_filter]

omit [Fintype V] [DecidableEq V] in
theorem ain (G : SimpleGraph V) (tf : G.CliqueFree 3)
    {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) : ¬ G.Adj a b := by
  intro h
  exact tf {v, a, b} (is3Clique_triple_iff.2 ⟨ha, hb, h⟩)

omit [DecidableEq V] in
theorem nind (G : SimpleGraph V) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v : V) :
    ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b := by
  intro a ha b hb
  exact ain G tf ((mem_neighborFinset G v a).mp ha)
    ((mem_neighborFinset G v b).mp hb)

theorem rct (G : SimpleGraph V) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v : V) {L R : Finset V}
    (left : L = (G.neighborFinset v)ᶜ \ R) :
    ∃ S : Finset V, (mo G S).card ≤ ((mo G L) ∩ (mo G (G.neighborFinset v))).card +
      ∑ a ∈ G.neighborFinset v, min (nr G a L).card (nr G a R).card := by
  let A := G.neighborFinset v
  let cheaper := fun a => (nr G a L).card ≤ (nr G a R).card
  let S := L ∪ A.filter cheaper
  let pieces := fun a => inc G a (if cheaper a then L else R)
  have sd (a : V) (ha : a ∈ A) : a ∈ S ↔ cheaper a := by
    have hn : a ∉ L := by simp [left, A, ha]
    simp [S, hn, ha]
  have outs (a : V) (ha : a ∉ A) : a ∈ S ↔ a ∈ L := by
    simp [S, ha]
  have right_side (a : V) (ha : a ∉ A) : a ∈ R ↔ a ∉ L := by
    simp [left, A, ha]
  have cover : mo G S ⊆ ((mo G L) ∩ (mo G A)) ∪ A.biUnion pieces := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨adj, same⟩ := (mMo G).mp he
      by_cases ha : a ∈ A
      · have hb : b ∉ A := fun h => nind G tf v a ha b h adj
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩)
        have relevant : cheaper a ↔ b ∈ L := (sd a ha).symm.trans
          (same.trans (outs b hb))
        by_cases hc : cheaper a
        · simpa only [pieces, if_pos hc] using mInc G adj (relevant.mp hc)
        · simpa only [pieces, if_neg hc] using
            mInc G adj ((right_side b hb).mpr (fun hl => hc (relevant.mpr hl)))
      · by_cases hb : b ∈ A
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, ?_⟩)
          rw [Sym2.eq_swap]
          have relevant : cheaper b ↔ a ∈ L := (sd b hb).symm.trans
            (same.symm.trans (outs a ha))
          by_cases hc : cheaper b
          · simpa only [pieces, if_pos hc] using mInc G adj.symm (relevant.mp hc)
          · simpa only [pieces, if_neg hc] using
              mInc G adj.symm ((right_side a ha).mpr (fun hl => hc (relevant.mpr hl)))
        · refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨?_, ?_⟩)
          · exact (mMo G).mpr ⟨adj, (outs a ha).symm.trans (same.trans (outs b hb))⟩
          · exact (mMo G).mpr ⟨adj, by simp [ha, hb]⟩
  refine ⟨S, (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)⟩
  apply Nat.add_le_add_left
  refine Finset.card_biUnion_le.trans ?_
  apply Finset.sum_le_sum
  intro a _
  change (inc G a (if cheaper a then L else R)).card ≤ _
  rw [icc]
  by_cases hc : cheaper a
  · simp [hc, Nat.min_eq_left (show (nr G a L).card ≤ (nr G a R).card from hc)]
  · simp [hc, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hc))]


theorem cend (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (tf : G.CliqueFree 3) {x y : V}
    (edge : s(x, y) ∈ mo G (G.neighborFinset v)) :
    x ∈ (insert v (G.neighborFinset v))ᶜ ∧ y ∈ (insert v (G.neighborFinset v))ᶜ := by
  obtain ⟨adj, same⟩ := (mMo G).mp edge
  have nx : x ∉ G.neighborFinset v := fun hx => nind G tf v
    x hx y (same.mp hx) adj
  have ny : y ∉ G.neighborFinset v := fun hy => nx (same.mpr hy)
  have hx : x ≠ v := by
    rintro rfl
    exact ny ((mem_neighborFinset _ _ _).mpr adj)
  have hy : y ≠ v := by
    rintro rfl
    exact nx ((mem_neighborFinset _ _ _).mpr adj.symm)
  simp only [Finset.mem_compl, Finset.mem_insert, not_or]
  exact ⟨⟨hx, nx⟩, hy, ny⟩


end RC

namespace OC

open SimpleGraph

variable {V : Type}

theorem boec (G : SimpleGraph V)
    (allEven : ∀ a (w : G.Walk a a), Even w.length) :
    G.IsBipartite := by
  classical
  let root := fun a => Quot.out (G.connectedComponentMk a)
  have reachable (a) : G.Reachable (root a) a :=
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk a))
  let path : ∀ a, G.Walk (root a) a := fun a => (reachable a).some
  let color : V → Fin 2 := fun a => if Even (path a).length then 0 else 1
  refine ⟨Coloring.mk color ?_⟩
  intro a b hab
  have sameRoot : root a = root b := congrArg Quot.out
    (ConnectedComponent.connectedComponentMk_eq_of_adj hab)
  let tail : G.Walk (root a) b := (path b).copy sameRoot.symm rfl
  have parity := allEven (root a) (((path a).concat hab).append tail.reverse)
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, tail, Walk.length_copy]
    at parity
  dsimp only [color]
  split_ifs with ha hb hb
  · simp only [Nat.even_iff] at parity ha hb
    omega
  · decide
  · decide
  · simp only [Nat.even_iff] at parity ha hb
    omega

theorem oonb (G : SimpleGraph V) (nb : ¬ G.IsBipartite) :
    ∃ (a : V) (w : G.Walk a a), Odd w.length := by
  by_contra absent
  apply nb
  apply boec
  intro a w
  exact Nat.not_odd_iff_even.mp (fun hw => absent ⟨a, w, hw⟩)

theorem so (G : SimpleGraph V) (nb : ¬ G.IsBipartite) :
    ∃ (a : V) (w : G.Walk a a), Odd w.length ∧
      ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length := by
  classical
  let data (n : ℕ) := ∃ (a : V) (w : G.Walk a a), Odd w.length ∧ w.length = n
  obtain ⟨a, w, odd⟩ := oonb G nb
  have existsData : ∃ n, data n := ⟨w.length, a, w, odd, rfl⟩
  obtain ⟨start, cycle, cycleOdd, minimal⟩ := Nat.find_spec existsData
  refine ⟨start, cycle, cycleOdd, ?_⟩
  intro b u oddU
  rw [minimal]
  exact Nat.find_min' existsData ⟨b, u, oddU, rfl⟩

/-- The two arcs of a sht odd closed walk admit no path shorter than both
arcs between their endpoints. The path would give two shorter closed walks
of opposite parity. -/
theorem ssc {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    {i j : ℕ} (ij : i ≤ j) (last : j ≤ w.length)
    (p : G.Walk (w.getVert i) (w.getVert j)) :
    min (j - i) (w.length - (j - i)) ≤ p.length := by
  by_contra! h
  have first : p.length < j - i := lt_of_lt_of_le h (Nat.min_le_left _ _)
  have second : p.length < w.length - (j - i) := lt_of_lt_of_le h (Nat.min_le_right _ _)
  have target : (w.drop i).getVert (j - i) = w.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le ij]
  let middle := ((w.drop i).take (j - i)).copy rfl target
  let arcA : G.Walk (w.getVert i) (w.getVert i) := middle.append p.reverse
  let arcB : G.Walk a a := ((w.take i).append p).append (w.drop j)
  have lengthA : arcA.length = (j - i) + p.length := by
    simp only [arcA, middle, Walk.length_append, Walk.length_copy, Walk.take_length,
      Walk.drop_length, Walk.length_reverse]
    rw [min_eq_left (by omega)]
  have lengthB : arcB.length = i + p.length + (w.length - j) := by
    simp only [arcB, Walk.length_append, Walk.take_length, Walk.drop_length]
    rw [min_eq_left (ij.trans last)]
  have hA : ¬ Odd arcA.length := fun h => by
    have bound := sht _ arcA h
    omega
  have hB : ¬ Odd arcB.length := fun h => by
    have bound := sht _ arcB h
    omega
  simp only [Nat.odd_iff] at odd hA hB
  omega

theorem sgi {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) :
    Function.Injective (fun i : Fin w.length => w.getVert i.val) := by
  intro i j eq
  suffices noOrder : ∀ (i j : Fin w.length), i.val < j.val →
      w.getVert i.val ≠ w.getVert j.val by
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (noOrder i j lt eq).elim
    · exact Fin.ext same
    · exact (noOrder j i gt eq.symm).elim
  intro l r order same
  have length := ssc odd sht (Nat.le_of_lt order) (Nat.le_of_lt r.isLt)
    ((Walk.nil : G.Walk (w.getVert l.val) (w.getVert l.val)).copy rfl same)
  simp only [Walk.length_copy, Walk.length_nil] at length
  have lpos : 0 < r.val - l.val := by omega
  have rpos : 0 < w.length - (r.val - l.val) := by have := r.isLt; omega
  omega


theorem sll {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (tf : G.CliqueFree 3) (odd : Odd w.length) : 5 ≤ w.length := by
  classical
  have not1 : w.length ≠ 1 := fun h => G.irrefl (w.adj_of_length_eq_one h)
  have not3 : w.length ≠ 3 := by
    intro h
    have e01 := w.adj_getVert_succ (i := 0) (by omega)
    have e12 := w.adj_getVert_succ (i := 1) (by omega)
    have e23 := w.adj_getVert_succ (i := 2) (by omega)
    change G.Adj (w.getVert 2) (w.getVert 3) at e23
    rw [← h, Walk.getVert_length] at e23
    rw [Walk.getVert_zero] at e01
    exact tf {a, w.getVert 1, w.getVert 2}
      (is3Clique_triple_iff.mpr ⟨e01, e23.symm, e12⟩)
  simp only [Nat.odd_iff] at odd
  omega

theorem see {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    {i j : Fin w.length} (lt : i.val < j.val)
    (edge : G.Adj (w.getVert i.val) (w.getVert j.val)) :
    j.val = i.val + 1 ∨ j.val + 1 = i.val + w.length := by
  have bound := ssc odd sht lt.le j.isLt.le edge.toWalk
  rw [Adj.length_toWalk] at bound
  have jlt := j.isLt
  omega

theorem sno {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (tf : G.CliqueFree 3) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    {v : V} {i j : Fin w.length} (lt : i.val < j.val)
    (left : G.Adj v (w.getVert i.val)) (right : G.Adj v (w.getVert j.val)) :
    j.val = i.val + 2 ∨ j.val + 2 = i.val + w.length := by
  classical
  have bound := ssc odd sht lt.le j.isLt.le
    (left.symm.toWalk.concat right)
  rw [Walk.length_concat, Adj.length_toWalk] at bound
  have miss : ¬ G.Adj (w.getVert i.val) (w.getVert j.val) := fun h =>
    tf {v, w.getVert i.val, w.getVert j.val}
      (is3Clique_triple_iff.mpr ⟨left, right, h⟩)
  have not1 : j.val ≠ i.val + 1 := fun h =>
    miss (h ▸ w.adj_getVert_succ i.isLt)
  have notWrap : j.val + 1 ≠ i.val + w.length := by
    intro h
    have jlt := j.isLt
    have hi0 : i.val = 0 := by omega
    have last : j.val + 1 = w.length := by omega
    have edge := w.adj_getVert_succ j.isLt
    rw [last, Walk.getVert_length] at edge
    apply miss
    rw [hi0, Walk.getVert_zero]
    exact edge.symm
  have jlt := j.isLt
  omega

private theorem no_two_step_triplet (n i j k : ℕ) (hl : 5 ≤ n) (odd : Odd n)
    (hi : i < n) (hj : j < n) (hk : k < n)
    (ij : j = i + 2 ∨ j + 2 = i + n ∨ i = j + 2 ∨ i + 2 = j + n)
    (ik : k = i + 2 ∨ k + 2 = i + n ∨ i = k + 2 ∨ i + 2 = k + n)
    (jk : k = j + 2 ∨ k + 2 = j + n ∨ j = k + 2 ∨ j + 2 = k + n) :
    False := by
  simp only [Nat.odd_iff] at odd
  omega

open scoped Classical in
theorem shortest_at_most_two_neighbors {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (tf : G.CliqueFree 3) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) (v : V) :
    (Finset.univ.filter (fun i : Fin w.length => G.Adj v (w.getVert i.val))).card ≤ 2 := by
  by_contra! tooMany
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.mp tooMany
  have nr (l r : Fin w.length) (ne : l ≠ r)
      (hl : G.Adj v (w.getVert l.val)) (hr : G.Adj v (w.getVert r.val)) :
      r.val = l.val + 2 ∨ r.val + 2 = l.val + w.length ∨
        l.val = r.val + 2 ∨ l.val + 2 = r.val + w.length := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · rcases sno tf odd sht lt hl hr with a | b
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (sno tf odd sht gt hr hl))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  exact no_two_step_triplet w.length i.val j.val k.val
    (sll tf odd) odd i.isLt j.isLt k.isLt
    (nr i j ij hi hj) (nr i k ik hi hk) (nr j k jk hj hk)


section Counting

open Finset
open scoped Classical

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cyv {a : V} (w : G.Walk a a) : Finset V :=
  univ.image (fun i : Fin w.length => w.getVert i.val)

def cye {a : V} (w : G.Walk a a) : Finset (Sym2 V) :=
  univ.image (fun i : Fin w.length => s(w.getVert i.val, w.getVert ((i.val + 1) % w.length)))

omit [Fintype V] [DecidableRel G.Adj] in
theorem mcv {a : V} (w : G.Walk a a) (x : V) :
    x ∈ cyv w ↔ ∃ i : Fin w.length, w.getVert i.val = x := by
  simp [cyv]

omit [Fintype V] [DecidableRel G.Adj] in
theorem ccv {a : V} (w : G.Walk a a) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) :
    (cyv w).card = w.length := by
  rw [cyv, Finset.card_image_of_injective _ (sgi odd sht)]
  simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_cycleEdges_of_adj {a : V} (w : G.Walk a a) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    {x y : V} (hx : x ∈ cyv w) (hy : y ∈ cyv w) (adj : G.Adj x y) :
    s(x, y) ∈ cye w := by
  obtain ⟨i, rfl⟩ := (mcv w x).mp hx
  obtain ⟨j, rfl⟩ := (mcv w y).mp hy
  have ordered (i j : Fin w.length) (lt : i.val < j.val)
      (adj : G.Adj (w.getVert i.val) (w.getVert j.val)) :
      s(w.getVert i.val, w.getVert j.val) ∈ cye w := by
    rcases see odd sht lt adj with next | wrap
    · apply Finset.mem_image.mpr
      refine ⟨i, mem_univ i, ?_⟩
      rw [← next, Nat.mod_eq_of_lt j.isLt]
    · have jl := j.isLt
      have i0 : i.val = 0 := by omega
      have jw : j.val + 1 = w.length := by omega
      apply Finset.mem_image.mpr
      refine ⟨j, mem_univ j, ?_⟩
      rw [jw, Nat.mod_self, i0, Sym2.eq_swap]
  have ne : i ≠ j := fun h => G.irrefl (h ▸ adj)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered i j lt adj
  · rw [Sym2.eq_swap]
    exact ordered j i gt adj.symm

omit [Fintype V] in
theorem ccn {a x : V} (w : G.Walk a a) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    (tf : G.CliqueFree 3) :
    (RC.nr G x (cyv w)).card ≤ 2 := by
  rw [RC.nr, cyv, Finset.filter_image,
    Finset.card_image_of_injective _ (sgi odd sht)]
  convert shortest_at_most_two_neighbors tf odd sht x using 1
  congr 1
  ext i
  simp

theorem ccore {a : V} (w : G.Walk a a) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) :
    G.edgeFinset.card ≤ w.length + (∑ x ∈ (cyv w)ᶜ,
      (RC.nr G x (cyv w)).card) +
      (G.induce (↑((cyv w)ᶜ) : Set V)).edgeFinset.card := by
  let C := cyv w
  let O := Cᶜ
  let U : Set V := O
  let coeEdge : Sym2 U ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let outs := (G.induce U).edgeFinset.map coeEdge
  let cross := O.biUnion (fun x => RC.inc G x C)
  have cover : G.edgeFinset ⊆ (cye w ∪ cross) ∪ outs := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have adj := mem_edgeFinset.mp he
      rw [mem_edgeSet] at adj
      by_cases hx : x ∈ C
      · by_cases hy : y ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_cycleEdges_of_adj w odd sht hx hy adj))
        · apply Finset.mem_union_left _
          apply Finset.mem_union_right _
          apply Finset.mem_biUnion.mpr
          refine ⟨y, Finset.mem_compl.mpr hy, ?_⟩
          rw [Sym2.eq_swap]
          exact RC.mInc G adj.symm hx
      · by_cases hy : y ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨x, Finset.mem_compl.mpr hx,
              RC.mInc G adj hy⟩))
        · apply Finset.mem_union_right _
          apply Finset.mem_map.mpr
          refine ⟨s(⟨x, Finset.mem_compl.mpr hx⟩, ⟨y, Finset.mem_compl.mpr hy⟩), ?_, rfl⟩
          rw [mem_edgeFinset, mem_edgeSet, comap_adj]
          exact adj
  have cycleBound : (cye w).card ≤ w.length := by
    unfold cye
    simpa using Finset.card_image_le
      (s := (univ : Finset (Fin w.length)))
      (f := fun i => s(w.getVert i.val, w.getVert ((i.val + 1) % w.length)))
  have crossBound : cross.card ≤ ∑ x ∈ O, (RC.nr G x C).card := by
    unfold cross
    simpa only [RC.icc] using
      (Finset.card_biUnion_le (s := O) (t := fun x => RC.inc G x C))
  have outCard : outs.card = (G.induce U).edgeFinset.card := by simp [outs]
  calc
    G.edgeFinset.card ≤ ((cye w ∪ cross) ∪ outs).card := Finset.card_le_card cover
    _ ≤ (cye w ∪ cross).card + outs.card := Finset.card_union_le _ _
    _ ≤ (cye w).card + cross.card + outs.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ w.length + (∑ x ∈ O, (RC.nr G x C).card) +
          (G.induce U).edgeFinset.card := by omega


private theorem dens (k crs outs : ℕ)
    (lo : 5 ≤ k) (hi : k ≤ 11) (odd : Odd k)
    (crossingBound : crs ≤ 2 * (11 - k))
    (outsideBound : outs ≤ ((11 - k) ^ 2 - ((11 - k) % 2) ^ 2) * (2 - 1) /
      (2 * 2) + ((11 - k) % 2).choose 2)
    (dense : 26 ≤ k + crs + outs) :
    k = 5 ∧ crs = 12 ∧ outs = 9 := by
  interval_cases k <;> norm_num [Nat.odd_iff] at * <;> omega

theorem dec (nv : Fintype.card V = 11)
    (tf : G.CliqueFree 3) (dense : 26 ≤ G.edgeFinset.card)
    (nb : ¬ G.IsBipartite) :
    ∃ (a : V) (w : G.Walk a a), w.length = 5 ∧ Odd w.length ∧
      (∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) ∧
      (G.induce (↑((cyv w)ᶜ) : Set V)).edgeFinset.card = 9 ∧
      ∀ x ∉ cyv w, (RC.nr G x (cyv w)).card = 2 := by
  obtain ⟨a, w, odd, sht⟩ := so G nb
  let C := cyv w
  let O := Cᶜ
  let U : Set V := O
  let outs := (G.induce U).edgeFinset.card
  let nearC := fun x => (RC.nr G x C).card
  let crs := ∑ x ∈ O, nearC x
  have cardC : C.card = w.length := ccv w odd sht
  have cardO : O.card = 11 - w.length := by
    change Cᶜ.card = _
    rw [Finset.card_compl, nv, cardC]
  have cardU : Fintype.card U = 11 - w.length := by
    have coeCard : Fintype.card U = O.card := by simp [U]
    exact coeCard.trans cardO
  have lengthBound : w.length ≤ 11 :=
    cardC ▸ nv ▸ Finset.card_le_univ C
  have nearBound (x : V) : nearC x ≤ 2 :=
    ccn w odd sht tf
  have crossingBound : crs ≤ 2 * (11 - w.length) := by
    calc
      crs ≤ ∑ _x ∈ O, (2 : ℕ) := Finset.sum_le_sum (fun x _ => nearBound x)
      _ = _ := by simp [cardO, Nat.mul_comm]
  have outsideFree : (G.induce U).CliqueFree 3 :=
    tf.comap (Embedding.induce _).isContained
  have outsideBound := CliqueFree.card_edgeFinset_le (r := 2) outsideFree
  dsimp only at outsideBound
  rw [cardU] at outsideBound
  have enough : 26 ≤ w.length + crs + outs :=
    dense.trans (ccore w odd sht)
  obtain ⟨five, twelve, nine⟩ := dens w.length crs outs
    (sll tf odd) lengthBound odd crossingBound outsideBound enough
  refine ⟨a, w, five, odd, sht, nine, ?_⟩
  intro x hx
  change nearC x = 2
  by_contra ne
  have lt := lt_of_le_of_ne (nearBound x) ne
  have sumLt := Finset.sum_lt_sum (fun y (_ : y ∈ O) => nearBound y)
    ⟨x, Finset.mem_compl.mpr hx, lt⟩
  have exactSum : (∑ _x ∈ O, (2 : ℕ)) = 12 := by simp [cardO, five]
  change crs < _ at sumLt
  omega

end Counting

end OC

namespace Ct

open SimpleGraph Finset RC
open scoped Classical

def cyc (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

instance (i j : Fin 5) : Decidable (cyc i j) := inferInstanceAs (Decidable (_ ∨ _))

def sd (i : Fin 5) : Prop := i = 0 ∨ i = 2 ∨ i = 3

instance (i : Fin 5) : Decidable (sd i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem sse : ∀ i j : Fin 5, cyc i j → (sd i ↔ sd j) →
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by decide +kernel

theorem osn : ∀ i j : Fin 5, ¬ sd i → sd j → ¬ cyc i j →
    (i = 1 ∧ j = 3) ∨ (i = 4 ∧ j = 2) := by decide +kernel

theorem cot (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v : Fin 25) (d13 : G.degree v = 13)
    (tag : {x : Fin 25 // x ∈ (insert v (G.neighborFinset v))ᶜ} → Fin 5)
    (shape : ∀ x y, G.Adj x.val y.val ↔ cyc (tag x) (tag y))
    (onlyTwo : ∀ x y, tag x = 2 → tag y = 2 → x = y)
    (onlyThree : ∀ x y, tag x = 3 → tag y = 3 → x = y) :
    ∃ S : Finset (Fin 25), (mo G S).card ≤ 14 := by
  classical
  let A := G.neighborFinset v
  let W := (insert v A)ᶜ
  let L := W.filter (fun x => ∃ hx : x ∈ W, sd (tag ⟨x, hx⟩))
  let R := Aᶜ \ L
  have memW (x : Fin 25) : x ∈ W ↔ x ≠ v ∧ x ∉ A := by
    simp only [W, Finset.mem_compl, Finset.mem_insert, not_or]
  have ltag (x : Fin 25) (hx : x ∈ W) : x ∈ L ↔ sd (tag ⟨x, hx⟩) := by
    constructor
    · intro h
      obtain ⟨h', hs⟩ := (Finset.mem_filter.mp h).2
      exact hs
    · intro h
      exact Finset.mem_filter.mpr ⟨hx, hx, h⟩
  have sub : L ⊆ Aᶜ := fun x hx =>
    Finset.mem_compl.mpr ((memW x).mp (Finset.mem_filter.mp hx).1).2
  have left : L = Aᶜ \ R := by
    ext x
    have implies : x ∈ L → x ∈ Aᶜ := fun h => sub h
    change x ∈ L ↔ x ∈ Aᶜ \ (Aᶜ \ L)
    simp only [Finset.mem_sdiff]
    tauto
  have monoEnds (e : Sym2 (Fin 25)) (he : e ∈ mo G L ∩ mo G A) :
      ∃ x y : {x : Fin 25 // x ∈ W}, tag x = 2 ∧ tag y = 3 ∧ s(x.val, y.val) = e := by
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hl, hn⟩ := Finset.mem_inter.mp he
      obtain ⟨adj, same⟩ := (mMo G).mp hl
      have ⟨hx, hy⟩ := cend G v tf hn
      have equal := (ltag x hx).symm.trans (same.trans (ltag y hy))
      rcases sse (tag ⟨x, hx⟩) (tag ⟨y, hy⟩) ((shape _ _).mp adj) equal with h | h
      · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h.1, h.2, rfl⟩
      · exact ⟨⟨y, hy⟩, ⟨x, hx⟩, h.2, h.1, Sym2.eq_swap⟩
  have monoBound : (mo G L ∩ mo G A).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨x, y, x2, y3, rfl⟩ := monoEnds e he
    obtain ⟨x', y', x'2, y'3, rfl⟩ := monoEnds f hf
    rw [onlyTwo x x' x2 x'2, onlyThree y y' y3 y'3]
  have cheapest (a : Fin 25) : min (nr G a L).card (nr G a R).card ≤ 1 := by
    by_contra! tooMuch
    have hL := lt_of_lt_of_le tooMuch (Nat.min_le_left (nr G a L).card (nr G a R).card)
    have hR := lt_of_lt_of_le tooMuch (Nat.min_le_right (nr G a L).card (nr G a R).card)
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.mp hL
    have hasB : ∃ b ∈ nr G a R, b ≠ v := by
      by_contra! no
      have leOne : (nr G a R).card ≤ 1 := Finset.card_le_one.mpr
        (fun s hs t ht => (no s hs).trans (no t ht).symm)
      omega
    obtain ⟨b, hb, bv⟩ := hasB
    have ⟨hbR, adjb⟩ := Finset.mem_filter.mp hb
    have br := Finset.mem_sdiff.mp hbR
    have hbW : b ∈ W := (memW b).mpr ⟨bv, Finset.mem_compl.mp br.1⟩
    have notSide : ¬ sd (tag ⟨b, hbW⟩) := fun hs => br.2 ((ltag b hbW).mpr hs)
    have trueType (c : Fin 25) (hc : c ∈ nr G a L) :
        ∃ hcW : c ∈ W, (tag ⟨b, hbW⟩ = 1 ∧ tag ⟨c, hcW⟩ = 3) ∨
          (tag ⟨b, hbW⟩ = 4 ∧ tag ⟨c, hcW⟩ = 2) := by
      obtain ⟨hcL, adjc⟩ := Finset.mem_filter.mp hc
      have hcW : c ∈ W := (Finset.mem_filter.mp hcL).1
      have noAdj := ain G tf adjb adjc
      exact ⟨hcW, osn _ _ notSide ((ltag c hcW).mp hcL)
        (fun cycle => noAdj ((shape _ _).mpr cycle))⟩
    obtain ⟨hxW, hxt⟩ := trueType x hx
    obtain ⟨hyW, hyt⟩ := trueType y hy
    rcases hxt with hxt | hxt <;> rcases hyt with hyt | hyt
    · exact xy (congrArg Subtype.val (onlyThree _ _ hxt.2 hyt.2))
    · exact (by decide : (1 : Fin 5) ≠ 4) (hxt.1.symm.trans hyt.1)
    · exact (by decide : (4 : Fin 5) ≠ 1) (hxt.1.symm.trans hyt.1)
    · exact xy (congrArg Subtype.val (onlyTwo _ _ hxt.2 hyt.2))
  obtain ⟨S, budget⟩ := rct G tf v left
  refine ⟨S, budget.trans ?_⟩
  have total : (∑ a ∈ A, min (nr G a L).card (nr G a R).card) ≤ 13 := by
    calc
      _ ≤ ∑ _a ∈ A, (1 : ℕ) := Finset.sum_le_sum (fun a _ => cheapest a)
      _ = 13 := by simp [A, card_neighborFinset_eq_degree, d13]
  change (mo G L ∩ mo G A).card +
    (∑ a ∈ A, min (nr G a L).card (nr G a R).card) ≤ 14
  omega

end Ct

namespace CM

open SimpleGraph Finset OC Ct D
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

private theorem cyclic_nat : ∀ i j : Fin 5, cyc i j ↔
    j.val = i.val + 1 ∨ j.val + 1 = i.val + 5 ∨
      i.val = j.val + 1 ∨ i.val + 1 = j.val + 5 := by decide +kernel

private theorem cpy : ∀ i j : Fin 5, cyc i j ↔
    j = i - 1 ∨ j = i + 1 := by decide +kernel

private theorem cdis : ∀ i j : Fin 5,
    Disjoint (cp i) (cp j) ↔ cyc i j := by decide +kernel

private theorem pte : ∀ i j : Fin 5, i ≠ j → ¬ cyc i j →
    ∃ t : Fin 5, ({i, j} : Finset (Fin 5)) = cp t := by decide +kernel

private theorem ncs : ∀ i : Fin 5, ¬ cyc i i := by decide +kernel

private theorem ncwn : ∀ t i j : Fin 5,
    i ∈ cp t → j ∈ cp t → ¬ cyc i j := by decide +kernel

private theorem ctr : ∀ i j c : Fin 5,
    cyc (i - c) (j - c) ↔ cyc i j := by decide +kernel

private theorem otr : ∀ i c : Fin 5,
    i = c ∨ i ∈ cp c → i - c ≠ 2 ∧ i - c ≠ 3 := by decide +kernel

private theorem tinj : ∀ i j c : Fin 5,
    i - c = j - c → i = j := by decide +kernel

private theorem pm (i j : Fin 5) : i ∈ cp j ↔ cyc j i := by
  rw [cpy]
  simp [cp]

private theorem cfl (i j : Fin 5) : cyc i j ↔ cyc j i :=
  or_comm

def cv {a : V} (w : G.Walk a a) (i : Fin 5) : V := w.getVert i.val

theorem cvi {a : V} (w : G.Walk a a) (h5 : w.length = 5)
    (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length) :
    Function.Injective (cv w) := by
  intro i j eq
  have h := sgi odd sht (a₁ := i.cast h5.symm)
    (a₂ := j.cast h5.symm) eq
  exact Fin.ext (congrArg (fun k : Fin w.length => k.val) h)

theorem mf5 [DecidableEq V] {a : V} (w : G.Walk a a)
    (h5 : w.length = 5) (x : V) : x ∈ cyv w ↔ ∃ i : Fin 5, cv w i = x := by
  rw [mcv]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.cast h5, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.cast h5.symm, hi⟩

theorem cva {a : V} (w : G.Walk a a) (h5 : w.length = 5)
    (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    (i j : Fin 5) : G.Adj (cv w i) (cv w j) ↔ cyc i j := by
  have forward (i j : Fin 5) (lt : i.val < j.val) (adj : G.Adj (cv w i) (cv w j)) :
      j.val = i.val + 1 ∨ j.val + 1 = i.val + 5 := by
    have step := see odd sht (i := i.cast h5.symm) (j := j.cast h5.symm)
      lt adj
    simpa only [Fin.val_cast, h5] using step
  have ordinary (i j : Fin 5) (step : j.val = i.val + 1) : G.Adj (cv w i) (cv w j) := by
    unfold cv
    rw [step]
    exact w.adj_getVert_succ (by rw [h5]; exact i.isLt)
  have wrap (i j : Fin 5) (step : j.val + 1 = i.val + 5) : G.Adj (cv w i) (cv w j) := by
    have hlt := j.isLt
    have hz : i.val = 0 := by omega
    have last : j.val + 1 = w.length := by omega
    have adj := w.adj_getVert_succ (i := j.val) (by rw [h5]; exact j.isLt)
    rw [last, Walk.getVert_length] at adj
    unfold cv
    rw [hz, Walk.getVert_zero]
    exact adj.symm
  rw [cyclic_nat]
  constructor
  · intro adj
    have ne : i ≠ j := fun h => G.irrefl (h ▸ adj)
    rcases lt_or_gt_of_ne ne with lt | gt
    · rcases forward i j lt adj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (forward j i gt adj.symm))
  · rintro (h | h | h | h)
    · exact ordinary i j h
    · exact wrap i j h
    · exact (ordinary j i h).symm
    · exact (wrap j i h).symm

theorem att [DecidableEq V] [DecidableRel G.Adj] {a : V}
    (w : G.Walk a a) (h5 : w.length = 5) (odd : Odd w.length)
    (sht : ∀ b (u : G.Walk b b), Odd u.length → w.length ≤ u.length)
    (tf : G.CliqueFree 3) (x : V)
    (two : (RC.nr G x (cyv w)).card = 2) :
    ∃ t : Fin 5, ∀ i : Fin 5, G.Adj x (cv w i) ↔ i ∈ cp t := by
  obtain ⟨u, v, ne, pair⟩ := Finset.card_eq_two.mp two
  have memU : u ∈ RC.nr G x (cyv w) := by rw [pair]; simp
  have memV : v ∈ RC.nr G x (cyv w) := by rw [pair]; simp
  obtain ⟨hu, xu⟩ := Finset.mem_filter.mp memU
  obtain ⟨hv, xv⟩ := Finset.mem_filter.mp memV
  obtain ⟨i, rfl⟩ := (mf5 w h5 u).mp hu
  obtain ⟨j, rfl⟩ := (mf5 w h5 v).mp hv
  have diff : i ≠ j := fun eq => ne (congrArg (cv w) eq)
  have notCyclic : ¬ cyc i j := fun h => RC.ain G tf
    xu xv ((cva w h5 odd sht i j).mpr h)
  obtain ⟨t, ht⟩ := pte i j diff notCyclic
  refine ⟨t, fun k => ?_⟩
  have embed : cv w k ∈ cyv w := (mf5 w h5 _).mpr ⟨k, rfl⟩
  have nr : G.Adj x (cv w k) ↔ cv w k ∈ RC.nr G x (cyv w) :=
    ⟨fun e => Finset.mem_filter.mpr ⟨embed, e⟩, fun e => (Finset.mem_filter.mp e).2⟩
  rw [nr, pair, ← ht]
  simp only [Finset.mem_insert, Finset.mem_singleton, (cvi w h5 odd sht).eq_iff]

def e6 (i : Fin 3) : Fin 6 := ⟨2 * i.val, by have := i.isLt; omega⟩

def o6 (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private theorem p6 : ∀ i : Fin 6, (∃ j : Fin 3, i = e6 j) ∨
    (∃ j : Fin 3, i = o6 j) := by decide +kernel

private theorem a6 : ∀ i j : Fin 3, (turanGraph 6 2).Adj (e6 i) (o6 j) := by
  decide +kernel

private theorem even_nonedges6 : ∀ i j : Fin 3, ¬ (turanGraph 6 2).Adj (e6 i) (e6 j) := by
  decide +kernel

private theorem odd_nonedges6 : ∀ i j : Fin 3, ¬ (turanGraph 6 2).Adj (o6 i) (o6 j) := by
  decide +kernel


private theorem ptm (f : Fin 6 → Fin 5)
    (compat : ∀ i j : Fin 3, Disjoint (cp (f (e6 i))) (cp (f (o6 j)))) :
    ∃ c : Fin 5, (∀ i, f i = c ∨ f i ∈ cp c) ∧
      ∀ i j, (turanGraph 6 2).Adj i j ↔ cyc (f i) (f j) := by
  obtain ⟨c, center⟩ : ∃ c : Fin 5,
      ((∀ i : Fin 3, f (e6 i) = c) ∧ (∀ j : Fin 3, f (o6 j) ∈ cp c)) ∨
        ((∀ j : Fin 3, f (o6 j) = c) ∧ (∀ i : Fin 3, f (e6 i) ∈ cp c)) := by
    rcases otc (fun i => f (e6 i)) (fun j => f (o6 j)) compat with
      h | h
    · refine ⟨f (e6 0), Or.inl ⟨h.1, fun j => ?_⟩⟩
      exact (pm _ _).mpr ((cpy _ _).mpr (h.2 j))
    · refine ⟨f (o6 0), Or.inr ⟨h.1, fun i => ?_⟩⟩
      exact (pm _ _).mpr ((cpy _ _).mpr (h.2 i))
  have evenConflict (i j : Fin 3) : ¬ cyc (f (e6 i)) (f (e6 j)) := by
    rcases center with e | o
    · rw [e.1 i, e.1 j]
      exact ncs c
    · exact ncwn c _ _ (o.2 i) (o.2 j)
  have oddConflict (i j : Fin 3) : ¬ cyc (f (o6 i)) (f (o6 j)) := by
    rcases center with e | o
    · exact ncwn c _ _ (e.2 i) (e.2 j)
    · rw [o.1 i, o.1 j]
      exact ncs c
  refine ⟨c, ?_, ?_⟩
  · intro i
    rcases p6 i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases center with h | h
      · exact Or.inl (h.1 k)
      · exact Or.inr (h.2 k)
    · rcases center with h | h
      · exact Or.inr (h.2 k)
      · exact Or.inl (h.1 k)
  · intro i j
    rcases p6 i with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases p6 j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact iff_of_false (even_nonedges6 s t) (evenConflict s t)
    · exact iff_of_true (a6 s t) ((cdis _ _).mp (compat s t))
    · exact iff_of_true (a6 t s).symm
        ((cfl _ _).mp ((cdis _ _).mp (compat t s)))
    · exact iff_of_false (odd_nonedges6 s t) (oddConflict s t)

theorem eb [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (nv : Fintype.card V = 11) (tf : G.CliqueFree 3)
    (dense : 26 ≤ G.edgeFinset.card) (nb : ¬ G.IsBipartite) :
    ∃ tag : V → Fin 5, (∀ x y, G.Adj x y ↔ cyc (tag x) (tag y)) ∧
      (∀ x y, tag x = 2 → tag y = 2 → x = y) ∧
      (∀ x y, tag x = 3 → tag y = 3 → x = y) := by
  classical
  obtain ⟨a, w, h5, odd, sht, outsideEdges, two⟩ :=
    dec nv tf dense nb
  let C := cyv w
  let O : Set V := ↑(Cᶜ)
  have numberOutside : Fintype.card O = 6 := by
    have card : Fintype.card O = Cᶜ.card :=
      Fintype.card_of_finset' Cᶜ (fun _ => Iff.rfl)
    rw [card, Finset.card_compl, nv, show C.card = w.length from ccv w odd sht, h5]
  have outsideFree : (G.induce O).CliqueFree 3 :=
    tf.comap (Embedding.induce _).isContained
  obtain ⟨iso⟩ := sixm (G.induce O) numberOutside outsideFree (by
    convert outsideEdges using 1
    apply congrArg Finset.card
    ext e
    simp only [mem_edgeFinset, O, C])
  have existence (x : O) :
      ∃ t : Fin 5, ∀ i : Fin 5, G.Adj x.val (cv w i) ↔ i ∈ cp t :=
    att w h5 odd sht tf x.val
      (two x.val (Finset.mem_compl.mp x.property))
  let xt : O → Fin 5 := fun x => Classical.choose (existence x)
  have externalSpec (x : O) (i : Fin 5) :
      G.Adj x.val (cv w i) ↔ i ∈ cp (xt x) :=
    Classical.choose_spec (existence x) i
  let f : Fin 6 → Fin 5 := fun i => xt (iso.symm i)
  have compat (i j : Fin 3) :
      Disjoint (cp (f (e6 i))) (cp (f (o6 j))) := by
    apply Finset.disjoint_left.mpr
    intro k hkLeft hkRight
    let l := iso.symm (e6 i)
    let r := iso.symm (o6 j)
    have lr : G.Adj l.val r.val := by
      change (G.induce O).Adj l r
      apply iso.map_adj_iff.mp
      simpa [l, r] using a6 i j
    have lk := (externalSpec l k).mpr hkLeft
    have rk := (externalSpec r k).mpr hkRight
    exact RC.ain G tf lk.symm rk.symm lr
  obtain ⟨c, classes, adjParity⟩ := ptm f compat
  have externalShape (x y : O) :
      G.Adj x.val y.val ↔ cyc (xt x) (xt y) := by
    have eq := adjParity (iso x) (iso y)
    change (G.induce O).Adj x y ↔ _
    rw [← iso.map_adj_iff]
    simpa [f] using eq
  have existsIdx (x : V) (hx : x ∈ C) : ∃ i : Fin 5, cv w i = x :=
    (mf5 w h5 x).mp hx
  let idx (x : V) (hx : x ∈ C) := Classical.choose (existsIdx x hx)
  have idxSpec (x : V) (hx : x ∈ C) : cv w (idx x hx) = x :=
    Classical.choose_spec (existsIdx x hx)
  let out (x : V) (hx : x ∉ C) : O := ⟨x, Finset.mem_compl.mpr hx⟩
  let raw (x : V) := if hx : x ∈ C then idx x hx else xt (out x hx)
  have rawShape (x y : V) : G.Adj x y ↔ cyc (raw x) (raw y) := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [raw, dif_pos hx, dif_pos hy]
      calc
        G.Adj x y ↔ G.Adj (cv w (idx x hx)) (cv w (idx y hy)) := by rw [idxSpec x hx, idxSpec y hy]
        _ ↔ _ := cva w h5 odd sht _ _
    · simp only [raw, dif_pos hx, dif_neg hy]
      calc
        G.Adj x y ↔ G.Adj (out y hy).val (cv w (idx x hx)) := by
          rw [idxSpec x hx]
          exact G.adj_comm x y
        _ ↔ idx x hx ∈ cp (xt (out y hy)) := externalSpec _ _
        _ ↔ _ := (pm _ _).trans (cfl _ _)
    · simp only [raw, dif_neg hx, dif_pos hy]
      calc
        G.Adj x y ↔ G.Adj (out x hx).val (cv w (idx y hy)) := by rw [idxSpec y hy]
        _ ↔ idx y hy ∈ cp (xt (out x hx)) := externalSpec _ _
        _ ↔ _ := pm _ _
    · simpa only [raw, dif_neg hx, dif_neg hy] using externalShape (out x hx) (out y hy)
  have outsideCannot (x : V) (hx : x ∉ C) : raw x - c ≠ 2 ∧ raw x - c ≠ 3 := by
    apply otr
    simpa [raw, hx, f] using classes (iso (out x hx))
  have unique (k : Fin 5) (hk : k = 2 ∨ k = 3) (x y : V)
      (ex : raw x - c = k) (ey : raw y - c = k) : x = y := by
    have onCycle (a : V) (ha : raw a - c = k) : a ∈ C := by
      by_contra notOn
      rcases hk with h2 | h3
      · exact (outsideCannot a notOn).1 (ha.trans h2)
      · exact (outsideCannot a notOn).2 (ha.trans h3)
    have xc := onCycle x ex
    have yc := onCycle y ey
    have same : raw x = raw y := tinj _ _ c (ex.trans ey.symm)
    have sameIdx : idx x xc = idx y yc := by simpa [raw, xc, yc] using same
    exact (idxSpec x xc).symm.trans ((congrArg (cv w) sameIdx).trans (idxSpec y yc))
  exact ⟨fun x => raw x - c, fun x y => (rawShape x y).trans (ctr _ _ c).symm,
    unique 2 (Or.inl rfl), unique 3 (Or.inr rfl)⟩

end CM

open SimpleGraph Finset

open D CM Ct RC in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1.H3 := by
  intro G inst tf v d13 residual nb
  classical
  let W : Finset (Fin 25) := rc G v
  let U : Set (Fin 25) := W
  let H := G.induce U
  have nv : Fintype.card U = 11 := by
    have card : Fintype.card U = W.card := by simp [U]
    exact card.trans (rcc G v d13)
  have free : H.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have dense : 26 ≤ H.edgeFinset.card := (rcb G tf v d13 residual).1
  obtain ⟨tag, shape, onlyTwo, onlyThree⟩ := eb (G := H) nv free dense nb
  obtain ⟨S, hS⟩ := cot G tf v d13 tag shape onlyTwo onlyThree
  refine ⟨S, ?_⟩
  rw [← mmat G S]
  exact hS.trans (by decide)