import OMAStatements.S_opg_antichains_in_the_cycle_continuous_order

-- Problem: Antichains in the cycle continuous order
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open scoped BigOperators

namespace CycleContinuousAntichainProof

/-- **Multigraphs with loops and parallel edges.** A multigraph $G$ consists of a type $V$ of
vertices, a type $E$ of edges, and a map assigning to each edge an ordered pair of vertices,
its two endpoints. Distinct edges may have the same endpoints (parallel edges), and the two
endpoints of an edge may coincide (a loop). Neither $V$ nor $E$ is required to be finite.

Source: [OPG-323] Antichains in the cycle continuous order
(URL: http://www.openproblemgarden.org/op/antichains_in_the_cycle_continuous_order). -/
structure aa where
  V : Type
  E : Type
  ends : E → V × V

/-- **Finite multigraphs with at least one edge.** A multigraph $G$ is finite and nontrivial
when its set of vertices and its set of edges are both finite and it has at least one edge.
These are the graphs on which the cycle-continuous order is considered.

Source: [OPG-323]
(URL: http://www.openproblemgarden.org/op/antichains_in_the_cycle_continuous_order). -/
def ab (G : aa) : Prop :=
  Finite G.V ∧ Finite G.E ∧ Nonempty G.E

/-- **Binary cycle space.** Let $G$ be a multigraph. A set $S$ of edges of $G$ is a binary cycle
when $S$ is finite and every vertex $v$ is an endpoint of an even number of edges of $S$, where
only edges with exactly one endpoint equal to $v$ are counted; loops are not counted, which
agrees modulo $2$ with counting each loop twice. The cycle space of $G$ is the set of all
binary cycles of $G$.

Source: [OPG-323]
(URL: http://www.openproblemgarden.org/op/antichains_in_the_cycle_continuous_order). -/
noncomputable def ac (G : aa) : Set (Set G.E) :=
  {S | Set.Finite S ∧ ∀ v : G.V, Even (Set.ncard
    {e ∈ S | ((G.ends e).1 = v ∧ (G.ends e).2 ≠ v) ∨
      ((G.ends e).1 ≠ v ∧ (G.ends e).2 = v)})}

/-- **Cycle-continuous maps.** Let $G$ and $H$ be multigraphs. A map $f$ from the edges of $G$
to the edges of $H$ is cycle-continuous when, for every binary cycle $C$ of $H$, the preimage
$f^{-1}(C)$ is a binary cycle of $G$.

Source: [OPG-323]
(URL: http://www.openproblemgarden.org/op/antichains_in_the_cycle_continuous_order). -/
noncomputable def IsCycleContinuous (G H : aa) (f : G.E → H.E) : Prop :=
  ∀ C ∈ ac H, f ⁻¹' C ∈ ac G

/-- **Infinite antichains in the cycle-continuous order.** There is a sequence
$G_0, G_1, G_2, \dots$ of pairwise distinct finite multigraphs, each with at least one edge,
such that for all $i \ne j$ there is no cycle-continuous map from the edges of $G_i$ to the
edges of $G_j$.

Source: [OPG-323]
(URL: http://www.openproblemgarden.org/op/antichains_in_the_cycle_continuous_order). -/
noncomputable def ad : Prop :=
  ∃ G : ℕ → aa, (∀ n, ab (G n)) ∧ Function.Injective G ∧
    ∀ i j, i ≠ j → ¬∃ f : (G i).E → (G j).E, IsCycleContinuous (G i) (G j) f

/-! ## The finite snark and its binary cycles -/

private abbrev ae := Fin 18
private abbrev af := Fin 27
private abbrev ag := ZMod 2

-- The dot product of two Petersen graphs, with edges numbered in the order shown.
private def endpoints (e : af) : ae × ae :=
  (#[(0, 1), (0, 4), (0, 8), (1, 2), (1, 5), (2, 3), (2, 6),
    (3, 7), (3, 9), (4, 6), (4, 7), (5, 7), (5, 10), (6, 11),
    (8, 12), (8, 13), (9, 10), (9, 14), (10, 15), (11, 12), (11, 16),
    (12, 17), (13, 15), (13, 16), (14, 16), (14, 17), (15, 17)] : Array (ae × ae))[e.val]!

-- The incident edge numbers, in increasing order at each vertex.
private def star (v : ae) (j : Fin 3) : af :=
  ((#[![0, 1, 2], ![0, 3, 4], ![3, 5, 6], ![5, 7, 8], ![1, 9, 10], ![4, 11, 12], ![6, 9, 13],
    ![7, 10, 11], ![2, 14, 15], ![8, 16, 17], ![12, 16, 18], ![13, 19, 20], ![14, 19, 21],
    ![15, 22, 23],
    ![17, 24, 25], ![18, 22, 26], ![20, 23, 24], ![21, 25, 26]] : Array (Fin 3 → af))[v.val]!) j

private def total {A : Type*} [AddCommMonoid A] (x : af → A) (v : ae) : A :=
  ∑ j, x (star v j)

private def ah (x : af → ag) : Prop :=
  ∀ v, total x v = 0

private def bits (m : ℕ) (e : af) : ag :=
  if m.testBit e.val then 1 else 0

private theorem bits_xor (m n : ℕ) (e : af) :
    bits (m ^^^ n) e = bits m e + bits n e := by
  simp only [bits, Nat.testBit_xor]
  cases m.testBit e.val <;> cases n.testBit e.val <;> decide

private theorem ai {x y : af → ag} (hx : ah x) (hy : ah y) :
    ah (fun e => x e + y e) := by
  intro v
  change (∑ j, (x (star v j) + y (star v j))) = 0
  rw [Finset.sum_add_distrib]
  change total x v + total y v = 0
  rw [hx v, hy v, add_zero]

private abbrev aj := Fin 10

private def ak (i : aj) : af :=
  (#[0, 1, 3, 5, 7, 9, 14,
    16, 19, 22] : Array af)[i.val]!

-- Fundamental cycles of the spanning tree, encoded as binary edge masks.
private def al (i : aj) : ℕ :=
  #[126128149, 126131206, 118763608, 17965408, 101063040, 118767104, 60866560,
    101122048, 54001664, 130023424][i.val]!

private theorem am : ∀ i, ah (bits (al i)) := by
  change ∀ i v, total (bits (al i)) v = 0
  decide +kernel

private theorem ao : ∀ i j, bits (al i) (ak j) = if i = j then 1 else 0 := by
  decide +kernel

-- If the ak coordinates vanish, repeatedly apply balance at a leaf of the
-- remaining spanning tree to show that each tree edge has coordinate zero.
private theorem ap {x : af → ag} (hx : ah x)
    (h : ∀ i, x (ak i) = 0) (e : af) : x e = 0 := by
  have leaf (v : ae) : x (star v 0) + x (star v 1) + x (star v 2) = 0 := by
    simpa only [total, Fin.sum_univ_three] using hx v
  have left (a b c : ag) (ha : a + b + c = 0) (hb : b = 0) (hc : c = 0) : a = 0 := by
    simpa [hb, hc] using ha
  have middle (a b c : ag) (ha : a + b + c = 0) (hb : a = 0) (hc : c = 0) : b = 0 := by
    simpa [hb, hc] using ha
  have right (a b c : ag) (ha : a + b + c = 0) (hb : a = 0) (hc : b = 0) : c = 0 := by
    simpa [hb, hc] using ha
  have e0 : x 0 = 0 := h 0
  have e1 : x 1 = 0 := h 1
  have e3 : x 3 = 0 := h 2
  have e5 : x 5 = 0 := h 3
  have e7 : x 7 = 0 := h 4
  have e9 : x 9 = 0 := h 5
  have e14 : x 14 = 0 := h 6
  have e16 : x 16 = 0 := h 7
  have e19 : x 19 = 0 := h 8
  have e22 : x 22 = 0 := h 9
  have e2 : x 2 = 0 := right _ _ _ (leaf 0) e0 e1
  have e4 : x 4 = 0 := right _ _ _ (leaf 1) e0 e3
  have e6 : x 6 = 0 := right _ _ _ (leaf 2) e3 e5
  have e8 : x 8 = 0 := right _ _ _ (leaf 3) e5 e7
  have e10 : x 10 = 0 := right _ _ _ (leaf 4) e1 e9
  have e13 : x 13 = 0 := right _ _ _ (leaf 6) e6 e9
  have e11 : x 11 = 0 := right _ _ _ (leaf 7) e7 e10
  have e12 : x 12 = 0 := right _ _ _ (leaf 5) e4 e11
  have e15 : x 15 = 0 := right _ _ _ (leaf 8) e2 e14
  have e17 : x 17 = 0 := right _ _ _ (leaf 9) e8 e16
  have e18 : x 18 = 0 := right _ _ _ (leaf 10) e12 e16
  have e20 : x 20 = 0 := right _ _ _ (leaf 11) e13 e19
  have e21 : x 21 = 0 := right _ _ _ (leaf 12) e14 e19
  have e23 : x 23 = 0 := right _ _ _ (leaf 13) e15 e22
  have e26 : x 26 = 0 := right _ _ _ (leaf 15) e18 e22
  have e24 : x 24 = 0 := right _ _ _ (leaf 16) e20 e23
  have e25 : x 25 = 0 := right _ _ _ (leaf 14) e17 e24
  fin_cases e <;> assumption

private def closure : List aj → List ℕ
  | [] => [0]
  | j :: js =>
    let rest := closure js
    rest ++ rest.map (al j ^^^ ·)

private theorem aq (js : List aj) {m : ℕ} (hm : m ∈ closure js) :
    ah (bits m) := by
  induction js generalizing m with
  | nil =>
    simp only [closure, List.mem_singleton] at hm
    subst m
    intro v
    simp [total, bits]
  | cons j js ih =>
    simp only [closure, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨r, hr, rfl⟩
    · exact ih hm
    · have he : bits (al j ^^^ r) = fun e => bits (al j) e + bits r e :=
        funext (bits_xor _ _)
      rw [he]
      exact ai (am j) (ih hr)

private theorem ar (b : ag) : b = 0 ∨ b = 1 := by
  exact (by decide : ∀ x : ag, x = 0 ∨ x = 1) b

private theorem au (x : af → ag) (js : List aj) (hj : js.Nodup) :
    ∃ m ∈ closure js, ∀ i, bits m (ak i) = if i ∈ js then x (ak i) else 0 := by
  induction js with
  | nil => exact ⟨0, by simp [closure], by simp [bits]⟩
  | cons j js ih =>
    obtain ⟨hn, hj⟩ := List.nodup_cons.mp hj
    obtain ⟨r, hr, h⟩ := ih hj
    rcases ar (x (ak j)) with hj | hj
    · refine ⟨r, List.mem_append_left _ hr, fun i => ?_⟩
      rw [h]
      by_cases hi : i = j
      · subst i
        simp [hn, hj]
      · simp [hi]
    · refine ⟨al j ^^^ r, List.mem_append_right _ (List.mem_map_of_mem hr), fun i => ?_⟩
      rw [bits_xor, ao, h]
      by_cases hi : i = j
      · subst i
        simp [hn, hj]
      · simp [Ne.symm hi, hi]

private def av : List ℕ := closure (List.finRange 10)

private theorem aw {x : af → ag} (hx : ah x) :
    ∃ m ∈ av, x = bits m := by
  have hn : (List.finRange 10).Nodup := by decide
  obtain ⟨m, hm, h⟩ := au x (List.finRange 10) hn
  have hm' := aq _ hm
  have hz : ah (fun e => x e + bits m e) := ai hx hm'
  refine ⟨m, hm, funext fun e => ?_⟩
  have hzero (i : aj) : x (ak i) + bits m (ak i) = 0 := by
    rw [h i]
    simp only [List.mem_finRange, ite_true]
    exact (by decide : ∀ a : ag, a + a = 0) _
  have he := ap hz hzero e
  exact (by decide : ∀ a b : ag, a + b = 0 → a = b) _ _ he


/-! ## Flows on edge deletions and cycles at attachment vertices -/

private abbrev ax := ag × ag

private def ay (x : af → ax) : Prop :=
  ah (Prod.fst ∘ x) ∧ ah (Prod.snd ∘ x)

private def touches (m : ℕ) (v : ae) : Bool :=
  m.testBit (star v 0).val || m.testBit (star v 1).val || m.testBit (star v 2).val

private def az : List ℕ :=
  av.filter fun m => (List.finRange 18).all (touches m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Kernel evaluation enumerates the fundamental cycle combinations.
private theorem a0 :
    (az.all fun m => az.all fun k =>
      (List.finRange 27).any fun e => !(m.testBit e.val || k.testBit e.val)) = true := by
  decide +kernel

private theorem a1 {x : af → ax} (hx : ay x) (hn : ∀ e, x e ≠ 0)
    {m k : ℕ} (hm : Prod.fst ∘ x = bits m) (hk : Prod.snd ∘ x = bits k) :
    (∀ v, touches m v = true) ∧ ∀ v, touches k v = true := by
  have localFact :
      ∀ (a b c : ax), a ≠ 0 → b ≠ 0 → c ≠ 0 →
        a.1 + b.1 + c.1 = 0 → a.2 + b.2 + c.2 = 0 →
        (a.1 ≠ 0 ∨ b.1 ≠ 0 ∨ c.1 ≠ 0) ∧ (a.2 ≠ 0 ∨ b.2 ≠ 0 ∨ c.2 ≠ 0) := by
    decide +kernel
  have hv (v : ae) := localFact _ _ _ (hn (star v 0)) (hn (star v 1)) (hn (star v 2))
    (by simpa only [total, Fin.sum_univ_three, Function.comp_apply] using hx.1 v)
    (by simpa only [total, Fin.sum_univ_three, Function.comp_apply] using hx.2 v)
  have hb (p : ℕ) (e : af) : bits p e ≠ 0 ↔ p.testBit e.val = true := by
    unfold bits
    cases p.testBit e.val <;> decide
  constructor <;> intro v
  · have h := (hv v).1
    change (Prod.fst ∘ x) (star v 0) ≠ 0 ∨
      (Prod.fst ∘ x) (star v 1) ≠ 0 ∨ (Prod.fst ∘ x) (star v 2) ≠ 0 at h
    simpa only [hm, hb, touches, Bool.or_eq_true, or_assoc] using h
  · have h := (hv v).2
    change (Prod.snd ∘ x) (star v 0) ≠ 0 ∨
      (Prod.snd ∘ x) (star v 1) ≠ 0 ∨ (Prod.snd ∘ x) (star v 2) ≠ 0 at h
    simpa only [hk, hb, touches, Bool.or_eq_true, or_assoc] using h

private theorem a2 (x : af → ax) (hx : ay x) : ∃ e, x e = 0 := by
  by_contra! hn
  obtain ⟨m, hm, hxm⟩ := aw hx.1
  obtain ⟨k, hk, hxk⟩ := aw hx.2
  obtain ⟨hmt, hkt⟩ := a1 hx hn hxm hxk
  have hm' : m ∈ az := List.mem_filter.mpr ⟨hm, List.all_eq_true.mpr fun v _ => hmt v⟩
  have hk' : k ∈ az := List.mem_filter.mpr ⟨hk, List.all_eq_true.mpr fun v _ => hkt v⟩
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp a0 _ hm') _ hk')
  change (!(m.testBit e.val || k.testBit e.val)) = true at he
  have hz : m.testBit e.val = false ∧ k.testBit e.val = false := by simpa using he
  apply hn e
  apply Prod.ext
  · change (Prod.fst ∘ x) e = 0
    rw [hxm]; simp [bits, hz.1]
  · change (Prod.snd ∘ x) e = 0
    rw [hxk]; simp [bits, hz.2]

private def a3 (p : ℕ × ℕ) (e : af) : ax := (bits p.1 e, bits p.2 e)

private def a4 (e : af) : ℕ × ℕ :=
  #[(49769150, 123328472), (58060600, 115037941), (91486891, 65875315),
    (58059667, 115037941), (49768109, 123329483), (58059667, 115039821),
    (49769150, 123327891), (58060147, 115036766), (49769150, 91985653),
    (49768693, 123329835), (49769150, 123329483), (49768109, 123327347),
    (49769150, 91916237), (58559454, 115037941), (58560373, 99302059),
    (50268915, 130645805), (57997995, 114970485), (58559454, 130645805),
    (91917278, 130645805), (65359733, 91486891), (40812333, 130643422),
    (130645805, 23055091), (61456173, 111135475), (58559454, 105641203),
    (82935597, 40809950), (91486891, 14503797), (30310189, 58559454)][e.val]!

private def a5 (i j : Fin 3) : ℕ × ℕ :=
  #[(49769566, 123328472), (58060600, 115036766), (49769566, 91986662),
    (49770005, 123328472), (58060600, 115039821), (49768693, 91987533),
    (58059667, 99302475), (58060600, 99302475), (91486891, 50269784)][3 * i.val + j.val]!

private theorem a6 (e : af) :
    ∃ x : af → ax, ay x ∧ ∀ f, x f = 0 ↔ f = e := by
  refine ⟨a3 (a4 e), ?_, ?_⟩
  · have h : ∀ e v, total (bits (a4 e).1) v = 0 ∧
        total (bits (a4 e).2) v = 0 := by decide +kernel
    exact ⟨fun v => (h e v).1, fun v => (h e v).2⟩
  · exact (by decide +kernel : ∀ e f, a3 (a4 e) f = 0 ↔ f = e) e

private theorem a7 (i j : Fin 3) :
    ∃ x : af → ax, ay x ∧ ∀ f, x f = 0 ↔ f = star 0 i ∨ f = star 3 j := by
  refine ⟨a3 (a5 i j), ?_, ?_⟩
  · have h : ∀ i j v, total (bits (a5 i j).1) v = 0 ∧
        total (bits (a5 i j).2) v = 0 := by decide +kernel
    exact ⟨fun v => (h i j v).1, fun v => (h i j v).2⟩
  · exact (by decide +kernel : ∀ i j f,
      a3 (a5 i j) f = 0 ↔ f = star 0 i ∨ f = star 3 j) i j

-- For each of the three ports and each pair of edges of that port, a cycle
-- meeting the port in just that pair and avoiding the other attachment vertex
-- if there are two active ports in that block.
private def a8 (v : ae) (i : Fin 3) : ℕ :=
  let k := if v = 0 then 0 else if v = 3 then 3 else 6
  #[126131206, 126128149, 3091, 101063040, 17965408, 118765792,
    126128149, 69488661, 60866560][k + i.val]!

private theorem a9 (v : ae) (h : v = 0 ∨ v = 3 ∨ v = 17)
    (p : Fin 3 → ag) (hp : ∑ k, p k = 0) :
    ∃ y : af → ag, ah y ∧ (∀ k, y (star v k) = p k) ∧
      (v = 0 → ∀ k, y (star 3 k) = 0) ∧ (v = 3 → ∀ k, y (star 0 k) = 0) := by
  have hcase : p = (fun _ => 0) ∨ ∃ i : Fin 3, ∀ k, p k = if i = k then 0 else 1 := by
    have h' : ∀ p : Fin 3 → ag, p 0 + p 1 + p 2 = 0 →
        p = (fun _ => 0) ∨ ∃ i : Fin 3, ∀ k, p k = if i = k then 0 else 1 := by
      decide +kernel
    exact h' _ (by simpa only [Fin.sum_univ_three] using hp)
  rcases hcase with rfl | ⟨i, hi⟩
  · exact ⟨fun _ => 0, fun _ => by simp [total], fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨bits (a8 v i), fun w => ?_, fun k => ?_, fun he k => ?_, fun he k => ?_⟩
  · exact (by decide +kernel : ∀ v, v = 0 ∨ v = 3 ∨ v = 17 →
      ∀ i w, total (bits (a8 v i)) w = 0) v h i w
  · rw [hi]
    exact (by decide +kernel : ∀ v, v = 0 ∨ v = 3 ∨ v = 17 →
      ∀ i k, bits (a8 v i) (star v k) = if i = k then 0 else 1) v h i k
  · subst v
    exact (by decide +kernel : ∀ i k, bits (a8 0 i) (star 3 k) = 0) i k
  · subst v
    exact (by decide +kernel : ∀ i k, bits (a8 3 i) (star 0 k) = 0) i k


/-! ## Paths of 3-joined blocks -/

-- The path has n+3 blocks and n+2 junctions. Both terminal blocks use port 17.
private abbrev ba (n : ℕ) := Fin (n + 3)
private abbrev bb (n : ℕ) := Fin (n + 2)

private def bc {n : ℕ} (i : ba n) : ae :=
  if i.val = n + 2 then 17 else 0

private def bd {n : ℕ} (i : ba n) : ae :=
  if i.val = 0 then 17 else 3

private abbrev bf {n : ℕ} (i : ba n) : Prop := 0 < i.val

private abbrev bg {n : ℕ} (i : ba n) : Prop := i.val + 1 < n + 3

private def prev {n : ℕ} (i : ba n) (h : bf i) : bb n :=
  ⟨i.val - 1, by have hi := i.isLt; unfold bf at h; omega⟩

private def next {n : ℕ} (i : ba n) (h : bg i) : bb n :=
  ⟨i.val, by unfold bg at h; omega⟩

private theorem bh {n : ℕ} (i : ba n) (h : bf i) : (prev i h).succ = i := by
  apply Fin.ext
  unfold bf at h
  change i.val - 1 + 1 = i.val
  omega

private theorem bi {n : ℕ} (i : ba n) (h : bg i) :
    (next i h).castSucc = i := Fin.ext rfl

private theorem bj {n : ℕ} (j : bb n) : bf j.succ :=
  Nat.succ_pos _

private theorem bk {n : ℕ} (j : bb n) : bg j.castSucc := by
  have hj := j.isLt
  change j.val + 1 < n + 3
  omega

private theorem bl {n : ℕ} (j : bb n) :
    prev j.succ (bj j) = j := by
  apply Fin.ext
  change j.val + 1 - 1 = j.val
  omega

private theorem bm {n : ℕ} (j : bb n) :
    next j.castSucc (bk j) = j := Fin.ext rfl

private abbrev bn {n : ℕ} (i : ba n) (e : af) : Prop :=
  bf i ∧ (∃ k, star (bc i) k = e)

private abbrev bo {n : ℕ} (i : ba n) (e : af) : Prop :=
  bg i ∧ (∃ k, star (bd i) k = e)

private abbrev bp (n : ℕ) :=
  {p : ba n × af // ¬bn p.1 p.2 ∧ ¬bo p.1 p.2} ⊕ (bb n × Fin 3)

private def bq (v : ae) : Prop := v = 0 ∨ v = 3 ∨ v = 17

private theorem br (v : ae) : Function.Injective (star v) := by
  exact (by decide +kernel : ∀ (v : ae) (i j : Fin 3), star v i = star v j → i = j) v

private theorem bs (v w : ae) (hv : bq v) (hw : bq w)
    (hne : v ≠ w) (i j : Fin 3) : star v i ≠ star w j := by
  exact (by
    unfold bq
    decide +kernel : ∀ v w, bq v → bq w → v ≠ w → ∀ i j, star v i ≠ star w j)
    v w hv hw hne i j

private theorem bt {n : ℕ} (i : ba n) : bq (bc i) := by
  unfold bc bq
  split <;> simp

private theorem bu {n : ℕ} (i : ba n) : bq (bd i) := by
  unfold bd bq
  split <;> simp

private theorem bv {n : ℕ} (i : ba n) (hl : bf i) (hr : bg i) :
    bc i = 0 ∧ bd i = 3 := by
  unfold bf at hl
  unfold bg at hr
  have hlast : i.val ≠ n + 2 := by omega
  have hfirst : i.val ≠ 0 := by omega
  simp [bc, bd, hlast, hfirst]

private theorem bw {n : ℕ} {i : ba n} {e : af}
    (hl : bn i e) : ¬bo i e := by
  rintro ⟨hr, k, hk⟩
  obtain ⟨hl, j, hj⟩ := hl
  obtain ⟨hleft, hright⟩ := bv i hl hr
  have h₀ : bq 0 := Or.inl rfl
  have h₃ : bq 3 := Or.inr (Or.inl rfl)
  exact bs 0 3 h₀ h₃ (by decide) j k
    (by simpa only [hleft, hright] using hj.trans hk.symm)

private noncomputable def bx {n : ℕ} (i : ba n) (e : af) : bp n := by
  classical
  exact if h : bn i e then .inr (prev i h.1, h.2.choose)
    else if h' : bo i e then .inr (next i h'.1, h'.2.choose)
    else .inl ⟨(i, e), h, h'⟩

private theorem bz {n : ℕ} (j : bb n) (k : Fin 3) :
    bx j.succ (star (bc j.succ) k) = .inr (j, k) := by
  have h : bn j.succ (star (bc j.succ) k) := ⟨bj j, k, rfl⟩
  simp only [bx, dif_pos h, bl]
  rw [br _ h.2.choose_spec]

private theorem b0 {n : ℕ} (j : bb n) (k : Fin 3) :
    bx j.castSucc (star (bd j.castSucc) k) = .inr (j, k) := by
  have h : bo j.castSucc (star (bd j.castSucc) k) := ⟨bk j, k, rfl⟩
  have hn : ¬bn j.castSucc (star (bd j.castSucc) k) := fun hl => bw hl h
  simp only [bx, dif_neg hn, dif_pos h, bm]
  rw [br _ h.2.choose_spec]

private theorem b1 {n : ℕ} (i : ba n) (e : af)
    (p : {p : ba n × af // ¬bn p.1 p.2 ∧ ¬bo p.1 p.2}) :
    bx i e = .inl p ↔ (i, e) = p.val := by
  constructor
  · intro h
    unfold bx at h
    split at h
    · cases h
    split at h
    · cases h
    · exact congrArg Subtype.val (Sum.inl.inj h)
  · rintro h
    obtain ⟨⟨i', e'⟩, hl, hr⟩ := p
    cases h
    simp [bx, hl, hr]

private theorem b2 {n : ℕ} (i : ba n) (e : af)
    (j : bb n) (k : Fin 3) :
    bx i e = .inr (j, k) ↔
      (i = j.castSucc ∧ e = star (bd i) k) ∨
        (i = j.succ ∧ e = star (bc i) k) := by
  constructor
  · intro h
    unfold bx at h
    split at h
    · rename_i hl
      obtain ⟨rfl, hk⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact Or.inr ⟨(bh i hl.1).symm, hk ▸ hl.2.choose_spec.symm⟩
    split at h
    · rename_i _ hr
      obtain ⟨rfl, hk⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact Or.inl ⟨(bi i hr.1).symm, hk ▸ hr.2.choose_spec.symm⟩
    · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact b0 j k
    · exact bz j k

private theorem b3 {n : ℕ} (i : ba n) : Function.Injective (bx i) := by
  intro e f h
  obtain hp | ⟨j, k, hp⟩ := (bx i e).rec
    (fun p => Or.inl ⟨p, rfl⟩) (fun p => Or.inr ⟨p.1, p.2, rfl⟩)
    (motive := fun x =>
      (∃ p, x = .inl p) ∨ ∃ (j : bb n) (k : Fin 3), x = .inr (j, k))
  · obtain ⟨p, hp⟩ := hp
    have he := (b1 i e p).mp hp
    have hf := (b1 i f p).mp (h.symm.trans hp)
    exact congrArg Prod.snd (he.trans hf.symm)
  · have he := (b2 i e j k).mp hp
    have hf := (b2 i f j k).mp (h.symm.trans hp)
    have hn : j.castSucc ≠ j.succ := by
      intro hn
      have hval := congrArg Fin.val hn
      change j.val = j.val + 1 at hval
      omega
    rcases he with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
      rcases hf with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
    · rfl
    · exact (hn (he.symm.trans hf)).elim
    · exact (hn (hf.symm.trans he)).elim
    · rfl


private def b4 (v : ae) (e : af) : ae :=
  if (endpoints e).1 = v then (endpoints e).2 else (endpoints e).1

private def b5 {A : Type*} (p : A × A) (v : A) : Prop :=
  (p.1 = v ∧ p.2 ≠ v) ∨ (p.1 ≠ v ∧ p.2 = v)

private theorem b6 (v : ae) (e : af) :
    b5 (endpoints e) v ↔ ∃ k, star v k = e := by
  exact (by
    unfold b5
    decide +kernel : ∀ v e, b5 (endpoints e) v ↔ ∃ k, star v k = e) v e

private theorem b7 (v : ae) (k : Fin 3) :
    b5 (endpoints (star v k)) (b4 v (star v k)) := by
  exact (by
    unfold b5
    decide +kernel : ∀ v k, b5 (endpoints (star v k)) (b4 v (star v k))) v k

private theorem b8 {v : ae} (hv : bq v) (k : Fin 3) :
    ¬bq (b4 v (star v k)) := by
  exact (by
    unfold bq
    decide +kernel : ∀ v, bq v → ∀ k, ¬bq (b4 v (star v k))) v hv k

private theorem b9 {v w : ae} {e : af} (hv : b5 (endpoints e) v)
    (hw : b5 (endpoints e) w) (hne : w ≠ v) : b4 v e = w := by
  unfold b5 at hv hw
  rcases hv with ⟨hv, hnv⟩ | ⟨hnv, hv⟩ <;>
    rcases hw with ⟨hw, _⟩ | ⟨_, hw⟩
  · exact (hne (hw.symm.trans hv)).elim
  · simpa only [b4, hv, ite_true] using hw
  · simpa only [b4, hnv, ite_false] using hw
  · exact (hne (hw.symm.trans hv)).elim

private def ca {n : ℕ} : bp n → (ba n × ae) × (ba n × ae)
  | .inl ⟨(i, e), _⟩ => ((i, (endpoints e).1), (i, (endpoints e).2))
  | .inr (j, k) =>
    ((j.castSucc, b4 (bd j.castSucc) (star (bd j.castSucc) k)),
      (j.succ, b4 (bc j.succ) (star (bc j.succ) k)))

-- Keep the attachment vertices removed by the joins as isolated vertices.
private def cb (n : ℕ) : aa :=
  ⟨ba n × ae, bp n, ca⟩

private def cc {n : ℕ} (i : ba n) (v : ae) : Prop :=
  (bf i → v ≠ bc i) ∧ (bg i → v ≠ bd i)

set_option maxHeartbeats 600000 in
-- The proof unfolds the dependent edge labels and checks their incidence.
private theorem cd {n : ℕ} (i : ba n) (v : ae) (a : bp n) :
    b5 (ca a) (i, v) ↔
      cc i v ∧ ∃ k, bx i (star v k) = a := by
  cases a with
  | inl p =>
    rcases p with ⟨⟨j,e⟩, hnl, hnr⟩
    have hp : (fun k => bx i (star v k) = .inl ⟨(j,e), hnl, hnr⟩) =
        (fun k => i = j ∧ star v k = e) := by
      funext k
      rw [b1, Prod.mk.injEq]
    rw [hp]
    by_cases hj : i = j
    · subst j
      have h : b5 (ca (.inl ⟨(i, e), hnl, hnr⟩)) (i, v) ↔
          b5 (endpoints e) v := by simp [ca, b5]
      rw [h, b6]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨⟨fun hl he => hnl ⟨hl, k, he ▸ hk⟩,
          fun hr he => hnr ⟨hr, k, he ▸ hk⟩⟩, k, rfl, hk⟩
      · rintro ⟨_, k, _, hk⟩
        exact ⟨k, hk⟩
    · simp [ca, b5, Ne.symm hj, hj]
  | inr p =>
    rcases p with ⟨j, k⟩
    have hnj : j.castSucc ≠ j.succ := fun h => by
      have hh := congrArg Fin.val h
      change j.val = j.val + 1 at hh
      omega
    have hneq : (ca (.inr (j, k))).1 ≠ (ca (.inr (j,k))).2 :=
      fun he => hnj (congrArg Prod.fst he)
    have touch : b5 (ca (.inr (j, k))) (i, v) ↔
        (ca (.inr (j, k))).1 = (i, v) ∨ (ca (.inr (j, k))).2 = (i, v) := by
      unfold b5
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨h, fun he => hneq (h.trans he.symm)⟩
        · exact Or.inr ⟨fun he => hneq (he.trans h.symm), h⟩
    rw [touch]
    simp only [ca, Prod.mk.injEq, b2]
    by_cases hh : i = j.castSucc
    · subst i
      have hport := b8 (bu j.castSucc) k
      have hr := bk j
      have ht := (b6 (bd j.castSucc) _).mpr ⟨k, rfl⟩
      have hi := b7 (bd j.castSucc) k
      have hal :
          cc j.castSucc (b4 (bd j.castSucc) (star (bd j.castSucc) k)) :=
        ⟨fun _ he => hport (he.symm ▸ bt _),
          fun _ he => hport (he.symm ▸ bu _)⟩
      simp only [hnj, Ne.symm hnj, false_and, true_and, or_false]
      constructor
      · rintro rfl
        exact ⟨hal, (b6 _ _).mp hi⟩
      · rintro ⟨ha, l, hl⟩
        exact b9 ht ((b6 _ _).mpr ⟨l, hl⟩) (ha.2 hr)
    · by_cases hl : i = j.succ
      · subst i
        have hport := b8 (bt j.succ) k
        have hleft := bj j
        have ht := (b6 (bc j.succ) _).mpr ⟨k, rfl⟩
        have hi := b7 (bc j.succ) k
        have hal : cc j.succ (b4 (bc j.succ) (star (bc j.succ) k)) :=
          ⟨fun _ he => hport (he.symm ▸ bt _),
          fun _ he => hport (he.symm ▸ bu _)⟩
        simp only [hnj, Ne.symm hnj, false_and, true_and, false_or]
        constructor
        · rintro rfl
          exact ⟨hal, (b6 _ _).mp hi⟩
        · rintro ⟨ha, l, hl⟩
          exact b9 ht ((b6 _ _).mpr ⟨l, hl⟩) (ha.1 hleft)
      · simp [hh, hl, Ne.symm hh, Ne.symm hl]

private def support {E : Type*} (x : E → ag) : Set E := {e | x e = 1}

private theorem ce {E : Type*} (x : E → ag) (e : E) [Decidable (e ∈ support x)] :
    (if e ∈ support x then 1 else 0 : ag) = x e := by
  rcases ar (x e) with hx | hx <;> simp [support, hx]

private theorem cf {E : Type*} (a : Fin 3 → E) (ha : Function.Injective a)
    (x : E → ag) :
    Even (Set.ncard {e ∈ support x | e ∈ Set.range a}) ↔ ∑ k, x (a k) = 0 := by
  classical
  have heq : {e ∈ support x | e ∈ Set.range a} = a '' (a ⁻¹' support x) := by
    ext e
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, hx, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ ha, even_iff_two_dvd,
    ← ZMod.natCast_eq_zero_iff]
  have hu : (a ⁻¹' support x).toFinset =
      Finset.univ.filter (fun k => a k ∈ support x) := by ext k; simp
  rw [Set.ncard_eq_toFinset_card', hu, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ce]

private theorem cg {n : ℕ} (x : bp n → ag) :
    support x ∈ ac (cb n) ↔
      ∀ i v, cc i v → total (x ∘ bx i) v = 0 := by
  classical
  have : Finite (cb n).E := by unfold cb; infer_instance
  change (Set.Finite (support x) ∧ ∀ p : ba n × ae,
    Even (Set.ncard {a ∈ support x | b5 (ca a) p})) ↔ _
  simp only [Set.toFinite, true_and, Prod.forall]
  constructor <;> intro h i v
  · intro hv
    have eqn : {a ∈ support x | b5 (ca a) (i, v)} =
        {a ∈ support x | a ∈ Set.range (bx i ∘ star v)} := by
      ext a
      simp [cd, hv, Set.range]
    have hi := h i v
    rw [eqn] at hi
    exact (cf _ ((b3 i).comp (br v)) x).mp hi
  · by_cases hv : cc i v
    · have eqn : {a ∈ support x | b5 (ca a) (i, v)} =
          {a ∈ support x | a ∈ Set.range (bx i ∘ star v)} := by
        ext a
        simp [cd, hv, Set.range]
      rw [eqn]
      exact (cf _ ((b3 i).comp (br v)) x).mpr (h i v hv)
    · have eqn : {a ∈ support x | b5 (ca a) (i, v)} = ∅ := by
        ext a
        simp [cd, hv]
      simp [eqn]


/-! ## Restriction and extension of binary cycles -/

private theorem ch (x : af → ag) : ∑ v, total x v = 0 := by
  classical
  let slot : ae × Fin 3 → af := fun p => star p.1 p.2
  calc
    ∑ v, total x v = ∑ p, x (slot p) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ p, ∑ e, if slot p = e then x e else 0 := by
      simp [Finset.sum_ite_eq]
    _ = ∑ e, ∑ p, if slot p = e then x e else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have hc : ∀ e : af, (Finset.univ.filter (fun p => slot p = e)).card = 2 := by
        decide +kernel
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc, two_nsmul]
      exact (by decide : ∀ a : ag, a + a = 0) _

private theorem ci {n : ℕ} {x : bp n → ag}
    (h : ∀ i v, cc i v → total (x ∘ bx i) v = 0) (i : ba n) :
    ah (x ∘ bx i) := by
  have go (k : ℕ) : ∀ (i : ba n), i.val = k → ah (x ∘ bx i) := by
    induction k with
    | zero =>
      intro i hi
      have h₁ (v : ae) (hv : v ≠ bd i) : total (x ∘ bx i) v = 0 :=
        h i v ⟨fun hl => by omega, fun _ => hv⟩
      have hs := ch (x ∘ bx i)
      rw [Finset.sum_eq_single (bd i) (fun v _ hv => h₁ v hv)
        (fun hv => (hv (Finset.mem_univ _)).elim)] at hs
      intro v
      by_cases hv : v = bd i
      · exact hv.symm ▸ hs
      · exact h₁ v hv
    | succ k ih =>
      intro i hi
      have hl : bf i := by omega
      let j := prev i hl
      have hji : j.succ = i := bh i hl
      have hj : j.castSucc.val = k := by
        change i.val - 1 = k
        omega
      have hleft : total (x ∘ bx i) (bc i) = 0 := by
        rw [← hji]
        simpa only [total, Function.comp_apply, bz, b0] using
          ih j.castSucc hj (bd j.castSucc)
      have hv (v : ae) (hn : v ≠ bd i) : total (x ∘ bx i) v = 0 := by
        by_cases he : v = bc i
        · exact he.symm ▸ hleft
        · exact h i v ⟨fun _ => he, fun _ => hn⟩
      have hs := ch (x ∘ bx i)
      rw [Finset.sum_eq_single (bd i) (fun v _ hn => hv v hn)
        (fun hn => (hn (Finset.mem_univ _)).elim)] at hs
      intro v
      by_cases he : v = bd i
      · exact he.symm ▸ hs
      · exact hv v he
  exact go i.val i rfl

private def cj {n : ℕ} {A : Type*} (y : ba n → af → A) : Prop :=
  ∀ (j : bb n) (k : Fin 3),
    y j.castSucc (star (bd j.castSucc) k) = y j.succ (star (bc j.succ) k)

private def ck {n : ℕ} {A : Type*} (y : ba n → af → A) : bp n → A
  | .inl ⟨(i, e), _⟩ => y i e
  | .inr (j, k) => y j.castSucc (star (bd j.castSucc) k)

private theorem cl {n : ℕ} {A : Type*} {y : ba n → af → A}
    (hy : cj y) (i : ba n) (e : af) : ck y (bx i e) = y i e := by
  cases ha : bx i e with
  | inl p =>
    obtain ⟨⟨b, f⟩, h⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((b1 i e ⟨(b, f), h⟩).mp ha)
    rfl
  | inr p =>
    obtain ⟨j, k⟩ := p
    rcases (b2 i e j k).mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hy j k

private theorem cm {n : ℕ} {y : ba n → af → ag}
    (hy : ∀ i, ah (y i)) (hc : cj y) :
    support (ck y) ∈ ac (cb n) := by
  apply (cg _).mpr
  intro i v _
  have he : ck y ∘ bx i = y i := funext (cl hc i)
  rw [he]
  exact hy i v

private theorem cn {m n : ℕ} {f : bp m → bp n}
    (hf : IsCycleContinuous (cb m) (cb n) f) {x : bp n → ag}
    (hx : support x ∈ ac (cb n)) (i : ba m) :
    ah (x ∘ f ∘ bx i) :=
  ci ((cg (x ∘ f)).mp (hf _ hx)) i

private theorem co {n : ℕ} (i : ba n) (hr : bg i) (p : Fin 3 → ag)
    (hp : ∑ k, p k = 0) :
    ∃ y : af → ag, ah y ∧ (∀ k, y (star (bd i) k) = p k) ∧
      (bf i → ∀ k, y (star (bc i) k) = 0) := by
  obtain ⟨y, hy, he, _, hzero⟩ := a9 _ (bu i) p hp
  refine ⟨y, hy, he, fun hl k => ?_⟩
  obtain ⟨h₀, h₃⟩ := bv i hl hr
  rw [h₀]
  exact hzero h₃ k

private theorem cp {n : ℕ} (i : ba n) (hl : bf i) (p : Fin 3 → ag)
    (hp : ∑ k, p k = 0) :
    ∃ y : af → ag, ah y ∧ (∀ k, y (star (bc i) k) = p k) ∧
      (bg i → ∀ k, y (star (bd i) k) = 0) := by
  obtain ⟨y, hy, he, hzero, _⟩ := a9 _ (bt i) p hp
  refine ⟨y, hy, he, fun hr k => ?_⟩
  obtain ⟨h₀, h₃⟩ := bv i hl hr
  rw [h₃]
  exact hzero h₀ k

-- A cycle on a block extends to the whole path using only its immediate neighbors.
private theorem cq {n : ℕ} (i : ba n) {x : af → ag} (hx : ah x) :
    ∃ z : bp n → ag, support z ∈ ac (cb n) ∧ z ∘ bx i = x := by
  classical
  let l (j : ba n) (h : bg j) :=
    co j h (x ∘ star (bc i)) (hx (bc i))
  let r (j : ba n) (h : bf j) :=
    cp j h (x ∘ star (bd i)) (hx (bd i))
  let y (j : ba n) : af → ag :=
    if j.val = i.val then x
    else if h : j.val + 1 = i.val then (l j (by have hi := i.isLt; omega)).choose
    else if h : i.val + 1 = j.val then (r j (by omega)).choose
    else fun _ => 0
  have yp (j : ba n) (h : j.val + 1 = i.val) :
      y j = (l j (by have hi := i.isLt; omega)).choose := by
    dsimp only [y]
    split
    · omega
    · rfl
  have ys (j : ba n) (h : i.val + 1 = j.val) :
      y j = (r j (by omega)).choose := by
    dsimp only [y]
    split
    · omega
    split
    · omega
    · rfl
  have yi (j : ba n) (h : j.val = i.val) : y j = x := by
    exact if_pos h
  have yz (j : ba n) (h₀ : j.val ≠ i.val) (h₁ : j.val + 1 ≠ i.val)
      (h₂ : i.val + 1 ≠ j.val) : y j = fun _ => 0 := by
    dsimp only [y]
    rw [if_neg h₀, dif_neg h₁, dif_neg h₂]
  have hy (j : ba n) : ah (y j) := by
    by_cases h₀ : j.val = i.val
    · rw [yi j h₀]
      exact hx
    by_cases h₁ : j.val + 1 = i.val
    · rw [yp j h₁]
      exact (l _ (by have hi := i.isLt; omega)).choose_spec.1
    by_cases h₂ : i.val + 1 = j.val
    · rw [ys j h₂]
      exact (r _ (by omega)).choose_spec.1
    rw [yz j h₀ h₁ h₂]
    intro v
    simp [total]
  have hc : cj y := by
    intro j k
    have hval : j.castSucc.val = j.val := rfl
    have hsucc : j.succ.val = j.val + 1 := rfl
    by_cases h₀ : j.val = i.val
    · have hEq : j.castSucc = i := Fin.ext h₀
      rw [yi _ h₀, ys j.succ (by omega),
        (r j.succ (bj j)).choose_spec.2.1 k, hEq]
      rfl
    · by_cases h₁ : j.val + 1 = i.val
      · have hEq : j.succ = i := Fin.ext h₁
        rw [yp j.castSucc h₁, yi j.succ h₁,
          (l j.castSucc (bk j)).choose_spec.2.1 k, hEq]
        rfl
      · by_cases h₂ : j.val + 1 + 1 = i.val
        · rw [yz j.castSucc h₀ h₁ (by omega), yp j.succ h₂]
          exact ((l j.succ (by have hi := i.isLt; omega)).choose_spec.2.2
            (bj j) k).symm
        · by_cases h₃ : i.val + 1 = j.val
          · rw [ys j.castSucc h₃, yz j.succ h₁ h₂ (by omega)]
            exact (r j.castSucc (by omega)).choose_spec.2.2 (bk j) k
          · rw [yz j.castSucc h₀ h₁ h₃, yz j.succ h₁ h₂ (by omega)]
  refine ⟨ck y, cm hy hc, funext fun e => ?_⟩
  rw [Function.comp_apply, cl hc]
  rw [yi i rfl]

/-! ## Covering a proper edge range with two cycles -/

-- These six linear automorphisms permute the three nonzero colors.
private def cr (j : Fin 6) (p : ax) : ax :=
  ![p, (p.2, p.1), (p.1, p.1 + p.2), (p.1 + p.2, p.1),
    (p.2, p.1 + p.2), (p.1 + p.2, p.2)] j

private theorem cs (j : Fin 6) (a : ax) : cr j a = 0 ↔ a = 0 :=
  (by decide +kernel : ∀ j a, cr j a = 0 ↔ a = 0) j a

private theorem ct (j : Fin 6) {x : af → ax} (hx : ay x) :
    ay (cr j ∘ x) := by
  have hl : ∀ (j : Fin 6) (a b c : ax), a + b + c = 0 →
      cr j a + cr j b + cr j c = 0 := by
    decide +kernel
  have hz (v : ae) : total (cr j ∘ x) v = 0 := by
    simp only [total, Fin.sum_univ_three, Function.comp_apply]
    apply hl
    exact Prod.ext
      (by simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_zero, Prod.snd_zero] using hx.1 v)
      (by simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_zero, Prod.snd_zero] using hx.2 v)
  constructor <;> intro v
  · simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero] using congrArg Prod.fst (hz v)
  · simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero] using congrArg Prod.snd (hz v)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
-- Kernel evaluation checks all pairs of triples of colors.
set_option synthInstance.maxSize 512 in
private theorem cu (a b : Fin 3 → ax)
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (hz : ∀ k, a k = 0 ↔ b k = 0) : ∃ j : Fin 6, ∀ k, cr j (a k) = b k := by
  have h : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ax,
      a₀ + a₁ + a₂ = 0 → b₀ + b₁ + b₂ = 0 →
      decide (a₀ = 0) = decide (b₀ = 0) →
      decide (a₁ = 0) = decide (b₁ = 0) →
      decide (a₂ = 0) = decide (b₂ = 0) →
      ∃ j, cr j a₀ = b₀ ∧ cr j a₁ = b₁ ∧ cr j a₂ = b₂ := by
    decide +kernel
  have hc (k : Fin 3) : decide (a k = 0) = decide (b k = 0) := by
    by_cases he : a k = 0
    · simp [he, (hz k).mp he]
    · have hn : b k ≠ 0 := fun hb => he ((hz k).mpr hb)
      simp [he, hn]
  obtain ⟨j, h₀, h₁, h₂⟩ := h _ _ _ _ _ _ ha hb (hc 0) (hc 1) (hc 2)
  refine ⟨j, fun k => ?_⟩
  fin_cases k <;> assumption

private theorem cv {x : af → ax} (hx : ay x) (v : ae) :
    x (star v 0) + x (star v 1) + x (star v 2) = 0 :=
  Prod.ext
    (by simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_zero, Prod.snd_zero] using hx.1 v)
    (by simpa only [total, Fin.sum_univ_three, Function.comp_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_zero, Prod.snd_zero] using hx.2 v)

-- Work left to right. Adjusting the next block leaves all earlier junctions unchanged.
private theorem cw {n : ℕ} (x : ba n → af → ax)
    (hx : ∀ i, ay (x i))
    (hz : ∀ (j : bb n) k,
      x j.castSucc (star (bd j.castSucc) k) = 0 ↔
        x j.succ (star (bc j.succ) k) = 0) :
    ∃ y : ba n → af → ax, (∀ i, ay (y i)) ∧
      (∀ i e, y i e = 0 ↔ x i e = 0) ∧ cj y := by
  classical
  have go (l : ℕ) : ∃ y : ba n → af → ax, (∀ i, ay (y i)) ∧
      (∀ i e, y i e = 0 ↔ x i e = 0) ∧
      (∀ (j : bb n), j.val < l → ∀ k,
        y j.castSucc (star (bd j.castSucc) k) =
          y j.succ (star (bc j.succ) k)) := by
    induction l with
    | zero => exact ⟨x, hx, fun _ _ => Iff.rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ l ih =>
      obtain ⟨y, hy, hz', hc⟩ := ih
      by_cases hl : l < n + 2
      · let j : bb n := ⟨l, hl⟩
        let a := y j.succ ∘ star (bc j.succ)
        let b := y j.castSucc ∘ star (bd j.castSucc)
        have ha : a 0 + a 1 + a 2 = 0 := cv (hy j.succ) _
        have hb : b 0 + b 1 + b 2 = 0 := cv (hy j.castSucc) _
        obtain ⟨t, ht⟩ := cu a b ha hb fun k =>
          (hz' _ _).trans ((hz j k).symm.trans (hz' _ _).symm)
        let yy (i : ba n) : af → ax := if i = j.succ then cr t ∘ y i else y i
        refine ⟨yy, ?_, ?_, ?_⟩
        · intro i
          unfold yy
          split
          · exact ct t (hy i)
          · exact hy i
        · intro i e
          unfold yy
          split
          · exact (cs t _).trans (hz' i e)
          · exact hz' i e
        · intro j' hj' k
          have hn : j'.castSucc ≠ j.succ := by
            intro h
            have eq := congrArg Fin.val h
            change j'.val = l + 1 at eq
            omega
          by_cases he : j' = j
          · subst j'
            simpa only [yy, hn, ite_false, ite_true, a, b, Function.comp_apply] using (ht k).symm
          · have hns : j'.succ ≠ j.succ := fun h => he (Fin.ext (by
              have eq := congrArg Fin.val h
              change j'.val + 1 = l + 1 at eq
              change j'.val = l
              omega))
            have hlt : j'.val < l := by
              have hne : j'.val ≠ l := fun h => he (Fin.ext h)
              omega
            simpa only [yy, hn, hns, ite_false] using hc j' hlt k
      · exact ⟨y, hy, hz', fun j _ k => hc j (by have hj := j.isLt; omega) k⟩
  obtain ⟨y, hy, hz', hc⟩ := go (n + 2)
  exact ⟨y, hy, hz', fun j => hc j j.isLt⟩

-- If a set of edges omits an edge of every block, there is a binary pair of
-- cycles whose union covers the set. At each incomplete junction, prescribe zero
-- on one missing edge and nowhere else on the junction.
private theorem cx {n : ℕ} (P : bp n → Prop)
    (hmiss : ∀ i : ba n, ∃ e, ¬P (bx i e)) :
    ∃ z : bp n → ax,
      (support (Prod.fst ∘ z) ∈ ac (cb n)) ∧
      (support (Prod.snd ∘ z) ∈ ac (cb n)) ∧ ∀ e, P e → z e ≠ 0 := by
  classical
  let missing (j : bb n) : Option (Fin 3) :=
    if h : ∃ k : Fin 3, ¬P (.inr (j, k)) then some h.choose else none
  have missing_some (j : bb n) (k : Fin 3) (h : missing j = some k) :
      ¬P (.inr (j, k)) := by
    unfold missing at h
    split at h
    · rename_i he
      exact (Option.some.inj h) ▸ he.choose_spec
    · cases h
  have missing_none (j : bb n) (h : missing j = none) (k : Fin 3) :
      P (.inr (j, k)) := by
    by_contra hn
    have he : ∃ k : Fin 3, ¬P (.inr (j, k)) := ⟨k, hn⟩
    unfold missing at h
    rw [dif_pos he] at h
    cases h
  let l (i : ba n) : Option (Fin 3) := if h : bf i then missing (prev i h) else none
  let r (i : ba n) : Option (Fin 3) := if h : bg i then missing (next i h) else none
  have l_active (i : ba n) (h : bf i) : l i = missing (prev i h) := by
    unfold l
    rw [dif_pos h]
  have r_active (i : ba n) (h : bg i) : r i = missing (next i h) := by
    unfold r
    rw [dif_pos h]
  have l_some (i : ba n) (k : Fin 3) (h : l i = some k) : bf i := by
    unfold l at h
    split at h
    · assumption
    · cases h
  have r_some (i : ba n) (k : Fin 3) (h : r i = some k) : bg i := by
    unfold r at h
    split at h
    · assumption
    · cases h
  have left_gap (i : ba n) (k : Fin 3) (h : l i = some k) :
      ¬P (bx i (star (bc i) k)) := by
    have hl := l_some i k h
    rw [l_active i hl] at h
    rw [← bh i hl, bz]
    exact missing_some _ _ h
  have right_gap (i : ba n) (k : Fin 3) (h : r i = some k) :
      ¬P (bx i (star (bd i) k)) := by
    have hr := r_some i k h
    rw [r_active i hr] at h
    rw [← bi i hr, b0]
    exact missing_some _ _ h
  have localFlow (i : ba n) : ∃ (x : af → ax) (extra : Option af),
      ay x ∧ (∀ e, extra = some e → ¬P (bx i e) ∧ ¬bn i e ∧ ¬bo i e) ∧
        ∀ e, x e = 0 ↔
          ((∃ k, l i = some k ∧ e = star (bc i) k) ∨
            (∃ k, r i = some k ∧ e = star (bd i) k) ∨ extra = some e) := by
    cases hL : l i with
    | none =>
      cases hR : r i with
      | none =>
        obtain ⟨e, he⟩ := hmiss i
        obtain ⟨x, hx, hz⟩ := a6 e
        have hnl : ¬bn i e := by
          rintro ⟨hl, k, rfl⟩
          rw [l_active i hl] at hL
          rw [← bh i hl, bz] at he
          exact he (missing_none _ hL k)
        have hnr : ¬bo i e := by
          rintro ⟨hr, k, rfl⟩
          rw [r_active i hr] at hR
          rw [← bi i hr, b0] at he
          exact he (missing_none _ hR k)
        refine ⟨x, some e, hx, fun f hf => ?_, fun f => ?_⟩
        · cases Option.some.inj hf
          exact ⟨he, hnl, hnr⟩
        · simpa [hL, hR, eq_comm] using hz f
      | some k =>
        obtain ⟨x, hx, hz⟩ := a6 (star (bd i) k)
        refine ⟨x, none, hx, (fun _ he => by cases he), fun e => ?_⟩
        simpa [hL, hR] using hz e
    | some j =>
      cases hR : r i with
      | none =>
        obtain ⟨x, hx, hz⟩ := a6 (star (bc i) j)
        refine ⟨x, none, hx, (fun _ he => by cases he), fun e => ?_⟩
        simpa [hL, hR] using hz e
      | some k =>
        obtain ⟨hl, hr⟩ := bv i (l_some i j hL) (r_some i k hR)
        obtain ⟨x, hx, hz⟩ := a7 j k
        refine ⟨x, none, hx, (fun _ he => by cases he), fun e => ?_⟩
        simpa [hL, hR, hl, hr] using hz e
  choose x extra hx hex hz using localFlow
  have hP (i : ba n) (e : af) (hp : P (bx i e)) : x i e ≠ 0 := by
    intro he
    rcases (hz i e).mp he with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | he
    · exact left_gap i k hk hp
    · exact right_gap i k hk hp
    · exact (hex i e he).1 hp
  have hLeft (i : ba n) (hl : bf i) (k : Fin 3) :
      x i (star (bc i) k) = 0 ↔ l i = some k := by
    constructor
    · intro h
      rcases (hz _ _).mp h with ⟨k', hk', he⟩ | ⟨k', hk', he⟩ | he
      · exact br _ he ▸ hk'
      · have hle : bn i (star (bc i) k) := ⟨hl, k, rfl⟩
        exact (bw hle ⟨r_some i k' hk', k', he.symm⟩).elim
      · exact ((hex _ _ he).2.1 ⟨hl, k, rfl⟩).elim
    · exact fun h => (hz _ _).mpr (Or.inl ⟨k, h, rfl⟩)
  have hRight (i : ba n) (hr : bg i) (k : Fin 3) :
      x i (star (bd i) k) = 0 ↔ r i = some k := by
    constructor
    · intro h
      rcases (hz _ _).mp h with ⟨k', hk', he⟩ | ⟨k', hk', he⟩ | he
      · have hre : bo i (star (bd i) k) := ⟨hr, k, rfl⟩
        exact (bw ⟨l_some i k' hk', k', he.symm⟩ hre).elim
      · exact br _ he ▸ hk'
      · exact ((hex _ _ he).2.2 ⟨hr, k, rfl⟩).elim
    · exact fun h => (hz _ _).mpr (Or.inr (Or.inl ⟨k, h, rfl⟩))
  have hpattern (j : bb n) (k : Fin 3) :
      x j.castSucc (star (bd j.castSucc) k) = 0 ↔
        x j.succ (star (bc j.succ) k) = 0 := by
    rw [hRight _ (bk j), hLeft _ (bj j),
      l_active _ (bj j), r_active _ (bk j),
      bl, bm]
  obtain ⟨y, hy, hcolors, hcy⟩ := cw x hx hpattern
  have hp' (t : ax → ag) (ht : ∀ i, ah (t ∘ y i)) :
      support (t ∘ ck y) ∈ ac (cb n) := by
    apply (cg _).mpr
    intro i v _
    have he : (t ∘ ck y) ∘ bx i = t ∘ y i := by
      funext e
      simp only [Function.comp_apply, cl hcy]
    rw [he]
    exact ht i v
  refine ⟨ck y, hp' _ fun i => (hy i).1, hp' _ fun i => (hy i).2, fun e he hz' => ?_⟩
  cases e with
  | inl p =>
    obtain ⟨⟨i, e⟩, h⟩ := p
    have hi : bx i e = .inl ⟨(i, e), h⟩ := (b1 ..).mpr rfl
    exact hP i e (hi ▸ he) ((hcolors _ _).mp hz')
  | inr p =>
    obtain ⟨j, k⟩ := p
    exact hP j.castSucc (star (bd j.castSucc) k)
      (b0 j k ▸ he) ((hcolors _ _).mp hz')

private theorem cy {m n : ℕ} {f : bp m → bp n}
    (hf : IsCycleContinuous (cb m) (cb n) f) (i : ba m) :
    ∃ j : ba n, Set.range (bx j) ⊆ Set.range (f ∘ bx i) := by
  classical
  by_contra! hn
  obtain ⟨z, hz₁, hz₂, hp⟩ := cx (fun e => e ∈ Set.range (f ∘ bx i))
    fun j => by
      obtain ⟨_, ⟨e, rfl⟩, he⟩ := Set.not_subset.mp (hn j)
      exact ⟨e, he⟩
  obtain ⟨e, he⟩ := a2 (z ∘ f ∘ bx i)
    ⟨cn hf hz₁ i, cn hf hz₂ i⟩
  exact hp _ ⟨e, rfl⟩ he


/-! ## Distinguishing the three attachment vertices -/

-- The number of five-edge cycles meeting an edge set determines the three port
-- types. Using a cycle-space invariant avoids requiring an automorphism theorem.
private def cz (s : Set af) : Set (af → ag) :=
  {x | ah x ∧ (support x).ncard = 5 ∧ (support x ∩ s).Nonempty}

private def c0 (m : ℕ) : ℕ :=
  (Finset.univ.filter fun e : af => m.testBit e.val = true).card

private theorem c1 (m : ℕ) : (support (bits m)).ncard = c0 m := by
  classical
  have he : support (bits m) =
      ↑(Finset.univ.filter fun e : af => m.testBit e.val = true) := by
    ext e
    cases h : m.testBit e.val <;> simp [bits, support, h]
  rw [he, Set.ncard_coe_finset]
  rfl

private theorem c2 (m : ℕ) (v : ae) :
    touches m v = true ↔ (support (bits m) ∩ Set.range (star v)).Nonempty := by
  have h : ∀ k : Fin 3, bits m (star v k) = 1 ↔ m.testBit (star v k).val = true := by
    intro k
    unfold bits
    cases m.testBit (star v k).val <;> decide
  simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_range]
  have hr : (∃ e, e ∈ support (bits m) ∧ ∃ k, star v k = e) ↔
      ∃ k, m.testBit (star v k).val = true := by
    constructor
    · rintro ⟨_, he, k, rfl⟩
      exact ⟨k, (h k).mp he⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, (h k).mpr hk, k, rfl⟩
  rw [hr, Fin.exists_fin_succ]
  simp [touches, Bool.or_eq_true, or_assoc]

private def c3 (v : ae) : Finset ℕ :=
  (av.filter (fun m => c0 m == 5 && touches m v)).toFinset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Kernel evaluation checks all 1024 masks in the binary cycle space.
private theorem c4 : av.all (fun m => decide (m < 2 ^ 27)) = true := by
  decide +kernel

private theorem c5 : Set.InjOn bits (↑av.toFinset : Set ℕ) := by
  intro m hm k hk he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 27
  · have hv := congrFun he ⟨i, hi⟩
    simp only [bits] at hv
    cases hp : m.testBit i <;> cases hq : k.testBit i <;> simp_all
  · have hm' : m < 2 ^ 27 :=
      of_decide_eq_true (List.all_eq_true.mp c4 _ (List.mem_toFinset.mp hm))
    have hk' : k < 2 ^ 27 :=
      of_decide_eq_true (List.all_eq_true.mp c4 _ (List.mem_toFinset.mp hk))
    have hle : 2 ^ 27 ≤ 2 ^ i := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega)
    rw [Nat.testBit_lt_two_pow (hm'.trans_le hle), Nat.testBit_lt_two_pow (hk'.trans_le hle)]

private theorem c6 (v : ae) (m : ℕ) :
    m ∈ c3 v ↔ m ∈ av ∧ bits m ∈ cz (Set.range (star v)) := by
  simp only [c3, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    c2, cz, Set.mem_ofPred_eq, c1]
  constructor
  · rintro ⟨hm, hcount, ht⟩
    exact ⟨hm, aq _ hm, hcount, ht⟩
  · rintro ⟨hm, _, hcount, ht⟩
    exact ⟨hm, hcount, ht⟩

private theorem c7 (v : ae) :
    (cz (Set.range (star v))).ncard = (c3 v).card := by
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.BijOn.ncard_eq (f := bits)
  refine ⟨fun m hm => ((c6 v m).mp hm).2, ?_, ?_⟩
  · intro m hm k hk
    exact c5
      (List.mem_toFinset.mpr ((c6 v m).mp hm).1)
      (List.mem_toFinset.mpr ((c6 v k).mp hk).1)
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := aw hx.1
    exact ⟨m, (c6 v m).mpr ⟨hm, hx⟩, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Kernel evaluation counts five-edge cycles by filtering all 1024 masks.
private theorem c8 :
    (c3 0).card = 2 ∧ (c3 3).card = 3 ∧ (c3 17).card = 4 := by
  decide +kernel

private theorem c9 (g : Equiv.Perm af)
    (hg : ∀ x, ah x → ah (x ∘ g)) (s : Set af) :
    (cz (g '' s)).ncard = (cz s).ncard := by
  classical
  have hinj : Function.Injective (fun x : af → ag => x ∘ g) := by
    intro x y h
    funext e
    obtain ⟨e', rfl⟩ := g.surjective e
    exact congrFun h e'
  let pb : {x : af → ag // ah x} → {x : af → ag // ah x} :=
    fun x => ⟨x.val ∘ g, hg _ x.property⟩
  have hsurj : Function.Surjective pb :=
    Finite.surjective_of_injective (fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)))
  have hc (x : af → ag) : (support (x ∘ g)).ncard = (support x).ncard := by
    exact (show Set.BijOn g (support (x ∘ g)) (support x) from
      ⟨fun _ h => h, g.injective.injOn, fun e he => ⟨g.symm e, by simpa [support] using he,
        g.apply_symm_apply e⟩⟩).ncard_eq
  have ht (x : af → ag) :
      (support (x ∘ g) ∩ s).Nonempty ↔ (support x ∩ (g '' s)).Nonempty := by
    constructor
    · rintro ⟨e, he, hs⟩
      exact ⟨g e, he, ⟨e, hs, rfl⟩⟩
    · rintro ⟨_, he, e, hs, rfl⟩
      exact ⟨e, he, hs⟩
  apply Set.BijOn.ncard_eq (f := fun x : af → ag => x ∘ g)
  refine ⟨fun x hx => ⟨hg x hx.1, (hc x).trans hx.2.1, (ht x).mpr hx.2.2⟩, hinj.injOn, ?_⟩
  intro y hy
  obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj ⟨y, hy.1⟩
  have hp : x ∘ g = y := congrArg Subtype.val hxy
  refine ⟨x, ⟨hx, ?_, (ht x).mp (hp ▸ hy.2.2)⟩, hp⟩
  rw [← hc x, hp]
  exact hy.2.1

private theorem da {v w : ae} (hv : bq v) (hw : bq w)
    (h : (cz (Set.range (star v))).ncard =
      (cz (Set.range (star w))).ncard) : v = w := by
  rw [c7, c7] at h
  obtain ⟨h₀, h₃, h₁₇⟩ := c8
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | rfl | omega

private theorem db {m n : ℕ} {f : bp m → bp n}
    (hf : IsCycleContinuous (cb m) (cb n) f) (i : ba m) :
    ∃ (j : ba n) (g : Equiv.Perm af),
      (∀ e, f (bx i e) = bx j (g e)) ∧
        ∀ x : af → ag, ah x → ah (x ∘ g) := by
  obtain ⟨j, hj⟩ := cy hf i
  have h (e : af) : ∃ t, f (bx i t) = bx j e := hj ⟨e, rfl⟩
  choose g hg using h
  have hinj : Function.Injective g := fun a b h => b3 j (by rw [← hg a, h, hg b])
  let e := (Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩).symm
  have he (t : af) : f (bx i t) = bx j (e t) := by
    have ht : g (e t) = t := e.symm_apply_apply t
    rw [← hg (e t), ht]
  refine ⟨j, e, he, fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := cq j hx
  have h' : z ∘ f ∘ bx i = x ∘ e := by
    funext t
    change z (f (bx i t)) = x (e t)
    rw [he]
    exact congrFun hzx (e t)
  exact h' ▸ cn hf hz i

/-! ## Comparing paths under cycle-continuous maps -/

private theorem dc {n : ℕ} {i j : ba n} {e f : af} (hne : i ≠ j)
    (h : bx i e = bx j f) :
    ∃ (q : bb n) (k : Fin 3),
      (i = q.castSucc ∧ j = q.succ ∧ e = star (bd i) k ∧ f = star (bc j) k) ∨
        (i = q.succ ∧ j = q.castSucc ∧ e = star (bc i) k ∧ f = star (bd j) k) := by
  cases hi : bx i e with
  | inl p =>
    have he := (b1 i e p).mp hi
    have hf := (b1 j f p).mp (h.symm.trans hi)
    exact (hne (congrArg Prod.fst (he.trans hf.symm))).elim
  | inr p =>
    obtain ⟨q, k⟩ := p
    have he := (b2 i e q k).mp hi
    have hf := (b2 j f q k).mp (h.symm.trans hi)
    rcases he with ⟨he, he'⟩ | ⟨he, he'⟩ <;> rcases hf with ⟨hf, hf'⟩ | ⟨hf, hf'⟩
    · exact (hne (he.trans hf.symm)).elim
    · exact ⟨q, k, Or.inl ⟨he, hf, he', hf'⟩⟩
    · exact ⟨q, k, Or.inr ⟨he, hf, he', hf'⟩⟩
    · exact (hne (he.trans hf.symm)).elim

private theorem dd {g : Equiv.Perm af}
    (hg : ∀ x, ah x → ah (x ∘ g))
    {v w : ae} (hv : bq v) (hw : bq w)
    (hm : Set.MapsTo g (Set.range (star v)) (Set.range (star w))) : v = w := by
  have h := Set.eq_of_subset_of_ncard_le (s := g '' Set.range (star v))
    (t := Set.range (star w)) (Set.image_subset_iff.mpr hm) (by
      rw [Set.ncard_image_of_injective _ g.injective,
        Set.ncard_range_of_injective (br v),
        Set.ncard_range_of_injective (br w)])
  apply da hv hw
  rw [← c9 g hg, h]

private theorem de {n : ℕ} (q : bb n)
    {g h : Equiv.Perm af}
    (hg : ∀ x, ah x → ah (x ∘ g))
    (hh : ∀ x, ah x → ah (x ∘ h))
    {v w : ae} (hv : bq v) (hw : bq w)
    (hjoin : ∀ k : Fin 3,
      bx q.castSucc (g (star v k)) = bx q.succ (h (star w k))) :
    v = bd q.castSucc ∧ w = bc q.succ := by
  have hne : q.castSucc ≠ q.succ := fun he => by
    have hval := congrArg Fin.val he
    change q.val = q.val + 1 at hval
    omega
  have matching (k : Fin 3) : ∃ l : Fin 3,
      g (star v k) = star (bd q.castSucc) l ∧
        h (star w k) = star (bc q.succ) l := by
    obtain ⟨r, l, h⟩ := dc hne (hjoin k)
    rcases h with h | h
    · exact ⟨l, h.2.2⟩
    · obtain ⟨ha, hb, _, _⟩ := h
      have hav := congrArg Fin.val ha
      have hbv := congrArg Fin.val hb
      change q.val = r.val + 1 at hav
      change q.val + 1 = r.val at hbv
      omega
  exact ⟨dd hg hv (bu _) (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨l, hl, _⟩ := matching k
      exact ⟨l, hl.symm⟩),
    dd hh hw (bt _) (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨l, _, hl⟩ := matching k
      exact ⟨l, hl.symm⟩)⟩

private theorem df {n : ℕ} (j : bb n) :
    (bd j.castSucc, bc j.succ) = (17, 0) ∨
      (bd j.castSucc, bc j.succ) = (3, 0) ∨
      (bd j.castSucc, bc j.succ) = (3, 17) := by
  have ha : j.castSucc.val = j.val := rfl
  have hb : j.succ.val = j.val + 1 := rfl
  unfold bd bc
  rw [ha, hb]
  by_cases h₀ : j.val = 0
  · have hn : j.val + 1 ≠ n + 2 := by omega
    exact Or.inl (by rw [if_pos h₀, if_neg hn])
  · by_cases hlast : j.val + 1 = n + 2
    · exact Or.inr (Or.inr (by rw [if_neg h₀, if_pos hlast]))
    · exact Or.inr (Or.inl (by rw [if_neg h₀, if_neg hlast]))

private theorem dg {n : ℕ} (j : bb n) :
    bd j.castSucc ≠ bc j.succ := by
  have h : ∀ a b : ae, (a, b) = (17, 0) ∨ (a, b) = (3, 0) ∨ (a, b) = (3, 17) →
      a ≠ b := by decide +kernel
  exact h _ _ (df j)

private theorem dh {m n : ℕ} (i : bb m) (j : bb n) :
    ¬(bd i.castSucc = bc j.succ ∧ bc i.succ = bd j.castSucc) := by
  let ok (a b : ae) := (a, b) = (17, 0) ∨ (a, b) = (3, 0) ∨ (a, b) = (3, 17)
  have h : ∀ a b : ae, ¬(ok a b ∧ ok b a) := by
    dsimp [ok]
    decide +kernel
  rintro ⟨ha, hb⟩
  apply h (bd i.castSucc) (bc i.succ)
  exact ⟨df i, ha ▸ hb ▸ df j⟩

private theorem di {m n : ℕ} {f : bp m → bp n}
    (hf : IsCycleContinuous (cb m) (cb n) f) : m = n := by
  have he (i : ba m) := db hf i
  choose p g hp hgood using he
  have hj (j : bb m) : ∃ q : bb n,
      p j.castSucc = q.castSucc ∧ p j.succ = q.succ ∧
        bd j.castSucc = bd q.castSucc ∧ bc j.succ = bc q.succ := by
    have hjoin (k : Fin 3) :
        bx (p j.castSucc) (g j.castSucc (star (bd j.castSucc) k)) =
          bx (p j.succ) (g j.succ (star (bc j.succ) k)) := by
      rw [← hp, ← hp, b0, bz]
    have hn : p j.castSucc ≠ p j.succ := by
      intro hn
      have heq : g j.castSucc '' Set.range (star (bd j.castSucc)) =
          g j.succ '' Set.range (star (bc j.succ)) := by
        ext e
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          refine ⟨_, ⟨k, rfl⟩, (b3 (p j.castSucc) ?_).symm⟩
          rw [hn]
          exact (hn ▸ hjoin k)
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          refine ⟨_, ⟨k, rfl⟩, b3 (p j.castSucc) ?_⟩
          rw [hn]
          exact (hn ▸ hjoin k)
      apply dg j
      apply da (bu _) (bt _)
      calc
        _ = (cz (g j.castSucc '' Set.range (star (bd j.castSucc)))).ncard :=
          (c9 _ (hgood j.castSucc) _).symm
        _ = (cz (g j.succ '' Set.range (star (bc j.succ)))).ncard :=
          congrArg (fun s => (cz s).ncard) heq
        _ = _ := c9 _ (hgood j.succ) _
    obtain ⟨q, k, h⟩ := dc hn (hjoin 0)
    rcases h with ⟨h₁, h₂, _, _⟩ | ⟨h₁, h₂, _, _⟩
    · refine ⟨q, h₁, h₂, de q (hgood j.castSucc) (hgood j.succ)
        (bu _) (bt _) (fun k => ?_)⟩
      rw [← h₁, ← h₂]
      exact hjoin k
    · have hc := de q (hgood j.succ) (hgood j.castSucc)
        (bt j.succ) (bu j.castSucc) (fun k => by
          rw [← h₂, ← h₁]
          exact (hjoin k).symm)
      exact (dh j q ⟨hc.2, hc.1⟩).elim
  have step (j : bb m) : (p j.succ).val = (p j.castSucc).val + 1 := by
    obtain ⟨q, h₁, h₂, _, _⟩ := hj j
    rw [h₁, h₂]
    rfl
  let first : bb m := ⟨0, by omega⟩
  have beginning (i : ba m) (hi : i.val = 0) : (p i).val = 0 := by
    obtain ⟨q, h₁, _, h, _⟩ := hj first
    have he : first.castSucc = i := Fin.ext hi.symm
    rw [← he, h₁]
    change q.val = 0
    have h17 : bd q.castSucc = 17 := h.symm
    by_contra hn
    unfold bd at h17
    have hq : q.castSucc.val ≠ 0 := hn
    rw [if_neg hq] at h17
    exact (by decide : (3 : ae) ≠ 17) h17
  have index (k : ℕ) : ∀ i : ba m, i.val = k → (p i).val = k := by
    induction k with
    | zero => exact beginning
    | succ k ih =>
      intro i hi
      have hl : bf i := by omega
      let j := prev i hl
      have he : j.succ = i := bh i hl
      have hv : j.castSucc.val = k := by
        change i.val - 1 = k
        omega
      rw [← he, step j, ih j.castSucc hv]
  let last : bb m := ⟨m + 1, by omega⟩
  obtain ⟨q, _, h₂, _, h⟩ := hj last
  have hend : bc last.succ = 17 := if_pos (show last.succ.val = m + 2 from rfl)
  have h17 : bc q.succ = 17 := h.symm.trans hend
  have hv : q.succ.val = n + 2 := by
    by_contra hn
    unfold bc at h17
    rw [if_neg hn] at h17
    exact (by decide : (0 : ae) ≠ 17) h17
  have hh := index (m + 2) last.succ rfl
  rw [h₂, hv] at hh
  omega

private theorem dj (n : ℕ) : ab (cb n) := by
  refine ⟨?_, ?_, ?_⟩
  · change Finite (ba n × ae)
    infer_instance
  · change Finite (bp n)
    infer_instance
  · exact ⟨Sum.inr (⟨0, by omega⟩, 0)⟩

/-- **Samal's theorem: infinite antichains in the cycle-continuous order exist.** There is a
sequence $G_0, G_1, G_2, \dots$ of pairwise distinct finite multigraphs, each with at least one
edge, such that for all $i \ne j$ there is no cycle-continuous map from the edges of $G_i$ to
the edges of $G_j$.

Samal (Theorem 1.3) proves this with an infinite set of cubic bridgeless graphs that are
pairwise incomparable under cycle-continuous maps, answering the DeVos-Nesetril-Raspaud
antichain question positively.

Source: Robert Samal, Cycle-continuous
mappings - order structure, Journal of Graph Theory 85 (2017) 56-73, arXiv:1212.6909,
https://arxiv.org/abs/1212.6909. Moved from
`OpenConjectures/GraphTheory/CycleContinuousAntichain`.
-/
theorem dk : ad := by
  refine ⟨cb, dj, ?_, ?_⟩
  · intro m n h
    have hid : ∃ f : (cb m).E → (cb n).E,
        IsCycleContinuous (cb m) (cb n) f := by
      rw [← h]
      exact ⟨id, fun _ hC => hC⟩
    obtain ⟨f, hf⟩ := hid
    exact di hf
  · rintro m n hn ⟨f, hf⟩
    exact hn (di hf)


/-! ## Bridge to the contest endpoint representation -/

private lemma dl {V E : Type} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (T : Finset E) (v : V) :
    Even ((T.filter fun e => src e = v).card + (T.filter fun e => tgt e = v).card) ↔
      Even (Set.ncard {e ∈ (T : Set E) | b5 (src e, tgt e) v}) := by
  classical
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  have hfilter (p : E → Prop) [DecidablePred p] :
      (((T.filter p).card : ℕ) : ZMod 2) =
        ∑ e ∈ T, (if p e then 1 else 0 : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hp : p e <;> simp [hp]
  have hfin : ({e ∈ (T : Set E) | b5 (src e, tgt e) v} : Set E).Finite :=
    T.finite_toSet.subset fun e he => he.1
  have hset : (((Set.ncard {e ∈ (T : Set E) | b5 (src e, tgt e) v}) : ℕ) : ZMod 2) =
      ∑ e ∈ T, (if b5 (src e, tgt e) v then 1 else 0 : ZMod 2) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hfinset : hfin.toFinset = T.filter (fun e => b5 (src e, tgt e) v) := by
      ext e
      simp
    rw [hfinset]
    exact hfilter (fun e => b5 (src e, tgt e) v)
  have hpoint (e : E) :
      (if b5 (src e, tgt e) v then 1 else 0 : ZMod 2) =
        (if src e = v then 1 else 0 : ZMod 2) +
          (if tgt e = v then 1 else 0 : ZMod 2) := by
    unfold b5
    by_cases hs : src e = v <;> by_cases ht : tgt e = v <;> simp [hs, ht] <;> decide
  have hmain :
      ((((T.filter fun e => src e = v).card + (T.filter fun e => tgt e = v).card) : ℕ) : ZMod 2) =
        ((Set.ncard {e ∈ (T : Set E) | b5 (src e, tgt e) v} : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, hfilter (fun e => src e = v), hfilter (fun e => tgt e = v),
      ← Finset.sum_add_distrib, hset]
    apply Finset.sum_congr rfl
    intro e he
    exact (hpoint e).symm
  rw [hmain]

private abbrev dm {V E : Type} (src tgt : E → V) : aa := ⟨V, E, fun e => (src e, tgt e)⟩

private theorem dn {V E V' E' : Type}
    [Fintype E] [DecidableEq V] [DecidableEq V'] [DecidableEq E'] [DecidableEq E]
    (src tgt : E → V) (src' tgt' : E' → V') (f : E → E')
    (hf : OMA.S_opg_antichains_in_the_cycle_continuous_order.IsCycleContinuous
      src tgt src' tgt' f) :
    IsCycleContinuous (dm src tgt) (dm src' tgt') f := by
  classical
  intro C hC
  let T := hC.1.toFinset
  have hTC : (T : Set E') = C := hC.1.coe_toFinset
  have hTcontest : OMA.S_opg_antichains_in_the_cycle_continuous_order.IsInCycleSpace src' tgt' T := by
    intro v
    rw [dl src' tgt' T v]
    have hv := hC.2 v
    rw [hTC]
    change Even (Set.ncard {e ∈ C | b5 ((dm src' tgt').ends e) v})
    exact hv
  have hpre := hf T hTcontest
  refine ⟨Set.toFinite _, ?_⟩
  intro v
  have hq := (dl src tgt
    (Finset.univ.filter fun e => f e ∈ T) v).mp (hpre v)
  have hmem (e : E) : (f e ∈ T) = (f e ∈ C) := by
    change (f e ∈ (T : Set E')) = (f e ∈ C)
    rw [hTC]
  have hP : ((Finset.univ.filter fun e => f e ∈ T) : Set E) = f ⁻¹' C := by
    ext e
    simp [hmem]
  rw [hP] at hq
  change Even (Set.ncard {e ∈ f ⁻¹' C | b5 (src e, tgt e) v})
  exact hq

/-- The contest form of Šámal's theorem, obtained directly from the path-graph length
invariance of cycle-continuous maps. -/
theorem dp : type_of% @OMA.S_opg_antichains_in_the_cycle_continuous_order.main := by
  let FV : ∀ n, Fintype (cb n).V :=
    fun n => @Fintype.ofFinite _ (dj n).1
  let DVE : ∀ n, DecidableEq (cb n).V :=
    fun n a b => Classical.propDecidable (a = b)
  let FE : ∀ n, Fintype (cb n).E :=
    fun n => @Fintype.ofFinite _ (dj n).2.1
  let DEE : ∀ n, DecidableEq (cb n).E :=
    fun n a b => Classical.propDecidable (a = b)
  refine ⟨fun n => (cb n).V, fun n => (cb n).E,
    FV, DVE, FE, DEE,
    fun n e => ((cb n).ends e).1,
    fun n e => ((cb n).ends e).2, ?_, ?_⟩
  · intro n
    exact (dj n).2.2
  · intro m n hmn f hf
    have hatlas : IsCycleContinuous (cb m) (cb n) f := by
      exact @dn
        (cb m).V (cb m).E (cb n).V (cb n).E
        (FE m) (DVE m) (DVE n) (DEE n) (DEE m)
        (fun e => ((cb m).ends e).1)
        (fun e => ((cb m).ends e).2)
        (fun e => ((cb n).ends e).1)
        (fun e => ((cb n).ends e).2) f hf
    exact hmn (di hatlas)

end CycleContinuousAntichainProof

open CycleContinuousAntichainProof

theorem OMA.solution : type_of% @OMA.S_opg_antichains_in_the_cycle_continuous_order.main :=
  dp
