import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

-- Credit: @avivorly

namespace WeightNineteenCliqueGeometry

open Finset
open scoped BigOperators

def columns (A : Fin 6 → Fin 19 → Bool) (p : Fin 19) : Finset (Fin 6) :=
  Finset.univ.filter fun v => A v p = true

def sharedPoints (A : Fin 6 → Fin 19 → Bool) : Finset (Fin 19) :=
  Finset.univ.filter fun p => 2 ≤ (columns A p).card

def cliques (A : Fin 6 → Fin 19 → Bool) : Finset (Finset (Fin 6)) :=
  (sharedPoints A).image (columns A)

lemma columns_one_to_one (A : Fin 6 → Fin 19 → Bool)
    (at_most_once : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    (sharedPoints A : Set (Fin 19)).InjOn (columns A) := by
  intro p hp q hq same
  by_contra different
  have common := at_most_once p q different
  rw [same,Finset.inter_self] at common
  have two := (Finset.mem_filter.mp hq).2
  omega

lemma total_entries (A : Fin 6 → Fin 19 → Bool)
    (row_sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5) :
    (∑ p : Fin 19, (columns A p).card) = 30 := by
  calc
    _ = ∑ p : Fin 19, ∑ v : Fin 6, if A v p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [columns]
    _ = ∑ v : Fin 6, ∑ p : Fin 19, if A v p = true then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _v : Fin 6, (5 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simpa using row_sizes v
    _ = _ := by simp

lemma savings_bound (A : Fin 6 → Fin 19 → Bool)
    (total : (∑ p : Fin 19, (columns A p).card) = 30) :
    11 ≤ ∑ p ∈ sharedPoints A, ((columns A p).card - 1) := by
  let nonzero : Finset (Fin 19) := Finset.univ.filter fun p => 0 < (columns A p).card
  have split_count (p : Fin 19) :
      (columns A p).card = (if 0 < (columns A p).card then 1 else 0) +
        (if 2 ≤ (columns A p).card then (columns A p).card-1 else 0) := by
    by_cases zero : (columns A p).card = 0
    · rw [zero]
      decide
    have positive : 0 < (columns A p).card := by omega
    by_cases many : 2 ≤ (columns A p).card
    · rw [if_pos positive, if_pos many]
      omega
    · rw [if_pos positive, if_neg many]
      omega
  have split_sum :
      (∑ p : Fin 19, (columns A p).card) =
        nonzero.card + ∑ p ∈ sharedPoints A, ((columns A p).card-1) := by
    calc
      _ = ∑ p : Fin 19, ((if 0 < (columns A p).card then 1 else 0) +
          (if 2 ≤ (columns A p).card then (columns A p).card-1 else 0)) :=
        Finset.sum_congr rfl (fun p _ => split_count p)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp [nonzero,sharedPoints]
  have count : nonzero.card ≤ 19 :=
    (Finset.card_le_card (Finset.subset_univ nonzero)).trans_eq (by simp)
  omega

theorem clique_projection (A : Fin 6 → Fin 19 → Bool)
    (row_sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5)
    (point_sizes : ∀ p, (columns A p).card ≤ 4)
    (at_most_once : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    (∀ s ∈ cliques A, 2 ≤ s.card ∧ s.card ≤ 4) ∧
    (∀ s ∈ cliques A, ∀ t ∈ cliques A, s ≠ t → (s ∩ t).card ≤ 1) ∧
    (∀ v : Fin 6, ((cliques A).filter fun s => v ∈ s).card ≤ 5) ∧
    11 ≤ ∑ s ∈ cliques A, (s.card-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(Finset.mem_filter.mp hp).2,point_sizes p⟩
  · intro s hs t ht different
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ht
    exact at_most_once p q (fun eq => different (congrArg (columns A) eq))
  · intro v
    let incident := (sharedPoints A).filter fun p => A v p = true
    have equal : (cliques A).filter (fun s => v ∈ s) = incident.image (columns A) := by
      ext s
      constructor
      · intro hs
        obtain ⟨h,yes⟩ := Finset.mem_filter.mp hs
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,(Finset.mem_filter.mp yes).2⟩,rfl⟩
      · intro hs
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨many,present⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ many,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩⟩
    have bound : incident ⊆ Finset.univ.filter (fun p => A v p = true) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    rw [equal]
    exact Finset.card_image_le.trans ((Finset.card_le_card bound).trans_eq (row_sizes v))
  · have extra := savings_bound A (total_entries A row_sizes)
    unfold cliques
    rw [Finset.sum_image (columns_one_to_one A at_most_once)]
    exact extra

end WeightNineteenCliqueGeometry


namespace FiniteSearchMasks

variable {α : Type}

def bitMask (xs : List α) (chosen : α → Bool) : Nat :=
  (xs.zipIdx.map fun (x, i) => if chosen x then 2^i else 0).foldr Nat.lor 0

lemma foldr_or_testBit (words : List Nat) (i : Nat) :
    (words.foldr Nat.lor 0).testBit i = true ↔ ∃ n ∈ words, n.testBit i = true := by
  induction words with
  | nil => simp
  | cons word words ih =>
      change (word ||| words.foldr Nat.lor 0).testBit i = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with bit | ⟨n, hn, bit⟩
        · exact ⟨word, Or.inl rfl, bit⟩
        · exact ⟨n, Or.inr hn, bit⟩
      · rintro ⟨n, h, bit⟩
        rcases h with rfl | mem
        · exact Or.inl bit
        · exact Or.inr ⟨n, mem, bit⟩

theorem bitMask_testBit (xs : List α) (chosen : α → Bool) (i : Nat) :
    (bitMask xs chosen).testBit i = true ↔ ∃ x, xs[i]? = some x ∧ chosen x = true := by
  rw [bitMask, foldr_or_testBit]
  constructor
  · rintro ⟨n, member, set⟩
    obtain ⟨⟨x,j⟩, hxj, rfl⟩ := List.mem_map.mp member
    cases hx : chosen x with
    | false => simp [hx] at set
    | true =>
      have ji : j = i := by simpa [hx, Nat.testBit_two_pow] using set
      subst j
      exact ⟨x, List.mk_mem_zipIdx_iff_getElem?.mp hxj, hx⟩
  · rintro ⟨x, hx, chosen_x⟩
    refine ⟨2^i, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    exact ⟨(x,i), List.mk_mem_zipIdx_iff_getElem?.mpr hx, by simp [chosen_x]⟩

lemma bitMask_getElem_testBit (xs : List α) (chosen : α → Bool) (i : ℕ) (in_list : i < xs.length) :
    (bitMask xs chosen).testBit i = chosen xs[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMask_testBit]
  simp [List.getElem?_eq_getElem in_list]

end FiniteSearchMasks


namespace WeightNineteenPairGraphs

open Finset FiniteSearchMasks WeightNineteenCliqueGeometry
open scoped BigOperators

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w =>
    if w = 0 then 0 else 1 + countBits fuel (w ^^^ 2^w.log2)

lemma countBits_correct (steps w : Nat) (S : Finset Nat) (size : S.card ≤ steps)
    (agreement : ∀ i, w.testBit i = true ↔ i ∈ S) : countBits steps w = S.card := by
  induction steps generalizing w S with
  | zero =>
    have empty : S.card = 0 := by omega
    exact empty.symm
  | succ n ih =>
    by_cases zero : w = 0
    · have none : S = ∅ := by
        ext i
        rw [← agreement i, zero]
        simp
      simp [countBits, zero, none]
    · let i := w.log2
      have chosen : i ∈ S := (agreement i).mp (Nat.testBit_log2 zero)
      have bit : w.testBit i = true := Nat.testBit_log2 zero
      have size' : (S.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem chosen]
        omega
      have reduced (j : Nat) :
          (w ^^^ 2^i).testBit j = true ↔ j ∈ S.erase i := by
        by_cases same : j = i
        · subst j
          simp [Nat.testBit_xor, Nat.testBit_two_pow_self, bit]
        · simp only [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm same, decide_false,
            Bool.xor_false, Finset.mem_erase]
          exact (agreement j).trans ⟨fun hit => ⟨same,hit⟩, fun hit => hit.2⟩
      simp only [countBits, if_neg zero]
      change 1 + countBits n (w ^^^ 2^i) = _
      rw [ih _ _ size' reduced, Finset.card_erase_of_mem chosen]
      have positive := Finset.card_pos.mpr ⟨i, chosen⟩
      omega


def pairs : List (Fin 6 × Fin 6) := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

lemma pairs_length : pairs.length = 15 := rfl

def pairOf (i : Fin 15) : Fin 6 × Fin 6 := pairs[i.val]'(by simpa only [pairs_length] using i.isLt)

def pairSet (i : Fin 15) : Finset (Fin 6) := {(pairOf i).1,(pairOf i).2}

lemma pairSet_size : ∀ i : Fin 15, (pairSet i).card = 2 := by decide +kernel

lemma pairSet_injective : Function.Injective pairSet := by
  have numeric : ∀ i j : Fin 15, pairSet i = pairSet j → i = j := by decide +kernel
  exact numeric

lemma pairSet_covers : ∀ s : Finset (Fin 6), s.card = 2 → ∃ i : Fin 15, pairSet i = s := by
  decide +kernel

def graphWord (chosen : Finset (Fin 15)) : Nat :=
  bitMask (List.finRange 15) (fun i => decide (i ∈ chosen))

lemma graphWord_bit (chosen : Finset (Fin 15)) (i : Fin 15) :
    (graphWord chosen).testBit i.val = true ↔ i ∈ chosen := by
  have within : i.val < (List.finRange 15).length := by simp
  unfold graphWord
  rw [bitMask_getElem_testBit _ _ _ within]
  simp

lemma graphWord_outside (chosen : Finset (Fin 15)) (i : Nat) (large : 15 ≤ i) :
    (graphWord chosen).testBit i = false := by
  cases bit : (graphWord chosen).testBit i
  · rfl
  · obtain ⟨v, found, _⟩ := (bitMask_testBit _ _ _).mp bit
    rw [List.getElem?_eq_none (by simpa using large)] at found
    contradiction

lemma graphWord_small (chosen : Finset (Fin 15)) : graphWord chosen < 2^15 := by
  by_cases empty : graphWord chosen = 0
  · simp [empty]
  · apply (Nat.log2_lt empty).mp
    by_contra outside
    exact Bool.false_ne_true
      ((graphWord_outside chosen _ (Nat.le_of_not_gt outside)).symm.trans (Nat.testBit_log2 empty))

lemma graphWord_count (chosen : Finset (Fin 15)) : countBits 15 (graphWord chosen) = chosen.card := by
  let values : Finset Nat := chosen.image Fin.val
  have cardEq : values.card = chosen.card := Finset.card_image_of_injective _ Fin.val_injective
  have bound : chosen.card ≤ 15 :=
    (Finset.card_le_card (Finset.subset_univ chosen)).trans_eq (by simp)
  have agreement (j : Nat) : (graphWord chosen).testBit j = true ↔ j ∈ values := by
    constructor
    · intro on
      have inner : j < 15 := by
        by_contra no
        exact Bool.false_ne_true ((graphWord_outside chosen j (Nat.le_of_not_gt no)).symm.trans on)
      exact Finset.mem_image.mpr ⟨⟨j,inner⟩,(graphWord_bit chosen ⟨j,inner⟩).mp on,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (graphWord_bit chosen i).mpr hi
  exact (countBits_correct _ _ values (cardEq.symm ▸ bound) agreement).trans cardEq

theorem encode_pair_layout (A : Fin 6 → Fin 19 → Bool)
    (sizes : ∀ v, (Finset.univ.filter fun p => A v p = true).card = 5)
    (max_two : ∀ p, (columns A p).card ≤ 2)
    (overlap : ∀ p q, p ≠ q → (columns A p ∩ columns A q).card ≤ 1) :
    ∃ word : Nat, word < 2^15 ∧ 11 ≤ countBits 15 word ∧
      ∀ i : Fin 15, word.testBit i.val = true ↔ ∃ p, A (pairOf i).1 p = true ∧ A (pairOf i).2 p = true := by
  let chosen : Finset (Fin 15) := Finset.univ.filter fun i => pairSet i ∈ cliques A
  have pair_card (s : Finset (Fin 6)) (hs : s ∈ cliques A) : s.card = 2 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact Nat.le_antisymm (max_two p) (Finset.mem_filter.mp hp).2
  have same : chosen.image pairSet = cliques A := by
    ext s
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hs
      obtain ⟨i,rep⟩ := pairSet_covers s (pair_card s hs)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rep.symm ▸ hs⟩,rep⟩
  have chosenCount : chosen.card = (cliques A).card :=
    (Finset.card_image_of_injective _ pairSet_injective).symm.trans (congrArg Finset.card same)
  have savings := (clique_projection A sizes (fun p => (max_two p).trans (by decide)) overlap).2.2.2
  have saved : (∑ s ∈ cliques A, (s.card-1)) = (cliques A).card := by
    calc
      _ = ∑ _s ∈ cliques A, (1 : Nat) :=
        Finset.sum_congr rfl (fun s hs => by rw [pair_card s hs])
      _ = _ := by simp
  rw [saved, ← chosenCount, ← graphWord_count chosen] at savings
  refine ⟨graphWord chosen, graphWord_small _, savings, ?_⟩
  intro i
  rw [graphWord_bit]
  constructor
  · intro h
    obtain ⟨p,_,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).2
    have first : (pairOf i).1 ∈ columns A p := by rw [eq]; simp [pairSet]
    have second : (pairOf i).2 ∈ columns A p := by rw [eq]; simp [pairSet]
    exact ⟨p, (Finset.mem_filter.mp first).2, (Finset.mem_filter.mp second).2⟩
  · rintro ⟨p,first,second⟩
    have included : pairSet i ⊆ columns A p := by
      intro a ha
      have eq : a = (pairOf i).1 ∨ a = (pairOf i).2 := by simpa [pairSet] using ha
      rcases eq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,first⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,second⟩
    have eq := Finset.eq_of_subset_of_card_le included ((max_two p).trans_eq (pairSet_size i).symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p,?_,eq.symm⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ Nat.le_of_eq (pairSet_size i).symm⟩


def image (word index : Nat) : Nat := ((word >>> (3*index)) &&& 7) % 6

def edgeIndex (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  i*(11-i)/2 + (j-i-1)

def edges : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]

def moveWord (graph word : Nat) : Nat :=
  (edges.zipIdx.map fun ((a,b),j) =>
    if graph.testBit j then 2^edgeIndex (image word a) (image word b) else 0).foldr Nat.lor 0

def representatives : List Nat := [0x7ff, 0xfdf, 0xfff, 0x16ff, 0x177f, 0x17fe, 0x17ff, 0x19ff, 0x1bbf, 0x1bfe, 0x1bff, 0x1fdd, 0x1fdf, 0x1fff, 0x3dfe, 0x3dff, 0x3fff, 0x7fff]

inductive Table where
  | leaf (value : Nat)
  | node (pivot : Nat) (left right : Table)

def Table.get (code : Nat) : Table → Nat
  | .leaf data => data
  | .node pivot left right => if code < pivot then left.get code else right.get code

set_option maxRecDepth 20000 in
def catalogue : Table := (.node 27647 (.node 19391 (.node 14831 (.node 11771 (.node 8061 (.node 7151 (.node 5887 (.node 4079 (.node 3839 (.node 3071 (.leaf 0x58d100) (.node 3583 (.leaf 0x4ad100) (.leaf 0x475100))) (.node 4031 (.node 3967 (.leaf 0x58ca00) (.leaf 0x4aca00)) (.node 4063 (.leaf 0x474a00) (.leaf 0x58d101)))) (.node 4094 (.node 4091 (.node 4087 (.leaf 0x58c840) (.leaf 0x4ac840)) (.node 4093 (.leaf 0x474840) (.leaf 0x58d021))) (.node 5119 (.node 4095 (.leaf 0x58c221) (.leaf 0x58d102)) (.node 5631 (.leaf 0x589900) (.leaf 0x551900))))) (.node 6141 (.node 6111 (.node 6015 (.leaf 0x58d103) (.node 6079 (.leaf 0x58d104) (.leaf 0x571104))) (.node 6135 (.node 6127 (.leaf 0x56a104) (.leaf 0x58d023)) (.node 6139 (.leaf 0x58d024) (.leaf 0x571024)))) (.node 6911 (.node 6143 (.node 6142 (.leaf 0x56a024) (.leaf 0x58d105)) (.node 6655 (.leaf 0x58d106) (.leaf 0x58d107))) (.node 7103 (.node 7039 (.leaf 0x58ca04) (.leaf 0x4a5a04)) (.node 7135 (.leaf 0x58d108) (.leaf 0x4a9908)))))) (.node 7679 (.node 7551 (.node 7165 (.node 7159 (.leaf 0x58c844) (.node 7163 (.leaf 0x4a5844) (.leaf 0x58d028))) (.node 7167 (.node 7166 (.leaf 0x4a9828) (.leaf 0x58d109)) (.node 7423 (.leaf 0x58d10a) (.leaf 0x570a04)))) (.node 7671 (.node 7647 (.node 7615 (.leaf 0x571108) (.leaf 0x435a04)) (.node 7663 (.leaf 0x455908) (.leaf 0x570844))) (.node 7677 (.node 7675 (.leaf 0x571028) (.leaf 0x435844)) (.node 7678 (.leaf 0x455828) (.leaf 0x571109))))) (.node 7933 (.node 7903 (.node 7807 (.leaf 0x57110a) (.node 7871 (.leaf 0x588b00) (.leaf 0x550b00))) (.node 7927 (.node 7919 (.leaf 0x568c04) (.leaf 0x58c223)) (.node 7931 (.leaf 0x58c224) (.leaf 0x570224)))) (.node 8031 (.node 7935 (.node 7934 (.leaf 0x58ca05) (.leaf 0x568424)) (.node 7999 (.leaf 0x58ca06) (.leaf 0x58ca07))) (.node 8055 (.node 8047 (.leaf 0x4a8b08) (.leaf 0x58c144)) (.node 8059 (.leaf 0x4a4344) (.leaf 0x58c228))))))) (.node 8190 (.node 8159 (.node 8125 (.node 8095 (.node 8062 (.leaf 0x58ca09) (.node 8063 (.leaf 0x4a8328) (.leaf 0x58ca0a))) (.node 8119 (.node 8111 (.leaf 0x454b08) (.leaf 0x570144)) (.node 8123 (.leaf 0x570228) (.leaf 0x434344)))) (.node 8151 (.node 8127 (.node 8126 (.leaf 0x570a09) (.leaf 0x454328)) (.node 8143 (.leaf 0x570a0a) (.leaf 0x58c845))) (.node 8157 (.node 8155 (.leaf 0x58c849) (.leaf 0x570849)) (.node 8158 (.leaf 0x58d10b) (.leaf 0x58ca0b))))) (.node 8181 (.node 8173 (.node 8167 (.leaf 0x58d10c) (.node 8171 (.leaf 0x588860) (.leaf 0x550860))) (.node 8175 (.node 8174 (.leaf 0x568884) (.leaf 0x568184)) (.node 8179 (.leaf 0x58c846) (.leaf 0x58c847)))) (.node 8186 (.node 8183 (.node 8182 (.leaf 0x4a8868) (.leaf 0x4a8168)) (.node 8185 (.leaf 0x58c84a) (.leaf 0x454868))) (.node 8188 (.node 8187 (.leaf 0x454168) (.leaf 0x57084a)) (.node 8189 (.leaf 0x58c84b) (.leaf 0x58d02c)))))) (.node 11007 (.node 10207 (.node 9727 (.node 8191 (.leaf 0x58c22c) (.node 9215 (.leaf 0x58d10d) (.leaf 0x4a9900))) (.node 10111 (.node 9983 (.leaf 0x4ad107) (.leaf 0x585a04)) (.node 10175 (.leaf 0x4aca04) (.leaf 0x4ad108)))) (.node 10237 (.node 10231 (.node 10223 (.leaf 0x589908) (.leaf 0x585844)) (.node 10235 (.leaf 0x4ac844) (.leaf 0x4ad028))) (.node 10239 (.node 10238 (.leaf 0x589828) (.leaf 0x4ad109)) (.node 10751 (.leaf 0x4ad10a) (.leaf 0x2b1900))))) (.node 11262 (.node 11247 (.node 11199 (.node 11135 (.leaf 0x4ad104) (.leaf 0x4ad103)) (.node 11231 (.leaf 0x3b1104) (.leaf 0x3aa104))) (.node 11259 (.node 11255 (.leaf 0x4ad024) (.leaf 0x4ad023)) (.node 11261 (.leaf 0x3b1024) (.leaf 0x3aa024)))) (.node 11711 (.node 11519 (.node 11263 (.leaf 0x4ad105) (.leaf 0x4ad106)) (.node 11647 (.leaf 0x3b1108) (.leaf 0x3b0a04))) (.node 11759 (.node 11743 (.leaf 0x195a04) (.leaf 0x295908)) (.node 11767 (.leaf 0x3b1028) (.leaf 0x3b0844)))))))) (.node 13311 (.node 12251 (.node 12143 (.node 12015 (.node 11775 (.node 11773 (.leaf 0x195844) (.node 11774 (.leaf 0x295828) (.leaf 0x3b1109))) (.node 11967 (.node 11903 (.leaf 0x3b110a) (.leaf 0x4a8b00)) (.node 11999 (.leaf 0x4aca07) (.leaf 0x588b08)))) (.node 12030 (.node 12027 (.node 12023 (.leaf 0x584344) (.leaf 0x4ac144)) (.node 12029 (.leaf 0x4ac228) (.leaf 0x4aca09))) (.node 12095 (.node 12031 (.leaf 0x588328) (.leaf 0x4aca0a)) (.node 12127 (.leaf 0x2b0b00) (.leaf 0x3a8c04))))) (.node 12207 (.node 12157 (.node 12151 (.leaf 0x4ac224) (.node 12155 (.leaf 0x4ac223) (.leaf 0x3b0224))) (.node 12159 (.node 12158 (.leaf 0x4aca05) (.leaf 0x3a8424)) (.node 12191 (.leaf 0x4aca06) (.leaf 0x294b08)))) (.node 12222 (.node 12219 (.node 12215 (.leaf 0x3b0228) (.leaf 0x3b0144)) (.node 12221 (.leaf 0x194344) (.leaf 0x3b0a09))) (.node 12239 (.node 12223 (.leaf 0x294328) (.leaf 0x3b0a0a)) (.node 12247 (.leaf 0x4ac849) (.leaf 0x4ac845)))))) (.node 12283 (.node 12270 (.node 12255 (.node 12253 (.leaf 0x3b0849) (.node 12254 (.leaf 0x4ad10b) (.leaf 0x4aca0b))) (.node 12267 (.node 12263 (.leaf 0x4ad10c) (.leaf 0x4a8860)) (.node 12269 (.leaf 0x4ac847) (.leaf 0x588868)))) (.node 12278 (.node 12275 (.node 12271 (.leaf 0x588168) (.leaf 0x4ac84a)) (.node 12277 (.leaf 0x2b0860) (.leaf 0x3a8884))) (.node 12281 (.node 12279 (.leaf 0x3a8184) (.leaf 0x4ac846)) (.node 12282 (.leaf 0x294868) (.leaf 0x294168))))) (.node 13183 (.node 12286 (.node 12284 (.leaf 0x3b084a) (.node 12285 (.leaf 0x4ac84b) (.leaf 0x4ad02c))) (.node 12799 (.node 12287 (.leaf 0x4ac22c) (.leaf 0x4ad10d)) (.node 13055 (.leaf 0x46a900) (.leaf 0x585a00)))) (.node 13303 (.node 13279 (.node 13247 (.leaf 0x4a5a00) (.leaf 0x589901)) (.node 13295 (.leaf 0x466a00) (.leaf 0x585840))) (.node 13309 (.node 13307 (.leaf 0x4a5840) (.leaf 0x589821)) (.node 13310 (.leaf 0x466840) (.leaf 0x581a21))))))) (.node 14263 (.node 14071 (.node 13819 (.node 13759 (.node 13567 (.leaf 0x589902) (.node 13695 (.leaf 0x566204) (.leaf 0x56a108))) (.node 13807 (.node 13791 (.leaf 0x44e908) (.leaf 0x42ea04)) (.node 13815 (.leaf 0x566044) (.leaf 0x56a028)))) (.node 13951 (.node 13822 (.node 13821 (.leaf 0x44e828) (.leaf 0x42e844)) (.node 13823 (.leaf 0x56a109) (.leaf 0x56a10a))) (.node 14047 (.node 14015 (.leaf 0x585300) (.leaf 0x565404)) (.node 14063 (.leaf 0x546300) (.leaf 0x581a23))))) (.node 14191 (.node 14078 (.node 14075 (.leaf 0x581a24) (.node 14077 (.leaf 0x585a05) (.leaf 0x562224))) (.node 14143 (.node 14079 (.leaf 0x561424) (.leaf 0x585a06)) (.node 14175 (.leaf 0x3a8c08) (.leaf 0x585a07)))) (.node 14206 (.node 14203 (.node 14199 (.leaf 0x581944) (.leaf 0x4a0b44)) (.node 14205 (.leaf 0x585a09) (.leaf 0x581a28))) (.node 14239 (.node 14207 (.leaf 0x4a1328) (.leaf 0x585a0a)) (.node 14255 (.leaf 0x446b08) (.leaf 0x585845)))))) (.node 14319 (.node 14299 (.node 14270 (.node 14267 (.leaf 0x585849) (.node 14269 (.leaf 0x58990b) (.leaf 0x566049))) (.node 14287 (.node 14271 (.leaf 0x585a0b) (.leaf 0x58990c)) (.node 14295 (.leaf 0x562144) (.leaf 0x562228)))) (.node 14311 (.node 14302 (.node 14301 (.leaf 0x566209) (.leaf 0x422b44)) (.node 14303 (.leaf 0x442b28) (.leaf 0x56620a))) (.node 14317 (.node 14315 (.leaf 0x585060) (.leaf 0x565084)) (.node 14318 (.leaf 0x546060) (.leaf 0x561184))))) (.node 14332 (.node 14327 (.node 14325 (.node 14323 (.leaf 0x585846) (.leaf 0x3a8888)) (.node 14326 (.leaf 0x585847) (.leaf 0x4a1168))) (.node 14330 (.node 14329 (.leaf 0x58584a) (.leaf 0x446868)) (.node 14331 (.leaf 0x58584b) (.leaf 0x58982c)))) (.node 14591 (.node 14334 (.node 14333 (.leaf 0x442968) (.leaf 0x56604a)) (.node 14335 (.leaf 0x581a2c) (.leaf 0x58990d))) (.node 14783 (.node 14719 (.leaf 0x3aa108) (.leaf 0x3a6204)) (.node 14815 (.leaf 0x28e908) (.leaf 0x18ea04))))))))) (.node 16109 (.node 15615 (.node 15311 (.node 15167 (.node 15039 (.node 14845 (.node 14839 (.leaf 0x3aa028) (.node 14843 (.leaf 0x3a6044) (.leaf 0x28e828))) (.node 14847 (.node 14846 (.leaf 0x18e844) (.leaf 0x3aa109)) (.node 14975 (.leaf 0x3aa10a) (.leaf 0x4a5300)))) (.node 15099 (.node 15087 (.node 15071 (.leaf 0x568c08) (.leaf 0x4a5a07)) (.node 15095 (.leaf 0x580b44) (.leaf 0x4a1944))) (.node 15102 (.node 15101 (.leaf 0x4a5a09) (.leaf 0x4a1a28)) (.node 15103 (.leaf 0x581328) (.leaf 0x4a5a0a))))) (.node 15231 (.node 15223 (.node 15199 (.leaf 0x3a5404) (.node 15215 (.leaf 0x2a6300) (.leaf 0x4a1a24))) (.node 15229 (.node 15227 (.leaf 0x4a1a23) (.leaf 0x4a5a05)) (.node 15230 (.leaf 0x3a2224) (.leaf 0x3a1424)))) (.node 15291 (.node 15279 (.node 15263 (.leaf 0x4a5a06) (.leaf 0x286b08)) (.node 15287 (.leaf 0x4a5849) (.leaf 0x4a5845))) (.node 15294 (.node 15293 (.leaf 0x4a990b) (.leaf 0x3a6049)) (.node 15295 (.leaf 0x4a5a0b) (.leaf 0x4a990c)))))) (.node 15353 (.node 15339 (.node 15325 (.node 15319 (.leaf 0x3a2228) (.node 15323 (.leaf 0x3a2144) (.leaf 0x3a6209))) (.node 15327 (.node 15326 (.leaf 0x182b44) (.leaf 0x282b28)) (.node 15335 (.leaf 0x3a620a) (.leaf 0x4a5060)))) (.node 15347 (.node 15342 (.node 15341 (.leaf 0x568888) (.leaf 0x4a5847)) (.node 15343 (.leaf 0x581168) (.leaf 0x4a584a))) (.node 15350 (.node 15349 (.leaf 0x3a5084) (.leaf 0x2a6060)) (.node 15351 (.leaf 0x3a1184) (.leaf 0x4a5846))))) (.node 15487 (.node 15356 (.node 15354 (.leaf 0x286868) (.node 15355 (.leaf 0x4a584b) (.leaf 0x4a982c))) (.node 15358 (.node 15357 (.leaf 0x282968) (.leaf 0x3a604a)) (.node 15359 (.leaf 0x4a1a2c) (.leaf 0x4a990d)))) (.node 15607 (.node 15583 (.node 15551 (.leaf 0x588b01) (.leaf 0x44cd08)) (.node 15599 (.leaf 0x445d08) (.leaf 0x584345))) (.node 15613 (.node 15611 (.leaf 0x584349) (.leaf 0x588b0b)) (.node 15614 (.leaf 0x58530b) (.leaf 0x564449))))))) (.node 15863 (.node 15807 (.node 15742 (.node 15727 (.node 15679 (.leaf 0x588b0c) (.node 15711 (.leaf 0x28cd08) (.leaf 0x285d08))) (.node 15739 (.node 15735 (.leaf 0x4a4349) (.leaf 0x4a4345)) (.node 15741 (.leaf 0x4a8b0b) (.leaf 0x4a530b)))) (.node 15799 (.node 15775 (.node 15743 (.leaf 0x3a4449) (.leaf 0x4a8b0c)) (.node 15791 (.leaf 0x236301) (.leaf 0x23630b))) (.node 15805 (.node 15803 (.leaf 0x15630b) (.leaf 0x116345)) (.node 15806 (.leaf 0x116349) (.leaf 0x115c49))))) (.node 15847 (.node 15835 (.node 15823 (.leaf 0x23630c) (.node 15831 (.leaf 0x232b0b) (.leaf 0x152b0b))) (.node 15838 (.node 15837 (.leaf 0x112b49) (.leaf 0x112b45)) (.node 15839 (.leaf 0x10ec49) (.leaf 0x232b0c)))) (.node 15855 (.node 15853 (.node 15851 (.leaf 0x588861) (.leaf 0x44c8a8)) (.node 15854 (.leaf 0x4458a8) (.leaf 0x564289))) (.node 15861 (.node 15859 (.leaf 0x58886c) (.leaf 0x28c8a8)) (.node 15862 (.leaf 0x2858a8) (.leaf 0x3a4289)))))) (.node 15999 (.node 15871 (.node 15867 (.node 15865 (.leaf 0x4a886c) (.node 15866 (.leaf 0x236061) (.leaf 0x115a89))) (.node 15869 (.node 15868 (.leaf 0x23606c) (.leaf 0x10ea89)) (.node 15870 (.leaf 0x23286c) (.leaf 0x58d10e)))) (.node 15991 (.node 15967 (.node 15935 (.leaf 0x58d10f) (.leaf 0x468d00)) (.node 15983 (.leaf 0x465500) (.leaf 0x584340))) (.node 15997 (.node 15995 (.leaf 0x4a4340) (.leaf 0x588321)) (.node 15998 (.leaf 0x581321) (.leaf 0x464540))))) (.node 16079 (.node 16059 (.node 16047 (.node 16031 (.leaf 0x588b02) (.leaf 0x42d504)) (.node 16055 (.leaf 0x564444) (.leaf 0x568428))) (.node 16062 (.node 16061 (.leaf 0x44c528) (.leaf 0x568c09)) (.node 16063 (.leaf 0x42c544) (.leaf 0x568c0a)))) (.node 16094 (.node 16091 (.node 16087 (.leaf 0x560c44) (.leaf 0x561428)) (.node 16093 (.leaf 0x565409) (.leaf 0x441d28))) (.node 16103 (.node 16095 (.leaf 0x421d44) (.leaf 0x56540a)) (.node 16107 (.leaf 0x584260) (.leaf 0x564284)))))))) (.node 16316 (.node 16238 (.node 16175 (.node 16121 (.node 16115 (.node 16110 (.leaf 0x560a84) (.node 16111 (.leaf 0x544460) (.leaf 0x584346))) (.node 16118 (.node 16117 (.leaf 0x3a8188) (.leaf 0x3a1188)) (.node 16119 (.leaf 0x584347) (.leaf 0x58434a)))) (.node 16125 (.node 16123 (.node 16122 (.leaf 0x2318ab) (.leaf 0x444568)) (.node 16124 (.leaf 0x58832c) (.leaf 0x440d68))) (.node 16127 (.node 16126 (.leaf 0x58132c) (.leaf 0x56444a)) (.node 16159 (.leaf 0x588b0d) (.leaf 0x18d504))))) (.node 16215 (.node 16189 (.node 16183 (.leaf 0x3a8428) (.node 16187 (.leaf 0x3a4444) (.leaf 0x28c528))) (.node 16191 (.node 16190 (.leaf 0x3a8c09) (.leaf 0x18c544)) (.node 16207 (.leaf 0x3a8c0a) (.leaf 0x3a1428)))) (.node 16223 (.node 16221 (.node 16219 (.leaf 0x3a0c44) (.leaf 0x3a5409)) (.node 16222 (.leaf 0x281d28) (.leaf 0x181d44))) (.node 16235 (.node 16231 (.leaf 0x3a540a) (.leaf 0x4a4260)) (.node 16237 (.leaf 0x568188) (.leaf 0x561188)))))) (.node 16283 (.node 16250 (.node 16245 (.node 16239 (.leaf 0x4a4347) (.node 16243 (.leaf 0x4a434a) (.leaf 0x3a4284))) (.node 16247 (.node 16246 (.leaf 0x3a0a84) (.leaf 0x2a4460)) (.node 16249 (.leaf 0x4a4346) (.leaf 0x1518ab)))) (.node 16254 (.node 16252 (.node 16251 (.leaf 0x284568) (.leaf 0x4a832c)) (.node 16253 (.leaf 0x280d68) (.leaf 0x4a132c))) (.node 16271 (.node 16255 (.leaf 0x3a444a) (.leaf 0x4a8b0d)) (.node 16279 (.leaf 0x231d0b) (.leaf 0x151d0b))))) (.node 16303 (.node 16295 (.node 16286 (.node 16285 (.leaf 0x111d49) (.leaf 0x10e549)) (.node 16287 (.leaf 0x111d45) (.leaf 0x231d0c))) (.node 16301 (.node 16299 (.leaf 0x588161) (.leaf 0x44c1a8)) (.node 16302 (.leaf 0x565089) (.leaf 0x4443a8)))) (.node 16311 (.node 16309 (.node 16307 (.leaf 0x58816c) (.leaf 0x28c1a8)) (.node 16310 (.leaf 0x3a5089) (.leaf 0x2843a8))) (.node 16314 (.node 16313 (.leaf 0x4a816c) (.leaf 0x111aa9)) (.node 16315 (.leaf 0x234461) (.leaf 0x23446c))))))) (.node 16367 (.node 16347 (.node 16334 (.node 16319 (.node 16317 (.leaf 0x10d589) (.node 16318 (.leaf 0x58ca0e) (.leaf 0x23056c))) (.node 16331 (.node 16327 (.leaf 0x58ca0f) (.leaf 0x581161)) (.node 16333 (.leaf 0x568889) (.leaf 0x4419a8)))) (.node 16342 (.node 16339 (.node 16335 (.leaf 0x440ba8) (.leaf 0x58116c)) (.node 16341 (.leaf 0x3a8889) (.leaf 0x2819a8))) (.node 16345 (.node 16343 (.leaf 0x280ba8) (.leaf 0x4a116c)) (.node 16346 (.leaf 0x10e2a9) (.leaf 0x10d4a9))))) (.node 16358 (.node 16350 (.node 16348 (.leaf 0x585a0e) (.node 16349 (.leaf 0x222c61) (.leaf 0x222c6c))) (.node 16355 (.node 16351 (.leaf 0x22256c) (.leaf 0x585a0f)) (.node 16357 (.leaf 0x4688a0) (.leaf 0x4650a0)))) (.node 16363 (.node 16361 (.node 16359 (.leaf 0x4642a0) (.leaf 0x588862)) (.node 16362 (.leaf 0x42d0a4) (.leaf 0x42c2a4))) (.node 16365 (.node 16364 (.leaf 0x56888a) (.leaf 0x421aa4)) (.node 16366 (.leaf 0x56508a) (.leaf 0x56428a)))))) (.node 16383 (.node 16375 (.node 16371 (.node 16369 (.leaf 0x58886d) (.node 16370 (.leaf 0x18d0a4) (.leaf 0x18c2a4))) (.node 16373 (.node 16372 (.leaf 0x3a888a) (.leaf 0x181aa4)) (.node 16374 (.leaf 0x3a508a) (.leaf 0x3a428a)))) (.node 16379 (.node 16377 (.node 16376 (.leaf 0x4a886d) (.leaf 0x111aa5)) (.node 16378 (.leaf 0x2318ac) (.leaf 0x2303ac))) (.node 16381 (.node 16380 (.leaf 0x58c84f) (.leaf 0x2223ac)) (.node 16382 (.leaf 0x58584f) (.leaf 0x58434f))))) (.node 18423 (.node 18303 (.node 17919 (.node 17407 (.leaf 0x58d110) (.leaf 0x475107)) (.node 18175 (.leaf 0x455900) (.leaf 0x531a04))) (.node 18399 (.node 18367 (.leaf 0x475108) (.leaf 0x474a04)) (.node 18415 (.leaf 0x551908) (.leaf 0x531844)))) (.node 18431 (.node 18429 (.node 18427 (.leaf 0x475028) (.leaf 0x474844)) (.node 18430 (.leaf 0x551828) (.leaf 0x475109))) (.node 19199 (.node 18943 (.leaf 0x47510a) (.leaf 0x295900)) (.node 19327 (.leaf 0x395108) (.leaf 0x1b1a04)))))))))) (.node 24239 (.node 22517 (.node 20476 (.node 20343 (.node 19965 (.node 19455 (.node 19447 (.node 19423 (.leaf 0x394a04) (.node 19439 (.leaf 0x2b1908) (.leaf 0x395028))) (.node 19453 (.node 19451 (.leaf 0x1b1844) (.leaf 0x394844)) (.node 19454 (.leaf 0x2b1828) (.leaf 0x395109)))) (.node 19935 (.node 19839 (.node 19711 (.leaf 0x39510a) (.leaf 0x475104)) (.node 19903 (.leaf 0x395104) (.leaf 0x475103))) (.node 19959 (.node 19951 (.leaf 0x356104) (.leaf 0x475024)) (.node 19963 (.leaf 0x395024) (.leaf 0x475023))))) (.node 20215 (.node 20095 (.node 19966 (.leaf 0x356024) (.node 19967 (.leaf 0x475105) (.leaf 0x475106))) (.node 20191 (.node 20159 (.leaf 0x474a07) (.leaf 0x454b00)) (.node 20207 (.leaf 0x550b08) (.leaf 0x530344)))) (.node 20223 (.node 20221 (.node 20219 (.leaf 0x474228) (.leaf 0x474144)) (.node 20222 (.leaf 0x474a09) (.leaf 0x550328))) (.node 20319 (.node 20287 (.leaf 0x474a0a) (.leaf 0x294b00)) (.node 20335 (.leaf 0x2b0b08) (.leaf 0x394228)))))) (.node 20445 (.node 20407 (.node 20350 (.node 20347 (.leaf 0x1b0344) (.node 20349 (.leaf 0x394144) (.leaf 0x394a09))) (.node 20383 (.node 20351 (.leaf 0x2b0328) (.leaf 0x394a0a)) (.node 20399 (.leaf 0x354c04) (.leaf 0x474224)))) (.node 20415 (.node 20413 (.node 20411 (.leaf 0x394224) (.leaf 0x474223)) (.node 20414 (.leaf 0x474a05) (.leaf 0x354424))) (.node 20439 (.node 20431 (.leaf 0x474a06) (.leaf 0x474849)) (.node 20443 (.leaf 0x394849) (.leaf 0x474845))))) (.node 20463 (.node 20455 (.node 20446 (.leaf 0x47510b) (.node 20447 (.leaf 0x474a0b) (.leaf 0x47510c))) (.node 20461 (.node 20459 (.leaf 0x474847) (.leaf 0x454860)) (.node 20462 (.leaf 0x550868) (.leaf 0x550168)))) (.node 20471 (.node 20469 (.node 20467 (.leaf 0x47484a) (.leaf 0x294860)) (.node 20470 (.leaf 0x2b0868) (.leaf 0x2b0168))) (.node 20474 (.node 20473 (.leaf 0x39484a) (.leaf 0x354884)) (.node 20475 (.leaf 0x354184) (.leaf 0x474846))))))) (.node 22267 (.node 21759 (.node 21439 (.node 20479 (.node 20477 (.leaf 0x47484b) (.node 20478 (.leaf 0x47502c) (.leaf 0x47422c))) (.node 21247 (.node 20991 (.leaf 0x47510d) (.leaf 0x44e900)) (.node 21375 (.leaf 0x52e204) (.leaf 0x46a908)))) (.node 21499 (.node 21487 (.node 21471 (.leaf 0x54e108) (.leaf 0x466a04)) (.node 21495 (.leaf 0x52e044) (.leaf 0x46a828))) (.node 21502 (.node 21501 (.leaf 0x54e028) (.leaf 0x466844)) (.node 21503 (.leaf 0x46a909) (.leaf 0x46a90a))))) (.node 22013 (.node 21983 (.node 21887 (.leaf 0x531a00) (.node 21951 (.leaf 0x551901) (.leaf 0x435a00))) (.node 22007 (.node 21999 (.leaf 0x42ea00) (.leaf 0x531840)) (.node 22011 (.leaf 0x551821) (.leaf 0x435840)))) (.node 22207 (.node 22015 (.node 22014 (.leaf 0x42e840) (.leaf 0x511a21)) (.node 22143 (.leaf 0x551902) (.leaf 0x52d404))) (.node 22255 (.node 22239 (.leaf 0x531300) (.leaf 0x52a300)) (.node 22263 (.leaf 0x511a23) (.leaf 0x531a05)))))) (.node 22459 (.node 22391 (.node 22271 (.node 22269 (.leaf 0x511a24) (.node 22270 (.leaf 0x50e224) (.leaf 0x50d424))) (.node 22367 (.node 22335 (.leaf 0x531a06) (.leaf 0x354c08)) (.node 22383 (.leaf 0x346c08) (.leaf 0x531845)))) (.node 22399 (.node 22397 (.node 22395 (.leaf 0x55190b) (.leaf 0x531849)) (.node 22398 (.leaf 0x52e049) (.leaf 0x531a0b))) (.node 22447 (.node 22431 (.leaf 0x55190c) (.leaf 0x531a07)) (.node 22455 (.leaf 0x511944) (.leaf 0x531a09))))) (.node 22494 (.node 22479 (.node 22462 (.node 22461 (.leaf 0x414b44) (.leaf 0x511a28)) (.node 22463 (.leaf 0x415328) (.leaf 0x531a0a))) (.node 22491 (.node 22487 (.leaf 0x50e144) (.leaf 0x52e209)) (.node 22493 (.leaf 0x50e228) (.leaf 0x406b44)))) (.node 22509 (.node 22503 (.node 22495 (.leaf 0x40ab28) (.leaf 0x52e20a)) (.node 22507 (.leaf 0x52d084) (.leaf 0x531060))) (.node 22511 (.node 22510 (.leaf 0x52a060) (.leaf 0x50d184)) (.node 22515 (.leaf 0x531846) (.leaf 0x354888)))))))) (.node 23546 (.node 23391 (.node 23031 (.node 22525 (.node 22521 (.node 22518 (.leaf 0x346888) (.node 22519 (.leaf 0x53184b) (.leaf 0x55182c))) (.node 22523 (.node 22522 (.leaf 0x531847) (.leaf 0x415168)) (.node 22524 (.leaf 0x53184a) (.leaf 0x40a968)))) (.node 22911 (.node 22527 (.node 22526 (.leaf 0x52e04a) (.leaf 0x511a2c)) (.node 22783 (.leaf 0x55190d) (.leaf 0x356108))) (.node 23007 (.node 22975 (.leaf 0x272908) (.leaf 0x336204)) (.node 23023 (.leaf 0x172a04) (.leaf 0x356028))))) (.node 23263 (.node 23038 (.node 23035 (.leaf 0x272828) (.node 23037 (.leaf 0x336044) (.leaf 0x172844))) (.node 23167 (.node 23039 (.leaf 0x356109) (.leaf 0x35610a)) (.node 23231 (.leaf 0x468d08) (.leaf 0x550b01)))) (.node 23293 (.node 23287 (.node 23279 (.leaf 0x346508) (.leaf 0x530345)) (.node 23291 (.leaf 0x550b0b) (.leaf 0x530349))) (.node 23295 (.node 23294 (.leaf 0x53130b) (.leaf 0x52c449)) (.node 23359 (.leaf 0x550b0c) (.leaf 0x270d08)))))) (.node 23511 (.node 23455 (.node 23419 (.node 23407 (.leaf 0x2a6301) (.node 23415 (.leaf 0x2a630b) (.leaf 0x1a2345))) (.node 23422 (.node 23421 (.leaf 0x1aa30b) (.leaf 0x1a2349)) (.node 23423 (.leaf 0x1a1c49) (.leaf 0x2a630c)))) (.node 23485 (.node 23479 (.node 23471 (.leaf 0x231d08) (.leaf 0x434349)) (.node 23483 (.leaf 0x454b0b) (.leaf 0x434345))) (.node 23487 (.node 23486 (.leaf 0x43530b) (.leaf 0x334449)) (.node 23503 (.leaf 0x454b0c) (.leaf 0x286b0b))))) (.node 23533 (.node 23518 (.node 23515 (.leaf 0x182b49) (.node 23517 (.leaf 0x18ab0b) (.leaf 0x182b45))) (.node 23527 (.node 23519 (.leaf 0x162c49) (.leaf 0x286b0c)) (.node 23531 (.leaf 0x4688a8) (.leaf 0x550861)))) (.node 23541 (.node 23535 (.node 23534 (.leaf 0x3460a8) (.leaf 0x52c289)) (.node 23539 (.leaf 0x55086c) (.leaf 0x2708a8))) (.node 23543 (.node 23542 (.leaf 0x2a6061) (.leaf 0x1a1a89)) (.node 23545 (.leaf 0x2a606c) (.leaf 0x2318a8))))))) (.node 24015 (.node 23871 (.node 23743 (.node 23549 (.node 23547 (.leaf 0x334289) (.node 23548 (.leaf 0x45486c) (.leaf 0x162a89))) (.node 23551 (.node 23550 (.leaf 0x28686c) (.leaf 0x57110e)) (.node 23679 (.leaf 0x57110f) (.leaf 0x54cc08)))) (.node 23803 (.node 23791 (.node 23775 (.leaf 0x435300) (.leaf 0x435a07)) (.node 23799 (.leaf 0x510b44) (.leaf 0x435a09))) (.node 23806 (.node 23805 (.leaf 0x415944) (.leaf 0x415a28)) (.node 23807 (.leaf 0x511328) (.leaf 0x435a0a))))) (.node 23935 (.node 23927 (.node 23903 (.leaf 0x335404) (.node 23919 (.leaf 0x232b08) (.leaf 0x435849))) (.node 23933 (.node 23931 (.leaf 0x45590b) (.leaf 0x435845)) (.node 23934 (.leaf 0x336049) (.leaf 0x435a0b)))) (.node 23995 (.node 23983 (.node 23967 (.leaf 0x45590c) (.leaf 0x236300)) (.node 23991 (.leaf 0x415a24) (.leaf 0x435a05))) (.node 23998 (.node 23997 (.leaf 0x415a23) (.leaf 0x316224)) (.node 23999 (.leaf 0x315424) (.leaf 0x435a06)))))) (.node 24057 (.node 24043 (.node 24029 (.node 24023 (.leaf 0x316228) (.node 24027 (.leaf 0x336209) (.leaf 0x316144))) (.node 24031 (.node 24030 (.leaf 0x112b44) (.leaf 0x212b28)) (.node 24039 (.leaf 0x33620a) (.leaf 0x54c888)))) (.node 24051 (.node 24046 (.node 24045 (.leaf 0x435060) (.leaf 0x435847)) (.node 24047 (.leaf 0x511168) (.leaf 0x43584a))) (.node 24054 (.node 24053 (.leaf 0x335084) (.leaf 0x232868)) (.node 24055 (.leaf 0x43584b) (.leaf 0x45582c))))) (.node 24159 (.node 24061 (.node 24059 (.node 24058 (.leaf 0x236060) (.leaf 0x315184)) (.node 24060 (.leaf 0x435846) (.leaf 0x212968))) (.node 24063 (.node 24062 (.leaf 0x33604a) (.leaf 0x415a2c)) (.node 24127 (.leaf 0x45590d) (.leaf 0x44cd00)))) (.node 24189 (.node 24183 (.node 24175 (.leaf 0x465504) (.leaf 0x52c444)) (.node 24187 (.leaf 0x468528) (.leaf 0x54c428))) (.node 24191 (.node 24190 (.leaf 0x468d09) (.leaf 0x464544)) (.node 24223 (.leaf 0x468d0a) (.leaf 0x42d500))))))))) (.node 25087 (.node 24477 (.node 24375 (.node 24302 (.node 24279 (.node 24253 (.node 24247 (.leaf 0x530340) (.node 24251 (.leaf 0x550321) (.leaf 0x434340))) (.node 24255 (.node 24254 (.leaf 0x511321) (.leaf 0x42c540)) (.node 24271 (.leaf 0x550b02) (.leaf 0x50cc44)))) (.node 24287 (.node 24285 (.node 24283 (.leaf 0x52d409) (.leaf 0x50d428)) (.node 24286 (.leaf 0x409d28) (.leaf 0x405d44))) (.node 24299 (.node 24295 (.leaf 0x52d40a) (.leaf 0x52c284)) (.node 24301 (.leaf 0x530260) (.leaf 0x50ca84))))) (.node 24314 (.node 24309 (.node 24303 (.leaf 0x528460) (.node 24307 (.leaf 0x530346) (.leaf 0x354188))) (.node 24311 (.node 24310 (.leaf 0x2858ab) (.leaf 0x344588)) (.node 24313 (.leaf 0x55032c) (.leaf 0x315188)))) (.node 24318 (.node 24316 (.node 24315 (.leaf 0x530347) (.leaf 0x53034a)) (.node 24317 (.leaf 0x408d68) (.leaf 0x51132c))) (.node 24351 (.node 24319 (.leaf 0x52c44a) (.leaf 0x550b0d)) (.node 24367 (.leaf 0x171504) (.leaf 0x354428)))))) (.node 24431 (.node 24411 (.node 24382 (.node 24379 (.leaf 0x270528) (.node 24381 (.leaf 0x334444) (.leaf 0x354c09))) (.node 24399 (.node 24383 (.leaf 0x170544) (.leaf 0x354c0a)) (.node 24407 (.leaf 0x285d0b) (.leaf 0x181d49)))) (.node 24423 (.node 24414 (.node 24413 (.leaf 0x189d0b) (.leaf 0x162549)) (.node 24415 (.leaf 0x181d45) (.leaf 0x285d0c))) (.node 24429 (.node 24427 (.leaf 0x4681a8) (.leaf 0x550161)) (.node 24430 (.leaf 0x52d089) (.leaf 0x3444a8))))) (.node 24443 (.node 24438 (.node 24435 (.leaf 0x55016c) (.node 24437 (.leaf 0x2701a8) (.leaf 0x181aa9))) (.node 24441 (.node 24439 (.leaf 0x2a4461) (.leaf 0x2a446c)) (.node 24442 (.leaf 0x335089) (.leaf 0x2303a8)))) (.node 24447 (.node 24445 (.node 24444 (.leaf 0x45416c) (.leaf 0x161589)) (.node 24446 (.leaf 0x570a0e) (.leaf 0x28456c))) (.node 24471 (.node 24463 (.leaf 0x570a0f) (.leaf 0x315428)) (.node 24475 (.leaf 0x335409) (.leaf 0x314c44))))))) (.node 24539 (.node 24508 (.node 24495 (.node 24487 (.node 24478 (.leaf 0x211d28) (.node 24479 (.leaf 0x111d44) (.leaf 0x33540a))) (.node 24493 (.node 24491 (.leaf 0x54c188) (.leaf 0x434260)) (.node 24494 (.leaf 0x50d188) (.leaf 0x434347)))) (.node 24503 (.node 24501 (.node 24499 (.leaf 0x43434a) (.leaf 0x334284)) (.node 24502 (.leaf 0x1898ab) (.leaf 0x230568))) (.node 24506 (.node 24505 (.leaf 0x45432c) (.leaf 0x314a84)) (.node 24507 (.leaf 0x234460) (.leaf 0x434346))))) (.node 24526 (.node 24511 (.node 24509 (.leaf 0x210d68) (.node 24510 (.leaf 0x41532c) (.leaf 0x33444a))) (.node 24523 (.node 24519 (.leaf 0x454b0d) (.leaf 0x4688a9)) (.node 24525 (.leaf 0x511161) (.leaf 0x4099a8)))) (.node 24534 (.node 24531 (.node 24527 (.leaf 0x408ba8) (.leaf 0x51116c)) (.node 24533 (.leaf 0x354889) (.leaf 0x1622a9))) (.node 24537 (.node 24535 (.leaf 0x1614a9) (.leaf 0x531a0e)) (.node 24538 (.leaf 0x2119a8) (.leaf 0x210ba8)))))) (.node 24559 (.node 24550 (.node 24542 (.node 24540 (.leaf 0x41516c) (.node 24541 (.leaf 0x206c61) (.leaf 0x206c6c))) (.node 24547 (.node 24543 (.leaf 0x20656c) (.leaf 0x531a0f)) (.node 24549 (.leaf 0x44c8a0) (.leaf 0x4650a4)))) (.node 24555 (.node 24553 (.node 24551 (.leaf 0x4642a4) (.leaf 0x4688aa)) (.node 24554 (.leaf 0x42d0a0) (.leaf 0x42c2a0))) (.node 24557 (.node 24556 (.leaf 0x550862) (.leaf 0x405aa4)) (.node 24558 (.leaf 0x52d08a) (.leaf 0x52c28a))))) (.node 24568 (.node 24564 (.node 24562 (.node 24561 (.leaf 0x55086d) (.leaf 0x1710a4)) (.node 24563 (.leaf 0x1702a4) (.leaf 0x35488a))) (.node 24566 (.node 24565 (.leaf 0x181aa5) (.leaf 0x2858ac)) (.node 24567 (.leaf 0x2843ac) (.leaf 0x57084f)))) (.node 24572 (.node 24570 (.node 24569 (.leaf 0x111aa4) (.leaf 0x33508a)) (.node 24571 (.leaf 0x33428a) (.leaf 0x45486d))) (.node 24574 (.node 24573 (.leaf 0x2063ac) (.leaf 0x53184f)) (.node 24575 (.leaf 0x53034f) (.leaf 0x571110)))))))) (.node 26618 (.node 26431 (.node 26095 (.node 25595 (.node 25535 (.node 25343 (.leaf 0x28e900) (.node 25471 (.leaf 0x38a908) (.leaf 0x1ae204))) (.node 25583 (.node 25567 (.leaf 0x2ae108) (.leaf 0x386a04)) (.node 25591 (.leaf 0x38a828) (.leaf 0x1ae044)))) (.node 25855 (.node 25598 (.node 25597 (.leaf 0x2ae028) (.leaf 0x386844)) (.node 25599 (.leaf 0x38a909) (.leaf 0x38a90a))) (.node 26047 (.node 25983 (.leaf 0x352908) (.leaf 0x276108)) (.node 26079 (.leaf 0x176204) (.leaf 0x332a04))))) (.node 26303 (.node 26109 (.node 26103 (.leaf 0x352828) (.node 26107 (.leaf 0x276028) (.leaf 0x176044))) (.node 26111 (.node 26110 (.leaf 0x332844) (.leaf 0x352909)) (.node 26239 (.leaf 0x35290a) (.leaf 0x388d08)))) (.node 26363 (.node 26351 (.node 26335 (.leaf 0x350d08) (.leaf 0x546301)) (.node 26359 (.leaf 0x522345) (.leaf 0x54630b))) (.node 26366 (.node 26365 (.leaf 0x52a30b) (.leaf 0x522349)) (.node 26367 (.leaf 0x521c49) (.leaf 0x54630c)))))) (.node 26575 (.node 26495 (.node 26487 (.node 26463 (.leaf 0x2b0b01) (.node 26479 (.leaf 0x266508) (.leaf 0x2b0b0b))) (.node 26493 (.node 26491 (.leaf 0x1b0345) (.leaf 0x1b0349)) (.node 26494 (.leaf 0x1b130b) (.leaf 0x1ac449)))) (.node 26555 (.node 26543 (.node 26527 (.leaf 0x2b0b0c) (.leaf 0x22e508)) (.node 26551 (.leaf 0x294b0b) (.leaf 0x194349))) (.node 26558 (.node 26557 (.leaf 0x194345) (.leaf 0x19530b)) (.node 26559 (.leaf 0x174449) (.leaf 0x294b0c))))) (.node 26605 (.node 26590 (.node 26587 (.node 26583 (.leaf 0x422b49) (.leaf 0x446b0b)) (.node 26589 (.leaf 0x42ab0b) (.leaf 0x422b45))) (.node 26599 (.node 26591 (.leaf 0x322c49) (.leaf 0x446b0c)) (.node 26603 (.leaf 0x3888a8) (.leaf 0x3508a8)))) (.node 26613 (.node 26607 (.node 26606 (.leaf 0x546061) (.leaf 0x521a89)) (.node 26611 (.leaf 0x54606c) (.leaf 0x2b0861))) (.node 26615 (.node 26614 (.leaf 0x2660a8) (.leaf 0x1ac289)) (.node 26617 (.leaf 0x2b086c) (.leaf 0x22e0a8))))))) (.node 27517 (.node 27135 (.node 27007 (.node 26621 (.node 26619 (.leaf 0x174289) (.node 26620 (.leaf 0x29486c) (.leaf 0x322a89))) (.node 26623 (.node 26622 (.leaf 0x44686c) (.leaf 0x3b110e)) (.node 26879 (.leaf 0x3b110f) (.leaf 0x2b1901)))) (.node 27127 (.node 27103 (.node 27071 (.leaf 0x1b1a00) (.leaf 0x195a00)) (.node 27119 (.leaf 0x18ea00) (.leaf 0x2b1821))) (.node 27133 (.node 27131 (.leaf 0x1b1840) (.leaf 0x195840)) (.node 27134 (.leaf 0x18e840) (.leaf 0xb1a21))))) (.node 27389 (.node 27359 (.node 27263 (.leaf 0x2b1902) (.node 27327 (.leaf 0x1ad404) (.leaf 0x274c08))) (.node 27383 (.node 27375 (.leaf 0x266c08) (.leaf 0x2b190b)) (.node 27387 (.leaf 0x1b1845) (.leaf 0x1b1849)))) (.node 27487 (.node 27391 (.node 27390 (.leaf 0x1ae049) (.leaf 0x1b1a0b)) (.node 27455 (.leaf 0x2b190c) (.leaf 0x1b1300))) (.node 27511 (.node 27503 (.leaf 0x1aa300) (.leaf 0x1b1a05)) (.node 27515 (.leaf 0xb1a23) (.leaf 0xb1a24)))))) (.node 27615 (.node 27581 (.node 27551 (.node 27518 (.leaf 0xae224) (.node 27519 (.leaf 0xad424) (.leaf 0x1b1a06))) (.node 27575 (.node 27567 (.leaf 0x1b1a07) (.leaf 0x1b1a09)) (.node 27579 (.leaf 0xb1944) (.leaf 0x94b44)))) (.node 27607 (.node 27583 (.node 27582 (.leaf 0xb1a28) (.leaf 0x95328)) (.node 27599 (.leaf 0x1b1a0a) (.leaf 0x1ae209))) (.node 27613 (.node 27611 (.leaf 0xae144) (.leaf 0xae228)) (.node 27614 (.leaf 0x86b44) (.leaf 0x8ab28))))) (.node 27638 (.node 27630 (.node 27627 (.node 27623 (.leaf 0x1ae20a) (.leaf 0x1ad084)) (.node 27629 (.leaf 0x274888) (.leaf 0x266888))) (.node 27635 (.node 27631 (.leaf 0x1b184b) (.leaf 0x2b182c)) (.node 27637 (.leaf 0x1b1060) (.leaf 0x1aa060)))) (.node 27643 (.node 27641 (.node 27639 (.leaf 0xad184) (.leaf 0x1b1846)) (.node 27642 (.leaf 0x1b1847) (.leaf 0x95168))) (.node 27645 (.node 27644 (.leaf 0x1b184a) (.leaf 0x8a968)) (.node 27646 (.leaf 0x1ae04a) (.leaf 0xb1a2c))))))))))) (.node 31481 (.node 30015 (.node 28589 (.node 28350 (.node 28127 (.node 28029 (.node 27901 (.node 27871 (.node 27775 (.leaf 0x2b190d) (.node 27839 (.leaf 0x2acc08) (.leaf 0x175404))) (.node 27895 (.node 27887 (.leaf 0x22ec08) (.leaf 0x29590b)) (.node 27899 (.leaf 0x195849) (.leaf 0x195845)))) (.node 27999 (.node 27903 (.node 27902 (.leaf 0x176049) (.leaf 0x195a0b)) (.node 27967 (.leaf 0x29590c) (.leaf 0x195300))) (.node 28023 (.node 28015 (.leaf 0x195a07) (.leaf 0x195a09)) (.node 28027 (.leaf 0xb0b44) (.leaf 0x95944))))) (.node 28093 (.node 28063 (.node 28030 (.leaf 0x95a28) (.node 28031 (.leaf 0xb1328) (.leaf 0x195a0a))) (.node 28087 (.node 28079 (.leaf 0x156300) (.leaf 0x195a05)) (.node 28091 (.leaf 0x95a24) (.leaf 0x95a23)))) (.node 28119 (.node 28095 (.node 28094 (.leaf 0x76224) (.leaf 0x75424)) (.node 28111 (.leaf 0x195a06) (.leaf 0x176209))) (.node 28125 (.node 28123 (.leaf 0x76228) (.leaf 0x76144)) (.node 28126 (.leaf 0x32b44) (.leaf 0x52b28)))))) (.node 28158 (.node 28149 (.node 28141 (.node 28135 (.leaf 0x17620a) (.node 28139 (.leaf 0x2ac888) (.leaf 0x175084))) (.node 28143 (.node 28142 (.leaf 0x22e888) (.leaf 0x19584b)) (.node 28147 (.leaf 0x29582c) (.leaf 0x195060)))) (.node 28154 (.node 28151 (.node 28150 (.leaf 0x195847) (.leaf 0xb1168)) (.node 28153 (.leaf 0x19584a) (.leaf 0x156060))) (.node 28156 (.node 28155 (.leaf 0x75184) (.leaf 0x195846)) (.node 28157 (.leaf 0x52968) (.leaf 0x17604a))))) (.node 28285 (.node 28255 (.node 28159 (.leaf 0x95a2c) (.node 28223 (.leaf 0x29590d) (.leaf 0x28cd00))) (.node 28279 (.node 28271 (.leaf 0x385504) (.leaf 0x388528)) (.node 28283 (.leaf 0x1ac444) (.leaf 0x2ac428)))) (.node 28335 (.node 28287 (.node 28286 (.leaf 0x388d09) (.leaf 0x384544)) (.node 28319 (.leaf 0x388d0a) (.leaf 0x331504))) (.node 28347 (.node 28343 (.leaf 0x350528) (.leaf 0x274428)) (.node 28349 (.leaf 0x174444) (.leaf 0x350d09))))))) (.node 28479 (.node 28406 (.node 28383 (.node 28375 (.node 28351 (.leaf 0x330544) (.node 28367 (.leaf 0x350d0a) (.leaf 0x421d49))) (.node 28381 (.node 28379 (.leaf 0x445d0b) (.leaf 0x429d0b)) (.node 28382 (.leaf 0x322549) (.leaf 0x421d45)))) (.node 28398 (.node 28395 (.node 28391 (.leaf 0x445d0c) (.leaf 0x3881a8)) (.node 28397 (.leaf 0x3501a8) (.leaf 0x421aa9))) (.node 28403 (.node 28399 (.leaf 0x544461) (.leaf 0x54446c)) (.node 28405 (.leaf 0x2b0161) (.leaf 0x1ad089))))) (.node 28414 (.node 28410 (.node 28407 (.leaf 0x2644a8) (.node 28409 (.leaf 0x2b016c) (.leaf 0x175089))) (.node 28412 (.node 28411 (.leaf 0x22c4a8) (.leaf 0x29416c)) (.node 28413 (.leaf 0x321589) (.leaf 0x3b0a0e)))) (.node 28471 (.node 28447 (.node 28415 (.leaf 0x44456c) (.leaf 0x3b0a0f)) (.node 28463 (.leaf 0x18d500) (.leaf 0x2b0321))) (.node 28477 (.node 28475 (.leaf 0x1b0340) (.leaf 0x194340)) (.node 28478 (.leaf 0xb1321) (.leaf 0x18c540)))))) (.node 28535 (.node 28519 (.node 28507 (.node 28495 (.leaf 0x2b0b02) (.node 28503 (.leaf 0x1ad409) (.leaf 0xacc44))) (.node 28510 (.node 28509 (.leaf 0xad428) (.leaf 0x89d28)) (.node 28511 (.leaf 0x85d44) (.leaf 0x1ad40a)))) (.node 28527 (.node 28525 (.node 28523 (.leaf 0x1ac284) (.leaf 0x274188)) (.node 28526 (.leaf 0x4458ab) (.leaf 0x264588))) (.node 28533 (.node 28531 (.leaf 0x2b032c) (.leaf 0x1b0260)) (.node 28534 (.leaf 0xaca84) (.leaf 0x1a8460))))) (.node 28559 (.node 28540 (.node 28538 (.node 28537 (.leaf 0x1b0346) (.leaf 0x75188)) (.node 28539 (.leaf 0x1b0347) (.leaf 0x1b034a))) (.node 28542 (.node 28541 (.leaf 0x88d68) (.leaf 0xb132c)) (.node 28543 (.leaf 0x1ac44a) (.leaf 0x2b0b0d)))) (.node 28574 (.node 28571 (.node 28567 (.leaf 0x175409) (.leaf 0x75428)) (.node 28573 (.leaf 0x74c44) (.leaf 0x51d28))) (.node 28583 (.node 28575 (.leaf 0x31d44) (.leaf 0x17540a)) (.node 28587 (.leaf 0x2ac188) (.leaf 0x174284)))))))) (.node 29167 (.node 28643 (.node 28619 (.node 28601 (.node 28595 (.node 28590 (.leaf 0x4298ab) (.node 28591 (.leaf 0x22c588) (.leaf 0x29432c))) (.node 28598 (.node 28597 (.leaf 0x194260) (.leaf 0xad188)) (.node 28599 (.leaf 0x194347) (.leaf 0x19434a)))) (.node 28605 (.node 28603 (.node 28602 (.leaf 0x74a84) (.leaf 0x154460)) (.node 28604 (.leaf 0x194346) (.leaf 0x50d68))) (.node 28607 (.node 28606 (.leaf 0x9532c) (.leaf 0x17444a)) (.node 28615 (.leaf 0x294b0d) (.leaf 0x3888a9))))) (.node 28631 (.node 28623 (.node 28621 (.leaf 0x3508a9) (.node 28622 (.leaf 0x3222a9) (.leaf 0x3214a9))) (.node 28629 (.node 28627 (.leaf 0x1b1a0e) (.leaf 0xb1161)) (.node 28630 (.leaf 0x899a8) (.leaf 0x88ba8)))) (.node 28636 (.node 28634 (.node 28633 (.leaf 0xb116c) (.leaf 0x519a8)) (.node 28635 (.leaf 0x50ba8) (.leaf 0x9516c))) (.node 28638 (.node 28637 (.leaf 0x46c61) (.leaf 0x46c6c)) (.node 28639 (.leaf 0x4656c) (.leaf 0x1b1a0f)))))) (.node 28661 (.node 28652 (.node 28647 (.node 28645 (.leaf 0x28c8a0) (.node 28646 (.leaf 0x3850a4) (.leaf 0x3842a4))) (.node 28650 (.node 28649 (.leaf 0x3888aa) (.leaf 0x3310a4)) (.node 28651 (.leaf 0x3302a4) (.leaf 0x3508aa)))) (.node 28657 (.node 28654 (.node 28653 (.leaf 0x421aa5) (.leaf 0x4458ac)) (.node 28655 (.leaf 0x4443ac) (.leaf 0x3b084f))) (.node 28659 (.node 28658 (.leaf 0x18d0a0) (.leaf 0x18c2a0)) (.node 28660 (.leaf 0x2b0862) (.leaf 0x85aa4))))) (.node 28668 (.node 28664 (.node 28662 (.leaf 0x1ad08a) (.node 28663 (.leaf 0x1ac28a) (.leaf 0x2b086d))) (.node 28666 (.node 28665 (.leaf 0x31aa4) (.leaf 0x17508a)) (.node 28667 (.leaf 0x17428a) (.leaf 0x29486d)))) (.node 28927 (.node 28670 (.node 28669 (.leaf 0x463ac) (.leaf 0x1b184f)) (.node 28671 (.leaf 0x1b034f) (.leaf 0x3b1110))) (.node 29119 (.node 29055 (.leaf 0x46a904) (.leaf 0x38a904)) (.node 29151 (.leaf 0x352904) (.leaf 0x46a903))))))) (.node 29647 (.node 29503 (.node 29375 (.node 29181 (.node 29175 (.leaf 0x46a824) (.node 29179 (.leaf 0x38a824) (.leaf 0x352824))) (.node 29183 (.node 29182 (.leaf 0x46a823) (.leaf 0x46a905)) (.node 29311 (.leaf 0x46a906) (.leaf 0x466a07)))) (.node 29435 (.node 29423 (.node 29407 (.leaf 0x546308) (.leaf 0x446b00)) (.node 29431 (.leaf 0x522344) (.leaf 0x462a28))) (.node 29438 (.node 29437 (.leaf 0x466a09) (.leaf 0x462944)) (.node 29439 (.leaf 0x542328) (.leaf 0x466a0a))))) (.node 29567 (.node 29559 (.node 29535 (.leaf 0x2a6308) (.node 29551 (.leaf 0x286b00) (.leaf 0x382a28))) (.node 29565 (.node 29563 (.leaf 0x1a2344) (.leaf 0x386a09)) (.node 29566 (.leaf 0x382944) (.leaf 0x2a2328)))) (.node 29627 (.node 29615 (.node 29599 (.leaf 0x386a0a) (.leaf 0x346c04)) (.node 29623 (.leaf 0x466849) (.leaf 0x386849))) (.node 29630 (.node 29629 (.leaf 0x46a90b) (.leaf 0x466845)) (.node 29631 (.leaf 0x466a0b) (.leaf 0x46a90c)))))) (.node 29689 (.node 29675 (.node 29661 (.node 29655 (.leaf 0x462a24) (.node 29659 (.leaf 0x382a24) (.leaf 0x466a05))) (.node 29663 (.node 29662 (.leaf 0x462a23) (.leaf 0x342c24)) (.node 29671 (.leaf 0x466a06) (.leaf 0x466847)))) (.node 29683 (.node 29678 (.node 29677 (.leaf 0x546068) (.leaf 0x446860)) (.node 29679 (.leaf 0x542168) (.leaf 0x46684a))) (.node 29686 (.node 29685 (.leaf 0x2a6068) (.leaf 0x286860)) (.node 29687 (.leaf 0x2a2168) (.leaf 0x38684a))))) (.node 29887 (.node 29693 (.node 29691 (.node 29690 (.leaf 0x346884) (.leaf 0x46684b)) (.node 29692 (.leaf 0x46a82c) (.leaf 0x342984))) (.node 29695 (.node 29694 (.leaf 0x466846) (.leaf 0x462a2c)) (.node 29823 (.leaf 0x46a90d) (.leaf 0x545c08)))) (.node 29947 (.node 29935 (.node 29919 (.leaf 0x42ea07) (.leaf 0x42ab00)) (.node 29943 (.leaf 0x506344) (.leaf 0x42ea09))) (.node 29950 (.node 29949 (.leaf 0x40ea28) (.leaf 0x40e944)) (.node 29951 (.leaf 0x50a328) (.leaf 0x42ea0a))))))))) (.node 30652 (.node 30445 (.node 30201 (.node 30159 (.node 30079 (.node 30071 (.node 30047 (.leaf 0x236308) (.node 30063 (.leaf 0x32ac04) (.leaf 0x42e849))) (.node 30077 (.node 30075 (.leaf 0x44e90b) (.leaf 0x332849)) (.node 30078 (.leaf 0x42e845) (.leaf 0x42ea0b)))) (.node 30139 (.node 30127 (.node 30111 (.leaf 0x44e90c) (.leaf 0x232b00)) (.node 30135 (.leaf 0x312a28) (.leaf 0x332a09))) (.node 30142 (.node 30141 (.leaf 0x116344) (.leaf 0x312944)) (.node 30143 (.leaf 0x216328) (.leaf 0x332a0a))))) (.node 30187 (.node 30173 (.node 30167 (.leaf 0x40ea24) (.node 30171 (.leaf 0x42ea05) (.leaf 0x312a24))) (.node 30175 (.node 30174 (.leaf 0x40ea23) (.leaf 0x30ac24)) (.node 30183 (.leaf 0x42ea06) (.leaf 0x545888)))) (.node 30195 (.node 30190 (.node 30189 (.leaf 0x42e847) (.leaf 0x42a860)) (.node 30191 (.leaf 0x50a168) (.leaf 0x42e84a))) (.node 30198 (.node 30197 (.leaf 0x236068) (.leaf 0x32a884)) (.node 30199 (.leaf 0x42e84b) (.leaf 0x44e82c)))))) (.node 30367 (.node 30271 (.node 30204 (.node 30202 (.leaf 0x232860) (.node 30203 (.leaf 0x216168) (.leaf 0x33284a))) (.node 30206 (.node 30205 (.leaf 0x30a984) (.leaf 0x42e846)) (.node 30207 (.leaf 0x40ea2c) (.leaf 0x44e90d)))) (.node 30331 (.node 30319 (.node 30303 (.leaf 0x468d04) (.leaf 0x445d00)) (.node 30327 (.leaf 0x521c44) (.leaf 0x461528))) (.node 30334 (.node 30333 (.leaf 0x465509) (.leaf 0x541c28)) (.node 30335 (.leaf 0x460d44) (.leaf 0x46550a))))) (.node 30415 (.node 30395 (.node 30383 (.leaf 0x429d00) (.node 30391 (.leaf 0x505c44) (.leaf 0x42d509))) (.node 30398 (.node 30397 (.leaf 0x40d528) (.leaf 0x509c28)) (.node 30399 (.leaf 0x40cd44) (.leaf 0x42d50a)))) (.node 30430 (.node 30427 (.node 30423 (.leaf 0x522340) (.leaf 0x542321)) (.node 30429 (.leaf 0x50a321) (.leaf 0x422b40))) (.node 30439 (.node 30431 (.leaf 0x421d40) (.leaf 0x546302)) (.node 30443 (.leaf 0x521a84) (.leaf 0x505a84))))))) (.node 30574 (.node 30511 (.node 30457 (.node 30451 (.node 30446 (.leaf 0x522260) (.node 30447 (.leaf 0x521460) (.leaf 0x522346))) (.node 30454 (.node 30453 (.leaf 0x28c8ab) (.leaf 0x342988)) (.node 30455 (.leaf 0x340d88) (.leaf 0x54232c)))) (.node 30461 (.node 30459 (.node 30458 (.leaf 0x30a988) (.leaf 0x308d88)) (.node 30460 (.leaf 0x50a32c) (.leaf 0x522347))) (.node 30463 (.node 30462 (.leaf 0x52234a) (.leaf 0x521c4a)) (.node 30495 (.leaf 0x54630d) (.leaf 0x16a504))))) (.node 30551 (.node 30525 (.node 30519 (.leaf 0x28cd0b) (.node 30523 (.leaf 0x18c549) (.leaf 0x170549))) (.node 30527 (.node 30526 (.leaf 0x18d50b) (.leaf 0x18c545)) (.node 30543 (.leaf 0x28cd0c) (.leaf 0x342c28)))) (.node 30559 (.node 30557 (.node 30555 (.leaf 0x262528) (.leaf 0x346c09)) (.node 30558 (.leaf 0x322c44) (.leaf 0x162544))) (.node 30571 (.node 30567 (.leaf 0x346c0a) (.leaf 0x4611a8)) (.node 30573 (.leaf 0x42d0a9) (.leaf 0x542161)))))) (.node 30619 (.node 30586 (.node 30581 (.node 30575 (.leaf 0x340ca8) (.node 30579 (.leaf 0x54216c) (.leaf 0x18c2a9))) (.node 30583 (.node 30582 (.leaf 0x2621a8) (.leaf 0x2a0c61)) (.node 30585 (.leaf 0x2a0c6c) (.leaf 0x32a889)))) (.node 30590 (.node 30588 (.node 30587 (.leaf 0x168589) (.leaf 0x56620e)) (.node 30589 (.leaf 0x2223a8) (.leaf 0x44296c))) (.node 30607 (.node 30591 (.leaf 0x280d6c) (.leaf 0x56620f)) (.node 30615 (.leaf 0x30ac28) (.leaf 0x32ac09))))) (.node 30639 (.node 30631 (.node 30622 (.node 30621 (.leaf 0x20e528) (.leaf 0x306c44)) (.node 30623 (.leaf 0x10e544) (.leaf 0x32ac0a))) (.node 30637 (.node 30635 (.leaf 0x4650a9) (.leaf 0x40d1a8)) (.node 30638 (.leaf 0x50a161) (.leaf 0x308ca8)))) (.node 30647 (.node 30645 (.node 30643 (.leaf 0x50a16c) (.leaf 0x1702a9)) (.node 30646 (.leaf 0x346889) (.leaf 0x1684a9))) (.node 30650 (.node 30649 (.leaf 0x52e20e) (.leaf 0x20e1a8)) (.node 30651 (.leaf 0x214c61) (.leaf 0x214c6c)))))))) (.node 31102 (.node 30703 (.node 30683 (.node 30670 (.node 30655 (.node 30653 (.leaf 0x2063a8) (.node 30654 (.leaf 0x40a96c) (.leaf 0x210d6c))) (.node 30667 (.node 30663 (.leaf 0x52e20f) (.leaf 0x541988)) (.node 30669 (.leaf 0x509988) (.leaf 0x422a60)))) (.node 30678 (.node 30675 (.node 30671 (.leaf 0x422b47) (.leaf 0x422b4a)) (.node 30677 (.leaf 0x18d0ab) (.leaf 0x322a84))) (.node 30681 (.node 30679 (.leaf 0x222568) (.leaf 0x442b2c)) (.node 30682 (.leaf 0x306a84) (.leaf 0x206568))))) (.node 30694 (.node 30686 (.node 30684 (.leaf 0x40ab2c) (.node 30685 (.leaf 0x222c60) (.leaf 0x422b46))) (.node 30691 (.node 30687 (.leaf 0x322c4a) (.leaf 0x446b0d)) (.node 30693 (.leaf 0x4688a4) (.leaf 0x4458a0)))) (.node 30699 (.node 30697 (.node 30695 (.leaf 0x460aa4) (.leaf 0x4650aa)) (.node 30698 (.leaf 0x4298a0) (.leaf 0x40caa4))) (.node 30701 (.node 30700 (.leaf 0x42d0aa) (.leaf 0x421aa0)) (.node 30702 (.leaf 0x546062) (.leaf 0x521a8a)))))) (.node 30719 (.node 30711 (.node 30707 (.node 30705 (.leaf 0x54606d) (.node 30706 (.leaf 0x16a0a4) (.leaf 0x18c2a5))) (.node 30709 (.node 30708 (.leaf 0x28c8ac) (.leaf 0x1622a4)) (.node 30710 (.leaf 0x34688a) (.leaf 0x280bac)))) (.node 30715 (.node 30713 (.node 30712 (.leaf 0x56604f) (.leaf 0x10e2a4)) (.node 30714 (.leaf 0x32a88a) (.leaf 0x210bac))) (.node 30717 (.node 30716 (.leaf 0x52e04f) (.leaf 0x322a8a)) (.node 30718 (.leaf 0x44686d) (.leaf 0x52234f))))) (.node 30974 (.node 30959 (.node 30911 (.node 30847 (.leaf 0x56a110) (.leaf 0x2a5c08)) (.node 30943 (.leaf 0x235c08) (.leaf 0x16ac04))) (.node 30971 (.node 30967 (.leaf 0x28e90b) (.leaf 0x18e849)) (.node 30973 (.leaf 0x172849) (.leaf 0x18e845)))) (.node 31087 (.node 31039 (.node 30975 (.leaf 0x18ea0b) (.leaf 0x28e90c)) (.node 31071 (.leaf 0x18ea07) (.leaf 0x18ab00))) (.node 31099 (.node 31095 (.leaf 0x18ea09) (.leaf 0xa6344)) (.node 31101 (.leaf 0x8ea28) (.leaf 0x8e944))))))) (.node 31231 (.node 31207 (.node 31166 (.node 31151 (.node 31103 (.leaf 0xaa328) (.node 31135 (.leaf 0x18ea0a) (.leaf 0x152b00))) (.node 31163 (.node 31159 (.leaf 0x172a09) (.leaf 0x72a28)) (.node 31165 (.leaf 0x36344) (.leaf 0x72944)))) (.node 31195 (.node 31183 (.node 31167 (.leaf 0x56328) (.leaf 0x172a0a)) (.node 31191 (.leaf 0x18ea05) (.leaf 0x8ea24))) (.node 31198 (.node 31197 (.leaf 0x72a24) (.leaf 0x8ea23)) (.node 31199 (.leaf 0x6ac24) (.leaf 0x18ea06))))) (.node 31222 (.node 31214 (.node 31211 (.leaf 0x2a5888) (.node 31213 (.leaf 0x235888) (.leaf 0x16a884))) (.node 31219 (.node 31215 (.leaf 0x18e84b) (.leaf 0x28e82c)) (.node 31221 (.leaf 0x18e847) (.leaf 0x18a860)))) (.node 31227 (.node 31225 (.node 31223 (.leaf 0xaa168) (.leaf 0x18e84a)) (.node 31226 (.leaf 0x152860) (.leaf 0x56168))) (.node 31229 (.node 31228 (.leaf 0x17284a) (.leaf 0x6a984)) (.node 31230 (.leaf 0x18e846) (.leaf 0x8ea2c)))))) (.node 31423 (.node 31358 (.node 31343 (.node 31295 (.leaf 0x28e90d) (.node 31327 (.leaf 0x388d04) (.leaf 0x285d00))) (.node 31355 (.node 31351 (.leaf 0x381528) (.leaf 0x1a1c44)) (.node 31357 (.leaf 0x385509) (.leaf 0x2a1c28)))) (.node 31415 (.node 31391 (.node 31359 (.leaf 0x380d44) (.leaf 0x38550a)) (.node 31407 (.leaf 0x32a504) (.leaf 0x42c549))) (.node 31421 (.node 31419 (.leaf 0x44cd0b) (.leaf 0x330549)) (.node 31422 (.leaf 0x42d50b) (.leaf 0x42c545))))) (.node 31467 (.node 31453 (.node 31447 (.node 31439 (.leaf 0x44cd0c) (.leaf 0x342528)) (.node 31451 (.leaf 0x262c28) (.leaf 0x346509))) (.node 31455 (.node 31454 (.leaf 0x162c44) (.leaf 0x322544)) (.node 31463 (.leaf 0x34650a) (.leaf 0x3811a8)))) (.node 31475 (.node 31470 (.node 31469 (.leaf 0x42c2a9) (.leaf 0x3421a8)) (.node 31471 (.leaf 0x540c61) (.leaf 0x540c6c))) (.node 31478 (.node 31477 (.leaf 0x18d0a9) (.leaf 0x2a2161)) (.node 31479 (.leaf 0x260ca8) (.leaf 0x2a216c)))))))))) (.node 32359 (.node 31975 (.node 31693 (.node 31610 (.node 31575 (.node 31519 (.node 31484 (.node 31482 (.leaf 0x16a889) (.node 31483 (.leaf 0x328589) (.leaf 0x3a620e))) (.node 31486 (.node 31485 (.leaf 0x221ca8) (.leaf 0x28296c)) (.node 31487 (.leaf 0x440d6c) (.leaf 0x3a620f)))) (.node 31549 (.node 31543 (.node 31535 (.leaf 0x189d00) (.leaf 0x18d509)) (.node 31547 (.leaf 0xa5c44) (.leaf 0x8d528))) (.node 31551 (.node 31550 (.leaf 0xa9c28) (.leaf 0x8cd44)) (.node 31567 (.leaf 0x18d50a) (.leaf 0x2a2321))))) (.node 31597 (.node 31582 (.node 31579 (.leaf 0x1a2340) (.node 31581 (.leaf 0xaa321) (.leaf 0x182b40))) (.node 31591 (.node 31583 (.leaf 0x181d40) (.leaf 0x2a6302)) (.node 31595 (.leaf 0x1a1a84) (.leaf 0x44c8ab)))) (.node 31605 (.node 31599 (.node 31598 (.leaf 0x262988) (.leaf 0x260d88)) (.node 31603 (.leaf 0x2a232c) (.leaf 0xa5a84))) (.node 31607 (.node 31606 (.leaf 0x1a2260) (.leaf 0x1a1460)) (.node 31609 (.leaf 0x1a2346) (.leaf 0x6a988)))))) (.node 31662 (.node 31639 (.node 31613 (.node 31611 (.leaf 0x68d88) (.node 31612 (.leaf 0xaa32c) (.leaf 0x1a2347))) (.node 31615 (.node 31614 (.leaf 0x1a234a) (.leaf 0x1a1c4a)) (.node 31631 (.leaf 0x2a630d) (.leaf 0x16ac09)))) (.node 31647 (.node 31645 (.node 31643 (.leaf 0x6ac28) (.leaf 0x4e528)) (.node 31646 (.leaf 0x66c44) (.leaf 0x2e544))) (.node 31659 (.node 31655 (.leaf 0x16ac0a) (.leaf 0x3850a9)) (.node 31661 (.leaf 0x3302a9) (.leaf 0x3460a9))))) (.node 31674 (.node 31669 (.node 31663 (.leaf 0x3284a9) (.node 31667 (.leaf 0x1ae20e) (.leaf 0x8d1a8))) (.node 31671 (.node 31670 (.leaf 0xaa161) (.leaf 0x68ca8)) (.node 31673 (.leaf 0xaa16c) (.leaf 0x4e1a8)))) (.node 31678 (.node 31676 (.node 31675 (.leaf 0x54c61) (.leaf 0x54c6c)) (.node 31677 (.leaf 0x463a8) (.leaf 0x8a96c))) (.node 31687 (.node 31679 (.leaf 0x50d6c) (.leaf 0x1ae20f)) (.node 31691 (.leaf 0x2a1988) (.leaf 0x42d0ab))))))) (.node 31734 (.node 31717 (.node 31705 (.node 31699 (.node 31694 (.leaf 0x162a84) (.node 31695 (.leaf 0x221d88) (.leaf 0x282b2c))) (.node 31702 (.node 31701 (.leaf 0xa9988) (.leaf 0x182a60)) (.node 31703 (.leaf 0x182b47) (.leaf 0x182b4a)))) (.node 31709 (.node 31707 (.node 31706 (.leaf 0x66a84) (.leaf 0x46568)) (.node 31708 (.leaf 0x8ab2c) (.leaf 0x142c60))) (.node 31711 (.node 31710 (.leaf 0x182b46) (.leaf 0x162c4a)) (.node 31715 (.leaf 0x286b0d) (.leaf 0x3888a4))))) (.node 31725 (.node 31721 (.node 31718 (.leaf 0x2858a0) (.node 31719 (.leaf 0x380aa4) (.leaf 0x3850aa))) (.node 31723 (.node 31722 (.leaf 0x32a0a4) (.leaf 0x42c2a5)) (.node 31724 (.leaf 0x44c8ac) (.leaf 0x3222a4)))) (.node 31730 (.node 31727 (.node 31726 (.leaf 0x3460aa) (.leaf 0x440bac)) (.node 31729 (.leaf 0x3a604f) (.leaf 0x1898a0))) (.node 31732 (.node 31731 (.leaf 0x8caa4) (.leaf 0x18d0aa)) (.node 31733 (.leaf 0x181aa0) (.leaf 0x2a6062)))))) (.node 31869 (.node 31741 (.node 31737 (.node 31735 (.leaf 0x1a1a8a) (.node 31736 (.leaf 0x2a606d) (.leaf 0x2e2a4))) (.node 31739 (.node 31738 (.leaf 0x16a88a) (.leaf 0x50bac)) (.node 31740 (.leaf 0x1ae04f) (.leaf 0x162a8a)))) (.node 31839 (.node 31743 (.node 31742 (.leaf 0x28686d) (.leaf 0x1a234f)) (.node 31807 (.leaf 0x3aa110) (.leaf 0x350d04))) (.node 31863 (.node 31855 (.leaf 0x346504) (.leaf 0x464549)) (.node 31867 (.leaf 0x384549) (.leaf 0x468d0b))))) (.node 31934 (.node 31919 (.node 31871 (.node 31870 (.leaf 0x46550b) (.leaf 0x464545)) (.node 31903 (.leaf 0x468d0c) (.leaf 0x231d00))) (.node 31931 (.node 31927 (.leaf 0x311528) (.leaf 0x331509)) (.node 31933 (.leaf 0x115c44) (.leaf 0x215c28)))) (.node 31963 (.node 31951 (.node 31935 (.leaf 0x310d44) (.leaf 0x33150a)) (.node 31959 (.leaf 0x30a528) (.leaf 0x32a509))) (.node 31966 (.node 31965 (.leaf 0x20ec28) (.leaf 0x10ec44)) (.node 31967 (.leaf 0x306544) (.leaf 0x32a50a)))))))) (.node 32186 (.node 32107 (.node 31999 (.node 31990 (.node 31982 (.node 31979 (.leaf 0x4642a9) (.node 31981 (.leaf 0x3111a8) (.leaf 0x30a1a8))) (.node 31987 (.node 31983 (.leaf 0x508c61) (.leaf 0x508c6c)) (.node 31989 (.leaf 0x1710a9) (.leaf 0x16a0a9)))) (.node 31995 (.node 31993 (.node 31991 (.leaf 0x344589) (.leaf 0x33620e)) (.node 31994 (.leaf 0x216161) (.leaf 0x20cca8))) (.node 31997 (.node 31996 (.leaf 0x21616c) (.leaf 0x205ca8)) (.node 31998 (.leaf 0x21296c) (.leaf 0x408d6c))))) (.node 32063 (.node 32055 (.node 32031 (.leaf 0x33620f) (.node 32047 (.leaf 0x151d00) (.leaf 0x171509))) (.node 32061 (.node 32059 (.leaf 0x71528) (.leaf 0x35c44)) (.node 32062 (.leaf 0x55c28) (.leaf 0x70d44)))) (.node 32093 (.node 32087 (.node 32079 (.leaf 0x17150a) (.leaf 0x16a509)) (.node 32091 (.leaf 0x6a528) (.leaf 0x4ec28))) (.node 32095 (.node 32094 (.leaf 0x2ec44) (.leaf 0x66544)) (.node 32103 (.leaf 0x16a50a) (.leaf 0x3842a9)))))) (.node 32143 (.node 32119 (.node 32111 (.node 32109 (.leaf 0x3310a9) (.node 32110 (.leaf 0x32a0a9) (.leaf 0x3444a9))) (.node 32117 (.node 32115 (.leaf 0x17620e) (.leaf 0x711a8)) (.node 32118 (.leaf 0x6a1a8) (.leaf 0xa8c61)))) (.node 32124 (.node 32122 (.node 32121 (.leaf 0xa8c6c) (.leaf 0x56161)) (.node 32123 (.leaf 0x4cca8) (.leaf 0x5616c))) (.node 32126 (.node 32125 (.leaf 0x45ca8) (.leaf 0x5296c)) (.node 32127 (.leaf 0x88d6c) (.leaf 0x17620f))))) (.node 32173 (.node 32158 (.node 32155 (.node 32151 (.leaf 0x216321) (.leaf 0x56321)) (.node 32157 (.leaf 0x116340) (.leaf 0x112b40))) (.node 32167 (.node 32159 (.leaf 0x111d40) (.leaf 0x236302)) (.node 32171 (.leaf 0x4688ab) (.leaf 0x115a84)))) (.node 32181 (.node 32175 (.node 32174 (.leaf 0x20e988) (.leaf 0x20cd88)) (.node 32179 (.leaf 0x21632c) (.leaf 0x35a84))) (.node 32183 (.node 32182 (.leaf 0x4e988) (.leaf 0x4cd88)) (.node 32185 (.leaf 0x5632c) (.leaf 0x116260))))))) (.node 32237 (.node 32217 (.node 32203 (.node 32189 (.node 32187 (.leaf 0x115460) (.node 32188 (.leaf 0x116346) (.leaf 0x116347))) (.node 32191 (.node 32190 (.leaf 0x11634a) (.leaf 0x115c4a)) (.node 32199 (.leaf 0x23630d) (.leaf 0x4650ab)))) (.node 32211 (.node 32206 (.node 32205 (.leaf 0x215988) (.leaf 0x10ea84)) (.node 32207 (.leaf 0x205d88) (.leaf 0x212b2c))) (.node 32214 (.node 32213 (.leaf 0x55988) (.leaf 0x2ea84)) (.node 32215 (.leaf 0x45d88) (.leaf 0x52b2c))))) (.node 32227 (.node 32220 (.node 32218 (.leaf 0x112a60) (.node 32219 (.leaf 0x112b47) (.leaf 0x112b4a))) (.node 32222 (.node 32221 (.leaf 0x10ac60) (.leaf 0x112b46)) (.node 32223 (.leaf 0x10ec4a) (.leaf 0x232b0d)))) (.node 32233 (.node 32230 (.node 32229 (.leaf 0x3508a4) (.leaf 0x3460a4)) (.node 32231 (.leaf 0x4642a5) (.leaf 0x4688ac))) (.node 32235 (.node 32234 (.leaf 0x2318a0) (.leaf 0x310aa4)) (.node 32236 (.leaf 0x3310aa) (.leaf 0x3062a4)))))) (.node 32253 (.node 32245 (.node 32241 (.node 32238 (.leaf 0x32a0aa) (.node 32239 (.leaf 0x408bac) (.leaf 0x33604f))) (.node 32243 (.node 32242 (.leaf 0x1518a0) (.leaf 0x70aa4)) (.node 32244 (.leaf 0x1710aa) (.leaf 0x662a4)))) (.node 32249 (.node 32247 (.node 32246 (.leaf 0x16a0aa) (.leaf 0x88bac)) (.node 32248 (.leaf 0x17604f) (.leaf 0x111aa0))) (.node 32251 (.node 32250 (.leaf 0x236062) (.leaf 0x115a8a)) (.node 32252 (.leaf 0x23606d) (.leaf 0x10ea8a))))) (.node 32318 (.node 32303 (.node 32255 (.node 32254 (.leaf 0x23286d) (.leaf 0x11634f)) (.node 32287 (.leaf 0x356110) (.leaf 0x468d03))) (.node 32315 (.node 32311 (.leaf 0x468524) (.leaf 0x388524)) (.node 32317 (.leaf 0x350524) (.leaf 0x468d05)))) (.node 32347 (.node 32335 (.node 32319 (.leaf 0x468523) (.leaf 0x468d06)) (.node 32343 (.leaf 0x461524) (.leaf 0x381524))) (.node 32350 (.node 32349 (.leaf 0x465505) (.leaf 0x342524)) (.node 32351 (.leaf 0x461523) (.leaf 0x465506))))))))) (.node 32615 (.node 32491 (.node 32439 (.node 32383 (.node 32374 (.node 32366 (.node 32363 (.leaf 0x464547) (.node 32365 (.leaf 0x544468) (.leaf 0x540c68))) (.node 32371 (.node 32367 (.leaf 0x444560) (.leaf 0x46454a)) (.node 32373 (.leaf 0x2a4468) (.leaf 0x2a0c68)))) (.node 32379 (.node 32377 (.node 32375 (.leaf 0x284560) (.leaf 0x38454a)) (.node 32378 (.leaf 0x46454b) (.leaf 0x344584))) (.node 32381 (.node 32380 (.leaf 0x46852c) (.leaf 0x340d84)) (.node 32382 (.leaf 0x46152c) (.leaf 0x464546))))) (.node 32423 (.node 32411 (.node 32399 (.leaf 0x468d0d) (.node 32407 (.leaf 0x40d524) (.leaf 0x42d505))) (.node 32414 (.node 32413 (.leaf 0x311524) (.leaf 0x30a524)) (.node 32415 (.leaf 0x40d523) (.leaf 0x42d506)))) (.node 32431 (.node 32429 (.node 32427 (.leaf 0x544388) (.leaf 0x42c547)) (.node 32430 (.leaf 0x508c68) (.leaf 0x428560))) (.node 32437 (.node 32435 (.leaf 0x42c54a) (.leaf 0x234468)) (.node 32438 (.leaf 0x42c54b) (.leaf 0x328584)))))) (.node 32470 (.node 32447 (.node 32443 (.node 32441 (.leaf 0x44c52c) (.node 32442 (.leaf 0x214c68) (.leaf 0x230560))) (.node 32445 (.node 32444 (.leaf 0x33054a) (.leaf 0x308d84)) (.node 32446 (.leaf 0x40d52c) (.leaf 0x42c546)))) (.node 32462 (.node 32459 (.node 32455 (.leaf 0x44cd0d) (.leaf 0x540b88)) (.node 32461 (.leaf 0x508b88) (.leaf 0x421d47))) (.node 32467 (.node 32463 (.leaf 0x421560) (.leaf 0x421d4a)) (.node 32469 (.leaf 0x18c2ab) (.leaf 0x222c68))))) (.node 32478 (.node 32474 (.node 32471 (.leaf 0x321584) (.node 32473 (.leaf 0x441d2c) (.leaf 0x206c68))) (.node 32476 (.node 32475 (.leaf 0x305584) (.leaf 0x409d2c)) (.node 32477 (.leaf 0x222560) (.leaf 0x32254a)))) (.node 32486 (.node 32483 (.node 32479 (.leaf 0x421d46) (.leaf 0x445d0d)) (.node 32485 (.leaf 0x4681a4) (.leaf 0x4611a4))) (.node 32489 (.node 32487 (.leaf 0x4443a0) (.leaf 0x4642aa)) (.node 32490 (.leaf 0x40d1a4) (.leaf 0x4283a0))))))) (.node 32559 (.node 32507 (.node 32499 (.node 32494 (.node 32492 (.leaf 0x42c2aa) (.node 32493 (.leaf 0x4213a0) (.leaf 0x421aaa))) (.node 32497 (.node 32495 (.leaf 0x544462) (.leaf 0x54446d)) (.node 32498 (.leaf 0x18d0a5) (.leaf 0x1684a4)))) (.node 32503 (.node 32501 (.node 32500 (.leaf 0x28c1ac) (.leaf 0x1614a4)) (.node 32502 (.leaf 0x2819ac) (.leaf 0x34458a))) (.node 32505 (.node 32504 (.leaf 0x56444f) (.leaf 0x10d4a4)) (.node 32506 (.leaf 0x2119ac) (.leaf 0x32858a))))) (.node 32539 (.node 32510 (.node 32508 (.leaf 0x52c44f) (.node 32509 (.leaf 0x32158a) (.leaf 0x521c4f))) (.node 32527 (.node 32511 (.leaf 0x44456d) (.leaf 0x568c10)) (.node 32535 (.leaf 0x18d505) (.leaf 0x8d524)))) (.node 32551 (.node 32542 (.node 32541 (.leaf 0x71524) (.leaf 0x6a524)) (.node 32543 (.leaf 0x8d523) (.leaf 0x18d506))) (.node 32557 (.node 32555 (.leaf 0x2a4388) (.leaf 0x234388)) (.node 32558 (.leaf 0x18c54b) (.leaf 0x168584)))))) (.node 32590 (.node 32571 (.node 32566 (.node 32563 (.leaf 0x28c52c) (.node 32565 (.leaf 0x18c547) (.leaf 0xa8c68))) (.node 32569 (.node 32567 (.leaf 0x188560) (.leaf 0x18c54a)) (.node 32570 (.leaf 0x54c68) (.leaf 0x150560)))) (.node 32575 (.node 32573 (.node 32572 (.leaf 0x17054a) (.leaf 0x68d84)) (.node 32574 (.leaf 0x8d52c) (.leaf 0x18c546))) (.node 32587 (.node 32583 (.leaf 0x28cd0d) (.leaf 0x2a0b88)) (.node 32589 (.leaf 0x42c2ab) (.leaf 0x222b88))))) (.node 32603 (.node 32598 (.node 32595 (.node 32591 (.leaf 0x161584) (.leaf 0x281d2c)) (.node 32597 (.leaf 0xa8b88) (.leaf 0x181d47))) (.node 32601 (.node 32599 (.leaf 0x181560) (.leaf 0x181d4a)) (.node 32602 (.leaf 0x46c68) (.leaf 0x65584)))) (.node 32607 (.node 32605 (.node 32604 (.leaf 0x89d2c) (.leaf 0x142560)) (.node 32606 (.leaf 0x16254a) (.leaf 0x181d46))) (.node 32613 (.node 32611 (.leaf 0x285d0d) (.leaf 0x3881a4)) (.node 32614 (.leaf 0x3811a4) (.leaf 0x2843a0)))))))) (.node 32700 (.node 32662 (.node 32632 (.node 32623 (.node 32619 (.node 32617 (.leaf 0x3842aa) (.node 32618 (.leaf 0x42d0a5) (.leaf 0x3284a4))) (.node 32621 (.node 32620 (.leaf 0x44c1ac) (.leaf 0x3214a4)) (.node 32622 (.leaf 0x4419ac) (.leaf 0x3444aa)))) (.node 32628 (.node 32626 (.node 32625 (.leaf 0x3a444f) (.leaf 0x8d1a4)) (.node 32627 (.leaf 0x1883a0) (.leaf 0x18c2aa))) (.node 32630 (.node 32629 (.leaf 0x1813a0) (.leaf 0x181aaa)) (.node 32631 (.leaf 0x2a4462) (.leaf 0x2a446d))))) (.node 32639 (.node 32635 (.node 32633 (.leaf 0x2d4a4) (.node 32634 (.leaf 0x519ac) (.leaf 0x16858a))) (.node 32637 (.node 32636 (.leaf 0x1ac44f) (.leaf 0x16158a)) (.node 32638 (.leaf 0x1a1c4f) (.leaf 0x28456d)))) (.node 32654 (.node 32651 (.node 32647 (.leaf 0x3a8c10) (.leaf 0x4642ab)) (.node 32653 (.leaf 0x214b88) (.leaf 0x206b88))) (.node 32659 (.node 32655 (.leaf 0x10d584) (.leaf 0x211d2c)) (.node 32661 (.leaf 0x54b88) (.leaf 0x46b88)))))) (.node 32683 (.node 32670 (.node 32666 (.node 32663 (.leaf 0x2d584) (.node 32665 (.leaf 0x51d2c) (.leaf 0x111d47))) (.node 32668 (.node 32667 (.leaf 0x111560) (.leaf 0x111d4a)) (.node 32669 (.leaf 0x10a560) (.leaf 0x10e54a)))) (.node 32678 (.node 32675 (.node 32671 (.leaf 0x111d46) (.leaf 0x231d0d)) (.node 32677 (.leaf 0x3501a4) (.leaf 0x4650a5))) (.node 32681 (.node 32679 (.leaf 0x3444a4) (.leaf 0x4681ac)) (.node 32682 (.leaf 0x3111a4) (.leaf 0x2303a0))))) (.node 32692 (.node 32687 (.node 32685 (.node 32684 (.leaf 0x3302aa) (.leaf 0x3054a4)) (.node 32686 (.leaf 0x4099ac) (.leaf 0x3284aa))) (.node 32690 (.node 32689 (.leaf 0x33444f) (.leaf 0x711a4)) (.node 32691 (.leaf 0x1503a0) (.leaf 0x1702aa)))) (.node 32696 (.node 32694 (.node 32693 (.leaf 0x654a4) (.leaf 0x899ac)) (.node 32695 (.leaf 0x1684aa) (.leaf 0x17444f))) (.node 32698 (.node 32697 (.leaf 0x1113a0) (.leaf 0x111aaa)) (.node 32699 (.leaf 0x234462) (.leaf 0x23446d))))))) (.node 32737 (.node 32721 (.node 32711 (.node 32703 (.node 32701 (.leaf 0x10d58a) (.node 32702 (.leaf 0x115c4f) (.leaf 0x23056d))) (.node 32709 (.node 32707 (.leaf 0x354c10) (.leaf 0x4688a5)) (.node 32710 (.leaf 0x3421a4) (.leaf 0x340ca4)))) (.node 32716 (.node 32714 (.node 32713 (.leaf 0x4611ac) (.leaf 0x30a1a4)) (.node 32715 (.leaf 0x308ca4) (.leaf 0x40d1ac))) (.node 32718 (.node 32717 (.leaf 0x2223a0) (.leaf 0x3222aa)) (.node 32719 (.leaf 0x3214aa) (.leaf 0x322c4f))))) (.node 32728 (.node 32724 (.node 32722 (.leaf 0x6a1a4) (.node 32723 (.leaf 0x68ca4) (.leaf 0x8d1ac))) (.node 32726 (.node 32725 (.leaf 0x1423a0) (.leaf 0x1622aa)) (.node 32727 (.leaf 0x1614aa) (.leaf 0x162c4f)))) (.node 32732 (.node 32730 (.node 32729 (.leaf 0x10a3a0) (.leaf 0x10e2aa)) (.node 32731 (.leaf 0x10d4aa) (.leaf 0x10ec4f))) (.node 32734 (.node 32733 (.leaf 0x222c62) (.leaf 0x222c6d)) (.node 32735 (.leaf 0x22256d) (.leaf 0x346c10)))))) (.node 32752 (.node 32744 (.node 32740 (.node 32738 (.leaf 0x4688a3) (.node 32739 (.leaf 0x4681a3) (.leaf 0x4688a6))) (.node 32742 (.node 32741 (.leaf 0x4611a3) (.leaf 0x4650a6)) (.node 32743 (.leaf 0x4642a6) (.leaf 0x4688ad)))) (.node 32748 (.node 32746 (.node 32745 (.leaf 0x40d1a3) (.leaf 0x42d0a6)) (.node 32747 (.leaf 0x42c2a6) (.leaf 0x44c8ad))) (.node 32750 (.node 32749 (.leaf 0x421aa6) (.leaf 0x4458ad)) (.node 32751 (.leaf 0x4443ad) (.leaf 0x568890))))) (.node 32760 (.node 32756 (.node 32754 (.node 32753 (.leaf 0x8d1a3) (.leaf 0x18d0a6)) (.node 32755 (.leaf 0x18c2a6) (.leaf 0x28c8ad))) (.node 32758 (.node 32757 (.leaf 0x181aa6) (.leaf 0x2858ad)) (.node 32759 (.leaf 0x2843ad) (.leaf 0x3a8890)))) (.node 32764 (.node 32762 (.node 32761 (.leaf 0x111aa6) (.leaf 0x2318ad)) (.node 32763 (.leaf 0x2303ad) (.leaf 0x354890))) (.node 32766 (.node 32765 (.leaf 0x2223ad) (.leaf 0x346890)) (.node 32767 (.leaf 0x344590) (.leaf 0x58d111))))))))))))

def orbit (record : Nat) : Nat := record &&& 31
def relabel (record : Nat) : Nat := record >>> 5

def checkWord (w : Nat) : Bool :=
  if 11 ≤ countBits 15 w then
    let record := catalogue.get w
    decide (((List.range 6).map (image (relabel record))).Nodup) &&
      representatives[orbit record]? == some (moveWord w (relabel record))
  else true

def checkBlock (b : Nat) : Bool :=
  (List.range 256).all fun i => checkWord (256*b+i)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem allBlocks (b : Nat) (small : b < 128) : checkBlock b = true :=
  List.all_eq_true.mp (show (List.range 128).all checkBlock = true by decide +kernel) b (List.mem_range.mpr small)

theorem dense_graph_representatives (w : Nat) (small : w < 2^15) (large : 11 ≤ countBits 15 w) :
    ∃ rep ∈ representatives, ∃ move, ((List.range 6).map (image move)).Nodup ∧ moveWord w move = rep := by
  have block := allBlocks (w/256) (by omega)
  have tested := List.all_eq_true.mp block (w%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 256*(w/256)+w%256 = w := by omega
  change checkWord (256*(w/256)+w%256) = true at tested
  rw [eq] at tested
  simp only [checkWord, if_pos large, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at tested
  exact ⟨_,List.mem_of_getElem? tested.2,relabel (catalogue.get w),tested.1,rfl⟩


end WeightNineteenPairGraphs

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro A size maxPair overlap
  obtain ⟨w,small,large,atPair⟩ := WeightNineteenPairGraphs.encode_pair_layout A size maxPair overlap
  obtain ⟨rep,good,move,permutation,image⟩ := WeightNineteenPairGraphs.dense_graph_representatives w small large
  refine ⟨w,small,?_ ,rep,good,move,permutation,?_⟩
  · intro i
    have within : i.val < WeightNineteenPairGraphs.pairs.length := by
      simpa only [WeightNineteenPairGraphs.pairs_length] using i.isLt
    change w.testBit i.val = true ↔ ∃ p,
      A (WeightNineteenPairGraphs.pairs[i.val]!).1 p = true ∧
      A (WeightNineteenPairGraphs.pairs[i.val]!).2 p = true
    have pair_eq : WeightNineteenPairGraphs.pairs[i.val]! = WeightNineteenPairGraphs.pairOf i :=
      getElem!_pos WeightNineteenPairGraphs.pairs i.val within
    rw [pair_eq]
    exact atPair i
  · exact image
