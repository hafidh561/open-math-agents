import OMAStatements.S_opg_monadic_second_order_logic_with_cardinality_predicates

-- Problem: Monadic second-order logic with cardinality predicates
-- Upstream: formal-conjectures statements/opg-monadic-second-order-logic-with-cardinality-predicates.lean:0 (declaration OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates.main)

namespace OMA_Disproof_MSO_Card

open OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates

/-! ### Section 1: Edgeless graphs and the full-set cardinality formula -/

def edgeless (n : ℕ) : Graph := ⟨n, fun _ _ => false⟩

lemma q9 {α β : Type*} (l : List α) (c : List β) :
    l.flatMap (fun _ => c) = (List.replicate l.length c).flatten := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [ih, List.replicate_succ]

lemma q26 (n : ℕ) :
    Graph.encode (edgeless n) = List.replicate n true ++ List.replicate (n * n + 1) false := by
  unfold Graph.encode edgeless
  congr 1
  have hrow : (fun _ : Fin n => (List.finRange n).map (fun _ : Fin n => false)) =
      (fun _ : Fin n => List.replicate n false) := by
    funext _
    rw [List.map_const', List.length_finRange]
  dsimp only
  rw [hrow, q9, List.length_finRange, List.flatten_replicate_replicate,
    ← List.replicate_succ]

lemma q3 (n : ℕ) :
    (Graph.encode (edgeless n)).length = n * n + n + 1 := by
  rw [q26, List.length_append, List.length_replicate, List.length_replicate]
  omega

def q50 (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

lemma q16 (n : ℕ) : (q50 n).IsTree := by
  constructor
  · refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin (n + 1), (q50 n).Reachable w 0 := fun w => by
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl _
      · have hadj : (q50 n).Adj w 0 := Or.inr ⟨rfl, hw⟩
        exact hadj.reachable
    exact (h0 u).trans (h0 v).symm
  · intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    match p with
    | .nil => simp at hlen
    | .cons _ .nil => simp at hlen
    | .cons _ (.cons _ .nil) => simp at hlen
    | .cons (u := a) (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3 w)) =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
        List.mem_cons] at hnd
      change (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) at h1
      change (b = 0 ∧ c ≠ 0) ∨ (c = 0 ∧ b ≠ 0) at h2
      change (c = 0 ∧ d ≠ 0) ∨ (d = 0 ∧ c ≠ 0) at h3
      rcases h1 with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
      · subst ha0
        have hc0 : c = 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hb0; exact h
        subst hc0
        have hd0 : d ≠ 0 := by rcases h3 with ⟨_, h⟩ | ⟨h, h'⟩; exact h; exact absurd rfl h'
        cases w with
        | nil => exact absurd rfl hd0
        | cons _ w' =>
          have hmem : (0 : Fin (n + 1)) ∈ w'.support := SimpleGraph.Walk.end_mem_support w'
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.2.1 (Or.inr hmem)
      · subst hb0
        have hc0 : c ≠ 0 := by rcases h2 with ⟨_, h⟩ | ⟨h, h'⟩; exact h; exact absurd rfl h'
        have hd0 : d = 0 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h hc0; exact h
        subst hd0
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w))

lemma edgeless_treewidthLE_zero (n : ℕ) : (edgeless n).TreewidthLE 0 := by
  cases n with
  | zero =>
    refine ⟨1, ⊥, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · refine ⟨fun u v => ?_⟩
        fin_cases u; fin_cases v
        exact SimpleGraph.Reachable.refl _
      · intro v p hp
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => exact h
    · intro v; exact Fin.elim0 v
    · intro u; exact Fin.elim0 u
    · intro v; exact Fin.elim0 v
    · intro _; simp
  | succ k =>
    refine ⟨k + 1, q50 k, fun t => {t}, q16 k, ?_, ?_, ?_, ?_⟩
    · intro v; exact ⟨v, Finset.mem_singleton_self v⟩
    · intro u v h; simp [edgeless] at h
    · intro v
      refine { nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩, preconnected := fun a b => ?_ }
      have hab : a = b := by
        apply Subtype.ext
        have ha : v = a.1 := Finset.mem_singleton.mp a.2
        have hb : v = b.1 := Finset.mem_singleton.mp b.2
        exact ha.symm.trans hb
      rw [hab]
    · intro t; change ({t} : Finset (Fin (k + 1))).card ≤ 1; simp

def cardAllFormula : Formula :=
  .exS 0 (.and (.neg (.exV 0 (.neg (.mem 0 0)))) (.cardIn 0))

lemma cardAllFormula_closed : cardAllFormula.Closed := by
  simp [Formula.Closed, cardAllFormula, Formula.freeV, Formula.freeS]

lemma models_cardAllFormula (A : Set ℕ) (G : Graph) :
    Models A G cardAllFormula ↔ G.n ∈ A := by
  simp only [Models, cardAllFormula, Formula.Sat, Function.update_self, not_exists, not_and,
    not_not]
  constructor
  · rintro ⟨S, hsub, hall, hcard⟩
    have hS : S = Finset.range G.n := by
      ext v
      constructor
      · intro hv; exact hsub hv
      · intro hv; exact hall v (Finset.mem_range.mp hv)
    rwa [hS, Finset.card_range] at hcard
  · intro hn
    refine ⟨Finset.range G.n, Finset.Subset.rfl, fun v hv => Finset.mem_range.mpr hv, ?_⟩
    simpa [Finset.card_range] using hn

/-! ### Section 2: Flat micro-operation TM simulator and Primrec diagonal set -/

abbrev Instr := ((ℕ × ℕ) × ℕ) × List ℕ
abbrev q71 := (Option ℕ × ℕ) × List (List ℕ)
abbrev q34 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev FlatMachine := List Instr × q34

def q58 (s : List ℕ) : ℕ :=
  Option.casesOn s.head? 0 Nat.succ

def q59 (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some b, v), stks.set a (tbl.getD v 0 :: stks.getD a []))

def q60 (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some b, tbl.getD (Nat.pair v (q58 (stks.getD a []))) 0), stks)

def q67 (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some b, tbl.getD (Nat.pair v (q58 (stks.getD a []))) 0),
    stks.set a (stks.getD a []).tail)

def q61 (b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some b, tbl.getD v 0), stks)

def q46 (a b : ℕ) (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some (if tbl.getD v 0 = 0 then b else a), v), stks)

def q62 (tbl : List ℕ) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((some (tbl.getD v 0), v), stks)

def q63 (v : ℕ) (stks : List (List ℕ)) : q71 :=
  ((none, v), stks)

def q51 (instr : Instr) (v : ℕ) (stks : List (List ℕ)) : q71 :=
  let op := instr.1.1.1
  if op = 0 then q59 instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 1 then q60 instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 2 then q67 instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 3 then q61 instr.1.2 instr.2 v stks
  else if op = 4 then q46 instr.1.1.2 instr.1.2 instr.2 v stks
  else if op = 5 then q62 instr.2 v stks
  else q63 v stks

def q52 (prog : List Instr) (cfg : q71) : q71 :=
  Option.casesOn cfg.1.1 cfg fun pc =>
    Option.casesOn prog[pc]? ((none, cfg.1.2), cfg.2) fun instr =>
      q51 instr cfg.1.2 cfg.2

def q39 {α : Type*} (k : ℕ) (x : α) : List α :=
  (List.range k).map fun _ => x

lemma q31 {α : Type*} (k : ℕ) (x : α) : q39 k x = List.replicate k x := by
  unfold q39
  rw [List.map_const', List.length_range]

def runFlat (M : FlatMachine) (n : ℕ) : Bool :=
  let prog := M.1
  let numStacks := M.2.1
  let k0 := M.2.2.1
  let k1 := M.2.2.2.1
  let initPc := M.2.2.2.2.1
  let initVar := M.2.2.2.2.2.1
  let inpFalse := M.2.2.2.2.2.2.1
  let inpTrue := M.2.2.2.2.2.2.2.1
  let outTrue := M.2.2.2.2.2.2.2.2.1
  let B := M.2.2.2.2.2.2.2.2.2
  let inputStk := q39 n inpTrue ++ q39 (n * n + 1) inpFalse
  let initStks := (q39 numStacks ([] : List ℕ)).set k0 inputStk
  let initCfg : q71 := ((some initPc, initVar), initStks)
  let steps := B * (n + 2) ^ B
  let finalCfg := (q52 prog)^[steps] initCfg
  decide (finalCfg.1.1 = none ∧ finalCfg.2[k1]? = some [outTrue])

def diagBool (n : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := FlatMachine) n) false fun M => !(runFlat M n)

def diagSet : Set ℕ := {n | diagBool n = true}

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_headCode : Primrec q58 :=
  Primrec.option_casesOn Primrec.list_head? (Primrec.const 0)
    (Primrec.succ.comp Primrec.snd).to₂

lemma primrec_mkReplicate {α : Type*} [Primcodable α] : Primrec₂ (@q39 α) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂

lemma primrec_setStk :
    Primrec (fun p : List (List ℕ) × (ℕ × List ℕ) => p.1.set p.2.1 p.2.2) :=
  Primrec.list_set

abbrev q68 := Instr × (ℕ × List (List ℕ))

set_option maxHeartbeats 800000 in
lemma q17 :
    Primrec (fun x : q68 => q59 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : q68 => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : q68 => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  have hval : Primrec (fun x : q68 => x.1.2.getD x.2.1 0 :: x.2.2.getD x.1.1.1.2 []) :=
    Primrec.list_cons.comp
      ((Primrec.list_getD 0).comp htbl hv)
      ((Primrec.list_getD ([] : List ℕ)).comp hstks ha)
  have hset : Primrec (fun x : q68 =>
      x.2.2.set x.1.1.1.2 (x.1.2.getD x.2.1 0 :: x.2.2.getD x.1.1.1.2 [])) :=
    primrec_setStk.comp (Primrec.pair hstks (Primrec.pair ha hval))
  exact Primrec.pair (Primrec.pair (Primrec.option_some.comp hb) hv) hset

lemma q18 :
    Primrec (fun x : q68 => q60 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : q68 => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : q68 => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  have hhead : Primrec (fun x : q68 => q58 (x.2.2.getD x.1.1.1.2 [])) :=
    primrec_headCode.comp ((Primrec.list_getD ([] : List ℕ)).comp hstks ha)
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb)
      ((Primrec.list_getD 0).comp htbl (Primrec₂.natPair.comp hv hhead)))
    hstks

set_option maxHeartbeats 800000 in
lemma q27 :
    Primrec (fun x : q68 => q67 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : q68 => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : q68 => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  have hstkA : Primrec (fun x : q68 => x.2.2.getD x.1.1.1.2 []) :=
    (Primrec.list_getD ([] : List ℕ)).comp hstks ha
  have hset : Primrec (fun x : q68 =>
      x.2.2.set x.1.1.1.2 (x.2.2.getD x.1.1.1.2 []).tail) :=
    primrec_setStk.comp (Primrec.pair hstks (Primrec.pair ha (Primrec.list_tail.comp hstkA)))
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb)
      ((Primrec.list_getD 0).comp htbl (Primrec₂.natPair.comp hv (primrec_headCode.comp hstkA))))
    hset

lemma q19 :
    Primrec (fun x : q68 => q61 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have hb : Primrec (fun x : q68 => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp hb) ((Primrec.list_getD 0).comp htbl hv))
    hstks

lemma q10 :
    Primrec (fun x : q68 => q46 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  have ha : Primrec (fun x : q68 => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun x : q68 => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  have htblV : Primrec (fun x : q68 => x.1.2.getD x.2.1 0) :=
    (Primrec.list_getD 0).comp htbl hv
  exact Primrec.pair
    (Primrec.pair
      (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htblV (Primrec.const 0)) hb ha))
      hv)
    hstks

lemma q20 :
    Primrec (fun x : q68 => q62 x.1.2 x.2.1 x.2.2) := by
  have htbl : Primrec (fun x : q68 => x.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun x : q68 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hstks : Primrec (fun x : q68 => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.pair (Primrec.option_some.comp ((Primrec.list_getD 0).comp htbl hv)) hv)
    hstks

lemma q21 :
    Primrec (fun x : q68 => q63 x.2.1 x.2.2) :=
  Primrec.pair
    (Primrec.pair (Primrec.const none) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

lemma primrec_execInstr :
    Primrec (fun x : q68 => q51 x.1 x.2.1 x.2.2) := by
  have hop : Primrec (fun x : q68 => x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have h5 : Primrec (fun x : q68 =>
      if x.1.1.1.1 = 5 then q62 x.1.2 x.2.1 x.2.2 else q63 x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 5)) q20 q21
  have h4 : Primrec (fun x : q68 =>
      if x.1.1.1.1 = 4 then q46 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then q62 x.1.2 x.2.1 x.2.2 else q63 x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 4)) q10 h5
  have h3 : Primrec (fun x : q68 =>
      if x.1.1.1.1 = 3 then q61 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then q46 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then q62 x.1.2 x.2.1 x.2.2 else q63 x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 3)) q19 h4
  have h2 : Primrec (fun x : q68 =>
      if x.1.1.1.1 = 2 then q67 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 3 then q61 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then q46 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then q62 x.1.2 x.2.1 x.2.2 else q63 x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 2)) q27 h3
  have h1 : Primrec (fun x : q68 =>
      if x.1.1.1.1 = 1 then q60 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 2 then q67 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 3 then q61 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 4 then q46 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2
      else if x.1.1.1.1 = 5 then q62 x.1.2 x.2.1 x.2.2 else q63 x.2.1 x.2.2) :=
    Primrec.ite (Primrec.eq.comp hop (Primrec.const 1)) q18 h2
  exact Primrec.ite (Primrec.eq.comp hop (Primrec.const 0)) q17 h1

lemma primrec_microStep : Primrec₂ q52 := by
  unfold q52
  refine Primrec.option_casesOn
    (f := fun p : List Instr × q71 => p.2)
    (g := fun (p : List Instr × q71) (pc : ℕ) =>
      Option.casesOn p.1[pc]? ((none, p.2.1.2), p.2.2) fun instr =>
        q51 instr p.2.1.2 p.2.2)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    Primrec.snd ?_
  refine (Primrec.option_casesOn
    (o := fun q : (List Instr × q71) × ℕ => q.1.1[q.2]?)
    (f := fun q : (List Instr × q71) × ℕ => ((none, q.1.2.1.2), q.1.2.2))
    (g := fun (q : (List Instr × q71) × ℕ) (instr : Instr) =>
      q51 instr q.1.2.1.2 q.1.2.2)
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.pair
      (Primrec.pair (Primrec.const none)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    ?_).to₂
  exact (primrec_execInstr.comp (Primrec.pair Primrec.snd
    (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))).to₂

set_option maxHeartbeats 800000 in
lemma primrec_runFlat : Primrec₂ runFlat := by
  have hprog : Primrec (fun p : FlatMachine × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun p : FlatMachine × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hnum : Primrec (fun p : FlatMachine × ℕ => p.1.2.1) := Primrec.fst.comp hp
  have hk0 : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hp)
  have hk1 : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hinitPc : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  have hinitVar : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))
  have hinpF : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp hp)))))
  have hinpT : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))))))
  have houtT : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))))
  have hB : Primrec (fun p : FlatMachine × ℕ => p.1.2.2.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))))))
  have hn : Primrec (fun p : FlatMachine × ℕ => p.2) := Primrec.snd
  have hinputStk : Primrec (fun p : FlatMachine × ℕ =>
      q39 p.2 p.1.2.2.2.2.2.2.2.1 ++ q39 (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1) :=
    Primrec.list_append.comp
      (primrec_mkReplicate.comp hn hinpT)
      (primrec_mkReplicate.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hn hn) (Primrec.const 1)) hinpF)
  have hinitCfg : Primrec (fun p : FlatMachine × ℕ =>
      ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
        (q39 p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
          (q39 p.2 p.1.2.2.2.2.2.2.2.1 ++
            q39 (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))) :=
    Primrec.pair
      (Primrec.pair (Primrec.option_some.comp hinitPc) hinitVar)
      (primrec_setStk.comp
        (Primrec.pair (primrec_mkReplicate.comp hnum (Primrec.const ([] : List ℕ)))
          (Primrec.pair hk0 hinputStk)))
  have hsteps : Primrec (fun p : FlatMachine × ℕ =>
      p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2) :=
    Primrec.nat_mul.comp hB
      (primrec_nat_pow.comp (Primrec.nat_add.comp hn (Primrec.const 2)) hB)
  have hfinal : Primrec (fun p : FlatMachine × ℕ =>
      (q52 p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (q39 p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (q39 p.2 p.1.2.2.2.2.2.2.2.1 ++
              q39 (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))) :=
    Primrec.nat_iterate hsteps hinitCfg
      (primrec_microStep.comp (hprog.comp Primrec.fst) Primrec.snd).to₂
  have hp1 : PrimrecPred (fun p : FlatMachine × ℕ =>
      ((q52 p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (q39 p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (q39 p.2 p.1.2.2.2.2.2.2.2.1 ++
              q39 (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))).1.1 = none) :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hfinal)) (Primrec.const none)
  have hp2 : PrimrecPred (fun p : FlatMachine × ℕ =>
      ((q52 p.1.1)^[p.1.2.2.2.2.2.2.2.2.2 * (p.2 + 2) ^ p.1.2.2.2.2.2.2.2.2.2]
        ((some p.1.2.2.2.2.1, p.1.2.2.2.2.2.1),
          (q39 p.1.2.1 ([] : List ℕ)).set p.1.2.2.1
            (q39 p.2 p.1.2.2.2.2.2.2.2.1 ++
              q39 (p.2 * p.2 + 1) p.1.2.2.2.2.2.2.1))).2[p.1.2.2.2.1]? =
        some [p.1.2.2.2.2.2.2.2.2.1]) :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp hfinal) hk1)
      (Primrec.option_some.comp (Primrec.list_cons.comp houtT (Primrec.const [])))
  exact (hp1.and hp2).decide

lemma q22 : Primrec diagBool :=
  Primrec.option_casesOn Primrec.decode (Primrec.const false)
    (Primrec.not.comp (primrec_runFlat.comp Primrec.snd Primrec.fst)).to₂

lemma diagSet_computable : ComputablePred (· ∈ diagSet) := by
  have h : PrimrecPred (fun n => diagBool n = true) :=
    Primrec.eq.comp q22 (Primrec.const true)
  exact h.computablePred

/-! ### Section 3: Compiling any polytime TM2 to a FlatMachine -/

noncomputable section Compile

def q64 {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + q64 q
  | .peek _ _ q => 1 + q64 q
  | .pop _ _ q => 1 + q64 q
  | .load _ q => 1 + q64 q
  | .branch _ q₁ q₂ => 1 + q64 q₁ + q64 q₂
  | .goto _ => 1
  | .halt => 1

def q47 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    [Fintype σ] (k : K) : Turing.TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push k' f q =>
      letI := Classical.decEq (Γ k)
      (if hk : k' = k then Finset.univ.image (fun v => hk ▸ f v) else ∅) ∪ q47 k q
  | .peek _ _ q => q47 k q
  | .pop _ _ q => q47 k q
  | .load _ q => q47 k q
  | .branch _ q₁ q₂ =>
      letI := Classical.decEq (Γ k)
      q47 k q₁ ∪ q47 k q₂
  | .goto _ => ∅
  | .halt => ∅

def eK (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.K ≃ Fin (@Fintype.card h.tm.K h.tm.kFin) :=
  @Fintype.equivFin h.tm.K h.tm.kFin

def eΛ (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.Λ ≃ Fin (@Fintype.card h.tm.Λ h.tm.ΛFin) :=
  @Fintype.equivFin h.tm.Λ h.tm.ΛFin

def eσ (h : Turing.TM2ComputableAux Bool Bool) :
    h.tm.σ ≃ Fin (@Fintype.card h.tm.σ h.tm.σFin) :=
  @Fintype.equivFin h.tm.σ h.tm.σFin

def q72 (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) :
    Finset (h.tm.Γ k) :=
  letI := h.tm.kDecidableEq
  letI := h.tm.ΛFin
  letI := h.tm.σFin
  letI := Classical.decEq (h.tm.Γ k)
  (if hk0 : h.tm.k₀ = k then
    {hk0 ▸ h.inputAlphabet.invFun false, hk0 ▸ h.inputAlphabet.invFun true}
   else ∅) ∪
  (if hk1 : h.tm.k₁ = k then
    {hk1 ▸ h.outputAlphabet.invFun false, hk1 ▸ h.outputAlphabet.invFun true}
   else ∅) ∪
  Finset.univ.biUnion (fun l : h.tm.Λ => q47 k (h.tm.m l))

lemma q23 (h : Turing.TM2ComputableAux Bool Bool) (b : Bool) :
    h.inputAlphabet.invFun b ∈ q72 h h.tm.k₀ := by
  classical
  unfold q72
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  rw [dif_pos rfl]
  cases b <;> simp

lemma q14 (h : Turing.TM2ComputableAux Bool Bool) (b : Bool) :
    h.outputAlphabet.invFun b ∈ q72 h h.tm.k₁ := by
  classical
  unfold q72
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  rw [dif_pos rfl]
  cases b <;> simp

lemma q1 (h : Turing.TM2ComputableAux Bool Bool)
    (l : h.tm.Λ) (k : h.tm.K) :
    @q47 h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin k (h.tm.m l) ⊆
      q72 h k := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.ΛFin
  let _ := h.tm.σFin
  intro x hx
  unfold q72
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩

lemma q11 (h : Turing.TM2ComputableAux Bool Bool)
    {k' : h.tm.K} {f : h.tm.σ → h.tm.Γ k'} {q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ}
    (hsub : ∀ k, @q47 h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin
      k (.push k' f q) ⊆ q72 h k)
    (v : h.tm.σ) : f v ∈ q72 h k' := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.σFin
  apply hsub k'
  unfold q47
  refine Finset.mem_union_left _ ?_
  rw [dif_pos rfl]
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

def eSym (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) :
    {x : h.tm.Γ k // x ∈ q72 h k} ≃ Fin (q72 h k).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (q72 h k))

def q73 (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) (x : h.tm.Γ k) : ℕ :=
  letI := Classical.dec (x ∈ q72 h k)
  if hx : x ∈ q72 h k then (eSym h k ⟨x, hx⟩).val else 0

def q74 (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K) : ℕ → Option (h.tm.Γ k)
  | 0 => none
  | m + 1 => if hm : m < (q72 h k).card then some ((eSym h k).symm ⟨m, hm⟩).val else none

lemma q53 (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K} {x : h.tm.Γ k}
    (hx : x ∈ q72 h k) : q73 h k x < (q72 h k).card := by
  unfold q73
  rw [dif_pos hx]
  exact (eSym h k ⟨x, hx⟩).isLt

lemma q48 (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K} {x y : h.tm.Γ k}
    (hx : x ∈ q72 h k) (hy : y ∈ q72 h k) (heq : q73 h k x = q73 h k y) :
    x = y := by
  unfold q73 at heq
  rw [dif_pos hx, dif_pos hy] at heq
  have hfin : eSym h k ⟨x, hx⟩ = eSym h k ⟨y, hy⟩ := Fin.ext heq
  have hsub : (⟨x, hx⟩ : {z // z ∈ q72 h k}) = ⟨y, hy⟩ := (eSym h k).injective hfin
  exact congrArg Subtype.val hsub

lemma q28 (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K}
    {s : List (h.tm.Γ k)} (hs : ∀ x ∈ s, x ∈ q72 h k) :
    q74 h k (q58 (s.map (q73 h k))) = s.head? := by
  cases s with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ q72 h k := hs x List.mem_cons_self
    simp only [List.map_cons, q58, List.head?_cons, q74]
    have hlt : q73 h k x < (q72 h k).card := q53 h hx
    rw [dif_pos hlt]
    congr 1
    have hval : q73 h k x = (eSym h k ⟨x, hx⟩).val := by
      unfold q73; rw [dif_pos hx]
    have hfin : (⟨q73 h k x, hlt⟩ : Fin (q72 h k).card) = eSym h k ⟨x, hx⟩ :=
      Fin.ext hval
    rw [hfin, Equiv.symm_apply_apply]

lemma q40 (h : Turing.TM2ComputableAux Bool Bool) {k : h.tm.K}
    {s : List (h.tm.Γ k)} (hs : ∀ x ∈ s, x ∈ q72 h k) :
    q58 (s.map (q73 h k)) < (q72 h k).card + 1 := by
  cases s with
  | nil => simp [q58]
  | cons x xs =>
    have hx : x ∈ q72 h k := hs x List.mem_cons_self
    simp only [List.map_cons, q58, List.head?_cons]
    exact Nat.succ_lt_succ (q53 h hx)

def q54 (h : Turing.TM2ComputableAux Bool Bool) (S : ∀ k : h.tm.K, List (h.tm.Γ k)) : Prop :=
  ∀ k x, x ∈ S k → x ∈ q72 h k

def q69 (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) : List (List ℕ) :=
  List.ofFn fun i : Fin (@Fintype.card h.tm.K h.tm.kFin) =>
    (S ((eK h).symm i)).map (q73 h ((eK h).symm i))

lemma q29? (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) :
    (q69 h S)[(eK h k).val]? = some ((S k).map (q73 h k)) := by
  unfold q69
  rw [List.getElem?_ofFn]
  simp only [(eK h k).isLt, ↓reduceDIte, Fin.eta]
  have hkk : (eK h).symm (eK h k) = k := Equiv.symm_apply_apply _ _
  revert hkk
  generalize (eK h).symm (eK h k) = k'
  rintro rfl
  rfl

lemma q38 (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) :
    (q69 h S).getD (eK h k).val [] = (S k).map (q73 h k) := by
  rw [List.getD_eq_getElem?_getD, q29?]
  rfl

lemma q32 (h : Turing.TM2ComputableAux Bool Bool)
    (S : ∀ k : h.tm.K, List (h.tm.Γ k)) (k : h.tm.K) (l : List (h.tm.Γ k)) :
    q69 h (@Function.update _ _ h.tm.kDecidableEq S k l) =
      (q69 h S).set (eK h k).val (l.map (q73 h k)) := by
  let _ := h.tm.kDecidableEq
  apply List.ext_getElem
  · simp [q69]
  · intro i hi1 hi2
    simp only [q69, List.length_ofFn] at hi1
    simp only [q69, List.getElem_ofFn, List.getElem_set]
    by_cases heq : (eK h k).val = i
    · have hk : (eK h).symm ⟨i, hi1⟩ = k := by
        have hfin : (⟨i, hi1⟩ : Fin (@Fintype.card h.tm.K h.tm.kFin)) = eK h k := Fin.ext heq.symm
        rw [hfin, Equiv.symm_apply_apply]
      rw [if_pos heq]
      revert hk
      generalize (eK h).symm ⟨i, hi1⟩ = k'
      rintro rfl
      simp [Function.update_self]
    · have hk : (eK h).symm ⟨i, hi1⟩ ≠ k := by
        intro hEq
        apply heq
        have := congrArg (fun x => (eK h x).val) hEq
        simp at this
        exact this.symm
      rw [if_neg heq, Function.update_of_ne hk]

def q65 (h : Turing.TM2ComputableAux Bool Bool) (g : h.tm.σ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (@Fintype.card h.tm.σ h.tm.σFin) => g ((eσ h).symm i)

lemma q35 (h : Turing.TM2ComputableAux Bool Bool) (g : h.tm.σ → ℕ) (v : h.tm.σ) :
    (q65 h g).getD (eσ h v).val 0 = g v := by
  rw [List.getD_eq_getElem?_getD, q65, List.getElem?_ofFn]
  simp only [(eσ h v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, Option.getD_some]

def q55 (s g : ℕ) : ℕ := (max s (g + 1)) ^ 2

lemma q5 {s g a b : ℕ} (ha : a < s) (hb : b < g + 1) :
    Nat.pair a b < q55 s g := by
  unfold Nat.pair q55
  set m := max s (g + 1)
  have ham : a + 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le ha (le_max_left _ _))
  have hbm : b + 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le hb (le_max_right _ _))
  split_ifs with h
  · nlinarith
  · nlinarith

def q56 (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K)
    (f : h.tm.σ → Option (h.tm.Γ k) → h.tm.σ) : List ℕ :=
  let s := @Fintype.card h.tm.σ h.tm.σFin
  let g := (q72 h k).card
  List.ofFn fun i : Fin (q55 s g) =>
    let p := Nat.unpair i.val
    if hv : p.1 < s then (eσ h (f ((eσ h).symm ⟨p.1, hv⟩) (q74 h k p.2))).val else 0

lemma q33 (h : Turing.TM2ComputableAux Bool Bool) (k : h.tm.K)
    (f : h.tm.σ → Option (h.tm.Γ k) → h.tm.σ) (v : h.tm.σ) {c : ℕ}
    (hc : c < (q72 h k).card + 1) :
    (q56 h k f).getD (Nat.pair (eσ h v).val c) 0 =
      (eσ h (f v (q74 h k c))).val := by
  rw [List.getD_eq_getElem?_getD, q56, List.getElem?_ofFn]
  have hlt : Nat.pair (eσ h v).val c < q55 (@Fintype.card h.tm.σ h.tm.σFin) (q72 h k).card :=
    q5 (eσ h v).isLt hc
  rw [dif_pos hlt]
  simp only [Nat.unpair_pair, (eσ h v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
    Option.getD_some]

def q41 (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) : ℕ :=
  (Finset.range m).sum fun j =>
    if hj : j < @Fintype.card h.tm.Λ h.tm.ΛFin then
      q64 (h.tm.m ((eΛ h).symm ⟨j, hj⟩))
    else 0

def q70 (h : Turing.TM2ComputableAux Bool Bool) (l : h.tm.Λ) : ℕ :=
  q41 h (eΛ h l).val

def q75 (h : Turing.TM2ComputableAux Bool Bool) (c : h.tm.Cfg) : q71 :=
  ((c.l.map (q70 h), (eσ h c.var).val), q69 h c.stk)

def q42 (h : Turing.TM2ComputableAux Bool Bool) (base : ℕ) :
    Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ → List Instr
  | .push k f q =>
      (((0, (eK h k).val), base + 1), q65 h (fun v => q73 h k (f v))) ::
        q42 h (base + 1) q
  | .peek k f q =>
      (((1, (eK h k).val), base + 1), q56 h k f) ::
        q42 h (base + 1) q
  | .pop k f q =>
      (((2, (eK h k).val), base + 1), q56 h k f) ::
        q42 h (base + 1) q
  | .load f q =>
      (((3, 0), base + 1), q65 h (fun v => (eσ h (f v)).val)) ::
        q42 h (base + 1) q
  | .branch f q₁ q₂ =>
      (((4, base + 1), base + 1 + q64 q₁),
        q65 h (fun v => if f v then 1 else 0)) ::
        (q42 h (base + 1) q₁ ++ q42 h (base + 1 + q64 q₁) q₂)
  | .goto f =>
      [(((5, 0), 0), q65 h (fun v => q70 h (f v)))]
  | .halt =>
      [(((6, 0), 0), [])]

lemma q12 (h : Turing.TM2ComputableAux Bool Bool) (base : ℕ)
    (q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ) :
    (q42 h base q).length = q64 q := by
  induction q generalizing base with
  | push _ _ _ ih => simp [q42, q64, ih]; omega
  | peek _ _ _ ih => simp [q42, q64, ih]; omega
  | pop _ _ _ ih => simp [q42, q64, ih]; omega
  | load _ _ ih => simp [q42, q64, ih]; omega
  | branch _ _ _ ih1 ih2 => simp [q42, q64, ih1, ih2]; omega
  | goto _ => rfl
  | halt => rfl

def q15 (h : Turing.TM2ComputableAux Bool Bool) : ℕ → List Instr
  | 0 => []
  | m + 1 =>
      q15 h m ++
        if hm : m < @Fintype.card h.tm.Λ h.tm.ΛFin then
          q42 h (q41 h m) (h.tm.m ((eΛ h).symm ⟨m, hm⟩))
        else []

def q43 (h : Turing.TM2ComputableAux Bool Bool) : List Instr :=
  q15 h (@Fintype.card h.tm.Λ h.tm.ΛFin)

lemma q2 (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) :
    (q15 h m).length = q41 h m := by
  induction m with
  | zero => simp [q15, q41]
  | succ m ih =>
    simp only [q15, List.length_append, ih, q41, Finset.sum_range_succ]
    split_ifs with hm
    · rw [q12]
    · simp

def q66 (prog : List Instr) (base : ℕ) (slice : List Instr) : Prop :=
  ∀ j < slice.length, prog[base + j]? = slice[j]?

lemma q36 {prog : List Instr} {base : ℕ} {x : Instr} {xs : List Instr}
    (hs : q66 prog base (x :: xs)) : prog[base]? = some x := by
  have := hs 0 (by simp)
  simpa using this

lemma q37 {prog : List Instr} {base : ℕ} {x : Instr} {xs : List Instr}
    (hs : q66 prog base (x :: xs)) : q66 prog (base + 1) xs := by
  intro j hj
  have := hs (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

lemma q7 {prog : List Instr} {base : ℕ} {xs ys : List Instr}
    (hs : q66 prog base (xs ++ ys)) : q66 prog base xs := by
  intro j hj
  have := hs j (by simp; omega)
  rwa [List.getElem?_append_left hj] at this

lemma q6 {prog : List Instr} {base : ℕ} {xs ys : List Instr}
    (hs : q66 prog base (xs ++ ys)) : q66 prog (base + xs.length) ys := by
  intro j hj
  have := hs (xs.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this

lemma q30 {p1 p2 : List Instr} {base : ℕ} {slice : List Instr}
    (hb : base + slice.length ≤ p1.length) (hs : q66 p1 base slice) :
    q66 (p1 ++ p2) base slice := by
  intro j hj
  rw [List.getElem?_append_left (by omega)]
  exact hs j hj

lemma q0 (h : Turing.TM2ComputableAux Bool Bool) (m : ℕ) :
    ∀ k < m, ∀ (hk : k < @Fintype.card h.tm.Λ h.tm.ΛFin),
      q66 (q15 h m) (q41 h k)
        (q42 h (q41 h k) (h.tm.m ((eΛ h).symm ⟨k, hk⟩))) ∧
      q41 h k + q64 (h.tm.m ((eΛ h).symm ⟨k, hk⟩)) ≤ (q15 h m).length := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hkm hk
    by_cases hkeq : k = m
    · subst hkeq
      constructor
      · intro j hj
        unfold q15
        rw [dif_pos hk]
        rw [← q2 h k]
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · rw [q2]
        unfold q41
        rw [Finset.sum_range_succ, dif_pos hk]
    · have hklt : k < m := by omega
      obtain ⟨hslice, hle⟩ := ih k hklt hk
      constructor
      · unfold q15
        apply q30
        · rw [q12]; exact hle
        · exact hslice
      · refine hle.trans ?_
        simp [q15]

lemma q8 (h : Turing.TM2ComputableAux Bool Bool) (l : h.tm.Λ) :
    q66 (q43 h) (q70 h l) (q42 h (q70 h l) (h.tm.m l)) := by
  have hlt := (eΛ h l).isLt
  have ⟨hs, _⟩ := q0 h (@Fintype.card h.tm.Λ h.tm.ΛFin) (eΛ h l).val hlt hlt
  simpa [q43, q70] using hs

lemma q44 (h : Turing.TM2ComputableAux Bool Bool)
    (q : Turing.TM2.Stmt h.tm.Γ h.tm.Λ h.tm.σ) :
    ∀ (base : ℕ) (v : h.tm.σ) (S : ∀ k : h.tm.K, List (h.tm.Γ k)),
      q66 (q43 h) base (q42 h base q) →
      (∀ k, @q47 h.tm.K h.tm.kDecidableEq h.tm.Γ h.tm.Λ h.tm.σ h.tm.σFin k q ⊆ q72 h k) →
      q54 h S →
      q54 h (@Turing.TM2.stepAux _ _ _ _ h.tm.kDecidableEq q v S).stk ∧
      ∃ t ≤ q64 q,
        (q52 (q43 h))^[t] ((some base, (eσ h v).val), q69 h S) =
          q75 h (@Turing.TM2.stepAux _ _ _ _ h.tm.kDecidableEq q v S) := by
  classical
  let _ := h.tm.kDecidableEq
  let _ := h.tm.σFin
  induction q with
  | push k f q ih =>
    intro base v S hslice hpush hval
    have hfv : f v ∈ q72 h k := q11 h hpush v
    have hpush' : ∀ k', q47 k' q ⊆ q72 h k' := by
      intro k' x hx
      apply hpush k'
      exact Finset.mem_union_right _ hx
    have hval' : q54 h (Function.update S k (f v :: S k)) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hfv
        · exact hval k' x hx'
      · rw [Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hhead : (q43 h)[base]? =
        some (((0, (eK h k).val), base + 1), q65 h (fun w => q73 h k (f w))) :=
      q36 hslice
    have htail : q66 (q43 h) (base + 1) (q42 h (base + 1) q) :=
      q37 hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) v (Function.update S k (f v :: S k)) htail hpush' hval'
    refine ⟨hval_out, t + 1, by simp [q64]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
        ((some (base + 1), (eσ h v).val), q69 h (Function.update S k (f v :: S k))) := by
      simp only [q52, hhead, q51, q59, q35, q38, ↓reduceIte]
      rw [q32, List.map_cons]
    rw [hstep]
    exact hrun
  | peek k f q ih =>
    intro base v S hslice hpush hval
    have hhead : (q43 h)[base]? =
        some (((1, (eK h k).val), base + 1), q56 h k f) :=
      q36 hslice
    have htail : q66 (q43 h) (base + 1) (q42 h (base + 1) q) :=
      q37 hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) (f v (S k).head?) S htail hpush hval
    refine ⟨hval_out, t + 1, by simp [q64]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
        ((some (base + 1), (eσ h (f v (S k).head?)).val), q69 h S) := by
      simp only [q52, hhead, q51, q60, q38,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [q33 h k f v (q40 h (hval k)), q28 h (hval k)]
    rw [hstep]
    exact hrun
  | pop k f q ih =>
    intro base v S hslice hpush hval
    have hval' : q54 h (Function.update S k (S k).tail) := by
      intro k' x hx
      by_cases hk : k' = k
      · subst hk
        rw [Function.update_self] at hx
        exact hval k' x (List.mem_of_mem_tail hx)
      · rw [Function.update_of_ne hk] at hx
        exact hval k' x hx
    have hhead : (q43 h)[base]? =
        some (((2, (eK h k).val), base + 1), q56 h k f) :=
      q36 hslice
    have htail : q66 (q43 h) (base + 1) (q42 h (base + 1) q) :=
      q37 hslice
    obtain ⟨hval_out, t, ht, hrun⟩ :=
      ih (base + 1) (f v (S k).head?) (Function.update S k (S k).tail) htail hpush hval'
    refine ⟨hval_out, t + 1, by simp [q64]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
        ((some (base + 1), (eσ h (f v (S k).head?)).val),
          q69 h (Function.update S k (S k).tail)) := by
      simp only [q52, hhead, q51, q67, q38,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [q33 h k f v (q40 h (hval k)), q28 h (hval k),
        q32, List.map_tail]
    rw [hstep]
    exact hrun
  | load f q ih =>
    intro base v S hslice hpush hval
    have hhead : (q43 h)[base]? =
        some (((3, 0), base + 1), q65 h (fun w => (eσ h (f w)).val)) :=
      q36 hslice
    have htail : q66 (q43 h) (base + 1) (q42 h (base + 1) q) :=
      q37 hslice
    obtain ⟨hval_out, t, ht, hrun⟩ := ih (base + 1) (f v) S htail hpush hval
    refine ⟨hval_out, t + 1, by simp [q64]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
        ((some (base + 1), (eσ h (f v)).val), q69 h S) := by
      simp only [q52, hhead, q51, q61, q35,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte]
    rw [hstep]
    exact hrun
  | branch f q₁ q₂ ih1 ih2 =>
    intro base v S hslice hpush hval
    have hpush1 : ∀ k, q47 k q₁ ⊆ q72 h k := fun k x hx =>
      hpush k (Finset.mem_union_left _ hx)
    have hpush2 : ∀ k, q47 k q₂ ⊆ q72 h k := fun k x hx =>
      hpush k (Finset.mem_union_right _ hx)
    have hhead : (q43 h)[base]? =
        some (((4, base + 1), base + 1 + q64 q₁),
          q65 h (fun w => if f w then 1 else 0)) :=
      q36 hslice
    have htail := q37 hslice
    have hsl1 : q66 (q43 h) (base + 1) (q42 h (base + 1) q₁) :=
      q7 htail
    have hsl2 : q66 (q43 h) (base + 1 + q64 q₁)
        (q42 h (base + 1 + q64 q₁) q₂) := by
      simpa [q12] using q6 htail
    cases hfv : f v
    · obtain ⟨hval_out, t, ht, hrun⟩ := ih2 (base + 1 + q64 q₁) v S hsl2 hpush2 hval
      refine ⟨by simpa [Turing.TM2.stepAux, hfv] using hval_out, t + 1, by simp [q64]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
          ((some (base + 1 + q64 q₁), (eσ h v).val), q69 h S) := by
        simp only [q52, hhead, q51, q46, q35, hfv,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
          Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      simpa [Turing.TM2.stepAux, hfv] using hrun
    · obtain ⟨hval_out, t, ht, hrun⟩ := ih1 (base + 1) v S hsl1 hpush1 hval
      refine ⟨by simpa [Turing.TM2.stepAux, hfv] using hval_out, t + 1, by simp [q64]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : q52 (q43 h) ((some base, (eσ h v).val), q69 h S) =
          ((some (base + 1), (eσ h v).val), q69 h S) := by
        simp only [q52, hhead, q51, q46, q35, hfv,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [hstep]
      simpa [Turing.TM2.stepAux, hfv] using hrun
  | goto f =>
    intro base v S hslice _ hval
    have hhead : (q43 h)[base]? =
        some (((5, 0), 0), q65 h (fun w => q70 h (f w))) :=
      q36 hslice
    refine ⟨hval, 1, by simp [q64], ?_⟩
    simp only [q52, hhead, q51, q62, q35, q75, Turing.TM2.stepAux,
      Function.iterate_one, Option.map_some,
      show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
  | halt =>
    intro base v S hslice _ hval
    have hhead : (q43 h)[base]? = some (((6, 0), 0), []) := q36 hslice
    refine ⟨hval, 1, by simp [q64], ?_⟩
    simp [q52, hhead, q51, q63, q75, Turing.TM2.stepAux]

def q45 (h : Turing.TM2ComputableAux Bool Bool) : ℕ :=
  letI := h.tm.ΛFin
  Finset.univ.sup fun l : h.tm.Λ => q64 (h.tm.m l)

lemma q4 {α : Type*} (f : α → Option α) (k : ℕ) :
    (flip bind f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma q57 (h : Turing.TM2ComputableAux Bool Bool) (steps : ℕ) :
    ∀ (c0 c1 : h.tm.Cfg),
      q54 h c0.stk →
      (flip bind h.tm.step)^[steps] (some c0) = some c1 →
      q54 h c1.stk ∧
      ∃ t ≤ q45 h * steps,
        (q52 (q43 h))^[t] (q75 h c0) = q75 h c1 := by
  induction steps with
  | zero =>
    intro c0 c1 hval heq
    have hc : c0 = c1 := Option.some.inj heq
    subst hc
    exact ⟨hval, 0, by simp, rfl⟩
  | succ k ih =>
    intro c0 c1 hval heq
    rw [Function.iterate_succ_apply] at heq
    have hstep_some : ∃ c', h.tm.step c0 = some c' := by
      cases hs : h.tm.step c0 with
      | none =>
        change (flip bind h.tm.step)^[k] (h.tm.step c0) = some c1 at heq
        rw [hs, q4] at heq
        cases heq
      | some c' => exact ⟨c', rfl⟩
    obtain ⟨c', hc'⟩ := hstep_some
    change (flip bind h.tm.step)^[k] (h.tm.step c0) = some c1 at heq
    rw [hc'] at heq
    rcases c0 with ⟨lopt, v, S⟩
    cases lopt with
    | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hc'
    | some l =>
      simp only [Turing.FinTM2.step, Turing.TM2.step] at hc'
      have hc'_eq : Turing.TM2.stepAux (h.tm.m l) v S = c' := Option.some.inj hc'
      have h1 := q44 h (h.tm.m l) (q70 h l) v S
        (q8 h l)
        (fun k' => q1 h l k')
        hval
      rw [hc'_eq] at h1
      obtain ⟨hval', t1, ht1, hrun1⟩ := h1
      obtain ⟨hval1, t2, ht2, hrun2⟩ := ih c' c1 hval' heq
      have hsize : q64 (h.tm.m l) ≤ q45 h := by
        let _ := h.tm.ΛFin
        exact Finset.le_sup (f := fun l : h.tm.Λ => q64 (h.tm.m l)) (Finset.mem_univ l)
      refine ⟨hval1, t2 + t1, ?_, ?_⟩
      · calc t2 + t1
            ≤ q45 h * k + q45 h := Nat.add_le_add ht2 (ht1.trans hsize)
          _ = q45 h * (k + 1) := by ring
      · rw [Function.iterate_add_apply]
        change (q52 (q43 h))^[t2]
          ((q52 (q43 h))^[t1] ((some (q70 h l), (eσ h v).val), q69 h S)) =
          q75 h c1
        rw [hrun1, hrun2]

lemma q24 (prog : List Instr) (v : ℕ) (stks : List (List ℕ)) (d : ℕ) :
    (q52 prog)^[d] ((none, v), stks) = ((none, v), stks) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    simpa [q52] using ih

lemma q49 (D : ℕ) (p : Polynomial ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, D * p.eval (n * n + n + 1) ≤ B * (n + 2) ^ B := by
  let S := p.sum fun _ a => a
  let d := p.natDegree
  refine ⟨max (D * S) (2 * d), fun n => ?_⟩
  set B := max (D * S) (2 * d)
  set x := n * n + n + 1
  have hx1 : 1 ≤ x := by omega
  have hxn : x ≤ (n + 2) ^ 2 := by dsimp [x]; nlinarith
  have heval : p.eval x ≤ S * x ^ d := by
    rw [Polynomial.eval_eq_sum]
    calc p.sum (fun e a => a * x ^ e)
        ≤ p.sum (fun _ a => a * x ^ d) := by
          apply Finset.sum_le_sum
          intro e he
          have hed : e ≤ d := Polynomial.le_natDegree_of_mem_supp e he
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 hed)
      _ = S * x ^ d := by
          simp only [S, Polynomial.sum, ← Finset.sum_mul]
  have hpow1 : x ^ d ≤ (n + 2) ^ (2 * d) := by
    calc x ^ d ≤ ((n + 2) ^ 2) ^ d := Nat.pow_le_pow_left hxn d
      _ = (n + 2) ^ (2 * d) := by rw [← pow_mul]
  have hpow2 : (n + 2) ^ (2 * d) ≤ (n + 2) ^ B :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hDS : D * S ≤ B := le_max_left _ _
  calc D * p.eval x
      ≤ D * (S * x ^ d) := Nat.mul_le_mul_left D heval
    _ = (D * S) * x ^ d := by ring
    _ ≤ B * (n + 2) ^ B := Nat.mul_le_mul hDS (hpow1.trans hpow2)

lemma q25 (h : Turing.TM2ComputableAux Bool Bool) (l : List (h.tm.Γ h.tm.k₀)) :
    q69 h (Turing.initList h.tm l).stk =
      (List.replicate (@Fintype.card h.tm.K h.tm.kFin) []).set (eK h h.tm.k₀).val
        (l.map (q73 h h.tm.k₀)) := by
  apply List.ext_getElem
  · simp [q69]
  · intro i hi1 hi2
    simp only [q69, List.length_ofFn] at hi1
    simp only [q69, List.getElem_ofFn, List.getElem_set, List.getElem_replicate]
    by_cases heq : (eK h h.tm.k₀).val = i
    · have hk : (eK h).symm ⟨i, hi1⟩ = h.tm.k₀ := by
        have hfin : (⟨i, hi1⟩ : Fin (@Fintype.card h.tm.K h.tm.kFin)) = eK h h.tm.k₀ :=
          Fin.ext heq.symm
        rw [hfin, Equiv.symm_apply_apply]
      rw [if_pos heq]
      revert hk
      generalize (eK h).symm ⟨i, hi1⟩ = k'
      rintro rfl
      simp [Turing.initList]
    · have hk : (eK h).symm ⟨i, hi1⟩ ≠ h.tm.k₀ := by
        intro hEq
        apply heq
        have := congrArg (fun x => (eK h x).val) hEq
        simp at this
        exact this.symm
      rw [if_neg heq]
      simp [Turing.initList, hk]

lemma q13 (h : Turing.TM2ComputableAux Bool Bool) (bs : List Bool) :
    q54 h (Turing.initList h.tm (bs.map h.inputAlphabet.invFun)).stk := by
  intro k x hx
  unfold Turing.initList at hx
  dsimp only at hx
  split_ifs at hx with hk
  · subst hk
    change x ∈ bs.map h.inputAlphabet.invFun at hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    exact q23 h b
  · cases hx

lemma compile_polytime {f : Graph → Bool}
    (h : Turing.TM2ComputableInPolyTime Graph.encode (fun b : Bool => [b]) f) :
    ∃ M : FlatMachine, ∀ n : ℕ, runFlat M n = f (edgeless n) := by
  let hA := h.toTM2ComputableAux
  obtain ⟨B, hB⟩ := q49 (q45 hA) h.time
  let inpF := q73 hA hA.tm.k₀ (hA.inputAlphabet.invFun false)
  let inpT := q73 hA hA.tm.k₀ (hA.inputAlphabet.invFun true)
  let outT := q73 hA hA.tm.k₁ (hA.outputAlphabet.invFun true)
  let M : FlatMachine :=
    (q43 hA,
      (@Fintype.card hA.tm.K hA.tm.kFin,
       (eK hA hA.tm.k₀).val,
       (eK hA hA.tm.k₁).val,
       q70 hA hA.tm.main,
       (eσ hA hA.tm.initialState).val,
       inpF, inpT, outT, B))
  refine ⟨M, fun n => ?_⟩
  have hout := h.outputsFun (edgeless n)
  have hlen : (Graph.encode (edgeless n)).length = n * n + n + 1 := q3 n
  have hsteps_le : hout.steps ≤ h.time.eval (n * n + n + 1) := by
    rw [← hlen]; exact hout.steps_le_m
  have hsim := q57 hA hout.steps
    (Turing.initList hA.tm (List.map hA.inputAlphabet.invFun (Graph.encode (edgeless n))))
    (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))
    (q13 hA (Graph.encode (edgeless n)))
    hout.evals_in_steps
  obtain ⟨_, t, ht_le, hrun_t⟩ := hsim
  have ht_le_T : t ≤ B * (n + 2) ^ B := by
    calc t ≤ q45 hA * hout.steps := ht_le
      _ ≤ q45 hA * h.time.eval (n * n + n + 1) := Nat.mul_le_mul_left _ hsteps_le
      _ ≤ B * (n + 2) ^ B := hB n
  have hinit_eq :
      q75 hA (Turing.initList hA.tm
        (List.map hA.inputAlphabet.invFun (Graph.encode (edgeless n)))) =
      ((some (q70 hA hA.tm.main), (eσ hA hA.tm.initialState).val),
        (q39 (@Fintype.card hA.tm.K hA.tm.kFin) ([] : List ℕ)).set
          (eK hA hA.tm.k₀).val
          (q39 n inpT ++ q39 (n * n + 1) inpF)) := by
    unfold q75
    refine Prod.ext rfl ?_
    rw [q25, q31, q31, q31]
    congr 1
    rw [q26, List.map_append, List.map_append, List.map_replicate, List.map_replicate,
      List.map_replicate, List.map_replicate]
    rfl
  have hfinal_eq :
      (q52 (q43 hA))^[B * (n + 2) ^ B]
        ((some (q70 hA hA.tm.main), (eσ hA hA.tm.initialState).val),
          (q39 (@Fintype.card hA.tm.K hA.tm.kFin) ([] : List ℕ)).set
            (eK hA hA.tm.k₀).val
            (q39 n inpT ++ q39 (n * n + 1) inpF)) =
      q75 hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)])) := by
    rw [← hinit_eq]
    have hsplit : B * (n + 2) ^ B = (B * (n + 2) ^ B - t) + t := (Nat.sub_add_cancel ht_le_T).symm
    rw [hsplit, Function.iterate_add_apply, hrun_t]
    exact q24 (q43 hA) _ _ _
  have hstk_out :
      (q75 hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))).2[(eK hA hA.tm.k₁).val]? =
      some [q73 hA hA.tm.k₁ (hA.outputAlphabet.invFun (f (edgeless n)))] := by
    unfold q75
    dsimp only
    rw [q29?]
    simp [Turing.haltList]
  have hpc_out :
      (q75 hA (Turing.haltList hA.tm (List.map hA.outputAlphabet.invFun [f (edgeless n)]))).1.1 =
      none := rfl
  unfold runFlat
  dsimp only [M]
  rw [hfinal_eq, hpc_out, hstk_out]
  cases hfn : f (edgeless n)
  · simp only [decide_eq_false_iff_not, not_and, true_implies]
    intro heq
    have h1 : q73 hA hA.tm.k₁ (hA.outputAlphabet.invFun false) =
        q73 hA hA.tm.k₁ (hA.outputAlphabet.invFun true) := by
      have := Option.some.inj heq
      exact (List.cons.inj this).1
    have h2 : hA.outputAlphabet.invFun false = hA.outputAlphabet.invFun true :=
      q48 hA (q14 hA false) (q14 hA true) h1
    have h3 : false = true := hA.outputAlphabet.symm.injective h2
    exact Bool.false_ne_true h3
  · simp [outT]

end Compile

end OMA_Disproof_MSO_Card

/-! ### Section 4: Main disproof -/

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates.main) := by
  intro hmain
  obtain ⟨f, ⟨hTM⟩, hspec⟩ :=
    hmain OMA_Disproof_MSO_Card.diagSet OMA_Disproof_MSO_Card.diagSet_computable
      0 OMA_Disproof_MSO_Card.cardAllFormula OMA_Disproof_MSO_Card.cardAllFormula_closed
  obtain ⟨M, hM⟩ := OMA_Disproof_MSO_Card.compile_polytime hTM
  let n0 : ℕ := Encodable.encode M
  have h1 : f (OMA_Disproof_MSO_Card.edgeless n0) = true ↔ n0 ∈ OMA_Disproof_MSO_Card.diagSet := by
    have hs := hspec (OMA_Disproof_MSO_Card.edgeless n0)
      (OMA_Disproof_MSO_Card.edgeless_treewidthLE_zero n0)
    rw [OMA_Disproof_MSO_Card.models_cardAllFormula] at hs
    exact hs
  have h2 : OMA_Disproof_MSO_Card.diagBool n0 = !(OMA_Disproof_MSO_Card.runFlat M n0) := by
    unfold OMA_Disproof_MSO_Card.diagBool
    rw [show Encodable.decode (α := OMA_Disproof_MSO_Card.FlatMachine) n0 = some M from
      Encodable.encodek M]
  have h3 : OMA_Disproof_MSO_Card.runFlat M n0 = f (OMA_Disproof_MSO_Card.edgeless n0) := hM n0
  change f (OMA_Disproof_MSO_Card.edgeless n0) = true ↔
    OMA_Disproof_MSO_Card.diagBool n0 = true at h1
  rw [h2, h3] at h1
  cases hf : f (OMA_Disproof_MSO_Card.edgeless n0) <;> simp [hf] at h1
