import OMAReductions.R_BusyBeaver_BB_4_R2_H1_R1_H4_R1

namespace OMA.BB4H1

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h

-- ============================================================
-- FAR (Finite Automata Reduction) certificate verifier
-- ============================================================

inductive CanStop (tb : Table) : Position → Prop
  | missing {c} : tb.get c.state c.head = none → CanStop tb c
  | move {c m} : tb.get c.state c.head = some m → CanStop tb (c.move m) → CanStop tb c

theorem canStop_flip {tb : Table} {c : Position} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [Position.flip, Table.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get c.state c.head = some m.flip
      simp [Table.get_flip, h]
    · rwa [← flip_move]

theorem cannot_stop_run {M : Machine4} {tb : Table}
    (hm : Matches M tb) (c : Position) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get c.state c.head with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [multi_succ_front, step_move hm c m h, Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : Symbol) (xs : List Symbol) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List Symbol) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate) := Option (State × Fin cert.dfa.size)

def nodeId (cert : Certificate) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edgeRow (cert : Certificate) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def Certificate.edge (cert : Certificate) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

theorem edge_none (cert : Certificate) (a : Symbol) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId, hne]

def Certificate.onBlank (cert : Certificate) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (val : ℕ) : Certificate :=
  let extra := val / 2 % 16
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 32 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 32 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

def checkBlank (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (nodeId cert q) || cert.onBlank q
      else true

def checkAt (tb : Table) (cert : Certificate) (q : State) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  let pRow := cert.edgeRow p a
  match tb.get q a with
  | none => pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow := cert.edgeRow (some (m.state, l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow := cert.edgeRow s m.write
              (nodes cert).all fun t => !swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state, cert.dfa.next m.write l)))

def checkMachine (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

inductive Reads (cert : Certificate) : Node cert → ListBlank Symbol → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : Certificate} {p q : Node cert} {a : Symbol} {xs : ListBlank Symbol}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : Certificate} {p : Node cert} {xs : ListBlank Symbol} {a : Symbol}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, by simp [edge_none], .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem no_read_blank {cert : Certificate} (hb : checkBlank cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : Node cert} {t : ListBlank Symbol} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := allNodes hclosure p
      simp only [hp, if_true] at ht
      have hn := allNodes ht q
      have he0 : (cert.edgeRow p 0).testBit (nodeId cert q) = true := he
      simp [he0] at hn
      exact ih rfl hn
  exact fun hr => each hr rfl hstart

theorem reads_of_canStop {tb : Table} {cert : Certificate} (hchk : checkMachine tb cert = true)
    {c : Position} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    exact Reads.push (show cert.edge (some (c.state, cert.dfa.read c.ls)) c.head none = true from h) (.done _)
  | @move c m hh _ ih =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd, Certificate.edge] using h
      refine Reads.push hstep ?_
      simpa [Position.move, hd, TapeDFA.read_push, symHead_eq_headI, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [Position.move, hd, mk_push, symHead_eq_headI] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := allFin (allFin h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq : Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val = true := by
        simp [TapeDFA.read_pop]
      simp only [hbeq, if_true] at h'
      have h'' := allNodes h' s
      have he' : (cert.edgeRow (some (m.state, cert.dfa.read c.ls.tail)) c.ls.headI).testBit (nodeId cert s) = true := he
      simp only [he', if_true] at h''
      have h''' := allNodes h'' t
      have hf' : (cert.edgeRow s m.write).testBit (nodeId cert t) = true := hf
      simp [hf'] at h'''
      exact Reads.push h''' ht

def checkCertificate (tb : Table) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

theorem certificate_sound {tb : Table} {val : ℕ}
    (h : checkCertificate tb val = true) : ¬ CanStop tb startPos := by
  intro hs
  unfold checkCertificate at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply no_read_blank hb
  have blank : (ListBlank.mk ([] : List Symbol)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [Position.flip, startPos, TapeDFA.read, List.foldr_nil, blank] using
      (reads_of_canStop hm (canStop_flip hs))
  · simpa only [startPos, TapeDFA.read, List.foldr_nil, blank] using (reads_of_canStop hm hs)

-- ============================================================
-- Symmetry: swapping states 2 and 3
-- ============================================================

def swap23 : Equiv.Perm State := Equiv.swap (2 : State) (3 : State)

theorem swap23_0 : swap23 0 = 0 := by decide
theorem swap23_1 : swap23 1 = 1 := by decide
theorem swap23_3 : swap23 3 = 2 := by decide
def reindex23 (M : Machine4) : Machine4 :=
  fun q a => (M (swap23 q) a).map fun (s, b) => (s.map swap23, b)

def mapCfg23 (c : Cfg Symbol State) : Cfg Symbol State :=
  ⟨c.q.map swap23, c.tape⟩

theorem reindex23_step (M : Machine4) (c : Cfg Symbol State) :
    (reindex23 M).step (mapCfg23 c) = (M.step c).map mapCfg23 := by
  obtain ⟨q, t⟩ := c
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step, mapCfg23, Option.map_some, reindex23]
    have hinv : swap23 (swap23 q) = q := by fin_cases q <;> decide
    rw [hinv]
    cases M q t.head with
    | none => rfl
    | some entry => rfl

theorem reindex23_multi (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    (reindex23 M).multiStep (mapCfg23 c) k = (M.multiStep c k).map mapCfg23 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => exact reindex23_step M c'

theorem mapCfg23_init : mapCfg23 (Machine.init []) = Machine.init [] := by
  simp [mapCfg23, Machine.init, swap23_0]

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  (∃ q a, M q a = none) ∧
  NoRepeatHyp M ∧
  M.IsHalting

theorem goodMachine_reindex23 {M : Machine4} (hG : GoodMachine M) :
    GoodMachine (reindex23 M) := by
  obtain ⟨⟨q0, t0, hRun⟩, hForm, ⟨qm, am, hMiss⟩, hLoop, hHalts⟩ := hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨swap23 q0, t0, ?_⟩
    rw [← mapCfg23_init, reindex23_multi, hRun]; rfl
  · intro q a
    rcases hForm (swap23 q) a with h | ⟨q', z, h⟩
    · left; simp [reindex23, h]
    · right; exact ⟨swap23 q', z, by simp [reindex23, h]⟩
  · exact ⟨swap23 qm, am, by
      have : swap23 (swap23 qm) = qm := by fin_cases qm <;> decide
      simp [reindex23, this, hMiss]⟩
  · intro i p q a side near fixed hp hle cfg hEnter hCycle
    let cfgM : ListBlank Symbol → Cfg Symbol State := fun tail =>
      let free := near.foldr ListBlank.cons tail
      ⟨some (swap23 q), if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩
    have hmap : ∀ tail, mapCfg23 (cfgM tail) = cfg tail := by
      intro tail
      have : swap23 (swap23 q) = q := by fin_cases q <;> decide
      simp [mapCfg23, cfgM, cfg, this]
    apply hLoop i p (swap23 q) a side near fixed hp hle
    · obtain ⟨tail, ht⟩ := hEnter
      rw [← mapCfg23_init, reindex23_multi] at ht
      cases hMi : M.multiStep (Machine.init []) i with
      | none => simp [hMi] at ht
      | some c' =>
        simp only [hMi, Option.map_some, Option.some.injEq] at ht
        refine ⟨tail, ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [mapCfg23, cfg, Cfg.mk.injEq] at ht
        rcases ht with ⟨hq', ht'⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = swap23 q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht']
    · intro tail
      obtain ⟨tail', ht'⟩ := hCycle tail
      rw [← hmap tail, reindex23_multi] at ht'
      cases hMp : M.multiStep (cfgM tail) p with
      | none => simp [hMp] at ht'
      | some c' =>
        simp only [hMp, Option.map_some, Option.some.injEq] at ht'
        refine ⟨tail', ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [mapCfg23, cfg, Cfg.mk.injEq] at ht'
        rcases ht' with ⟨hq', ht''⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = swap23 q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht'']
  · obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
    refine (Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k, ?_⟩
    unfold Machine.HaltsAfter
    rw [← mapCfg23_init, reindex23_multi, hk]; rfl

def UsesOnly01 (tb : Table) : Prop :=
  tb.t20 = none ∧ tb.t21 = none ∧ tb.t30 = none ∧ tb.t31 = none ∧
  (∀ q a m, tb.get q a = some m → m.state = 0 ∨ m.state = 1)

theorem matches_reindex23 {M : Machine4} {tb : Table}
    (hm : Matches M tb) (h01 : UsesOnly01 tb) : Matches (reindex23 M) tb := by
  intro q a m hget
  have hms := h01.2.2.2.2 q a m hget
  have hq : q = 0 ∨ q = 1 := by
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · fin_cases a <;> simp [Table.get, h01.1, h01.2.1] at hget
    · fin_cases a <;> simp [Table.get, h01.2.2.1, h01.2.2.2.1] at hget
  have hsq : swap23 q = q := by rcases hq with rfl | rfl <;> decide
  have hsm : swap23 m.state = m.state := by rcases hms with h | h <;> rw [h] <;> decide
  simp only [reindex23, hsq, hm q a m hget, Move.command, Option.map_some, hsm]

theorem histValid_reindex23 {M : Machine4} {hist : List HistItem}
    (hv : HistValid M hist)
    (h01 : ∀ h ∈ hist, h.c.state = 0 ∨ h.c.state = 1) :
    HistValid (reindex23 M) hist := by
  intro h hh
  have ⟨hle, hrun⟩ := hv h hh
  refine ⟨hle, ?_⟩
  rw [← mapCfg23_init, reindex23_multi, hrun]
  have hs : swap23 h.c.state = h.c.state := by
    rcases h01 h hh with hs | hs <;> rw [hs] <;> decide
  simp [mapCfg23, Position.view, hs]

-- ============================================================
-- Stateful DFS Tree Verifier
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : Table) (q : State) (a : Symbol) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

def moves12 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩]

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

def movesAllowed (used2 : Bool) : List Move :=
  if used2 then moves16 else moves12

theorem mem_movesAllowed (used2 : Bool) (m : Move) (h : used2 = false → m.state ≠ 3) :
    m ∈ movesAllowed used2 := by
  obtain ⟨q, a, d⟩ := m
  cases used2
  · have h3 := h rfl
    fin_cases q <;> fin_cases a <;> cases d <;> simp_all [movesAllowed, moves12]
  · fin_cases q <;> fin_cases a <;> cases d <;> simp [movesAllowed, moves16]

inductive StepResult where
  | rep
  | done
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

def stepLoop (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, _, _ => .done
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      let nc := cur.c.move m
      let nstep := cur.step + 1
      let npos := if m.left then cur.pos - 1 else cur.pos + 1
      let ncur : HistItem := ⟨nstep, npos, nc⟩
      let nprev := cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 || Nat.beq nstep 107) &&
          findRep tb ncur nprev then
        .rep
      else
        stepLoop tb rem ncur nprev

def checkMoves (f : Move → List ℕ → Option (List ℕ)) : List Move → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

def checkTree : ℕ → Bool → Table → ℕ → HistItem → List HistItem → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | holesLeft + 1, used2, tb, rem, cur, prev, certs =>
    match stepLoop tb rem cur prev with
    | .rep => some certs
    | .done =>
      match certs with
      | [] => none
      | v :: rest => if checkCertificate tb v then some rest else none
    | .missing q a rem' cur' prev' =>
      if Nat.beq holesLeft 0 then some certs
      else
        checkMoves (fun m rest =>
          checkTree holesLeft (used2 || Nat.beq m.state.val 2) (tb.set q a m) rem' cur' prev' rest)
          (movesAllowed used2) certs

theorem checkMoves_each {f : Move → List ℕ → Option (List ℕ)} {ms : List Move}
    {a b : List ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

theorem stepLoop_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M)
    {used2 : Bool} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107)
    (hv : HistValid M (cur :: prev))
    (h01 : used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) :
    match stepLoop tb rem cur prev with
    | .rep => False
    | .done => True
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      HistValid M (cur' :: prev') ∧
      (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur' :: prev', h.c.state = 0 ∨ h.c.state = 1) := by
  induction rem generalizing cur prev with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv, h01⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      have hn01 : used2 = false → UsesOnly01 tb ∧ ∀ h ∈ ncur :: cur :: prev, h.c.state = 0 ∨ h.c.state = 1 := by
        intro hu
        have ⟨u, hprev01⟩ := h01 hu
        refine ⟨u, fun h hh => ?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms := u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd : m.left <;> simpa [ncur, Position.move, hd] using hms
        · exact hprev01 h hh'
      by_cases hrep : ((Nat.beq (cur.step + 1) 6 || Nat.beq (cur.step + 1) 12 || Nat.beq (cur.step + 1) 24 ||
          Nat.beq (cur.step + 1) 48 || Nat.beq (cur.step + 1) 107) && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv hn01

theorem usesOnly01_set {tb : Table} (h01 : UsesOnly01 tb) {q : State} {a : Symbol} {m : Move}
    (hq : q = 0 ∨ q = 1) (hm : m.state = 0 ∨ m.state = 1) :
    UsesOnly01 (tb.set q a m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.2.1
  · intro q' a' m' hh
    by_cases e : (q', a') = (q, a)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      rw [Table.get_set_self] at hh
      exact (Option.some.inj hh) ▸ hm
    · rw [Table.get_set_ne tb m e] at hh
      exact h01.2.2.2.2 q' a' m' hh

theorem checkTree_sound {holesLeft : ℕ} {used2 : Bool} {tb : Table}
    {rem : ℕ} {cur : HistItem} {prev : List HistItem} {a b : List ℕ}
    (hCount : (holes tb).card ≤ holesLeft)
    (hCheck : checkTree holesLeft used2 tb rem cur prev a = some b) :
    ∀ M : Machine4, GoodMachine M → Matches M tb →
      cur.step + rem = 107 →
      HistValid M (cur :: prev) →
      (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
      False := by
  induction holesLeft generalizing used2 tb rem cur prev a b with
  | zero => simp [checkTree] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv hu
    unfold checkTree at hCheck
    have hstep := stepLoop_sound hm hG hsum hv hu
    cases hsl : stepLoop tb rem cur prev with
    | rep => rw [hsl] at hstep; exact hstep
    | done =>
      simp only [hsl] at hCheck
      cases a with
      | nil => simp at hCheck
      | cons v rest =>
        simp only at hCheck
        split at hCheck
        · rename_i hcert
          have hns := certificate_sound hcert
          obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hG.2.2.2.2
          exact cannot_stop_run hm startPos hns (k + 1) hk
        · simp at hCheck
    | missing q a rem' cur' prev' =>
      simp only [hsl] at hCheck hstep
      obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hu'⟩ := hstep
      have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
      -- M must define (q, a) as some (some q', z) since cur'.step < 107 and M runs past 107
      have hM_def : ∃ q' z, M q a = some (some q', z) := by
        rcases hG.2.1 q a with hMnone | hMsome
        · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
            rw [Machine.multiStep_succ, hcur'_run]
            simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
          have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
          obtain ⟨q0, t0, hrun107⟩ := hG.1
          rw [h107] at hrun107
          contradiction
        · exact hMsome
      obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
      split at hCheck
      · -- holesLeft == 0: (holes tb).card ≤ 1 and (q, a) ∈ holes tb, so M has no none!
        rename_i h0
        have h0' : holesLeft = 0 := Nat.eq_of_beq_eq_true h0
        have hmem : (q, a) ∈ holes tb := by simp [holes, hnone]
        have hcard1 : (holes tb).card = 1 :=
          le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hmem⟩)
        obtain ⟨qm, am, hMmiss⟩ := hG.2.2.1
        have hqm_mem : (qm, am) ∈ holes tb := by
          simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hget : tb.get qm am with
          | none => rfl
          | some m =>
            have := hm qm am m hget
            rw [hMmiss] at this
            simp [Move.command] at this
        have heq_key : (qm, am) = (q, a) := by
          have hsub : ({(q, a)} : Finset Key) ⊆ holes tb := Finset.singleton_subset_iff.mpr hmem
          have hEq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          rw [← hEq, Finset.mem_singleton] at hqm_mem
          exact hqm_mem
        rcases Prod.mk.inj heq_key with ⟨rfl, rfl⟩
        rw [hMmiss] at hMqa
        contradiction
      · -- Branch on movesAllowed used2
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : M q a = m.command := by
          cases d <;> simpa [m, Move.command] using hMqa
        have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
        have hcard_next : (holes (tb.set q a m)).card ≤ holesLeft := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        by_cases hswap : used2 = false ∧ q' = 3
        · rcases hswap with ⟨hu2, rfl⟩
          have ⟨h01, hprev01⟩ := hu' hu2
          let m2 : Move := ⟨2, w, match d with | .left => true | .right => false⟩
          have hmem_m2 : m2 ∈ movesAllowed used2 := mem_movesAllowed used2 m2 (by simp [m2])
          obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m2
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hsq : swap23 q = q := by rcases hq01 with rfl | rfl <;> decide
          have hM2qa : (reindex23 M) q a = m2.command := by
            cases d <;> simp [reindex23, hsq, hm_cmd, m, m2, Move.command, swap23_3]
          have hcard2 : (holes (tb.set q a m2)).card ≤ holesLeft := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          exact ih hcard2 hxy (reindex23 M) (goodMachine_reindex23 hG)
            (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
            (histValid_reindex23 hv' hprev01) (by simp [m2])
        · have hmem_m : m ∈ movesAllowed used2 :=
            mem_movesAllowed used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
          obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m
          refine ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv' ?_
          intro hnext_u2
          simp only [Bool.or_eq_false_iff] at hnext_u2
          have ⟨h01, hprev01⟩ := hu' hnext_u2.1
          have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
          have hm01 : m.state = 0 ∨ m.state = 1 := by
            have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
            have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
            fin_cases q' <;> simp_all [m]
          exact ⟨usesOnly01_set h01 hq01 hm01, hprev01⟩

def TreeValid (tb : Table) (used2 : Bool) (rem : ℕ) (cur : HistItem) (prev : List HistItem) : Prop :=
  ∀ M : Machine4, GoodMachine M → Matches M tb →
    cur.step + rem = 107 →
    HistValid M (cur :: prev) →
    (used2 = false → UsesOnly01 tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
    False

def baseTable : Table := Table.empty.set 0 0 ⟨1, 0, false⟩
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move ⟨1, 0, false⟩⟩
def h2 : HistItem := ⟨2, 128, (startPos.move ⟨1, 0, false⟩).move ⟨2, 1, true⟩⟩

private theorem mk_base_hm_hv {M : Machine4}
    (hFirst : M 0 0 = some (some 1, Stmt.write 0 Dir.right)) :
    Matches M baseTable ∧ HistValid M [h1, h0] := by
  have hm0 : Matches M baseTable := by
    intro q a m hget
    fin_cases q <;> fin_cases a <;> simp [baseTable, Table.set, Table.empty, Table.get] at hget
    subst hget; exact hFirst
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm0 startPos ⟨1, 0, false⟩ rfl
  refine ⟨hm0, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

private theorem mk_step2_hm_hv {M : Machine4}
    (hFirst : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (hM10 : M 1 0 = some (some 2, Stmt.write 1 Dir.left)) :
    Matches M (baseTable.set 1 0 ⟨2, 1, true⟩) ∧ HistValid M [h2, h1, h0] := by
  obtain ⟨hm0, hv1⟩ := mk_base_hm_hv hFirst
  have hm1 : Matches M (baseTable.set 1 0 ⟨2, 1, true⟩) := matches_set hm0 hM10
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := (hv1 h1 (by simp)).2
  have hrun2 : M.multiStep (Machine.init []) 2 = some h2.c.view := by
    change M.multiStep (Machine.init []) (1 + 1) = some h2.c.view
    rw [Machine.multiStep_succ, hrun1, Option.bind_some]
    exact step_move hm1 h1.c ⟨2, 1, true⟩ rfl
  refine ⟨hm1, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide, hrun2⟩
  · exact hv1 h1 (by simp)
  · exact hv1 h0 (by simp)

private theorem tv_b11_3 : TreeValid ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, 1, true⟩, none, none, none⟩ true 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x2101842310860, 0x2014042440421, 0x204404a440421, 0x280002200200002800800020000400028000400420000000180000001a00000001000140000000250000002400040002100010000008020000010200000100200000102829ea726, 0x2101842310860, 0x2101842310860, 
    0x704042310860, 0x4000212220000000100000000800000000000010020000000000000008800000000000200020000000000000800800000000000010020000000000000008800000004000272a0000001010000000000000040000004000000000090000000000000010000001000000001000000002000000004000004000000000090000000000000001000000202000119500000008000000400000000012000000000000002000004000000000200000008000000000800000010000000012000000000000000200000200000020000000100000000800000004000000001000000080000000200000004000000020000000020000000080000004000000001000000100000000020000000080000013487ffd6bfc7d72e, 0x1ebc1307983cc001023079a5f8f303cc16c800079888dd900b640003cc798f307980f31e607981e612d44, 0x1ebc1307983cc001023079a5f8f303cc16c800079888dd900b640003cc798f307980f31e607981e612d44, 0x21018c25208e0, 0x2014042408421, 
    0x202405e439ce1, 0x204405a4294a1, 0x204405a4294a1, 0x2100842210860, 0x2100842210860, 0x21018c2318860, 
    0x21021c27388e0, 0x100024000840011000402800080804020100805a2, 0x1e600f379803cde60079bcc26076cc001f530007988a3ae0222c0003d398c570798f3007983cc1e709b84, 0x2014058420421, 0x2014058420421, 0x100804002040011000440101404010090400413a3, 
    0x100004000080012000402800080000020100805a2, 0x100014000480012000402800080402020100807a2, 0x100024000880012000402800080804020100805a2, 0x100024020880012000402800080804020100805a2, 0x1e600f379800f4e6003cfcc2da023000204600079889fe20222c0003cfcca71079879807983cc1e690384, 0x2014058420421, 
    0x2014058420421, 0x20440584214a1, 0x100800120040011000402020080804020100805a2, 0x504042210860, 0x504042210860, 0x10800420080402000402080082010020400817a2, 
    0x20440584214a1, 0x80440002200000002002000020000400028000402220000000280000000a00000002000460020000440000004400000004400040000020020000010200000100200000102029fa726, 0x80444022200000002002000008000400028000402220000000280000000a00000002000460020000440000004400000004400040000020020000010200000100200000102029fa726, 0xc0044020200000040a00040000000400408000600220000000280000000a00000002000460020000440000004400000004400040000020020000010200000100200000102028fa726, 0x1018050440421, 0x1018050440421, 
    0x1028050440ce1, 0x218052440421, 0x218052440421, 0x228052440ce1, 0x298052442521, 0x10030400500014000402800080402020180807a2, 
    0x2b9b9d6b1fffb00159fd8acfeeb9b9d6af77405cfec000acfeeb3fb0000567f60159fd80ad0173fb0000002becaec000000afb2bb0000000360f9c000000afb2bb0000000614f4c0000000f3a22b6b1fffb567f6000acfec567f60002b405e6e75ac7ffec00567f60567f759fd8000ad0019fd815cdcebae256000000164cd6c000002b554fd80000016f9d580002b3fb2b3fb00000159fd8103782cfeb, 0x818058440421, 0x20010800500014000402800080402020100807a2, 0x1018050440421, 0x1018050440421, 0x1018050440421, 
    0x1018050440421, 0x85670020004040080002200100000800108000000220000000280000001200000002f567020004404020000220100040000200400042b3840000202200000110400000040123fbd27, 0x818058440421, 0x818058440421, 0x2100884210860, 0x2100884210860, 
    0x100104004020010080420100804080012000403a3, 0x2101084210860, 0x2101084210860, 0x100044001001010040421100044100010800403a3, 0x100024000801010040401100044100010040403a3, 0x100104004001010040401100044100010040403a3, 
    0x2100884210860, 0x20800820020012000420100804080012000403a3, 0x2101084210860, 0x2101084210860, 0x2101084210860, 0x10080022000804020100804020104002100080da2, 
    0x501084240860, 0x501084240860, 0x501084240860, 0x501084240860, 0x501084240860, 0x501084240860, 
    0x21020846108e0, 0x21021846308e0, 0x10080022002004080100810020104002100082da2, 0xd021846408e0, 0x20800820020011000420100804040011000403a3, 0x2102048480421, 
    0x504084210860, 0x504084210860, 0x10080022004004100100804020104002100080da2, 0x8800220020014000420100804100014000403a3, 0x504084210860, 0x504084210860, 
    0x504084240860, 0x504084240860, 0x80102004020010080420100804100014000403a3, 0xf30079f9801e7e600798f300088b0001f5300088b0079bcc01e6f30079f9800097e0079f980007a79745, 0x1023000408c001023000f307983cc1ed98003cc3cc1e60f6cc001e61e60f301e63cc07987981e64f404, 0x3ca765455e90077b43ced4000059682fee6b2f7359401ded0f3b577359400079126a500002540be400077acc994000eee25d940015239eb1ecc39401dcd82cf41d650773594000ef59939f35940ee6b29dd4f9ec6d187b5a2f599504d6500773772b32650001dcda0d666a928734e9, 
    0x1023000408c001023000f307983cc1ed98003cc3cc1e60f6cc001e61e679801e7e60079bcc01e64f404, 0x77536165001dd4d8594007753616500077acc99400079126a5ee9d7a0f5b94d4704862f41b92800ee6b2bb9aca3c8967729a8dcd6c75367ae534fdcd65ee6b9f35947735a2ee276b94d46e6b45dc4ed729b5e6b287735cf9aca3b9ad8ea6cf5ca6aae6b36e6b28ee6b6b83703e8, 0x1014050480421, 0x1014050480421, 0x1084050482521, 0x1e6f30079bcc00f3f3000f307983cc1ed98003cc3cc1e60f6cc001e61e60f301e63cc07987981e64f404, 
    0x4004000004010000020040000040100008040402020001000000100008200000020004040200004000400020400000040004080400020000800080800000040008000100028fbc26, 0x2a04080104001100046010100410005400042ba3, 0x40801000040011000440101004100004000403a3, 0x1014050480421, 0x1014050480421, 0x1014050480421, 
    0x1024050480ce1, 0x1014050480421, 0x10440504814a1, 0x3040c4318860, 0x304084310860, 0x504084210860, 
    0x504084210860, 0x504084210860, 0x504084210860, 0x1023000f6cc00102301e6003cfccf301e6003cc1f530003cc7981e608118001e60f31ed98001e611c64, 0x9040846108e0, 0x8000a00028001400048010200410000c000403a3, 
    0x80012000480014000480102004100014000403a3, 0x80002000480014000480102004100004000403a3, 0x1084050482521, 0x1024050480ce1, 0x10440504814a1, 0x88b000222c0002d907b2d194a1e608132943cc3db652840994a1e608132947980f31e607981e612d44, 
    0xc0002001f0000000440000001500000800000048000000440000002040000002010000403fe1e0400000082001000002000080000200801000f04004000004000008000495727, 0x1ebc1307983cc00102307aafc7981e608118003cc3db5d90408c001e60798f307980f31e607981e612d44, 0x1ebc1307983cc00102307aafc7981e608118003cc3db5d90408c001e60798f307980f31e607981e612d44, 0x1ecb4307983cc00102307b2d194a1e608118003cc3db6528408c001e608132947980f31e607981e612d44, 0x3db3000f6cc003db3000f307983cc1ed98003cc3cc1e60f6cc001e61e679801e7e60079bcc01e64f404, 0x88b000222c0004bf000f307983cc1ed98003cc3cc1e60f6cc001e61e60f301e63cc07987981e64f404, 
    0x3db3000f6cc001f53000f307983cc1ed98003cc3cc1e60f6cc001e61e60f301e63cc07987981e64f404, 0x80004000201e100000018400000041000000504000201e100f00040000c200000020000800040008100f00040400000040009000080010201e0004080000010001200010004895726, 0x3db3000f6cc001f53000f307983cc1ed98003cc3cc1e60f6cc001e61e679801e7e60079bcc01e64f404, 0x80004000201e100000008400000041000000104000201e100f000400004200000020000800040008100f00040400000040008000080010201e0004080000010001000010004895726, 0x201008840800120004a0102004100114000423a3, 0x814058480421, 
    0x1e6f3001e9cc00f3f303cc000f6cc00111600092a78f303cc0f33cc079f983cd8ae0f307980003cc3a45, 0x1014050480421, 0x1014050480421, 0x1014050480421, 0x1084050482521, 0x1024050480ce1, 
    0x10440504814a1, 0x21009c87388e0, 0x1e61045a5800097e0001e622714b079bcc00f3f31e70452de9cc0079802682967b660007983cc1e616b84, 0x80004222200000002800040002000000020004422200010010000040040000040100040042220020000020200400000200000284440020200000010800000100008000100029fe726, 0x21021084208e0, 0x2014042408421, 
    0x100204004040011000420100084020010800403a3, 0x800000202000000108000001020000001040006a00100000100400000400400001000400600000200200002004000002002000d4c00020200000010008000100008000101028fe726, 0x80000080200000400800002002000002001000080008001440040004000040000100020040000080140000200400000200200010000010288000040040000100400000101408b5726, 0x21009c87388e0, 0x21009c87388e0, 0x4400020889000080004000000110000000100800000904440004400000004020001004000008010444040000040040000088000000420888004000080010200000010000ca5726, 
    0x4400020cb90000000840000001100000001008000009065c000440020000402000100000200801065c040000040040000080004000420cb8004000080010200000010000ca5726, 0x21011886308e0, 0x21011886308e0, 0xd011886408e0, 0x2010850440421, 0x2010850440421, 
    0x21011886308e0, 0x21011886308e0, 0x100800a2000814020402010080504002100082da2, 0xd011886408e0, 0x1e6f30079bcc00f3f3003cc00f3f3003cfcc007a730f303cc3cc3cc0798f3000f6ccf300f3000f30ae85, 0x9021084408e0, 
    0x21021084208e0, 0x100800820020100804020100804040021000825a2, 0x9021084408e0, 0x304042408421, 0x40800820040011000420100804020010800403a3, 0x3b9aca0001ebbd0280007aef40a0000fd51da8000218711a0000430e2403e00b64dc500ee6ee1acaee6b2f735b1cd650ee6b283b9ad8e6e3780265bb34135940773770d6500ee729b59401dcda09ae27c01310fa729b594003b9acbdcd73e6b281dcda09ca6d65000eee2675afe2e8, 
    0x80000004200000040800000102000000101000008008001040040004000040000200010040000080140000400400000400800040000004280800040000800101000000104008a5726, 0x8800220020104004020900804020020800825a2, 0x44000000110000000440000000500008000600020000100080000400200001000400040020200000022000400002000000280400020200000010800000100008000100029fe726, 0x44020000050000000400100000400408000600020000100080000400200001000400040020200000022000400002000000280400020000800010800000100008000100029fa726, 0x799e601e679803ccfa983cc1e601e67980798798f300f33cc03cc0025f8003ea60007987981e616824, 0x20fd33000f6cc010323000f300f33cc00f33cc099d173303d3a75046079879bcd6cfa733cfcc003cc3a45, 
    0x88b000222c0004bf000f560ecbcde60079f98f30983c1307983cc002321d979bcc007980f31e616b84, 0x1018042440421, 0x104804a440421, 0xc00000203000000208000001002000002080506000000418000005040000004010004000700010001c0002000100002000100080000020200000080800000102000000102818fbd26, 0x1ebc1307983cc001023000f300f30f300f379809a3f8f303cc0f4e60079f983cd8ae0f307980003cc3a45, 0x3d398007a73001e9ccb645b20798f301e60798f30f4e9cc003cfcc00fa98007b66001ed98001e631464, 
    0x3db3000f6cc001f53007983cc1e62d903cc7983cc0f30f303cc3cc102379801e7e6007a01181e816e04, 0x35280f379800f33cc079bcc000f6cc0011160009a4af3303cc0f4e61ed9f983cdc7a0f316c80003cc3a45, 0x87804a410421, 0x20800820020100808040101004020020800825a2, 0x400000201000000202000001002000002080506000000418000005040000004010004000700010001c0002000100002000100080000020200000080800000102000000102818fbd26, 0x1018042408421, 
    0x80600002001000002806000020008000028000640020000100080000400200001000400040300200000402000400002000004080600020000800010800000100008000100028fa726, 0x218042408421, 0x218042408421, 0x218042408421, 0x218042408421, 0x301810070000c0004200800c400401810060323, 
    0x85674030004010080002000100040000400040000200100000200200001000200002850702000040002000002010000400020080004003a00000002800000012000000040003fbd27, 0xf3001e7e6003d39800fe645b20798f301e60798f316c83cc0f303cc3cc798007b66001ed98001edc9464, 0x801020041004040080408010100800210008a5a2, 0x842042480421, 0x842042480421, 0x80112000900014000422100884004010100403a3, 
    0x600000201800000206000001008000002080506000000418000005040000004010004000700010001c0002000100002000400080000020200000080800000102000000102018fbd26, 0x2018050408421, 0x4010100500024000804800100808020200805a2, 0x16b8050412de1, 0x10020020910001400044010100400824020046ba3, 0x10a8050412de1, 
    0x2010850408421, 0x2012050408421, 0x20528504214a1, 0x20420504214a1, 0x20528504214a1, 0x20508504214a1, 
    0x20508504214a1, 0x20420504214a1, 0x218050408421, 0x818050408421, 0x1298050442521, 0x20010800500024000804800100804020100805a2, 
    0x298050442521, 0x100044001020100804100100804020020800825a2, 0x4011910070000c00044008100400401810060323, 0x218050408421, 0x4400110100424010084802010808020200885a2, 0x16b8050412de1, 
    0x1298050442521, 0x8420504814a1, 0x8420504814a1, 0x218048420421, 0x4bf000222c0004bf07980f31e600044580f30798f303cc3cc0798003cc1e61e60f307981e61e619764, 0x1400000009000000044000000050000000408002808940448000400000010200010004000080014044400040000400000088000000428088004000080010200000010000ca5726, 
    0xc00000009000000044000000050000000008002808940440000400000010200008000000080014044400000000400000080000000428088004000080010200000010000c85726, 0x218048420421, 0x4800120100404010080802000804020100805a2, 0x3db3000408c00102305c52a27e0f6cc1e60f30f30b8a34c001ed980079f9807987980799e601e612ec4, 0x218048420421, 0x228048420421, 
    0x28804a420421, 0x3db3000408c00102305c52a285983cc003db30f30b8a34c0f307980079f980799e60079bcc01e612ec4, 0x3db3000408c00102307985b21e603cc7980f30f30f4e9cc3cc0798008127307b660007983cc1e612ec4, 0x218050440421, 0x628050440ce1, 0x218050440421, 
    0x418042408421, 0x418042408421, 0x418048420421, 0x418048420421, 0x418050440421, 0x442048480421, 
    0x222b0d07983cc0098d3086ff28f379800f6d3989baa29303d3a74e6007980f737f9502300079803cc3a45, 0x500a10210860, 0x3db3000408c001f5304d5e6607981e6003db30f309ab9f30f3079800798f307980f31e607981e612d44, 0x504210210860, 0x842048480421, 0x882048480421, 
    0x1f53000408c001f53003ccf300798079bccf307983cc0f300f3798081366001e60f31e7e6001e704c64, 0x2139f307983cc007a730079800f379800f6cc009a3f8f303cc0f4e60079f983cd8ae0f307980003cc3a45, 0x100010000800040004000100004000100040400028081400010004000001002000100000200800140404000080004000008080000010200000040800000102000000100048b5726, 0x1024050480ce1, 0x1e601e61e601e6798081185b21e603cc7980f30f310233cc3cc079803d3a7307b660007983cc1ee246c4, 0x20080802004010100404100104100104000423a3, 
    0x20100804004010100404100104100104000423a3, 0x20100804040011000440101004100104000423a3, 0x480412000140009004002200080402010080522, 0x480412000140009004000200080002010080522, 0x8c40584835a1, 0x20800820020100810080102004020022000825a2, 
    0x20800820020100810080102004020022000825a2, 0x842048480421, 0x20800820020100810080102004020022000825a2, 0x20800820020100810080102004040021000825a2, 0x4000400004000000020004000020000000e0006000040002000e0006000040002000400068000400180004000100004000400080000020200000020800000102000000102008faf26, 0x218042408421, 
    0x218042408421, 0x218042408421, 0x218042408421, 0x218042408421, 0x842048480421, 0x842048480421, 
    0x801020041004040100808020100800220008a5a2, 0x842048480421, 0x8420504814a1, 0x2012050420421, 0x2010850408421, 0x2010850408421, 
    0x20528504214a1, 0x2010850408421, 0x218050408421, 0x1298050442521]) (b := []) (by decide) ?_
  decide +kernel


private theorem tv_b11_7 : TreeValid ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨1, 1, true⟩, none, none, none⟩ true 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel


private theorem tv_b11_11 : TreeValid ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨2, 1, true⟩, none, none, none⟩ true 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := []) (b := []) (by decide) ?_
  decide +kernel


private theorem tv_b11_15 : TreeValid ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, none, none⟩ true 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (holesLeft := 5) (a := [0x28820240a121, 0x28820840a121, 0x28820240a121, 0x1008202442121, 0x1008208442121, 0xf300003cde600f3007981e61e607987980f300000f303cc3cc0000798001e60000000003ea60f33505, 
    0x1e76c80f31e611176c816c800097e0f39f78000799023b64f6cc000f303cc0f31e60799e600f31e619824, 0x1e76c80f31e611176c816c800097e0f39f78000799023bdddeec000f303cc0f31e60799e600f31e619824, 0x1e9e80080799e7e60079f981e61e603cc7980f3003ccf300799e601e679faef95c01e679807a73088eb65, 0x4c820241a1a1, 0x3e80080799e601e679f981e61e603cc7980f3003ccf300799e601e679faef95c01e679807a73088eb65, 0x1e6b640f31e61116b6416c800097e0f362b80007984bf62bb15c0003cc3cc0f31e60799e600f31e619824, 
    0x10008400204010080500814000402020080807a2, 0x810860108860, 0x1e60000f31e60f33cc00f33cc079bdb30003cc097e0f307983cc1e60003cc0f31e60799e600f31e619824, 0x1e60000f31e60f33cc00f33cc097e0f30003cc097e0f307983cc1e60003cc0f31e60799e600f31e619824, 0x810860108860, 0x210860108860, 
    0x214060108860, 0x210860108860, 0xf300f31e60f30f3016c800097e0f3079800097e0f307983cc1e60003cc0f31e60799e600f31e619824, 0x2008080300014000500804000402020080807a2, 0x2080a0240a121, 0x100004000002404010002100084002000090081a3, 
    0x2080a0240a121, 0x208220840a121, 0x208202442121, 0x808208442121, 0x808208442121, 0x2002208442121, 
    0x2002208442121, 0xf300f31e60f30f3016c8003ea600025f8003cc04c0e60222c0003cc3cc7981e63cc1e607981e619824, 0x1e600f31e60f31e6016c8003ea60004458003cc04bff30222c0003cc3cc7981e63cc1e607981e619824, 0x2080a0240a121, 0x2082208422121, 0x20412084121a1, 
    0xa109605208e0, 0xa109605208e0, 0xa109605208e0, 0xf300f31e60f30f300f30f4e60088b0000f4e7e60fa9f9803cde60003cfcc01e7e601e63cc01e619824, 0xa109605208e0, 0x8121204208e0, 
    0x4000000400200001040000010002000010400020000400020004004000004000200800002002000100008000020020000080004000004004000010040000100040000100408e2726, 0x8121204208e0, 0x208202442121, 0x808208442121, 0x808208442121, 0x2002208442121, 
    0x2002208442121, 0x1ea4583cc3cc03cc1e60f324120007d4c0010231e616eaa581e61e60007d4c007a730007b66001e612ec4, 0x2de3883cc3cc03cc1e61aa93dc710f6cc00088b1e616f23d80f31e60007d4c007a730007b66001e612ec4, 0x8000a0402104008101000840140400220008a522, 0x21820240a121, 0x21820840a121, 
    0x21820240a121, 0x1088202442121, 0x1088208442121, 0x4000100900404010020100004000400110081a3, 0x4a82104529e1, 0x1e9db5d907983ea6000fa981e61e603cc7980f3003ccf300799e601e679faef95c01e679807a7308ad165, 
    0x43820241a1e1, 0x3db5d907983cc1e60fa981e61e603cc7980f3003ccf300799e601e679faef95c01e679807a7308ad165, 0x4a82104529e1, 0x10010400404010080500814000402020080807a2, 0x810860108860, 0x810860108860, 
    0x210860108860, 0x214060108860, 0x210860108860, 0x1088210442121, 0x2010080500014000500804000402020080807a2, 0x100014020001400050002100044002400090083a3, 
    0x100014020002404010002100084002000090083a3, 0x100014020002400090002100084002000090083a3, 0x100014020020400810020100804002400090083a3, 0x21821040a521, 0x21821040a521, 0x21821040a521, 
    0x4b821040ade1, 0x109821040a521, 0x218202442121, 0x8482084421a1, 0x4282084421e1, 0x29821044a521, 
    0x1088210442121, 0x29821044a521, 0x4a82104529e1, 0x1088210442121, 0x8482084121a1, 0x218202412121, 
    0x8482084121a1, 0x1000140204024000900061000840041001100a3a3, 0x1088210412121, 0x10000c020001400050001100044001400050081a3, 0x1001040200204008100201008040204008100a1a3, 0x1001040200204008100201008040084002100a1a3, 
    0x1001040200204008100201008040084002100a1a3, 0x4a82104129e1, 0x1088210412121, 0xa109605208e0, 0xa109605208e0, 0x8121204208e0, 
    0x775366fb830dd4d8594003b9acbdcd66dd4d85940007735b1dc8ec0dedaca01dcd82cd653b9b059aca10c38c89aca077360b35cf9aca07736826b2803b9e83aca07736826b28077394daca00ee8361ae132f143a5f7f44b3150300735947735b1cd65ee6b28ee6b2f94e7adff89, 0x2010080480012000500014000402020100807a2, 0xa109605208e0, 0xa109605208e0, 0x8121204208e0, 0x8121204208e0, 
    0x1814320c209e0, 0x100014020002400090022100084020400810083a3, 0x2121204208e0, 0x8121204208e0, 0x218208442121, 0x3ca7047238146f73597b9acbdcf41d650430e237b9acbdcd65ee6b29dd11eaca0077447ab2801dcddc359401dd4d8594001dd4d85cf9aca07736826b281dcda09aca00ee7a0eb280ee6ee1aca00ee853bb9309dc5cb4195cd653b9acdb9acaee6b45cd653b9acbdcd65f0487576a09, 
    0x80040002000040002800400020000400028000600020000800080001000200004000800040022000000028000400220000000240000020040000020200000100200000100029faf26, 0x298210442521, 0x1088210442121, 0x214220140860, 0x1088210442121, 0x298210442521, 
    0x40101005004040100a2102084086412190083a3, 0x1018202442121, 0x1018202442121, 0x1018210442521, 0x1018210442521, 0x218202442121, 
    0x818208442121, 0xa1820a412121, 0x218202412121, 0x818208412121, 0x818208442121, 0x1018210442521, 
    0x1018210442521, 0x100014000420400090020100804008400210083a3, 0x2010a0240a121, 0x2010a0240a121, 0x100014000402404010002100084002000090083a3, 0x2010a0240a121, 
    0x2010a064131a1, 0x2010a0a422121, 0x812208482121, 0x1014210482521, 0x2012208482121, 0x8010200420402010020100804100404010083a3, 
    0x200108004804020900a0102004100414010083a3, 0x80012000480404010080102004100014010083a3, 0x4142144835a1, 0x814218482521, 0x1014210482521, 0x2014202442121, 
    0x2014202442121, 0x1014202482121, 0x1014202482121, 0x214202482121, 0x814208482121, 0x1014210482521, 
    0x1014210482521, 0x814208482121, 0x21820240a121, 0x1218212442521, 0x21820240a121, 0x46001181002040100200830040c06001180c123, 
    0x1088210442121, 0x1088210442121, 0x1e61c7a7984459e601e600f4e6000f4e6007a733b538f303cc0f522c079faf39e9e61116003d3983cfa45, 0x488218472121, 0x1088210442121, 0x1088210442121, 
    0x288202442121, 0x888208442121, 0x888208442121, 0x1088210442121, 0x288202412121, 0x888208412121, 
    0x888208412121, 0x1088210412121, 0x80000010200000040800000102000000100040400020089000400014000001000002000100200000900440004000080004008000100010000800040004000100004000100048b5726, 0x1e61a947983cc1e601e60799e600799e603ccf320bf8f303cc0f4e6007a04eaa51e60f3001e67983cfa45, 0x1e9cc1ed98001e60f3081183cd11600025f800079889a300222c0003cfcc79807987980799e601e690384, 0x888208442121, 
    0x1088210442121, 0x888208442121, 0x100404010020402010020100804008400210081a3, 0x2080a0240a121, 0x2080a0240a121, 0x100004010002404010002100084002000090081a3, 
    0x2080a0240a121, 0x2080a0a422121, 0x2080a0a422121, 0xc221846808e0, 0x4220846808e0, 0x2082208482121, 
    0x424084280860, 0x424084280860, 0x421084280860, 0x421084280860, 0x424084280860, 0x421084280860, 
    0x421084280860, 0x421084280860, 0x84c50020200000010008000100008000100004420280010010000040040000040100040040020020000020200400000200000280000020200000010800000102000000100029fe726, 0x8221084808e0, 0x1c24388e809e0, 0x4000420088004000080010000100010000100800000904000004400000004020001004000008010004040040000040000088000000420000004080000010200000010000ca5726, 
    0x284202482121, 0xc211886808e0, 0xc211886808e0, 0xc211886808e0, 0xc211886808e0, 0x8221084808e0, 
    0x1c24388e809e0, 0x1c24388e809e0, 0x425210a80960, 0x28820240a121, 0x28820240a121, 0x28820240a121, 
    0x288212442121, 0x28820a422121, 0x425210a80960, 0x425210a80960, 0x825290c809e0, 0x4020100802400090080802000900024000805a2, 
    0x880a0a482121, 0x1425290a80960, 0x1c22390e809e0, 0x424210280860, 0x424210280860, 0xf307981e9cc007a7307981e61e607987980f30f300f33cc03cc0f3079800f4e60025f800097e1026865, 
    0x2040041100014000201800040402020080807a2, 0x1e61e58e18465e46000798f4e6000f4e6007a733cb0df303cc0f532e37a72cad63d2f497183d3984d1d45, 0xf307981e9cc007a7307981e61e607987980f30f300f33cc03cc0f307987981e61e679803cde61026865, 0x1001040040204008100011000441004008100a1a3, 0x2040081100014000402800080402020080807a2, 0x4040101100014000402800080804020100805a2, 
    0x2040081100014000402800000402020080807a2, 0x20422084121a1, 0x2010a0240a121, 0x2010a0240a121, 0x100014000402404010002100084002000090083a3, 0x2010a0240a121, 
    0x2030a064131e1, 0x2050a0a4221a1, 0xc221846808e0, 0x4220846808e0, 0x20422084821a1, 0x424084280860, 
    0x424084280860, 0x424084280860, 0x421084280860, 0x421084280860, 0x421084280860, 0x8221084808e0, 
    0x1027308e809e0, 0x1024308880960, 0x8221084808e0, 0x424084280860, 0xc211886808e0, 0xc211886808e0, 
    0xc211886808e0, 0x8221084808e0, 0x8221084808e0, 0x1824308c809e0, 0x4221084808e0, 0x8221084808e0, 
    0x58b48795790815f65760000002b3fb0159fd8015a0033fb000159fd959fd800159fdd67f615a084fec0000568213fb000015a02e7f60000567f8b3fb00002b4263fb000002b4263fb46a4f2af4c3fb00000000acfec00002b4109fd80159fd80acff167f6000acfec0159fd80ad0173fb023527962606c00000002b3fb000000164cd6c0159fd82b3fb002b3fb0acfec00acfec0567f90a78ca42b, 0x20100880404010100401010041002040100c3a3, 0x1425290a80960, 0x425210a80960, 0x825290c809e0, 0x10080400201400050080102004100084010091a3, 
    0x1425290a80960, 0x1425290a80960, 0x1c22390e809e0, 0x1425290a80960, 0x825290c809e0, 0x1021210880960, 
    0x1025210880960, 0x1425290a80960, 0x1021210880960, 0x1025210880960, 0x1024210880960, 0x80402000201400050080102004100404010081a3, 
    0x1021210880960, 0x1024210880960, 0x1025294a80960, 0x4040101100404010080802000802020080805a2, 0x1425290a80960, 0x425210a80960, 
    0x424210280860, 0x1024210880960, 0x1024210880960, 0x240860108860, 0x240860108860, 0x1e60079f9801e7e6003cc0222c00088b3cc0f3079bcc1e60f6d3981e61e60f303cc3cc0f307981e64f7c4, 
    0xa409605208e0, 0x8408604208e0, 0xa409605208e0, 0xa409605208e0, 0x20460f379800f307983cc0222cf307981e60f3097e16c87980799e601e63cc0079bcc007a73001ea5c384, 0x2080a0240a121, 
    0x2080a0a422121, 0x2080a0a422121, 0x204202482121, 0x8410884808e0, 0x8410884808e0, 0xc411886808e0, 
    0xc411886808e0, 0x2421204208e0, 0x2421204208e0, 0x8421204108e0, 0x8421204208e0, 0x1004202482121, 
    0x4421084808e0, 0x8421044808e0, 0x8421084808e0, 0x4421084808e0, 0x8421084808e0, 0x8421084808e0, 
    0x8421084808e0, 0x8421204808e0, 0x8421204808e0, 0x240860108860, 0xa409605208e0, 0x8421204408e0, 
    0x8421204408e0, 0x240860108860, 0x1e600f379803cde6007980222c00088b3cc0f30f33cc1e60f6d3981e61e60f303cc3cc0f307981e64f7c4, 0xa409605208e0, 0xa409605208e0, 0xa409605208e0, 
    0x2100084002014000500814000402020080807a2, 0x100014020002400090002100084002000090083a3, 0x214202482121, 0x8410884808e0, 0x8410908809e0, 0x441084280860, 
    0x441084280860, 0x441084280860, 0x841082180860, 0x8421104808e0, 0xc411886808e0, 0x2421204208e0, 
    0x2421204208e0, 0x8421204108e0, 0x8421204208e0, 0x1084202482121, 0x4421084808e0, 0x8421084808e0, 
    0x4421084808e0, 0x8421084808e0, 0x8421084808e0, 0x8421084808e0, 0x8421204808e0, 0x214208482121, 
    0x8442204809e0, 0x441084280860, 0x4421084808e0, 0x4200000004800000041000000041000866502020000400028000010000004000280004332a000000028000010020000040004000020010000080020000100020000100229fbf26, 0x282208482121, 0x481084280860, 
    0x481084280860, 0x481084280860, 0x4831886808e0, 0x481084280860, 0x481084280860, 0x485084280860, 
    0x481084280860, 0x484084280860, 0xa809605208e0, 0xc811886808e0]) (b := []) (by decide) ?_
  decide +kernel


private theorem solve_canon {M : Machine4} (hG : GoodMachine M)
    (hFirst : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (hM10 : M 1 0 = some (some 2, Stmt.write 1 Dir.left))
    {r : Fin 4} (hM20 : M 2 0 = some (some r, Stmt.write 1 Dir.left)) : False := by
  obtain ⟨hm1, hv⟩ := mk_step2_hm_hv hFirst hM10
  have hm2 : Matches M ((baseTable.set 1 0 ⟨2, 1, true⟩).set 2 0 ⟨r, 1, true⟩) := matches_set hm1 hM20
  fin_cases r
  · exact tv_b11_3 M hG hm2 rfl hv (by simp)
  · exact tv_b11_7 M hG hm2 rfl hv (by simp)
  · exact tv_b11_11 M hG hm2 rfl hv (by simp)
  · exact tv_b11_15 M hG hm2 rfl hv (by simp)

theorem step_proof : OMA.R_BusyBeaver_BB_4_R2_H1_R1_H4_R1.H4 := by
  intro M hFirst ⟨q, hq23, hM10, r, hMq0⟩ hRun _hUsed hForm hMissing hLoop hHalts
  have hG : GoodMachine M := ⟨hRun, hForm, hMissing, hLoop, hHalts⟩
  rcases hq23 with rfl | rfl
  · exact solve_canon hG hFirst hM10 hMq0
  · have hG' := goodMachine_reindex23 hG
    have hFirst' : reindex23 M 0 0 = some (some 1, Stmt.write 0 Dir.right) := by
      simp [reindex23, swap23_0, hFirst, swap23_1]
    have hM10' : reindex23 M 1 0 = some (some 2, Stmt.write 1 Dir.left) := by
      simp [reindex23, swap23_1, hM10, swap23_3]
    have hM20' : reindex23 M 2 0 = some (some (swap23 r), Stmt.write 1 Dir.left) := by
      have hswap2 : swap23 2 = 3 := by decide
      simp [reindex23, hswap2, hMq0]
    exact solve_canon hG' hFirst' hM10' hM20'

end OMA.BB4H1

-- Step BusyBeaver.BB_4.R2.H1.R1.H4.R1.H4
-- Credit: @hyprspacecoyote
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R2_H1_R1_H4_R1.H4 := OMA.BB4H1.step_proof
