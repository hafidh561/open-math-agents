import OMAStatements.S_oeis_a381190
import Mathlib

/-! Proof outline: minimal dominating sets are the dominating sets whose members all have q27
neighbours. A connected minimal dominating set contains exactly one apex (both apices force every
cycle vertex out of the set; no apex confines the set to three consecutive cycle vertices, which
cannot dominate the cycle for n >= 3). With the apex fixed, the set contains exactly one cycle vertex
of the other parity, and the remaining choices form a binary word on the n cycle vertices of the apex
parity with local constraints. Rotating the word shows that every position of the odd vertex gives
the same count, so a(n) = 2 n g(n), where g(n) counts the words by a transfer argument and satisfies
the Padovan recurrence g(n) = g(n-2) + g(n-3); the generating function follows. -/

namespace OMA.Helpers_a381190
open OMA.S_oeis_a381190 Finset

/-! ### Cycle arithmetic -/

lemma q22 {m x : ℕ} (hx : x < m) : (x + 1) % m = if x + 1 = m then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- the next cycle vertex -/
def sc {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- the previous cycle vertex -/
def pd {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by have := i.isLt; omega)⟩

lemma q8 {n : ℕ} (i : Fin (2 * n)) : (sc i).val = if i.val + 1 = 2 * n then 0 else i.val + 1 :=
  q22 i.isLt

lemma q12 {n : ℕ} (i : Fin (2 * n)) : (pd i).val = if i.val = 0 then 2 * n - 1 else i.val - 1 := by
  unfold pd
  simp only
  split_ifs with h
  · rw [h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show i.val + 2 * n - 1 = (i.val - 1) + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

lemma q20 {n : ℕ} (i : Fin (2 * n)) : sc (pd i) = i := by
  apply Fin.ext; rw [q8, q12]; have := i.isLt; split_ifs <;> omega

lemma q19 {n : ℕ} (i : Fin (2 * n)) : pd (sc i) = i := by
  apply Fin.ext
  have h1 := i.isLt
  have h2 := q8 i
  rw [q12]
  by_cases h : i.val + 1 = 2 * n
  · rw [if_pos h] at h2; rw [if_pos h2]; omega
  · rw [if_neg h] at h2; rw [if_neg (by omega), h2]; omega

lemma q86 {n : ℕ} (i : Fin (2 * n)) : (sc i).val % 2 ≠ i.val % 2 := by
  rw [q8]; have := i.isLt; split_ifs <;> omega

lemma q88 {n : ℕ} (i : Fin (2 * n)) : (pd i).val % 2 ≠ i.val % 2 := by
  rw [q12]; have := i.isLt; split_ifs <;> omega

lemma q21 {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : sc i ≠ pd i := by
  intro h; have h2 := congrArg Fin.val h; rw [q8, q12] at h2; have h3 := i.isLt
  split_ifs at h2 <;> omega

lemma q53 {n : ℕ} (i : Fin (2 * n)) : sc i ≠ i := by
  intro h; have h2 := congrArg Fin.val h; rw [q8] at h2; split_ifs at h2 <;> omega

lemma q54 {n : ℕ} (i : Fin (2 * n)) : pd i ≠ i := by
  intro h; have h2 := congrArg Fin.val h; rw [q12] at h2; have h3 := i.isLt
  split_ifs at h2 <;> omega

/-! ### Adjacency -/

lemma q37 {n : ℕ} (i j : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl j) ↔ j = sc i ∨ j = pd i := by
  show (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val ↔ _
  rw [q22 i.isLt, q22 j.isLt, Fin.ext_iff, Fin.ext_iff, q8, q12]
  have := i.isLt; have := j.isLt
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

lemma q92 {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inl i : V n) (Sum.inr b) ↔ i.val % 2 = b.val :=
  Iff.rfl

lemma q25 {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inr b : V n) (Sum.inl i) ↔ i.val % 2 = b.val :=
  Iff.rfl

lemma q36 {n : ℕ} (b c : Fin 2) : ¬ Adj (Sum.inr b : V n) (Sum.inr c) := fun h => h

lemma q0 {n : ℕ} {u v : V n} (h : Adj u v) : Adj v u := by
  rcases u with i | b <;> rcases v with j | c
  · rw [q37] at h ⊢
    rcases h with rfl | rfl
    · right; rw [q19]
    · left; rw [q20]
  · exact h
  · exact h
  · exact absurd h (q36 b c)

lemma q15 {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl (sc i)) := (q37 _ _).mpr (Or.inl rfl)

lemma q16 {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl (pd i)) := (q37 _ _).mpr (Or.inr rfl)

/-- the apex adjacent to cycle vertex `i` -/
def q7 {n : ℕ} (i : Fin (2 * n)) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩

lemma q42 {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inr (q7 i)) := rfl

/-- the other apex -/
def q13 (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

lemma q48 (b : Fin 2) : q13 b ≠ b := by
  intro h; have := congrArg Fin.val h; simp [q13] at this; omega

lemma q6 (b c : Fin 2) : c = b ∨ c = q13 b := by
  rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
  simp only [q13, Fin.mk.injEq]; omega

lemma q34 {n : ℕ} (i : Fin (2 * n)) : q7 (sc i) = q13 (q7 i) := by
  apply Fin.ext; simp only [q7, q13]; have := q86 i; omega

lemma q35 {n : ℕ} (i : Fin (2 * n)) : q7 (pd i) = q13 (q7 i) := by
  apply Fin.ext; simp only [q7, q13]; have := q88 i; omega

lemma q3 {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inl i : V n) (Sum.inr b) ↔ q7 i = b := by
  rw [q92, Fin.ext_iff]; rfl

/-- every neighbour of a cycle vertex -/
lemma q14 {n : ℕ} (i : Fin (2 * n)) (u : V n) (h : Adj u (Sum.inl i)) :
    u = Sum.inl (sc i) ∨ u = Sum.inl (pd i) ∨ u = Sum.inr (q7 i) := by
  rcases u with j | b
  · have h' := (q37 i j).mp (q0 h)
    rcases h' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have h' := (q3 i b).mp (q0 h)
    subst h'; exact Or.inr (Or.inr rfl)

/-! ### Minimal dominating sets via q27 neighbours -/

def nb {n : ℕ} (u w : V n) : Prop := w = u ∨ Adj w u

lemma q9 {n : ℕ} (S : Finset (V n)) : MinimalDominating S ↔
    Dominating S ∧ ∀ v ∈ S, ∃ u, nb v u ∧ ∀ w, nb u w → w ∈ S → w = v := by
  unfold MinimalDominating
  constructor
  · rintro ⟨hD, hM⟩
    refine ⟨hD, fun v hv => ?_⟩
    have hT := hM (S.erase v) (Finset.mem_ssubsets.mpr (Finset.erase_ssubset hv))
    unfold Dominating at hT
    push Not at hT
    obtain ⟨u, hu1, hu2⟩ := hT
    have key : ∀ w, nb u w → w ∈ S → w = v := by
      intro w hn hw
      by_contra hne
      rcases hn with h | h
      · subst h; exact hu1 (Finset.mem_erase.mpr ⟨hne, hw⟩)
      · exact hu2 w (Finset.mem_erase.mpr ⟨hne, hw⟩) h
    refine ⟨u, ?_, key⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have q101 : u ∉ S := fun h => hu1 (Finset.mem_erase.mpr ⟨huv, h⟩)
      rcases hD u with h | ⟨w, hw, ha⟩
      · exact absurd h q101
      · have e := key w (Or.inr ha) hw
        subst e; exact q0 ha
  · rintro ⟨hD, hP⟩
    refine ⟨hD, fun T hT hTD => ?_⟩
    rw [Finset.mem_ssubsets] at hT
    obtain ⟨v, hvS, hvT⟩ := Finset.exists_of_ssubset hT
    obtain ⟨u, _, hu⟩ := hP v hvS
    rcases hTD u with h | ⟨w, hw, ha⟩
    · have e := hu u (Or.inl rfl) (hT.1 h); subst e; exact hvT h
    · have e := hu w (Or.inr ha) (hT.1 hw); subst e; exact hvT hw

/-- a q27 neighbour of a cycle vertex `i ∈ S` is one of four vertices -/
lemma q39 {n : ℕ} (S : Finset (V n)) (i : Fin (2 * n))
    (h : ∃ u, nb (Sum.inl i) u ∧ ∀ w, nb u w → w ∈ S → w = Sum.inl i) :
    (∀ w, nb (Sum.inl i) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inl (sc i)) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inl (pd i)) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inr (q7 i)) w → w ∈ S → w = Sum.inl i) := by
  obtain ⟨u, hu, hP⟩ := h
  rcases hu with rfl | hu
  · exact Or.inl hP
  · rcases q14 i u hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr (Or.inl hP))
    · exact Or.inr (Or.inr (Or.inr hP))

/-! ### Connectivity -/

lemma q57 {n : ℕ} {S : Finset (V n)} (hC : Connected S) {v w : V n} (hv : v ∈ S) (hw : w ∈ S)
    (hne : v ≠ w) : ∃ u ∈ S, Adj v u := by
  obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {v} (by simpa using hv) (by simp)
    (fun h => hne (by rw [← h] at hw; exact (Finset.mem_singleton.mp hw).symm))
  rw [Finset.mem_singleton] at hx
  subst hx
  exact ⟨y, hy, hxy⟩


/-! ### Apices -/

lemma q1 {n : ℕ} {u w : V n} (h : Adj w u) : nb u w := Or.inr h

theorem q44 {n : ℕ} (S : Finset (V n)) (hM : MinimalDominating S) (hC : Connected S) :
    ¬ (Sum.inr 0 ∈ S ∧ Sum.inr 1 ∈ S) := by
  rintro ⟨h0, h1⟩
  have q49 : ∀ b : Fin 2, (Sum.inr b : V n) ∈ S := by
    intro b; fin_cases b
    · exact h0
    · exact h1
  have q102 : ∀ i, (Sum.inl i : V n) ∉ S := by
    intro i hi
    obtain ⟨_, hP⟩ := (q9 S).mp hM
    rcases q39 S i (hP _ hi) with h | h | h | h
    · exact absurd (h _ (q1 (q0 (q42 i))) (q49 _)) (by simp)
    · exact absurd (h _ (q1 (q0 (q42 _))) (q49 _)) (by simp)
    · exact absurd (h _ (q1 (q0 (q42 _))) (q49 _)) (by simp)
    · exact absurd (h _ (Or.inl rfl) (q49 _)) (by simp)
  obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {Sum.inr 0} (by simpa using h0) (by simp)
    (fun h => by
      have := h ▸ h1
      simp at this)
  rw [Finset.mem_singleton] at hx
  subst hx
  rcases y with j | c
  · exact q102 j hy
  · exact q36 _ _ hxy

lemma q17 {n : ℕ} (hn : 3 ≤ n) (i u : Fin (2 * n)) (hu : u = pd i ∨ u = i ∨ u = sc i) :
    u ≠ sc (sc (sc i)) ∧ ¬ Adj (Sum.inl u : V n) (Sum.inl (sc (sc (sc i)))) := by
  rw [q37]
  have hi := i.isLt
  have e1 := q8 i
  have e2 := q8 (sc i)
  have e3 := q8 (sc (sc i))
  have e4 := q8 u
  have e5 := q12 u
  have e6 := q12 i
  have hu' : u.val = (pd i).val ∨ u.val = i.val ∨ u.val = (sc i).val := by
    rcases hu with rfl | rfl | rfl <;> simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Fin.val h
    split_ifs at e1 e2 e3 e6 <;> omega
  · rcases h with h | h <;> have h' := congrArg Fin.val h <;> split_ifs at e1 e2 e3 e4 e5 e6 <;> omega

theorem q59 {n : ℕ} (hn : 3 ≤ n) (S : Finset (V n)) (hM : MinimalDominating S)
    (hC : Connected S) : Sum.inr 0 ∈ S ∨ Sum.inr 1 ∈ S := by
  by_contra hno
  push Not at hno
  have hap : ∀ b : Fin 2, (Sum.inr b : V n) ∉ S := by
    intro b; fin_cases b
    · exact hno.1
    · exact hno.2
  obtain ⟨hD, hP⟩ := (q9 S).mp hM
  -- members are cycle vertices
  have q96 : ∀ v ∈ S, ∃ i, v = (Sum.inl i : V n) := by
    intro v hv
    rcases v with i | b
    · exact ⟨i, rfl⟩
    · exact absurd hv (hap b)
  -- a member of each parity
  have q95 : ∀ b : Fin 2, ∃ i, q7 i = b ∧ (Sum.inl i : V n) ∈ S := by
    intro b
    rcases hD (Sum.inr b) with h | ⟨u, hu, ha⟩
    · exact absurd h (hap b)
    · obtain ⟨i, rfl⟩ := q96 u hu
      exact ⟨i, (q3 i b).mp ha, hu⟩
  -- every member has a cycle neighbour in S
  have q75 : ∀ i, (Sum.inl i : V n) ∈ S → (Sum.inl (sc i) : V n) ∈ S ∨ (Sum.inl (pd i) : V n) ∈ S := by
    intro i hi
    obtain ⟨j, hj, hjS⟩ := q95 (q13 (q7 i))
    have hne : (Sum.inl i : V n) ≠ Sum.inl j := by
      intro h; rw [Sum.inl.injEq] at h; subst h; exact q48 _ hj.symm
    obtain ⟨u, hu, ha⟩ := q57 hC hi hjS hne
    rcases q14 i u (q0 ha) with rfl | rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
    · exact absurd hu (hap _)
  -- the three-vertex window
  have q100 : ∃ i, ∀ v ∈ S, v = Sum.inl (pd i) ∨ v = Sum.inl i ∨ v = Sum.inl (sc i) := by
    by_cases hα : ∃ i, (Sum.inl i : V n) ∈ S ∧
        ∀ w, nb (Sum.inr (q7 i)) w → w ∈ S → w = Sum.inl i
    · obtain ⟨i, hi, hPi⟩ := hα
      refine ⟨i, fun v hv => ?_⟩
      obtain ⟨j, rfl⟩ := q96 v hv
      by_cases hji : j = i
      · subst hji; exact Or.inr (Or.inl rfl)
      have hpj : q7 j ≠ q7 i := by
        intro h
        have := hPi (Sum.inl j) (q1 ((q3 j _).mpr h)) hv
        exact hji (Sum.inl.inj this)
      rcases q75 j hv with h | h
      · have hk : q7 (sc j) = q7 i := by
          rw [q34]; rcases q6 (q7 i) (q7 j) with h' | h'
          · exact absurd h' hpj
          · rw [h']; apply Fin.ext; simp [q13]; omega
        have := hPi _ (q1 ((q3 _ _).mpr hk)) h
        have := Sum.inl.inj this
        left; rw [← this, q19]
      · have hk : q7 (pd j) = q7 i := by
          rw [q35]; rcases q6 (q7 i) (q7 j) with h' | h'
          · exact absurd h' hpj
          · rw [h']; apply Fin.ext; simp [q13]; omega
        have := hPi _ (q1 ((q3 _ _).mpr hk)) h
        have := Sum.inl.inj this
        right; right; rw [← this, q20]
    · push Not at hα
      -- every member has a cycle q27 neighbour
      have hcp : ∀ i, (Sum.inl i : V n) ∈ S →
          ((Sum.inl (sc i) : V n) ∉ S ∧ (Sum.inl (sc (sc i)) : V n) ∉ S) ∨
          ((Sum.inl (pd i) : V n) ∉ S ∧ (Sum.inl (pd (pd i)) : V n) ∉ S) := by
        intro i hi
        rcases q39 S i (hP _ hi) with h | h | h | h
        · exfalso
          rcases q75 i hi with h' | h'
          · exact q53 i (Sum.inl.inj (h _ (q1 (q0 (q15 i))) h'))
          · exact q54 i (Sum.inl.inj (h _ (q1 (q0 (q16 i))) h'))
        · left
          refine ⟨fun h' => q53 i (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
          have := Sum.inl.inj (h _ (q1 (q0 (q15 _))) h')
          have h2 := congrArg pd this
          rw [q19] at h2
          exact q21 hn i h2
        · right
          refine ⟨fun h' => q54 i (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
          have := Sum.inl.inj (h _ (q1 (q0 (q16 _))) h')
          have h2 := congrArg sc this
          rw [q20] at h2
          exact q21 hn i h2.symm
        · obtain ⟨w, hw1, hw2, hw3⟩ := hα i hi
          exact absurd (h w hw1 hw2) hw3
      obtain ⟨i, -, hiS⟩ := q95 0
      refine ⟨i, ?_⟩
      have q56 : ∀ (x : Fin (2 * n)) (y : V n), y ∈ S → Adj (Sum.inl x) y →
          y = Sum.inl (sc x) ∨ y = Sum.inl (pd x) := by
        intro x y hy ha
        rcases q14 x y (q0 ha) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; exact absurd hy (hap _)
      have q68 : ∀ k : Fin (2 * n), (Sum.inl k : V n) ∈ S →
          (∀ y ∈ S, (Adj (Sum.inl i) y ∨ Adj (Sum.inl k) y) → y = Sum.inl i ∨ y = Sum.inl k) →
          ∀ v ∈ S, v = Sum.inl i ∨ v = Sum.inl k := by
        intro k hk hcl
        by_contra hcon
        push Not at hcon
        obtain ⟨v, hv, hv1, hv2⟩ := hcon
        obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {Sum.inl i, Sum.inl k}
          (Finset.mem_powerset.mpr <| by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hiS
            · exact hk)
          (by simp)
          (fun h => by
            have := h ▸ hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h'
            · exact hv1 h'
            · exact hv2 h')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hyA
        push Not at hyA
        rcases hx with rfl | rfl
        · rcases hcl y hy (Or.inl hxy) with h | h
          · exact hyA.1 h
          · exact hyA.2 h
        · rcases hcl y hy (Or.inr hxy) with h | h
          · exact hyA.1 h
          · exact hyA.2 h
      rcases hcp i hiS with ⟨hs1, hs2⟩ | ⟨hp1, hp2⟩
      · have hpi : (Sum.inl (pd i) : V n) ∈ S := by
          rcases q75 i hiS with h | h
          · exact absurd h hs1
          · exact h
        have hk2 : (Sum.inl (pd (pd i)) : V n) ∉ S := by
          rcases hcp (pd i) hpi with ⟨h1, _⟩ | ⟨h2, _⟩
          · rw [q20] at h1; exact absurd hiS h1
          · exact h2
        have := q68 (pd i) hpi (by
          intro y hy ha
          rcases ha with ha | ha
          · rcases q56 i y hy ha with rfl | rfl
            · exact absurd hy hs1
            · exact Or.inr rfl
          · rcases q56 (pd i) y hy ha with rfl | rfl
            · rw [q20]; exact Or.inl rfl
            · exact absurd hy hk2)
        intro v hv
        rcases this v hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · have hsi : (Sum.inl (sc i) : V n) ∈ S := by
          rcases q75 i hiS with h | h
          · exact h
          · exact absurd h hp1
        have hk2 : (Sum.inl (sc (sc i)) : V n) ∉ S := by
          rcases hcp (sc i) hsi with ⟨h2, _⟩ | ⟨h1, _⟩
          · exact h2
          · rw [q19] at h1; exact absurd hiS h1
        have := q68 (sc i) hsi (by
          intro y hy ha
          rcases ha with ha | ha
          · rcases q56 i y hy ha with rfl | rfl
            · exact Or.inr rfl
            · exact absurd hy hp1
          · rcases q56 (sc i) y hy ha with rfl | rfl
            · exact absurd hy hk2
            · rw [q19]; exact Or.inl rfl)
        intro v hv
        rcases this v hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  obtain ⟨i, hi⟩ := q100
  have hx := hD (Sum.inl (sc (sc (sc i))))
  rcases hx with hx | ⟨u, hu, ha⟩
  · rcases hi _ hx with h | h | h <;> have h' := Sum.inl.inj h
    · exact (q17 hn i (pd i) (Or.inl rfl)).1 h'.symm
    · exact (q17 hn i i (Or.inr (Or.inl rfl))).1 h'.symm
    · exact (q17 hn i (sc i) (Or.inr (Or.inr rfl))).1 h'.symm
  · rcases hi u hu with rfl | rfl | rfl
    · exact (q17 hn i (pd i) (Or.inl rfl)).2 ha
    · exact (q17 hn i i (Or.inr (Or.inl rfl))).2 ha
    · exact (q17 hn i (sc i) (Or.inr (Or.inr rfl))).2 ha


/-! ### One apex: characterisation -/

lemma q18 (b : Fin 2) : q13 (q13 b) = b := by
  apply Fin.ext; simp only [q13]; omega

lemma q11 {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : q7 i = b ∨ q7 i = q13 b := q6 b (q7 i)

def q98 {n : ℕ} (S : Finset (V n)) (b : Fin 2) : Prop :=
  (∃ o, q7 o = q13 b ∧ (Sum.inl o : V n) ∈ S ∧ ∀ i, q7 i = q13 b → (Sum.inl i : V n) ∈ S → i = o) ∧
  (∀ i, q7 i = q13 b → (Sum.inl (pd i) : V n) ∈ S ∨ (Sum.inl (sc i) : V n) ∈ S) ∧
  (∀ i, q7 i = b → (Sum.inl i : V n) ∈ S →
    ((Sum.inl (pd i) : V n) ∉ S ∧ (Sum.inl (pd (pd i)) : V n) ∉ S) ∨
    ((Sum.inl (sc i) : V n) ∉ S ∧ (Sum.inl (sc (sc i)) : V n) ∉ S)) ∧
  (∃ w, q7 w = b ∧ (Sum.inl w : V n) ∉ S ∧ (Sum.inl (pd w) : V n) ∉ S ∧ (Sum.inl (sc w) : V n) ∉ S)

lemma q61 {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : sc (sc i) ≠ i := by
  intro h
  have h2 := congrArg pd h
  rw [q19] at h2
  exact q21 hn i h2

lemma q63 {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : pd (pd i) ≠ i := by
  intro h
  have h2 := congrArg sc h
  rw [q20] at h2
  exact q21 hn i h2.symm

theorem q69 {n : ℕ} (hn : 3 ≤ n) (S : Finset (V n)) (b : Fin 2) (hb : (Sum.inr b : V n) ∈ S)
    (hM : MinimalDominating S) (hC : Connected S) : (Sum.inr (q13 b) : V n) ∉ S ∧ q98 S b := by
  have hnb : (Sum.inr (q13 b) : V n) ∉ S := by
    intro h
    apply q44 S hM hC
    rcases q6 0 b with rfl | rfl
    · exact ⟨hb, h⟩
    · rw [q18] at h
      exact ⟨h, hb⟩
  refine ⟨hnb, ?_⟩
  obtain ⟨hD, hP⟩ := (q9 S).mp hM
  -- the S-neighbours of an opposite member lie on the cycle
  have onb : ∀ o, q7 o = q13 b → (Sum.inl o : V n) ∈ S →
      (Sum.inl (pd o) : V n) ∈ S ∨ (Sum.inl (sc o) : V n) ∈ S := by
    intro o ho hoS
    obtain ⟨u, hu, ha⟩ := q57 hC hoS hb (by simp)
    rcases q14 o u (q0 ha) with rfl | rfl | rfl
    · exact Or.inr hu
    · exact Or.inl hu
    · rw [ho] at hu; exact absurd hu hnb
  have q79 : ∀ o : Fin (2 * n), q7 o = q13 b → q7 (sc o) = b := by
    intro o ho; rw [q34, ho, q18]
  have q80 : ∀ o : Fin (2 * n), q7 o = q13 b → q7 (pd o) = b := by
    intro o ho; rw [q35, ho, q18]
  obtain ⟨o, ho, hoS⟩ : ∃ o, q7 o = q13 b ∧ (Sum.inl o : V n) ∈ S := by
    rcases hD (Sum.inr (q13 b)) with h | ⟨u, hu, ha⟩
    · exact absurd h hnb
    · rcases u with i | c
      · exact ⟨i, (q3 i _).mp ha, hu⟩
      · exact absurd ha (q36 _ _)
  refine ⟨⟨o, ho, hoS, ?_⟩, ?_, ?_, ?_⟩
  · -- uniqueness of the opposite member
    rcases q39 S o (hP _ hoS) with h | h | h | h
    · exfalso
      rcases onb o ho hoS with h' | h'
      · exact q54 o (Sum.inl.inj (h _ (q1 (q0 (q16 o))) h'))
      · exact q53 o (Sum.inl.inj (h _ (q1 (q0 (q15 o))) h'))
    · exfalso
      have := h (Sum.inr b) (q1 ((q25 _ _).mpr (by rw [← q79 o ho]; rfl))) hb
      simp at this
    · exfalso
      have := h (Sum.inr b) (q1 ((q25 _ _).mpr (by rw [← q80 o ho]; rfl))) hb
      simp at this
    · intro i hi hiS
      rw [ho] at h
      exact Sum.inl.inj (h _ (q1 ((q3 i _).mpr hi)) hiS)
  · intro i hi
    by_cases hiS : (Sum.inl i : V n) ∈ S
    · exact onb i hi hiS
    · rcases hD (Sum.inl i) with h | ⟨u, hu, ha⟩
      · exact absurd h hiS
      · rcases q14 i u ha with rfl | rfl | rfl
        · exact Or.inr hu
        · exact Or.inl hu
        · rw [hi] at hu; exact absurd hu hnb
  · intro e he heS
    rcases q39 S e (hP _ heS) with h | h | h | h
    · exfalso
      have := h (Sum.inr b) (q1 ((q25 _ _).mpr (by rw [← he]; rfl))) hb
      simp at this
    · right
      refine ⟨fun h' => q53 e (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
      exact q61 hn e (Sum.inl.inj (h _ (q1 (q0 (q15 _))) h'))
    · left
      refine ⟨fun h' => q54 e (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
      exact q63 hn e (Sum.inl.inj (h _ (q1 (q0 (q16 _))) h'))
    · exfalso
      rw [he] at h
      have := h (Sum.inr b) (Or.inl rfl) hb
      simp at this
  · obtain ⟨u, hu, hPu⟩ := hP _ hb
    rcases hu with rfl | hu
    · exfalso
      rcases onb o ho hoS with h' | h'
      · have := hPu _ (q1 ((q3 _ _).mpr (q80 o ho))) h'; simp at this
      · have := hPu _ (q1 ((q3 _ _).mpr (q79 o ho))) h'; simp at this
    · rcases u with w | c
      · have hw : q7 w = b := (q3 w b).mp hu
        refine ⟨w, hw, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
        · have := hPu _ (Or.inl rfl) h'; simp at this
        · have := hPu _ (q1 (q0 (q16 w))) h'; simp at this
        · have := hPu _ (q1 (q0 (q15 w))) h'; simp at this
      · exact absurd hu (q36 _ _)

theorem q70 {n : ℕ} (S : Finset (V n)) (b : Fin 2) (hb : (Sum.inr b : V n) ∈ S)
    (hnb : (Sum.inr (q13 b) : V n) ∉ S) (h : q98 S b) : Connected S ∧ MinimalDominating S := by
  obtain ⟨⟨o, ho, hoS, huniq⟩, hCb, hCc, ⟨w, hw, hw1, hw2, hw3⟩⟩ := h
  have q79 : ∀ o : Fin (2 * n), q7 o = q13 b → q7 (sc o) = b := by
    intro o ho; rw [q34, ho, q18]
  have q80 : ∀ o : Fin (2 * n), q7 o = q13 b → q7 (pd o) = b := by
    intro o ho; rw [q35, ho, q18]
  -- members are the apex b and cycle vertices
  have q89 : ∀ c : Fin 2, (Sum.inr c : V n) ∈ S → c = b := by
    intro c hc
    rcases q6 b c with h | h
    · exact h
    · subst h; exact absurd hc hnb
  -- an even neighbour of the opposite member
  obtain ⟨e, he, heS, hoe⟩ : ∃ e, q7 e = b ∧ (Sum.inl e : V n) ∈ S ∧ Adj (Sum.inl e : V n) (Sum.inl o) := by
    rcases hCb o ho with h | h
    · exact ⟨pd o, q80 o ho, h, q0 (q16 o)⟩
    · exact ⟨sc o, q79 o ho, h, q0 (q15 o)⟩
  refine ⟨⟨⟨_, hb⟩, fun A hA hAne hAS => ?_⟩, (q9 S).mpr ⟨fun v => ?_, fun v hv => ?_⟩⟩
  · rw [Finset.mem_powerset] at hA
    by_cases hbA : (Sum.inr b : V n) ∈ A
    · obtain ⟨v, hvS, hvA⟩ : ∃ v ∈ S, v ∉ A := by
        by_contra hcon
        push Not at hcon
        exact hAS (Finset.Subset.antisymm hA hcon)
      rcases v with i | c
      · rcases q11 i b with hi | hi
        · exact ⟨_, hbA, _, hvS, hvA, (q25 i b).mpr (by rw [← hi]; rfl)⟩
        · have hio := huniq i hi hvS
          subst hio
          by_cases heA : (Sum.inl e : V n) ∈ A
          · exact ⟨_, heA, _, hvS, hvA, hoe⟩
          · exact ⟨_, hbA, _, heS, heA, (q25 e b).mpr (by rw [← he]; rfl)⟩
      · have := q89 c hvS; subst this; exact absurd hbA hvA
    · obtain ⟨u, huA⟩ := hAne
      have huS := hA huA
      rcases u with i | c
      · rcases q11 i b with hi | hi
        · exact ⟨_, huA, _, hb, hbA, (q3 i b).mpr hi⟩
        · have hio := huniq i hi huS
          subst hio
          by_cases heA : (Sum.inl e : V n) ∈ A
          · exact ⟨_, heA, _, hb, hbA, (q3 e b).mpr he⟩
          · exact ⟨_, huA, _, heS, heA, q0 hoe⟩
      · have := q89 c huS; subst this; exact absurd huA hbA
  · -- domination
    rcases v with i | c
    · rcases q11 i b with hi | hi
      · exact Or.inr ⟨_, hb, (q25 i b).mpr (by rw [← hi]; rfl)⟩
      · by_cases hiS : (Sum.inl i : V n) ∈ S
        · exact Or.inl hiS
        · rcases hCb i hi with h | h
          · exact Or.inr ⟨_, h, q0 (q16 i)⟩
          · exact Or.inr ⟨_, h, q0 (q15 i)⟩
    · rcases q6 b c with h | h
      · subst h; exact Or.inl hb
      · subst h; exact Or.inr ⟨_, hoS, (q3 o _).mpr ho⟩
  · -- q27 neighbours
    rcases v with i | c
    · rcases q11 i b with hi | hi
      · rcases hCc i hi hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨Sum.inl (pd i), q1 (q0 (q16 i)), fun x hx hxS => ?_⟩
          rcases hx with rfl | hx
          · exact absurd hxS h1
          · rcases q14 (pd i) x hx with rfl | rfl | rfl
            · rw [q20]
            · exact absurd hxS h2
            · rw [q35, hi] at hxS
              exact absurd hxS hnb
        · refine ⟨Sum.inl (sc i), q1 (q0 (q15 i)), fun x hx hxS => ?_⟩
          rcases hx with rfl | hx
          · exact absurd hxS h1
          · rcases q14 (sc i) x hx with rfl | rfl | rfl
            · exact absurd hxS h2
            · rw [q19]
            · rw [q34, hi] at hxS
              exact absurd hxS hnb
      · have hio := huniq i hi hv
        subst hio
        refine ⟨Sum.inr (q13 b), q1 ((q3 _ _).mpr hi), fun x hx hxS => ?_⟩
        rcases hx with rfl | hx
        · exact absurd hxS hnb
        · rcases x with j | c
          · rw [huniq j ((q3 j _).mp hx) hxS]
          · exact absurd hx (q36 _ _)
    · have := q89 c hv
      subst this
      refine ⟨Sum.inl w, q1 ((q3 w c).mpr hw), fun x hx hxS => ?_⟩
      rcases hx with rfl | hx
      · exact absurd hxS hw1
      · rcases q14 w x hx with rfl | rfl | rfl
        · exact absurd hxS hw3
        · exact absurd hxS hw2
        · rw [hw]


/-! ### Columns -/

def cv {n : ℕ} (b : Fin 2) (k : Fin n) : Fin (2 * n) := ⟨2 * k.val + b.val, by omega⟩

def ov {n : ℕ} (b : Fin 2) (k : Fin n) : Fin (2 * n) := sc (cv b k)

def nx {n : ℕ} (k : Fin n) : Fin n := ⟨(k.val + 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def pv {n : ℕ} (k : Fin n) : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

lemma q24 {n : ℕ} (k : Fin n) : (nx k).val = if k.val + 1 = n then 0 else k.val + 1 := q22 k.isLt

lemma q23 {n : ℕ} (k : Fin n) : (pv k).val = if k.val = 0 then n - 1 else k.val - 1 := by
  unfold pv
  simp only
  split_ifs with h
  · rw [h, Nat.mod_eq_of_lt (by have := k.isLt; omega)]; omega
  · rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]

lemma q30 {n : ℕ} (k : Fin n) : pv (nx k) = k := by
  apply Fin.ext; rw [q23, q24]; have := k.isLt
  by_cases h : k.val + 1 = n
  · rw [if_pos h, if_pos rfl]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

lemma q43 {n : ℕ} (k : Fin n) : nx (pv k) = k := by
  apply Fin.ext; rw [q24, q23]; have := k.isLt
  by_cases h : k.val = 0
  · rw [if_pos h, if_pos (by omega)]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

lemma q41 {n : ℕ} (b : Fin 2) (k : Fin n) : q7 (cv b k) = b := by
  apply Fin.ext; simp only [q7, cv]; omega

lemma q40 {n : ℕ} (b : Fin 2) (k : Fin n) : q7 (ov b k) = q13 b := by
  unfold ov; rw [q34, q41]

lemma q29 {n : ℕ} (b : Fin 2) (i : Fin (2 * n)) (h : q7 i = b) : ∃ k : Fin n, cv b k = i := by
  have h' := congrArg Fin.val h
  simp only [q7] at h'
  exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp only [cv]; omega)⟩

lemma q28 {n : ℕ} (b : Fin 2) (i : Fin (2 * n)) (h : q7 i = q13 b) : ∃ k : Fin n, ov b k = i := by
  obtain ⟨k, hk⟩ := q29 b (pd i) (by rw [q35, h, q18])
  exact ⟨k, by unfold ov; rw [hk, q20]⟩

lemma q67 {n : ℕ} (b : Fin 2) {k k' : Fin n} (h : cv b k = cv b k') : k = k' := by
  have := congrArg Fin.val h; simp only [cv] at this; exact Fin.ext (by omega)

lemma q65 {n : ℕ} (b : Fin 2) {k k' : Fin n} (h : ov b k = ov b k') : k = k' := by
  have := congrArg pd h; unfold ov at this; rw [q19, q19] at this; exact q67 b this

lemma q46 {n : ℕ} (b : Fin 2) (k k' : Fin n) : cv b k ≠ ov b k' := by
  intro h; have := congrArg q7 h; rw [q41, q40] at this; exact q48 b this.symm

lemma q55 {n : ℕ} (b : Fin 2) (k : Fin n) : pd (cv b k) = ov b (pv k) := by
  apply Fin.ext
  unfold ov
  rw [q12, q8]
  have h3 := q23 k
  have hv1 : (cv b k).val = 2 * k.val + b.val := rfl
  have hv2 : (cv b (pv k)).val = 2 * (pv k).val + b.val := rfl
  rw [hv1, hv2]
  generalize (pv k).val = m at h3 ⊢
  have := k.isLt; have := b.isLt
  split_ifs at h3 ⊢ <;> omega

lemma q62 {n : ℕ} (b : Fin 2) (k : Fin n) : sc (ov b k) = cv b (nx k) := by
  have h := q55 b (nx k)
  rw [q30] at h
  rw [← h, q20]

lemma q64 {n : ℕ} (b : Fin 2) (k : Fin n) : pd (ov b k) = cv b k := q19 _

/-! ### Sets from columns -/

def q10 {n : ℕ} (j : Fin n) (e : Fin n → Bool) : Prop :=
  (∀ k, e k = true ∨ e (nx k) = true) ∧
  (∀ k, e k = true → (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false)) ∧
  (∃ k, e k = false ∧ pv k ≠ j ∧ k ≠ j)

instance {n : ℕ} (j : Fin n) (e : Fin n → Bool) : Decidable (q10 j e) := by unfold q10; infer_instance

def mk {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) : Finset (V n) :=
  univ.filter (fun v => v = Sum.inr b ∨ (∃ k, v = Sum.inl (cv b k) ∧ e k = true) ∨ v = Sum.inl (ov b j))

lemma q31 {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (c : Fin 2) :
    (Sum.inr c : V n) ∈ mk b j e ↔ c = b := by
  simp [mk]

lemma q2 {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (k : Fin n) :
    (Sum.inl (cv b k) : V n) ∈ mk b j e ↔ e k = true := by
  simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inl.injEq, false_or]
  constructor
  · rintro (⟨k', hk', he⟩ | h)
    · rw [q67 b hk']; exact he
    · exact absurd h (q46 b k j)
  · intro h; exact Or.inl ⟨k, rfl, h⟩

lemma q4 {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (k : Fin n) :
    (Sum.inl (ov b k) : V n) ∈ mk b j e ↔ k = j := by
  simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inl.injEq, false_or]
  constructor
  · rintro (⟨k', hk', _⟩ | h)
    · exact absurd hk'.symm (q46 b k' k)
    · exact q65 b h
  · intro h; subst h; exact Or.inr rfl

lemma q5 (x : Bool) : ¬ (x = true) ↔ x = false := by cases x <;> simp

theorem q66 {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) : q98 (mk b j e) b ↔ q10 j e := by
  unfold q98 q10
  have hCa : ∃ o, q7 o = q13 b ∧ (Sum.inl o : V n) ∈ mk b j e ∧
      ∀ i, q7 i = q13 b → (Sum.inl i : V n) ∈ mk b j e → i = o := by
    refine ⟨ov b j, q40 b j, (q4 b j e j).mpr rfl, fun i hi hiS => ?_⟩
    obtain ⟨k, rfl⟩ := q28 b i hi
    rw [q4] at hiS
    rw [hiS]
  have e1 : (∀ i, q7 i = q13 b → (Sum.inl (pd i) : V n) ∈ mk b j e ∨ (Sum.inl (sc i) : V n) ∈ mk b j e) ↔
      ∀ k, e k = true ∨ e (nx k) = true := by
    constructor
    · intro h k
      have := h (ov b k) (q40 b k)
      rwa [q64, q62, q2, q2] at this
    · intro h i hi
      obtain ⟨k, rfl⟩ := q28 b i hi
      rw [q64, q62, q2, q2]
      exact h k
  have e2 : (∀ i, q7 i = b → (Sum.inl i : V n) ∈ mk b j e →
      ((Sum.inl (pd i) : V n) ∉ mk b j e ∧ (Sum.inl (pd (pd i)) : V n) ∉ mk b j e) ∨
      ((Sum.inl (sc i) : V n) ∉ mk b j e ∧ (Sum.inl (sc (sc i)) : V n) ∉ mk b j e)) ↔
      ∀ k, e k = true → (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false) := by
    have key : ∀ k : Fin n,
        ((Sum.inl (pd (cv b k)) : V n) ∉ mk b j e ∧ (Sum.inl (pd (pd (cv b k))) : V n) ∉ mk b j e) ∨
        ((Sum.inl (sc (cv b k)) : V n) ∉ mk b j e ∧ (Sum.inl (sc (sc (cv b k))) : V n) ∉ mk b j e) ↔
        (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false) := by
      intro k
      rw [q55, q64, show sc (cv b k) = ov b k from rfl, q62, q4, q2, q4,
        q2, q5, q5]
    constructor
    · intro h k hk
      exact (key k).mp (h (cv b k) (q41 b k) ((q2 b j e k).mpr hk))
    · intro h i hi hiS
      obtain ⟨k, rfl⟩ := q29 b i hi
      rw [q2] at hiS
      exact (key k).mpr (h k hiS)
  have e3 : (∃ w, q7 w = b ∧ (Sum.inl w : V n) ∉ mk b j e ∧ (Sum.inl (pd w) : V n) ∉ mk b j e ∧
      (Sum.inl (sc w) : V n) ∉ mk b j e) ↔ ∃ k, e k = false ∧ pv k ≠ j ∧ k ≠ j := by
    constructor
    · rintro ⟨w, hw, h1, h2, h3⟩
      obtain ⟨k, rfl⟩ := q29 b w hw
      rw [q2, q5] at h1
      rw [q55, q4] at h2
      rw [show sc (cv b k) = ov b k from rfl, q4] at h3
      exact ⟨k, h1, h2, h3⟩
    · rintro ⟨k, h1, h2, h3⟩
      refine ⟨cv b k, q41 b k, ?_, ?_, ?_⟩
      · rw [q2, q5]; exact h1
      · rw [q55, q4]; exact h2
      · rw [show sc (cv b k) = ov b k from rfl, q4]; exact h3
  rw [e1, e2, e3]
  exact ⟨fun h => h.2, fun h => ⟨hCa, h⟩⟩


/-! ### Counting -/

theorem q71 {n : ℕ} (hn : 3 ≤ n) (b : Fin 2) :
    ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr b : V n) ∈ S)).card =
    ((univ : Finset (Fin n × (Fin n → Bool))).filter (fun p => q10 p.1 p.2)).card := by
  symm
  refine Finset.card_bij (fun p _ => mk b p.1 p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hb : (Sum.inr b : V n) ∈ mk b p.1 p.2 := (q31 _ _ _ _).mpr rfl
    have hnb : (Sum.inr (q13 b) : V n) ∉ mk b p.1 p.2 := by
      rw [q31]; exact q48 b
    exact ⟨q70 _ b hb hnb ((q66 b p.1 p.2).mpr hp), hb⟩
  · intro p _ q _ h
    have hj : p.1 = q.1 := by
      have : (Sum.inl (ov b p.1) : V n) ∈ mk b q.1 q.2 := h ▸ (q4 b p.1 p.2 p.1).mpr rfl
      exact (q4 b q.1 q.2 p.1).mp this
    have he : p.2 = q.2 := by
      funext k
      have := congrArg (fun S => (Sum.inl (cv b k) : V n) ∈ S) h
      simp only [q2] at this
      exact Bool.eq_iff_iff.mpr (Iff.of_eq this)
    exact Prod.ext hj he
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨⟨hC, hM⟩, hb⟩ := hS
    obtain ⟨hnb, hcnd⟩ := q69 hn S b hb hM hC
    obtain ⟨o, ho, hoS, huniq⟩ := hcnd.1
    obtain ⟨j, rfl⟩ := q28 b o ho
    have hS : mk b j (fun k => decide ((Sum.inl (cv b k) : V n) ∈ S)) = S := by
      ext v
      rcases v with i | c
      · rcases q11 i b with hi | hi
        · obtain ⟨k, rfl⟩ := q29 b i hi
          rw [q2, decide_eq_true_iff]
        · obtain ⟨k, rfl⟩ := q28 b i hi
          rw [q4]
          constructor
          · intro h; subst h; exact hoS
          · intro h; exact q65 b (huniq _ (q40 b k) h)
      · rw [q31]
        constructor
        · intro h; subst h; exact hb
        · intro h
          rcases q6 b c with h' | h'
          · exact h'
          · subst h'; exact absurd h hnb
    refine ⟨(j, fun k => decide ((Sum.inl (cv b k) : V n) ∈ S)), ?_, hS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← q66 b, hS]
    exact hcnd

theorem q81 {n : ℕ} (hn : 3 ≤ n) :
    a n = ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr 0 : V n) ∈ S)).card +
    ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr 1 : V n) ∈ S)).card := by
  unfold a
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases q59 hn S h.2 h.1 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · rw [Finset.disjoint_filter]
    intro S _ h1 h2
    exact q44 S h1.1.2 h1.1.1 ⟨h1.2, h2.2⟩

theorem q52 {n : ℕ} :
    ((univ : Finset (Fin n × (Fin n → Bool))).filter (fun p => q10 p.1 p.2)).card =
    ∑ j : Fin n, ((univ : Finset (Fin n → Bool)).filter (fun e => q10 j e)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

lemma q60 {n : ℕ} (k j : Fin n) : pv k = j ↔ k = nx j := by
  constructor
  · intro h; rw [← h, q43]
  · intro h; rw [h, q30]

lemma q99 {n : ℕ} {k k' : Fin n} (h : nx k = nx k') : k = k' := by
  rw [← q30 k, h, q30]

theorem q33 {n : ℕ} (j : Fin n) (e : Fin n → Bool) :
    q10 (nx j) (fun k => e (pv k)) ↔ q10 j e := by
  unfold q10
  have q49 : ∀ P : Fin n → Prop, (∀ k, P k) ↔ ∀ k, P (nx k) := by
    intro P
    exact ⟨fun h k => h _, fun h k => by rw [← q43 k]; exact h _⟩
  have hex : ∀ P : Fin n → Prop, (∃ k, P k) ↔ ∃ k, P (nx k) := by
    intro P
    exact ⟨fun ⟨k, hk⟩ => ⟨pv k, by rw [q43]; exact hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  rw [q49, q49 (fun k => e (pv k) = true → _), hex]
  simp only [q30]
  have e1 : ∀ k : Fin n, (k ≠ nx j ↔ pv k ≠ j) := fun k => by rw [ne_eq, ne_eq, q60]
  simp only [e1, q30]

theorem q51 {n : ℕ} (j : Fin n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => q10 j e)).card =
    ((univ : Finset (Fin n → Bool)).filter (fun e => q10 (nx j) e)).card := by
  refine Finset.card_bij' (fun e _ => fun k => e (pv k)) (fun e _ => fun k => e (nx k)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (q33 j e).mpr he
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [← q33 j]
    simp only [q43]
    exact he
  · intro e _
    funext k; simp only [q30]
  · intro e _
    funext k; simp only [q43]

theorem q47 {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => q10 j e)).card =
    ((univ : Finset (Fin n → Bool)).filter (fun e => q10 ⟨0, hn⟩ e)).card := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (by omega)]
    have : (⟨m + 1, hm⟩ : Fin n) = nx ⟨m, by omega⟩ := by
      apply Fin.ext; rw [q24]; simp only; split_ifs <;> omega
    rw [this, ← q51]

theorem q104 {n : ℕ} (hn : 3 ≤ n) :
    a n = 2 * n * ((univ : Finset (Fin n → Bool)).filter (fun e => q10 ⟨n - 1, by omega⟩ e)).card := by
  rw [q81 hn, q71 hn, q71 hn, q52]
  rw [Finset.sum_congr rfl (fun j _ => q47 (by omega : 0 < n) j)]
  rw [q47 (by omega : 0 < n) ⟨n - 1, by omega⟩]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring


/-! ### The linear count -/

def GP {n : ℕ} (e : Fin n → Bool) : Prop :=
  (∀ k, e k = true ∨ e (nx k) = true) ∧
  (∀ k, e k = true → (k.val ≠ 0 ∧ e (pv k) = false) ∨ (k.val + 1 ≠ n ∧ e (nx k) = false))

instance {n : ℕ} (e : Fin n → Bool) : Decidable (GP e) := by unfold GP; infer_instance

lemma q74 {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : pv k = ⟨n - 1, by omega⟩ ↔ k.val = 0 := by
  rw [Fin.ext_iff, q23]; simp only; have := k.isLt; split_ifs <;> omega

lemma q76 {n : ℕ} (hn : 2 ≤ n) (e : Fin n → Bool) :
    q10 ⟨n - 1, by omega⟩ e ↔ GP e ∧ ∃ k, e k = false ∧ k.val ≠ 0 ∧ k.val + 1 ≠ n := by
  unfold q10 GP
  have e1 : ∀ k : Fin n, (pv k ≠ ⟨n - 1, by omega⟩ ↔ k.val ≠ 0) := fun k => by rw [ne_eq, q74 hn]
  have e2 : ∀ k : Fin n, (k ≠ ⟨n - 1, by omega⟩ ↔ k.val + 1 ≠ n) := fun k => by
    rw [ne_eq, Fin.ext_iff]; simp only; have := k.isLt; omega
  simp only [e1, e2]
  tauto

lemma q84 {n : ℕ} (hn : 5 ≤ n) (e : Fin n → Bool) (h : GP e) :
    ∃ k, e k = false ∧ k.val ≠ 0 ∧ k.val + 1 ≠ n := by
  by_contra hcon
  push Not at hcon
  have h1 : e ⟨1, by omega⟩ = true := by
    by_contra h'; exact (q5 _).mp h' |> fun h'' => by
      have := hcon ⟨1, by omega⟩ h'' (by simp); simp at this; omega
  have h2 : e ⟨2, by omega⟩ = true := by
    by_contra h'; exact (q5 _).mp h' |> fun h'' => by
      have := hcon ⟨2, by omega⟩ h'' (by simp); simp at this; omega
  have h3 : e ⟨3, by omega⟩ = true := by
    by_contra h'; exact (q5 _).mp h' |> fun h'' => by
      have := hcon ⟨3, by omega⟩ h'' (by simp); simp at this; omega
  have hp : pv (⟨2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    apply Fin.ext; rw [q23]; simp
  have hx : nx (⟨2, by omega⟩ : Fin n) = ⟨3, by omega⟩ := by
    apply Fin.ext; rw [q24]; simp only; split_ifs <;> omega
  rcases h.2 ⟨2, by omega⟩ h2 with ⟨_, h'⟩ | ⟨_, h'⟩
  · rw [hp, h1] at h'; exact absurd h' (by simp)
  · rw [hx, h3] at h'; exact absurd h' (by simp)

def Wn (p : Option Bool) (c : Bool) (q : Option Bool) : Prop :=
  (∀ x, q = some x → c = true ∨ x = true) ∧ (c = true → p = some false ∨ q = some false)

instance (p : Option Bool) (c : Bool) (q : Option Bool) : Decidable (Wn p c q) := by
  unfold Wn; infer_instance

def Wo (a b c : Option Bool) : Prop :=
  match b with
  | none => True
  | some x => Wn a x c

def q83 : (t : ℕ) → Bool → Option Bool → Bool → (Fin t → Bool) → Prop
  | 0, e0, p, c, _ => Wn p c none ∧ (c = true ∨ e0 = true)
  | t + 1, e0, p, c, y => Wn p c (some (y 0)) ∧ q83 t e0 (some c) (y 0) (Fin.tail y)

instance q90 : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool) (y : Fin t → Bool),
    Decidable (q83 t e0 p c y)
  | 0, _, _, _, _ => instDecidableAnd
  | t + 1, _, _, _, _ => @instDecidableAnd _ _ _ (q90 t _ _ _ _)

def Qs (t : ℕ) (p : Option Bool) (c : Bool) (y : Fin t → Bool) : ℕ → Option Bool
  | 0 => p
  | 1 => some c
  | k + 2 => if h : k < t then some (y ⟨k, h⟩) else none

def q38 (t : ℕ) (c : Bool) (y : Fin t → Bool) : Bool := if h : t = 0 then c else y ⟨t - 1, by omega⟩

lemma q72 (t : ℕ) (p : Option Bool) (c : Bool) (y : Fin (t + 1) → Bool) (k : ℕ) :
    Qs (t + 1) p c y (k + 1) = Qs t (some c) (y 0) (Fin.tail y) k := by
  match k with
  | 0 => rfl
  | 1 => simp [Qs]
  | m + 2 =>
    simp only [Qs]
    by_cases h : m < t
    · rw [dif_pos (by omega), dif_pos h]; rfl
    · rw [dif_neg (by omega), dif_neg h]

lemma q45 (t : ℕ) (c : Bool) (y : Fin (t + 1) → Bool) :
    q38 (t + 1) c y = q38 t (y 0) (Fin.tail y) := by
  unfold q38
  by_cases h : t = 0
  · subst h; rfl
  · rw [dif_neg (by omega), dif_neg h]
    simp only [Fin.tail]
    congr 1
    apply Fin.ext; simp only [Fin.val_succ]; omega

lemma q32 (m : ℕ) (f : ℕ → Prop) : (∀ k ≤ m + 1, f k) ↔ f 0 ∧ ∀ k ≤ m, f (k + 1) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => exact h k (by omega)

lemma q82 : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool) (y : Fin t → Bool),
    q83 t e0 p c y ↔ (∀ k ≤ t, Wo (Qs t p c y k) (Qs t p c y (k + 1)) (Qs t p c y (k + 2))) ∧
      (q38 t c y = true ∨ e0 = true) := by
  intro t
  induction t with
  | zero =>
    intro e0 p c y
    simp only [q83, Nat.le_zero, forall_eq]
    rfl
  | succ t ih =>
    intro e0 p c y
    rw [q83, ih, q32, q45]
    simp only [q72]
    have e2 : Qs (t + 1) p c y 2 = some (y 0) := by simp [Qs]
    simp only [Qs] at e2 ⊢
    rw [and_assoc]
    rfl

def Pp {m : ℕ} (e : Fin m → Bool) (k : ℕ) : Option Bool :=
  if h : 1 ≤ k ∧ k - 1 < m then some (e ⟨k - 1, h.2⟩) else none

lemma q105 (t : ℕ) (e : Fin (t + 1) → Bool) (k : ℕ) : Qs t none (e 0) (Fin.tail e) k = Pp e k := by
  match k with
  | 0 => simp [Qs, Pp]
  | 1 => simp only [Qs, Pp]; rw [dif_pos (by omega)]; rfl
  | m + 2 =>
    simp only [Qs, Pp]
    by_cases h : m < t
    · rw [dif_pos h, dif_pos (by omega)]; rfl
    · rw [dif_neg h, dif_neg (by omega)]

lemma q58 {m : ℕ} (e : Fin m → Bool) (k : Fin m) : Pp e (k.val + 1) = some (e k) := by
  unfold Pp; rw [dif_pos ⟨by omega, by have := k.isLt; omega⟩]; rfl

lemma q94 (t : ℕ) (e : Fin (t + 1) → Bool) :
    GP e ↔ (∀ k : Fin (t + 1), Wn (Pp e k.val) (e k) (Pp e (k.val + 2))) ∧
      (e (Fin.last t) = true ∨ e 0 = true) := by
  have hp : ∀ k : Fin (t + 1), Pp e k.val = if k.val = 0 then none else some (e (pv k)) := by
    intro k
    unfold Pp
    split_ifs with h1 h2 h2
    · omega
    · congr 2; apply Fin.ext; rw [q23, if_neg h2]
    · rfl
    · exfalso; apply h1; have := k.isLt; omega
  have hq : ∀ k : Fin (t + 1), Pp e (k.val + 2) = if k.val + 1 = t + 1 then none else some (e (nx k)) := by
    intro k
    unfold Pp
    split_ifs with h1 h2 h2
    · omega
    · congr 2; apply Fin.ext; rw [q24, if_neg h2]; simp
    · rfl
    · exfalso; apply h1; have := k.isLt; omega
  have q85 : nx (Fin.last t) = 0 := by apply Fin.ext; rw [q24]; simp
  unfold GP Wn
  simp only [hp, hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ⟨fun x hx => ?_, fun hk => ?_⟩, ?_⟩
    · split_ifs at hx with hk
      rw [Option.some.injEq] at hx
      rw [← hx]
      exact h1 k
    · rcases h2 k hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; rw [if_neg ha, hb]
      · right; rw [if_neg ha, hb]
    · have := h1 (Fin.last t); rw [q85] at this; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · by_cases hk : k.val + 1 = t + 1
      · have : k = Fin.last t := Fin.ext (by simp; omega)
        subst this; rw [q85]; exact h2
      · exact (h1 k).1 _ (by rw [if_neg hk])
    · rcases (h1 k).2 hk with h | h
      · split_ifs at h with ha
        rw [Option.some.injEq] at h
        exact Or.inl ⟨ha, h⟩
      · split_ifs at h with ha
        rw [Option.some.injEq] at h
        exact Or.inr ⟨ha, h⟩

lemma q73 (t : ℕ) (e : Fin (t + 1) → Bool) : GP e ↔ q83 t (e 0) none (e 0) (Fin.tail e) := by
  rw [q94, q82]
  simp only [q105]
  have hl : q38 t (e 0) (Fin.tail e) = e (Fin.last t) := by
    unfold q38
    split_ifs with h
    · subst h; rfl
    · simp only [Fin.tail]; congr 1; apply Fin.ext; simp; omega
  rw [hl]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h k hk
    have := h ⟨k, by omega⟩
    have e1 := q58 e ⟨k, by omega⟩
    simp only at e1 this
    rw [e1]; exact this
  · intro h k
    have := h k.val (by have := k.isLt; omega)
    rw [q58 e k] at this
    exact this

lemma q97 {m : ℕ} (R : Bool → (Fin m → Bool) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Bool)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Bool, ((univ : Finset (Fin m → Bool)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Bool => x 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

def Gf : ℕ → Bool → Option Bool → Bool → ℕ
  | 0, e0, p, c => if Wn p c none ∧ (c = true ∨ e0 = true) then 1 else 0
  | t + 1, e0, p, c => ∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0

lemma q77 : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool),
    ((univ : Finset (Fin t → Bool)).filter (fun y => q83 t e0 p c y)).card = Gf t e0 p c := by
  intro t
  induction t with
  | zero =>
    intro e0 p c
    rw [Finset.card_filter, Fintype.sum_unique]
    rfl
  | succ t ih =>
    intro e0 p c
    refine (q97 (fun x z => Wn p c (some x) ∧ q83 t e0 (some c) x z)).trans ?_
    show _ = ∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [← ih]
      congr 1
      ext z; simp [h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z _ ⟨h1, _⟩
      exact h h1

lemma q93 : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool),
    Gf (t + 3) e0 p c = Gf (t + 1) e0 p c + Gf t e0 p c := by
  intro t
  induction t with
  | zero => intro e0 p c; revert e0 p c; decide
  | succ t ih =>
    intro e0 p c
    show (∑ x : Bool, if Wn p c (some x) then Gf (t + 3) e0 (some c) x else 0) =
      (∑ x : Bool, if Wn p c (some x) then Gf (t + 1) e0 (some c) x else 0) +
      (∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact ih _ _ _
    · rfl

def gg (n : ℕ) : ℕ := ∑ c : Bool, Gf (n - 1) c none c

lemma q50 (n : ℕ) (hn : 4 ≤ n) : gg n = gg (n - 2) + gg (n - 3) := by
  unfold gg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  rw [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 - 1 = t + 1 by omega,
    show t + 4 - 3 - 1 = t by omega]
  exact q93 t c none c

lemma q78 (t : ℕ) : ((univ : Finset (Fin (t + 1) → Bool)).filter (fun e => GP e)).card = gg (t + 1) := by
  simp only [q73]
  rw [q97 (fun c z => q83 t c none c z)]
  unfold gg
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [q77]
  rfl

lemma c3 : ((univ : Finset (Fin 3 → Bool)).filter (fun e => q10 (⟨2, by norm_num⟩ : Fin 3) e)).card =
    gg 3 := by decide

lemma c4 : ((univ : Finset (Fin 4 → Bool)).filter (fun e => q10 (⟨3, by norm_num⟩ : Fin 4) e)).card =
    gg 4 := by decide

lemma q91 (n : ℕ) (hn : 3 ≤ n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => q10 ⟨n - 1, by omega⟩ e)).card = gg n := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · exact c3
    · exact c4
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [← q78]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [q76 (by omega)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', q84 h e h'⟩⟩

theorem q26 (n : ℕ) (hn : 3 ≤ n) : a n = 2 * n * gg n := by
  rw [q104 hn, q91 n hn]


/-! ### The generating function -/

theorem q103 (m : ℕ) : (a (m + 9) : ℤ) = 2 * a (m + 7) + 2 * a (m + 6) - a (m + 5) - 2 * a (m + 4) - a (m + 3) := by
  rw [q26 _ (by omega), q26 _ (by omega), q26 _ (by omega), q26 _ (by omega), q26 _ (by omega),
    q26 _ (by omega)]
  have e0 := q50 (m + 9) (by omega)
  have e2 := q50 (m + 7) (by omega)
  have e3 := q50 (m + 6) (by omega)
  rw [show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega] at e0
  rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega] at e2
  rw [show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega] at e3
  push_cast
  have e0' : (gg (m + 9) : ℤ) = gg (m + 7) + gg (m + 6) := by exact_mod_cast e0
  have e2' : (gg (m + 7) : ℤ) = gg (m + 5) + gg (m + 4) := by exact_mod_cast e2
  have e3' : (gg (m + 6) : ℤ) = gg (m + 4) + gg (m + 3) := by exact_mod_cast e3
  linear_combination 2 * (((m : ℤ) + 9) * e0' + (4 - ((m : ℤ) + 9)) * e2' + (6 - ((m : ℤ) + 9)) * e3')

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) * (X ^ 3 + X ^ 2 - 1) ^ 2 =
      -2 * X ^ 3 * (4 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 - 9 * X ^ 2 - 8 * X - 3) := by
  have v3 : (a 3 : ℤ) = 6 := by rw [q26 3 (by norm_num)]; decide
  have v4 : (a 4 : ℤ) = 16 := by rw [q26 4 (by norm_num)]; decide
  have v5 : (a 5 : ℤ) = 30 := by rw [q26 5 (by norm_num)]; decide
  have v6 : (a 6 : ℤ) = 36 := by rw [q26 6 (by norm_num)]; decide
  have v7 : (a 7 : ℤ) = 70 := by rw [q26 7 (by norm_num)]; decide
  have v8 : (a 8 : ℤ) = 96 := by rw [q26 8 (by norm_num)]; decide
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) with hA
  have hD : A * (X ^ 3 + X ^ 2 - 1) ^ 2 = A - PowerSeries.C (2 : ℤ) * (A * X ^ 2) -
      PowerSeries.C (2 : ℤ) * (A * X ^ 3) + A * X ^ 4 + PowerSeries.C (2 : ℤ) * (A * X ^ 5) + A * X ^ 6 := by
    simp only [map_ofNat]; ring
  have hN : (-2 * X ^ 3 * (4 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 - 9 * X ^ 2 - 8 * X - 3) : PowerSeries ℤ) =
      PowerSeries.C (6 : ℤ) * X ^ 3 + PowerSeries.C (16 : ℤ) * X ^ 4 + PowerSeries.C (18 : ℤ) * X ^ 5 -
        PowerSeries.C (8 : ℤ) * X ^ 6 - PowerSeries.C (16 : ℤ) * X ^ 7 - PowerSeries.C (8 : ℤ) * X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> norm_num only [v3, v4, v5, v6, v7, v8, ite_true, ite_false]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k - 9, by omega⟩
    have r := q103 m
    simp only [show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega,
      show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, if_true,
      show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
      show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega,
      show ¬ (m + 9 < 3) by omega, show ¬ (m + 7 < 3) by omega, show ¬ (m + 6 < 3) by omega,
      show ¬ (m + 5 < 3) by omega, show ¬ (m + 4 < 3) by omega, show ¬ (m + 3 < 3) by omega, if_false,
      show m + 9 - 7 ≠ 0 by omega, show m + 9 - 8 ≠ 0 by omega,
      show 7 ≤ m + 9 by omega, show 8 ≤ m + 9 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega,
      show m + 6 ≠ 0 by omega]
    linear_combination r

theorem result : type_of% @OMA.S_oeis_a381190.main := gf

end OMA.Helpers_a381190

theorem OMA.solution : type_of% @OMA.S_oeis_a381190.main := OMA.Helpers_a381190.result
