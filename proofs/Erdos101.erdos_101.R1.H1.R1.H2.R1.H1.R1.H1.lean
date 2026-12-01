import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1
-- Credit: @cristian-frunze
-- This H1 is the parent statement OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H1 specialised to F := Q
-- with the extra hypotheses Irreducible Q and 2 <= Q.totalDegree unused. Everything below up to
-- parent_H1 is copied verbatim from the merged proof proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.lean
-- (its OMA.solution renamed to Erdos101ParentStep.parent_H1).

/-! The matching extraction below is from the proof of Erdos101.erdos_101.R1.H1.R1.H2 by Chad Mazzola. -/
namespace Erdos101OrderedGrid

open scoped Classical

abbrev aa := ℕ × ℕ

def ad (n : ℕ) : Finset aa := Finset.range n ×ˢ Finset.range n
def ae (k : ℕ) (p : aa) : aa := (p.1/k,p.2/k)
def ag (G : Finset aa) (k : ℕ) (c : aa) := G.filter (fun p => ae k p = c)
def ah (G : Finset aa) (k : ℕ) := G.image (ae k)
def ai (G : Finset aa) (k r : ℕ) := (ah G k).filter (fun c => r ≤ (ag G k c).card)

lemma aj (G : Finset aa) {k : ℕ} (hk : 0 < k) (c : aa) :
    (ag G k c).card ≤ k^2 := by
  let rem : aa → aa := fun p => (p.1%k,p.2%k)
  have hinj : Set.InjOn rem (ag G k c : Finset aa) := by
    intro p hp q hq he
    have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change p.1/k = q.1/k at hx
    change p.2/k = q.2/k at hy
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change p.1%k = q.1%k at h₁
    change p.2%k = q.2%k at h₂
    apply Prod.ext
    · rw [← Nat.mod_add_div p.1 k,h₁,hx,Nat.mod_add_div]
    · rw [← Nat.mod_add_div p.2 k,h₂,hy,Nat.mod_add_div]
  have hsub : (ag G k c).image rem ⊆ ad k := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk),
      Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩
  rw [← Finset.card_image_of_injOn hinj]
  simpa [ad,pow_two] using Finset.card_le_card hsub

lemma ak {G : Finset aa} {n : ℕ} (h : G ⊆ ad n) (k : ℕ) :
    ah G k ⊆ ad (n/k+1) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (h hx)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp ha).le)),
     Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hb).le))⟩

lemma al {G : Finset aa} {k r : ℕ} (hk : 0 < k) :
    G.card ≤ (ah G k).card*r + (ai G k r).card*k^2 := by
  have hfib (c : aa) :
      (ag G k c).card ≤ r + (if r ≤ (ag G k c).card then k^2 else 0) := by
    split_ifs
    · exact (aj G hk c).trans (by omega)
    · omega
  calc
    G.card = ∑ c ∈ ah G k, (ag G k c).card := Finset.card_eq_sum_card_image .. 
    _ ≤ ∑ c ∈ ah G k, (r + (if r ≤ (ag G k c).card then k^2 else 0)) :=
      Finset.sum_le_sum (fun c _ => hfib c)
    _ = (ah G k).card*r + (ai G k r).card*k^2 := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,ai]

lemma am {G : Finset aa} {n t k r b : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (large : 4*t*r*b ≤ k) (occ : (ah G k).card ≤ b*(n/k+1)) (hrich : n ≤ t*G.card) :
    n ≤ 2*t*k^2*(ai G k r).card := by
  have hd : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn)
  have hm : 2*(t*((ah G k).card*r)) ≤ n := calc
    _ ≤ 2*(t*((b*(n/k+1))*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ occ))
    _ = (2*t*r*b)*(n/k+1) := by ring
    _ ≤ (2*t*r*b)*(n/k+n/k) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _)
    _ = (4*t*r*b)*(n/k) := by ring
    _ ≤ k*(n/k) := Nat.mul_le_mul_right _ large
    _ = (n/k)*k := Nat.mul_comm ..
    _ ≤ n := Nat.div_mul_le_self n k
  have bound := Nat.mul_le_mul_left t (al (G := G) (r := r) hk)
  nlinarith only [hrich,bound,hm]

lemma ao {ι : Type*} (A : Finset ι) (graphs : ι → Finset aa) {n k r M : ℕ}
    (hk : 0 < k) (hg : ∀ i ∈ A, graphs i ⊆ ad n)
    (hm : ∀ T : Finset aa, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) (c : aa) :
    (A.filter (fun i => c ∈ ai (graphs i) k r)).card ≤ k^(2*r)*M := by
  classical
  let P := ag (ad n) k c
  let samples := P.powersetCard r
  have hsub : A.filter (fun i => c ∈ ai (graphs i) k r) ⊆
      samples.biUnion (fun T => A.filter (fun i => T ⊆ graphs i)) := by
    intro i hi
    obtain ⟨hiA,hgood⟩ := Finset.mem_filter.mp hi
    obtain ⟨T,hT,hsize⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hgood).2
    have hTP : T ⊆ P := hT.trans (Finset.filter_subset_filter _ (hg i hiA))
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨hTP,hsize⟩,
      Finset.mem_filter.mpr ⟨hiA,hT.trans (Finset.filter_subset ..)⟩⟩
  have hnum : samples.card ≤ k^(2*r) := calc
    samples.card = P.card.choose r := Finset.card_powersetCard ..
    _ ≤ P.card^r := Nat.choose_le_pow ..
    _ ≤ (k^2)^r := Nat.pow_le_pow_left (aj _ hk _) r
    _ = _ := (pow_mul ..).symm
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ samples, M := Finset.sum_le_sum (fun T hT => hm T (Finset.mem_powersetCard.mp hT).2)
    _ = samples.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right M hnum

/-- A rich family of bounded ae occupancy has linear size when prescribed
r-point sets lie on at most M family members. -/
theorem ap (A : Finset ι) (graphs : ι → Finset aa) {n t k r b M : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (hg : ∀ i ∈ A, graphs i ⊆ ad n)
    (hc : ∀ i ∈ A, (ah (graphs i) k).card ≤ b*(n/k+1)) (hr : ∀ i ∈ A, n ≤ t*(graphs i).card)
    (hm : ∀ T : Finset aa, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) :
    A.card ≤ 8*t*k^(2+2*r)*M*n := by
  classical
  let cells := ad (n/k+1)
  have hn' : 0 < n := by omega
  have cellsub {i : ι} (hi : i ∈ A) : ai (graphs i) k r ⊆ cells :=
    (Finset.filter_subset ..).trans (ak (hg i hi) k)
  have decomp {i : ι} (hi : i ∈ A) :
      cells.filter (fun c => c ∈ ai (graphs i) k r) = ai (graphs i) k r := by
    ext c
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => cellsub hi h))
  have hsum : ∑ i ∈ A, (ai (graphs i) k r).card ≤ cells.card*(k^(2*r)*M) := calc
    _ = ∑ i ∈ A, (cells.filter (fun c => c ∈ ai (graphs i) k r)).card :=
      Finset.sum_congr rfl (fun i hi => by rw [decomp hi])
    _ = ∑ c ∈ cells, (A.filter (fun i => c ∈ ai (graphs i) k r)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
    _ ≤ ∑ _c ∈ cells, k^(2*r)*M := Finset.sum_le_sum (fun c _ => ao A graphs hk hg hm c)
    _ = _ := by simp
  have bound : cells.card ≤ 4*n^2 := by
    have hd := Nat.div_le_self n k
    calc
      cells.card = (n/k+1)^2 := by simp [cells,ad,pow_two]
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have htotal : A.card*n ≤ (8*t*k^(2+2*r)*M*n)*n := calc
    _ = ∑ _i ∈ A, n := by simp
    _ ≤ ∑ i ∈ A, (2*t*k^2)*(ai (graphs i) k r).card :=
      Finset.sum_le_sum (fun i hi => am hk hn large (hc i hi) (hr i hi))
    _ = (2*t*k^2)*∑ i ∈ A, (ai (graphs i) k r).card := (Finset.mul_sum ..).symm
    _ ≤ (2*t*k^2)*(cells.card*(k^(2*r)*M)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (2*t*k^2)*((4*n^2)*(k^(2*r)*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right htotal hn'

end Erdos101OrderedGrid

noncomputable section
namespace Erdos101Parabola
open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
def aq (X : Finset ℝ) (x : ℝ) := (X.filter (· < x)).card
def ar (X : Finset ℝ) (p : ℝ × ℝ) : aa := (aq X p.1,aq X p.2)
lemma au (X : Finset ℝ) : Monotone (aq X) := by
  intro x y h
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans_le h⟩

lemma av (X : Finset ℝ) {x y : ℝ} (hx : x ∈ X) (h : x < y) : aq X x < aq X y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩
  · intro he
    have hm : x ∈ X.filter (· < y) := Finset.mem_filter.mpr ⟨hx,h⟩
    rw [← he] at hm
    exact (lt_irrefl x) (Finset.mem_filter.mp hm).2

lemma aw (X : Finset ℝ) {x : ℝ} (hx : x ∈ X) : aq X x < X.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,?_⟩
  intro he
  have hm : x ∈ X.filter (· < x) := by rw [he]; exact hx
  exact (lt_irrefl x) (Finset.mem_filter.mp hm).2

lemma ax (X : Finset ℝ) : Set.InjOn (ar X) (↑(X ×ˢ X) : Set (ℝ × ℝ)) := by
  have inj {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (he : aq X x = aq X y) : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((av X hx h).ne he)
    · exact h
    · exact False.elim ((av X hy h).ne he.symm)
  intro p hp q hq h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hq
  exact Prod.ext (inj hx hz (congrArg Prod.fst h)) (inj hy hw (congrArg Prod.snd h))
def ay (T : Finset ℝ²) (Y : ℝ² → Finset ℝ) (n t : ℕ) :=
  (T ×ˢ T).filter (fun e => e.1 ≠ e.2 ∧ n ≤ t*(Y e.1 ∩ Y e.2).card)

/-- Dense rows in a bipartite incidence relation force many eg of rows
with a large common neighborhood. The diagonal contributes only linearly
many eg. -/
lemma az (T : Finset ℝ²) (X : Finset ℝ) (Y : ℝ² → Finset ℝ) {n s K : ℕ}
    (hn : 0 < n) (hX : X.card ≤ n) (hT : T.card ≤ n) (hY : ∀ p ∈ T, Y p ⊆ X)
    (many : n ≤ s*T.card) (rows : ∀ p ∈ T, n ≤ s*(Y p).card)
    (few : (ay T Y n (2*s^4)).card ≤ K*n) : n ≤ (2*s^4)*(1+K) := by
  let t := 2*s^4
  let D := T ×ˢ T
  let A := ay T Y n t
  let V := fun y => T.filter (fun p => y ∈ Y p)
  let O := fun e : ℝ² × ℝ² => (Y e.1 ∩ Y e.2).card
  let I := ∑ y ∈ X, (V y).card
  let Z := ∑ e ∈ D, O e
  have roweq {p : ℝ²} (hp : p ∈ T) : X.filter (fun y => y ∈ Y p) = Y p := by
    ext y
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hY p hp h))
  have inc : ∑ p ∈ T, (Y p).card = I := calc
    _ = ∑ p ∈ T, (X.filter (fun y => y ∈ Y p)).card := Finset.sum_congr rfl (fun p hp => by rw [roweq hp])
    _ = I := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p y => y ∈ Y p)
  have rn : T.card*n ≤ s*I := calc
    _ = ∑ _p ∈ T, n := by simp
    _ ≤ ∑ p ∈ T, s*(Y p).card := Finset.sum_le_sum rows
    _ = _ := by rw [← Finset.mul_sum,inc]
  have dense : n^2 ≤ s^2*I := calc
    _ ≤ (s*T.card)*n := by simpa [pow_two] using Nat.mul_le_mul_right n many
    _ = s*(T.card*n) := Nat.mul_assoc ..
    _ ≤ s*(s*I) := Nat.mul_le_mul_left s rn
    _ = _ := by ring
  have squares : ∑ y ∈ X, (V y).card^2 = Z := by
    have byY (y : ℝ) : (V y).card^2 = (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card := by
      have eq : (V y ×ˢ V y) = D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2) := by
        ext e
        simp only [D,V,Finset.mem_product,Finset.mem_filter]
        tauto
      rw [← eq,Finset.card_product,pow_two]
    have byE (e : ℝ² × ℝ²) (he : e ∈ D) :
        X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2) = Y e.1 ∩ Y e.2 := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_inter]
      exact and_iff_right_of_imp (fun h => hY e.1 (Finset.mem_product.mp he).1 h.1)
    calc
      _ = ∑ y ∈ X, (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_congr rfl (fun y _ => byY y)
      _ = ∑ e ∈ D, (X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y (e : ℝ² × ℝ²) => y ∈ Y e.1 ∧ y ∈ Y e.2)
      _ = _ := Finset.sum_congr rfl (fun e he => congrArg Finset.card (byE e he))
  have cs : I^2 ≤ X.card*Z := by
    have := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℕ)) (fun y => (V y).card)
    simpa [squares,I] using this
  have moment : n^3*n ≤ (s^4*Z)*n := calc
    _ = (n^2)^2 := by ring
    _ ≤ (s^2*I)^2 := Nat.pow_le_pow_left dense 2
    _ = s^4*I^2 := by ring
    _ ≤ s^4*(X.card*Z) := Nat.mul_le_mul_left _ cs
    _ ≤ s^4*(n*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX)
    _ = _ := by ring
  have lower : 2*n^3 ≤ t*Z := by
    change 2*n^3 ≤ (2*s^4)*Z
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right moment hn)
  have heach (e : ℝ² × ℝ²) (he : e ∈ D) :
      t*O e ≤ n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0) := by
    have bound : t*O e ≤ t*n := Nat.mul_le_mul_left _ ((Finset.card_le_card
      ((Finset.inter_subset_left).trans (hY e.1 (Finset.mem_product.mp he).1))).trans hX)
    by_cases h₁ : e.1 = e.2
    · simp [h₁]
      omega
    · by_cases h₂ : e ∈ A
      · simp [h₁,h₂]
        omega
      · have lt : ¬ n ≤ t*O e := fun hh => h₂ (Finset.mem_filter.mpr ⟨he,h₁,hh⟩)
        simp [h₁,h₂]
        omega
  have hdiag : D.filter (fun e => e.1 = e.2) = T.diag := (Finset.diag_eq_filter ..).symm
  have hA : D ∩ A = A := Finset.inter_eq_right.mpr (Finset.filter_subset ..)
  have small : D.card ≤ n^2 := by
    simpa [D,pow_two] using Nat.mul_le_mul hT hT
  have upper : t*Z ≤ n^3 + t*n^2 + K*t*n^2 := calc
    _ = ∑ e ∈ D, t*O e := Finset.mul_sum ..
    _ ≤ ∑ e ∈ D, (n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0)) :=
      Finset.sum_le_sum heach
    _ = D.card*n + T.card*(t*n) + A.card*(t*n) := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,hdiag,hA]
    _ ≤ n^2*n + n*(t*n) + (K*n)*(t*n) := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ hT)) (Nat.mul_le_mul_right _ few)
    _ = _ := by ring
  have finalBound : n*n^2 ≤ (t*(1+K))*n^2 := by nlinarith only [lower,upper]
  exact Nat.le_of_mul_le_mul_right finalBound (pow_pos hn _)
end Erdos101Parabola
end

/-
# A bound on the number of partners of one external secant center

Three noncollinear target endpoints suffice. The proof works over every
field, including the complex field used for generic samples on a curve.
-/

noncomputable section

namespace Erdos101SecantFibers

open MvPolynomial
open scoped Classical

variable {k : Type*} [Field k]

/-- Three pencils with noncollinear centers have at most one common point
for each ordered choice of one line from each c8. -/
theorem a0 {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]
    (Q A B C : Finset P) (a b c : P) (hn : ¬ Collinear k ({a,b,c} : Set P))
    (hQ : ∀ q ∈ Q, ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C,
      q ∈ line[k,a,x] ∧ q ∈ line[k,b,y] ∧ q ∈ line[k,c,z]) :
    Q.card ≤ A.card*B.card*C.card := by
  classical
  choose x hx y hy z hz h using hQ
  let f (q : P) := if hq : q ∈ Q then ((x q hq,y q hq),z q hq) else ((a,b),c)
  have count : Q.card ≤ ((A ×ˢ B) ×ˢ C).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      change q ∈ Q at hq
      change f q ∈ (A ×ˢ B) ×ˢ C
      simp only [f,dif_pos hq,Finset.mem_product]
      exact ⟨⟨hx q hq,hy q hq⟩,hz q hq⟩
    · intro q hq r hr he
      change q ∈ Q at hq
      change r ∈ Q at hr
      obtain ⟨⟨ex,ey⟩,ez⟩ : (x q hq = x r hr ∧ y q hq = y r hr) ∧ z q hq = z r hr := by
        simpa only [f,dif_pos hq,dif_pos hr,Prod.mk.injEq] using he
      obtain ⟨qa,qb,qc⟩ := h q hq
      obtain ⟨ra,rb,rc⟩ := h r hr
      rw [← ex] at ra
      rw [← ey] at rb
      rw [← ez] at rc
      by_contra qr
      have center {u v : P} (hq' : q ∈ line[k,u,v]) (hr' : r ∈ line[k,u,v]) : u ∈ line[k,q,r] := by
        rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hq' hr' qr]
        exact left_mem_affineSpan_pair .. 
      exact hn (collinear_triple_of_mem_affineSpan_pair (center qa ra) (center qb rb) (center qc rc))
  simpa using count

private lemma a1 {σ : Type*} (F : MvPolynomial σ k) (u : σ → Polynomial k)
    (hu : ∀ i, (u i).natDegree ≤ 1) : ((eval₂Hom Polynomial.C u) F).natDegree ≤ F.totalDegree := by
  let φ := eval₂Hom Polynomial.C u
  have he : φ F = ∑ v ∈ F.support, φ (monomial v (coeff v F)) := by
    simpa only [map_sum] using congrArg φ F.as_sum
  change (φ F).natDegree ≤ _
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  change ((eval₂Hom Polynomial.C u) (monomial v (coeff v F))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  calc
    _ ≤ (Polynomial.C (coeff v F)).natDegree + (v.prod (fun i e => (u i)^e)).natDegree :=
      Polynomial.natDegree_mul_le
    _ = (v.prod (fun i e => (u i)^e)).natDegree := by rw [Polynomial.natDegree_C,zero_add]
    _ ≤ ∑ i ∈ v.support, ((u i)^(v i)).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ i ∈ v.support, v i := Finset.sum_le_sum (fun i _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (v i) (hu i)))
    _ ≤ F.totalDegree := le_totalDegree hv

/-- A line di a point outside a hypersurface has at most its degree
many distinct intersections in any finite set. -/
theorem a2 {σ : Type*} (F : MvPolynomial σ k) (p x : σ → k)
    (hp : eval p F ≠ 0) (Y : Finset (σ → k))
    (hY : ∀ y ∈ Y, y ∈ line[k,p,x] ∧ eval y F = 0) : Y.card ≤ F.totalDegree := by
  classical
  let u (i : σ) : Polynomial k := Polynomial.C (p i)+Polynomial.C (x i-p i)*Polynomial.X
  let g := (eval₂Hom Polynomial.C u) F
  have hv (t : k) : g.eval t = eval ((AffineMap.lineMap p x) t) F := by
    have comp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
    change (eval₂ Polynomial.C u F).eval t = _
    rw [polynomial_eval_eval₂,comp,eval₂_id]
    apply congrArg (fun v : σ → k => eval v F)
    funext i
    simp [u,AffineMap.lineMap_apply_module]
    ring
  have hn : g ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using (hv 0).symm
  have hsub : Y ⊆ g.roots.toFinset.image (fun t => (AffineMap.lineMap p x) t) := by
    intro y hy
    obtain ⟨hline,hzero⟩ := hY y hy
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    exact Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
      (by change g.eval t = 0; rw [hv,ht,hzero])),ht⟩
  have hu (i : σ) : (u i).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans (a1 F u hu))))

/-- Each of three fixed source endpoints gives a line di the same
external center p. Every possible partner q must join each target endpoint
to a curve intersection on its corresponding source line. -/
theorem three_sample_fiber (F : MvPolynomial (Fin 2) k)
    (p x₁ x₂ x₃ z₁ z₂ z₃ : Fin 2 → k) (hp : eval p F ≠ 0)
    (hn : ¬ Collinear k ({z₁,z₂,z₃} : Set (Fin 2 → k)))
    (Q : Finset (Fin 2 → k))
    (hq : ∀ q ∈ Q, ∃ a b c : Fin 2 → k, eval a F = 0 ∧ eval b F = 0 ∧ eval c F = 0 ∧
      a ∈ line[k,p,x₁] ∧ b ∈ line[k,p,x₂] ∧ c ∈ line[k,p,x₃] ∧
      q ∈ line[k,z₁,a] ∧ q ∈ line[k,z₂,b] ∧ q ∈ line[k,z₃,c]) :
    Q.card ≤ F.totalDegree^3 := by
  classical
  choose a b c ha hb hc la lb lc qa qb qc using hq
  let A := Q.attach.image (fun q => a q.val q.property)
  let B := Q.attach.image (fun q => b q.val q.property)
  let C := Q.attach.image (fun q => c q.val q.property)
  have ha' := a2 F p x₁ hp A (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨la _ q.property,ha _ q.property⟩)
  have hb' := a2 F p x₂ hp B (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lb _ q.property,hb _ q.property⟩)
  have hc' := a2 F p x₃ hp C (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lc _ q.property,hc _ q.property⟩)
  have hcount := a0 Q A B C z₁ z₂ z₃ hn (by
    intro q h
    exact ⟨_,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,qa q h,qb q h,qc q h⟩)
  exact hcount.trans ((Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc').trans_eq (by ring))


end Erdos101SecantFibers
end

noncomputable section

namespace Erdos101SecantSamples

open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
/-- Some fixed sample attains the multiplicity needed by the ordered-ad count. -/
theorem a3 (A : Finset ι) (graphs : ι → Finset aa) {n t k r b : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (space : r ≤ (ad n).card)
    (hg : ∀ i ∈ A, graphs i ⊆ ad n)
    (hc : ∀ i ∈ A, (ah (graphs i) k).card ≤ b*(n/k+1))
    (hr : ∀ i ∈ A, n ≤ t*(graphs i).card) :
    ∃ T ⊆ ad n, T.card=r ∧ A.card ≤ 8*t*k^(2+2*r)*(A.filter (fun i => T ⊆ graphs i)).card*n := by
  classical
  let m (T : Finset aa) := (A.filter (fun i => T ⊆ graphs i)).card
  obtain ⟨T₀,hs₀,hn₀⟩ := Finset.exists_subset_card_eq space
  obtain ⟨T,hT,hmax⟩ := ((ad n).powersetCard r).exists_max_image m
    ⟨T₀,Finset.mem_powersetCard.mpr ⟨hs₀,hn₀⟩⟩
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T,hsub,hcard,ap A graphs hk hn large hg hc hr ?_⟩
  intro B hB
  by_cases h : B ⊆ ad n
  · exact hmax B (Finset.mem_powersetCard.mpr ⟨h,hB⟩)
  · have he : A.filter (fun i => B ⊆ graphs i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hs => h (hs.trans (hg i hi)))
    simp [he]

private lemma a4 (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

private lemma a5 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (P : Finset (ι × ι)) (hN : 8*P.card < E.card) :
    ∃ c ∈ E, ∀ z ∈ P, left c ∉ line[ℝ,left z.1,left z.2] ∧ right c ∉ line[ℝ,right z.1,right z.2] := by
  classical
  let hit (f : ι → ℝ²) (z : ι × ι) := E.filter (fun i => f i ∈ line[ℝ,f z.1,f z.2])
  have hcount (f : ι → ℝ²) (hinj : Set.InjOn f E) (hf : ∀ i ∈ E, f i ∈ S) (z) :
      (hit f z).card ≤ 4 := by
    apply le_trans _ (a4 S hcap (f z.1) (f z.2))
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hf i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    · exact hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))
  let B := P.biUnion (fun z => hit left z ∪ hit right z)
  have hB : B.card ≤ 8*P.card := calc
    _ ≤ ∑ z ∈ P, (hit left z ∪ hit right z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ P, 8 := Finset.sum_le_sum (fun z _ => (Finset.card_union_le ..).trans
      (Nat.add_le_add (hcount left hl (fun i hi => (hs i hi).1) z)
        (hcount right hr (fun i hi => (hs i hi).2) z)))
    _ = _ := by simp [mul_comm]
  obtain ⟨c,hc⟩ := Finset.sdiff_nonempty_of_card_lt_card (hB.trans_lt hN)
  obtain ⟨hcE,hout⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c,hcE,fun z hz => ⟨fun h => hout ?_,fun h => hout ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩

def a6 (left right : ι → ℝ²) (a b c : ι) : Prop :=
  (¬ Collinear ℝ ({left a,left b,left c} : Set ℝ²)) ∧
  (¬ Collinear ℝ ({right a,right b,right c} : Set ℝ²))

def a7 (left right : ι → ℝ²) (a b c d : ι) : Prop :=
  a6 left right a b c ∧ a6 left right a b d ∧
  a6 left right a c d ∧ a6 left right b c d

/-- Every specified pair in a matching of size at least 25 can be the first
member of a projective a7 on both sides. -/
theorem a8 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) {a : ι} (ha : a ∈ E) :
    ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, a7 left right a b c d := by
  classical
  have noncol {p q r : ℝ²} (hpq : p ≠ q) (hn : r ∉ line[ℝ,p,q]) :
      ¬ Collinear ℝ ({p,q,r} : Set ℝ²) := fun h =>
    hn (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
  have make {i j v} (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
      (h : left v ∉ line[ℝ,left i,left j] ∧ right v ∉ line[ℝ,right i,right j]) :
      a6 left right i j v :=
    ⟨noncol (fun e => hne (hl hi hj e)) h.1,noncol (fun e => hne (hr hi hj e)) h.2⟩
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (s := E) (show 1 < E.card by omega) a
  have hab := Ne.symm hba
  obtain ⟨c,hc,off⟩ := a5 E S left right hs hcap hl hr {(a,b)} (by simp; omega)
  have abc := make ha hb hab (off (a,b) (by simp))
  have hac : a ≠ c := fun e => ne₁₃_of_not_collinear abc.1 (congrArg left e)
  have hbc : b ≠ c := fun e => ne₂₃_of_not_collinear abc.1 (congrArg left e)
  let P : Finset (ι × ι) := {(a,b),(a,c),(b,c)}
  have hP : P.card ≤ 3 := Finset.card_le_three
  obtain ⟨d,hd,off'⟩ := a5 E S left right hs hcap hl hr P (by omega)
  exact ⟨b,hb,c,hc,d,hd,abc,make ha hb hab (off' (a,b) (by simp [P])),
    make ha hc hac (off' (a,c) (by simp [P])),make hb hc hbc (off' (b,c) (by simp [P]))⟩

/-- Four matched eg, in general position on both sides. -/
theorem a9 (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E,
      a6 left right a b c ∧ a6 left right a b d ∧
      a6 left right a c d ∧ a6 left right b c d := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  exact ⟨a,ha,a8 E S left right hs hcap hl hr hN ha⟩
abbrev ba := MvPolynomial (Fin 2) ℝ
/-- One pivot on the curve witnesses an ordered endpoint pair for these centers. -/
def bb (F : ba) (p q x z : ℝ²) : Prop :=
  ∃ y : ℝ², MvPolynomial.eval (fun i => y i) F=0 ∧ y ∈ line[ℝ,p,x] ∧ q ∈ line[ℝ,z,y]

private def bc := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)

private lemma bg {p x y : ℝ²} (h : y ∈ line[ℝ,p,x]) :
    bc y ∈ line[ℝ,bc p,bc x] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  simp [AffineMap.lineMap_apply_module]

private lemma bh {x y z : ℝ²} (h : ¬ Collinear ℝ ({x,y,z} : Set ℝ²)) :
    ¬ Collinear ℝ ({bc x,bc y,bc z} : Set (Fin 2 → ℝ)) := by
  intro h'
  obtain ⟨b,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h'
  apply h ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ?_)
  refine ⟨bc.symm b,bc.symm v,?_⟩
  intro a ha
  have hm : bc a ∈ ({bc x,bc y,bc z} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> simp
  obtain ⟨s,hs⟩ := hv _ hm
  refine ⟨s,?_⟩
  apply bc.injective
  simpa [vadd_eq_add] using hs

/-- Count distinct first centers of realizations, accounting for repeated partners. -/
theorem bi (F : ba) (A : Finset (ℝ² × ℝ²)) (left right : ι → ℝ²)
    (a b c : ι) (hn : ¬ Collinear ℝ ({right a,right b,right c} : Set ℝ²))
    (outside : ∀ e ∈ A, MvPolynomial.eval (fun i => e.1 i) F ≠ 0)
    (hits : ∀ e ∈ A, bb F e.1 e.2 (left a) (right a) ∧
      bb F e.1 e.2 (left b) (right b) ∧ bb F e.1 e.2 (left c) (right c)) :
    A.card ≤ F.totalDegree^3*(A.image Prod.fst).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  let ag := A.filter (fun w => w.1=e.1)
  let endpoint (w : ℝ² × ℝ²) := bc w.2
  have hinj : Set.InjOn endpoint ag := by
    intro w hw s hs h
    exact Prod.ext ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hs).2.symm)
      (bc.injective h)
  change ag.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply Erdos101SecantFibers.three_sample_fiber F (bc e.1) (bc (left a)) (bc (left b))
    (bc (left c)) (bc (right a)) (bc (right b)) (bc (right c)) (outside e he) (bh hn)
  intro q hq
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hwA,hp'⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨y,hy,ly,ry⟩,⟨u,hu,lu,ru⟩,⟨v,hv,lv,rv⟩⟩ := hits w hwA
  rw [hp'] at ly lu lv
  exact ⟨bc y,bc u,bc v,hy,hu,hv,bg ly,bg lu,bg lv,
    bg ry,bg ru,bg rv⟩
end Erdos101SecantSamples
end

/- Finite derivative-sign tests for comparing the endpoints of algebraic
secant correspondences. The univariate facts are Thom's lemma and the
order on Thom encodings. They apply to different specialized polynomials
of the same bounded degree. -/

noncomputable section
namespace Erdos101SecantOrder

open Polynomial Set
open scoped Classical

/-- The i-th formal derivative, starting with the polynomial itself. -/
def bj : ℕ → ℝ[X] → ℝ[X]
  | 0, f => f
  | i+1, f => bj i f.derivative

def bk (d : ℕ) (f : ℝ[X]) (x : ℝ) (i : Fin (d+1)) : SignType :=
  SignType.sign ((bj i.val f).eval x)

private lemma bl {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : bk d f x = bk d g y) :
    SignType.sign (f.eval x) = SignType.sign (g.eval y) := congrFun h 0

private lemma bm {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : bk (d+1) f x = bk (d+1) g y) :
    bk d f.derivative x = bk d g.derivative y := funext (fun i => congrFun h i.succ)

private lemma bn {d : ℕ} {f g : ℝ[X]} {x y : ℝ}
    (h : SignType.sign (f.eval x) = SignType.sign (g.eval y))
    (t : bk d f.derivative x = bk d g.derivative y) : bk (d+1) f x = bk (d+1) g y := by
  funext i; refine Fin.cases h (fun j => congrFun t j) i

private lemma bo {f : ℝ[X]} {d : ℕ} (h : f.natDegree ≤ d+1) : f.derivative.natDegree ≤ d :=
  (Polynomial.natDegree_derivative_le _).trans (by omega)

private lemma bp {f : ℝ[X]} (deg : f.natDegree ≤ 0) (a b : ℝ) : bk 0 f a = bk 0 f b := by
  funext i; fin_cases i; change SignType.sign (f.eval a) = SignType.sign (f.eval b)
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)]; simp

private lemma bq {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : 0 ≤ y) : 0 ≤ x := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_neg_one_iff.mp (same.symm.trans (sign_neg hx)))

private lemma br {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : y ≤ 0) : x ≤ 0 := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_one_iff.mp (same.symm.trans (sign_pos hx)))

private lemma bs {f : ℝ[X]} {a b : ℝ}
    (constant : ∀ z ∈ Icc a b, SignType.sign (f.derivative.eval z) = SignType.sign (f.derivative.eval a)) :
    (0 ≤ f.derivative.eval a → MonotoneOn f.eval (Icc a b)) ∧
    (f.derivative.eval a ≤ 0 → AntitoneOn f.eval (Icc a b)) := by
  constructor <;> intro h
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact bq (constant _ (interior_subset hx)) h
  · apply antitoneOn_of_deriv_nonpos (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact br (constant _ (interior_subset hx)) h

/-- Each complete sign condition on a polynomial and all its derivatives
holds throughout the interval between any two points realizing it. -/
theorem bt (d : ℕ) {f : ℝ[X]} (deg : f.natDegree ≤ d) {a b : ℝ}
    (same : bk d f a = bk d f b) {z : ℝ} (hz : z ∈ Icc a b) : bk d f a = bk d f z := by
  induction d generalizing f a b z with
  | zero => exact bp deg a z
  | succ d ih =>
    have t := bm same
    have within (x : ℝ) (hx : x ∈ Icc a b) := ih (bo deg) t hx
    apply bn _ (within z hz)
    have dir := bs (fun x hx => (bl (within x hx)).symm)
    have ab := hz.1.trans hz.2
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have mono := dir.1 pos
      have left := SignType.sign.monotone (mono (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (mono hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm left (right.trans (bl same).symm.le)
    · have anti := dir.2 neg
      have left := SignType.sign.monotone (anti (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (anti hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm ((bl same).le.trans right) left

/-- If matching sign codes occur in opposite orders for two polynomials,
the two endpoint codes must be identical. -/
theorem bu (d : ℕ) {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    {a b c e : ℝ} (ab : a ≤ b) (ec : e ≤ c) (ac : bk d f a = bk d g c)
    (be : bk d f b = bk d g e) : bk d f a = bk d f b := by
  induction d generalizing f g with
  | zero => exact bp df a b
  | succ d ih =>
    have df' := bo df
    have dg' := bo dg
    have t := ih df' dg' (bm ac) (bm be)
    have tg := (bm be).symm.trans (t.symm.trans (bm ac))
    have fdir := bs (fun x hx => (bl (bt d df' t hx)).symm)
    have gdir := bs (fun x hx => (bl (bt d dg' tg hx)).symm)
    have sg := bl ((bm be).symm.trans t.symm)
    apply bn _ t
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have h := SignType.sign.monotone (fdir.1 pos (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.1 (bq sg pos) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm h ((bl be).le.trans (k.trans (bl ac).symm.le))
    · have h := SignType.sign.monotone (fdir.2 neg (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.2 (br sg neg) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm ((bl ac).le.trans (k.trans (bl be).symm.le)) h

private lemma bv {d : ℕ} {f : ℝ[X]} (df : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {a b : ℝ} (ab : a < b) (ra : f.eval a = 0) : bk d f a ≠ bk d f b := by
  intro same
  apply nonzero
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite ab).mono
  intro z hz
  have eq := bl (bt d df same hz)
  exact sign_eq_zero_iff.mp (eq.symm.trans (ra ▸ sign_zero))

/-- For roots with a fixed bk, the sign codes at a threshold determine
on which side of that threshold the root lies. -/
theorem bw {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u = 0) (gv : g.eval v = 0)
    (roots : bk d f u = bk d g v) (cuts : bk d f t = bk d g t) : u < t ↔ v < t := by
  constructor
  · intro h; by_contra! bad
    exact bv df nf h fu (bu d df dg h.le bad roots cuts)
  · intro h; by_contra! bad
    exact bv dg ng h gv (bu d dg df h.le bad roots.symm cuts.symm)

end Erdos101SecantOrder
end

/- For a fixed Thom encoding, a cx threshold on the roots of a
polynomial relation pulls back to finitely many cuts on its cj axis.
These cut counts multiply when relations are composed. -/

noncomputable section
namespace Erdos101SecantCuts

open Polynomial Set Erdos101SecantOrder
open scoped Classical

/-- Two numbers occupy the same side of t, with equality distinguished. -/
def bx (a b t : ℝ) : Prop := (a<t ↔ b<t) ∧ (a=t ↔ b=t)

def bz (B : Finset ℝ) (a b : ℝ) : Prop := ∀ t ∈ B, bx a b t

private lemma b0 {B : Finset ℝ} {a b : ℝ} (same : bz B a b) : bz B b a :=
  fun t ht => ⟨(same t ht).1.symm,(same t ht).2.symm⟩

private lemma b1 {B : Finset ℝ} {a b : ℝ} (ab : a<b) (same : bz B a b)
    {t : ℝ} (ht : t ∈ B) : t ∉ Icc a b := by
  intro mem
  rcases mem.1.eq_or_lt with eq | lt
  · exact ab.ne (eq.trans (((same t ht).2.mp eq).symm))
  · exact (not_lt_of_ge mem.2) ((same t ht).1.mp lt)

private lemma b2 (f : ℝ[X]) {a b : ℝ} (ab : a<b)
    (same : bz f.roots.toFinset a b) : SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  by_cases hz : f=0
  · simp [hz]
  have away (z : ℝ) (mem : z ∈ Icc a b) (zero : f.eval z=0) : False :=
    b1 ab same (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr zero)) mem
  rcases lt_or_gt_of_ne (away a (left_mem_Icc.mpr ab.le)) with neg|pos
  · have last : f.eval b < 0 := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval a) (f.eval b) from ⟨neg.le,bad⟩)
      exact away z mem hz
    rw [sign_neg neg, sign_neg last]
  · have last : 0 < f.eval b := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc' ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval b) (f.eval a) from ⟨bad,pos.le⟩)
      exact away z mem hz
    rw [sign_pos pos,sign_pos last]

private lemma b3 (f : ℝ[X]) {a b : ℝ} (same : bz f.roots.toFinset a b) :
    SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact b2 f lt same
  · rw [eq]
  · exact (b2 f gt (b0 same)).symm

private lemma b4 {d : ℕ} {f : ℝ[X]} (deg : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {u t : ℝ} (root : f.eval u=0) (same : bk d f u=bk d f t) : u=t := by
  have sub (a b : ℝ) (lt : a<b) (ra : f.eval a=0) (eq : bk d f a=bk d f b) : False := by
    apply nonzero (f.eq_zero_of_infinite_isRoot ((Set.Icc_infinite lt).mono ?_))
    intro z hz
    have h := congrFun (bt d deg eq hz) 0
    change SignType.sign (f.eval a) = SignType.sign (f.eval z) at h
    exact sign_eq_zero_iff.mp (h.symm.trans (ra ▸ sign_zero))
  rcases lt_trichotomy u t with h|h|h
  · exact False.elim (sub u t h root same)
  · exact h
  · have hh := congrFun same 0
    change SignType.sign (f.eval u) = SignType.sign (f.eval t) at hh
    exact False.elim (sub t u h (sign_eq_zero_iff.mp (hh.symm.trans (root ▸ sign_zero))) same.symm)

private lemma b5 {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u=0) (gv : g.eval v=0)
    (rs : bk d f u=bk d g v) (cs : bk d f t=bk d g t) : bx u v t := by
  refine ⟨bw df dg nf ng fu gv rs cs,?_⟩
  constructor
  · rintro rfl; exact b4 dg ng gv (rs.symm.trans cs)
  · rintro rfl; exact b4 df nf fu (rs.trans cs.symm)

/-- Each ck threshold needs at most K cj cuts, independently of the
number of data points and of the c1 of that threshold. -/
def b6 (R : ℝ → ℝ → Prop) (K : ℕ) : Prop :=
  ∀ t : ℝ, ∃ B : Finset ℝ, B.card ≤ K ∧ ∀ {x x' y y' : ℝ}, R x y → R x' y' →
    bz B x x' → bx y y' t

def b7 (f : ℝ → ℝ[X]) (d : ℕ) (σ : Fin (d+1) → SignType) (x y : ℝ) : Prop :=
  f x ≠ 0 ∧ (f x).eval y=0 ∧ bk d (f x) y=σ

/-- For bounded bidegree (e,d), a branch requires at most (d+1)e cuts
per threshold. Pairs may be on unrelated real components of the curve. -/
theorem b8 (f : ℝ → ℝ[X]) (d e : ℕ) (degree : ∀ x, (f x).natDegree ≤ d)
    (profiles : ∀ t : ℝ, ∀ i : Fin (d+1), ∃ P : ℝ[X], P.natDegree ≤ e ∧
      ∀ x : ℝ, (bj i.val (f x)).eval t = P.eval x) (σ : Fin (d+1) → SignType) :
    b6 (b7 f d σ) ((d+1)*e) := by
  classical
  intro t
  choose P deg val using profiles t
  let B := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have bound : B.card ≤ (d+1)*e := calc
    _ ≤ ∑ i : Fin (d+1), (P i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (d+1), e := Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (deg i)))
    _ = _ := by simp
  refine ⟨B,bound,?_⟩
  intro x x' y y' h h' same
  refine b5 (degree x) (degree x') h.1 h'.1 h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm) ?_
  funext i
  simp only [bk,val]
  apply b3
  exact fun u hu => same u (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)

/-- Successive algebraic correspondences pull back the same threshold
di their actual shared intermediate c1. -/
theorem b9 {R T : ℝ → ℝ → Prop} {k l : ℕ} (first : b6 R k) (second : b6 T l) :
    b6 (fun x z => ∃ y, R x y ∧ T y z) (l*k) := by
  classical
  intro t
  obtain ⟨C,size,after⟩ := second t
  choose B bd before using first
  refine ⟨C.biUnion B,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ C, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ C, k := Finset.sum_le_sum (fun v _ => bd v)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right k size
  · intro x x' z z' h h' same
    obtain ⟨y,xy,yz⟩ := h
    obtain ⟨y',xy',yz'⟩ := h'
    apply after yz yz'
    intro c hc
    apply before c xy xy'
    exact fun b hb => same b (Finset.mem_biUnion.mpr ⟨c,hc,hb⟩)

end Erdos101SecantCuts
end

/- A bounded number of one-dimensional cuts per threshold gives a linear
bound for the number of ah boxes of any ranked Cartesian ad. -/

noncomputable section
namespace Erdos101SecantBlocks

open Erdos101SecantCuts Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

private def ca (B : Finset ℝ) (x : ℝ) := (aq B x,decide (x ∈ B))

private lemma cc {B : Finset ℝ} {a b : ℝ} (eq : ca B a=ca B b) : bz B a b := by
  have r : aq B a = aq B b := congrArg Prod.fst eq
  have e : (a ∈ B) ↔ b ∈ B := by simpa only [ca,decide_eq_decide] using congrArg Prod.snd eq
  have eqIf {x y : ℝ} (rk : aq B x=aq B y) (hx : x∈B) (hy : y∈B) : x=y := by
    rcases lt_trichotomy x y with lt|h|gt
    · exact False.elim ((av B hx lt).ne rk)
    · exact h
    · exact False.elim ((av B hy gt).ne rk.symm)
  intro z hz
  have threshold {x y : ℝ} (rk : aq B x=aq B y) (mem : x∈B ↔ y∈B) (h : x<z) : y<z := by
    by_contra! bad
    rcases bad.eq_or_lt with gz|lt
    · exact h.ne ((eqIf rk (mem.mpr (gz ▸ hz)) (gz ▸ hz)).trans gz.symm)
    · exact ((au B h.le).trans_lt (av B hz lt)).ne rk
  refine ⟨⟨threshold r e,threshold r.symm e.symm⟩,?_⟩
  constructor
  · rintro rfl; exact (eqIf r hz (e.mp hz)).symm
  · rintro rfl; exact eqIf r (e.mpr hz) hz

private lemma cd (X : Finset ℝ) (g : ℝ → ℕ) (m : ℕ) (mono : Monotone g)
    (bounded : ∀ x∈X, g x < m) : ∃ V : Finset ℝ, V.card ≤ m ∧
      ∀ x ∈ X, ∀ y ∈ X, bz V x y → g x = g y := by
  classical
  let J := X.image g
  let ag (j : J) := X.filter (fun x => g x=j.val)
  have active (j : J) : (ag j).Nonempty := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp j.property
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩
  let start (j : J) := (ag j).min' (active j)
  let V := J.attach.image start
  have bound : J ⊆ Finset.range m := by
    intro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (bounded x hx)
  have small : V.card ≤ m := calc
    _ ≤ J.attach.card := Finset.card_image_le
    _ = J.card := Finset.card_attach
    _ ≤ (Finset.range m).card := Finset.card_le_card bound
    _ = _ := Finset.card_range _
  refine ⟨V,small,?_⟩
  intro x hx y hy cells
  have forbid {a b : ℝ} (hb : b ∈ X) (cuts : ∀ z ∈ V, a<z ↔ b<z) (lt : g a<g b) : False := by
    let j : J := ⟨g b,Finset.mem_image_of_mem g hb⟩
    have hm : start j ∈ ag j := Finset.min'_mem _ _
    have c1 : g (start j)=g b := (Finset.mem_filter.mp hm).2
    have top : start j ≤ b := Finset.min'_le (ag j) b (show b ∈ ag j from Finset.mem_filter.mpr ⟨hb,rfl⟩)
    have bottom : a<start j := by
      by_contra! other; exact (not_lt_of_ge (c1 ▸ mono other)) lt
    have included : start j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    exact (not_lt_of_ge top) ((cuts _ included).mp bottom)
  exact le_antisymm (le_of_not_gt (forbid hx (fun z h => (cells z h).1.symm)))
    (le_of_not_gt (forbid hy (fun z h => (cells z h).1)))

/-- For a relation admitting K cj cuts per ck cut, any d4
inside X×X occupy at most 2(K+2)(|X|/k+1) boxes of side k ar. -/
theorem ce {R : ℝ → ℝ → Prop} {K : ℕ} (pull : b6 R K) (X : Finset ℝ)
    (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, R p.1 p.2) (k : ℕ) :
    (ah (P.image (ar X)) k).card ≤ 2*(K+2)*(X.card/k+1) := by
  classical
  let m := X.card/k+1
  let g (a : ℝ) := aq X a/k
  have mono : Monotone g := fun _ _ h => Nat.div_le_div_right (au X h)
  have bounded (x : ℝ) (hx : x∈X) : g x < m := Nat.lt_succ_of_le (Nat.div_le_div_right (aw X hx).le)
  obtain ⟨V,small,controls⟩ := cd X g m mono bounded
  choose B size pulls using pull
  let C := V ∪ V.biUnion B
  have cb : C.card ≤ m + m*K := calc
    _ ≤ V.card+(V.biUnion B).card := Finset.card_union_le ..
    _ ≤ V.card+∑ t ∈ V, (B t).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ V.card+∑ _ ∈ V, K := Nat.add_le_add_left (Finset.sum_le_sum (fun t _ => size t)) _
    _ ≤ _ := by simpa using Nat.add_le_add small (Nat.mul_le_mul_right K small)
  let cells := ah (P.image (ar X)) k
  have found (b : cells) : ∃ p ∈ P, ae k (ar X p) = b.val := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp b.property
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨p,hp,eq⟩
  choose pt mem blockEq using found
  let index (j : cells) := ca C (pt j).1
  have inj : Function.Injective index := by
    intro i j eq
    have h := cc eq
    have si := Finset.mem_product.mp (inside (mem i))
    have sj := Finset.mem_product.mp (inside (mem j))
    have inX : bz V (pt i).1 (pt j).1 := fun t ht => h t (Finset.mem_union_left _ ht)
    have inY : bz V (pt i).2 (pt j).2 := by
      intro t ht
      apply pulls t (hits _ (mem i)) (hits _ (mem j))
      exact fun z hz => h z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,hz⟩))
    apply Subtype.ext
    rw [← blockEq i,← blockEq j]
    exact Prod.ext (controls _ si.1 _ sj.1 inX) (controls _ si.2 _ sj.2 inY)
  have bounds : cells.attach.image index ⊆ Finset.range (C.card+1) ×ˢ (Finset.univ : Finset Bool) := by
    intro q hq; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..)),Finset.mem_univ _⟩
  have cm := Finset.card_le_card bounds
  rw [Finset.card_image_of_injective _ inj,Finset.card_attach,Finset.card_product,Finset.card_range] at cm
  change cells.card ≤ 2*(K+2)*m
  have mpos : 1 ≤ m := Nat.le_add_left 1 _
  simp only [Finset.card_univ,Fintype.card_bool] at cm
  nlinarith only [cm,cb,mpos]

/-- The bounds for finitely many branches add, allowing a different
branch, or several witnesses, for every individual record. -/
theorem cf {ι : Type*} [Fintype ι] (R : ι → ℝ → ℝ → Prop) {K : ℕ}
    (pull : ∀ i, b6 (R i) K) (X : Finset ℝ) (P : Finset (ℝ × ℝ))
    (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, ∃ i, R i p.1 p.2) (k : ℕ) :
    (ah (P.image (ar X)) k).card ≤ (Fintype.card ι*(2*(K+2)))*(X.card/k+1) := by
  classical
  let part (i : ι) := P.filter (fun p => R i p.1 p.2)
  let boxes (i : ι) := ah ((part i).image (ar X)) k
  have cover : ah (P.image (ar X)) k ⊆ Finset.univ.biUnion boxes := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,hi⟩ := hits p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hi⟩ : p ∈ part i))⟩
  have bound (i : ι) : (boxes i).card ≤ 2*(K+2)*(X.card/k+1) :=
    ce (pull i) X (part i) ((Finset.filter_subset ..).trans inside) (fun _ hp => (Finset.mem_filter.mp hp).2) k
  calc
    _ ≤ (Finset.univ.biUnion boxes).card := Finset.card_le_card cover
    _ ≤ ∑ i : ι, (boxes i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 2*(K+2)*(X.card/k+1) := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [Nat.mul_assoc]

end Erdos101SecantBlocks
end

/- Bivariate polynomial cj for the cut estimate. The two degrees are
bounded by the same integer. The resulting bound is uniform in the real
coefficients of the polynomial and in the chosen threshold. -/

noncomputable section
namespace Erdos101SecantPolynomials

open Polynomial Erdos101SecantOrder Erdos101SecantCuts
open scoped Classical

abbrev Bi := Polynomial (Polynomial ℝ)

def cg (P : Bi) (x : ℝ) : ℝ[X] := P.map (evalRingHom x)

def ch (x y : ℝ) : Bi →+* ℝ := (evalRingHom y).comp (mapRingHom (evalRingHom x))

def ci (a : ℝ) : Bi := C (C a)
def cj : Bi := C X
def ck : Bi := X

@[simp] lemma eval_scalar (x y a : ℝ) : ch x y (ci a)=a := by simp [ch,ci]
@[simp] lemma eval_input (x y : ℝ) : ch x y cj=x := by simp [ch,cj]
@[simp] lemma eval_output (x y : ℝ) : ch x y ck=y := by simp [ch,ck]

/-- Every monomial has both individual exponents at most d. -/
def cl (d : ℕ) (P : Bi) : Prop := P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natDegree ≤ d

lemma cl.mono {P : Bi} {d e : ℕ} (Pbd : cl d P) (de : d ≤ e) : cl e P :=
  ⟨Pbd.1.trans de,fun i => (Pbd.2 i).trans de⟩

lemma cn (a : ℝ) : cl 0 (ci a) := by
  refine ⟨by simp [ci],?_⟩
  intro i; rw [ci,coeff_C]; split <;> simp

lemma co : cl 1 cj := by
  refine ⟨by simp [cj],?_⟩
  intro i; rw [cj,coeff_C]; split <;> simp

lemma cq : cl 1 ck := by
  refine ⟨by simp [ck],?_⟩
  intro i; rw [ck,coeff_X]; split <;> simp

lemma cl.add {P Q : Bi} {d : ℕ} (h : cl d P) (k : cl d Q) : cl d (P+Q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_add]; exact (natDegree_add_le ..).trans (max_le (h.2 i) (k.2 i))

lemma cl.sub {P Q : Bi} {d : ℕ} (h : cl d P) (k : cl d Q) : cl d (P-Q) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_sub]; exact (natDegree_sub_le ..).trans (max_le (h.2 i) (k.2 i))

lemma cl.mul {P Q : Bi} {d e : ℕ} (h : cl d P) (k : cl e Q) : cl (d+e) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),?_⟩
  intro i; rw [coeff_mul]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _; exact natDegree_mul_le.trans (Nat.add_le_add (h.2 u.1) (k.2 u.2))

lemma cl.pow {P : Bi} {d : ℕ} (h : cl d P) (n : ℕ) : cl (d*n) (P^n) := by
  induction n with
  | zero => simpa [ci] using cn 1
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

lemma cr {α : Type*} (A : Finset α) {P : α → Bi} {d : ℕ} (bd : ∀ a∈A, cl d (P a)) :
    cl d (∑ a∈A, P a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa [ci] using (cn 0).mono (Nat.zero_le d)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (bd a (Finset.mem_insert_self ..)).add (ih (fun j hj => bd j (Finset.mem_insert_of_mem hj)))

private def ct : ℕ → Bi → Bi
  | 0, P => P
  | i+1, P => ct i P.derivative

private lemma cu (i : ℕ) (P : Bi) (x : ℝ) : bj i (cg P x) = cg (ct i P) x := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih => simpa only [bj,ct,cg,derivative_map] using ih P.derivative

private lemma cw (i : ℕ) (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) :
    ∀ n, ((ct i P).coeff n).natDegree ≤ d := by
  induction i generalizing P with
  | zero => exact bd
  | succ i ih =>
    apply ih P.derivative
    intro n; rw [coeff_derivative]
    have e : (n : ℝ[X])+1=C ((n : ℝ)+1) := by simp
    rw [e]; exact (natDegree_mul_C_le ..).trans (bd _)

private lemma cx (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) (t : ℝ) :
    (P.eval (C t)).natDegree ≤ d := by
  rw [eval_eq_sum_range]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _; rw [← map_pow]; exact (natDegree_mul_C_le ..).trans (bd i)

/-- Each fixed derivative-sign branch of a bivariate polynomial of bounded
degree has a uniform number of cj cuts at every ck threshold. -/
theorem cy (P : Bi) {d : ℕ} (bound : cl d P) (σ : Fin (d+1) → SignType) :
    b6 (b7 (cg P) d σ) ((d+1)*d) := by
  apply b8
  · intro x; exact natDegree_map_le.trans bound.1
  · intro t i
    let Q := ct i.val P
    refine ⟨Q.eval (C t),cx Q (cw i.val _ bound.2) t,?_⟩
    intro x; rw [cu]
    have h := Polynomial.eval_map_apply (p := Q) (f := evalRingHom x) (C t)
    simpa [Q,cg] using h

end Erdos101SecantPolynomials
end

/- Explicit equations for the three plane algebraic relations connecting
two companion endpoints di a common pivot on a curve. Their degrees
are bounded before specializing either external center. -/

noncomputable section
namespace Erdos101SecantCoordinates

open Erdos101SecantPolynomials Polynomial
open scoped Classical

abbrev cz := ℝ × ℝ
abbrev c0 := MvPolynomial (Fin 2) ℝ

def c1 (F : c0) (p : cz) := MvPolynomial.eval ![p.1,p.2] F

def c2 (F : c0) (d : ℕ) (A B D : Bi) : Bi :=
  ∑ m ∈ F.support, ci (F.coeff m)*A^(m 0)*B^(m 1)*D^(d-(m 0+m 1))

private lemma c3 {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 ≤ d := by
  have h := (MvPolynomial.le_totalDegree hm).trans deg
  have exp : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  exact exp ▸ h

private lemma c4 (F : c0) (p : cz) :
    c1 F p = ∑ m ∈ F.support, F.coeff m*p.1^(m 0)*p.2^(m 1) := by
  change MvPolynomial.eval ![p.1,p.2] F = _
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [mul_assoc]

lemma c5 {F : c0} {d e : ℕ} (deg : F.totalDegree ≤ d) {A B D : Bi}
    (ha : cl e A) (hb : cl e B) (hd : cl e D) : cl (e*d) (c2 F d A B D) := by
  apply cr
  intro m hm
  have total := c3 deg hm
  have ex : m 0 + m 1 + (d-(m 0+m 1)) = d := by omega
  have sum : 0+e*(m 0)+e*(m 1)+e*(d-(m 0+m 1)) = e*d := by
    rw [zero_add,← Nat.mul_add,← Nat.mul_add,ex]
  rw [← sum]
  exact (((cn _).mul (ha.pow _)).mul (hb.pow _)).mul (hd.pow _)

lemma c6 {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (x y u : ℝ) (p : cz)
    (A B D : Bi) (ha : ch x y A=u*p.1) (hb : ch x y B=u*p.2) (hd : ch x y D=u) :
    ch x y (c2 F d A B D) = u^d*c1 F p := by
  rw [c2,map_sum,c4,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have total := c3 deg hm
  have powers : u^(m 0)*u^(m 1)*u^(d-(m 0+m 1))=u^d := by
    rw [← pow_add,← pow_add]; congr 1; omega
  simp only [map_mul,map_pow,eval_scalar,ha,hb,hd,mul_pow]
  linear_combination (F.coeff m*p.1^(m 0)*p.2^(m 1))*powers

private lemma c7 {d : ℕ} {P : Bi} (bd : cl d P) (c : ℝ) : cl d (P*ci c) := by
  simpa using bd.mul (cn c)

def c8 (F : c0) (d : ℕ) (p : cz) (s a : Bi) :=
  c2 F d a (ci p.2+s*(a-ci p.1)) (ci 1)

lemma c9 {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p : cz)
    {s a : Bi} (hs : cl 1 s) (ha : cl 1 a) : cl (2*d) (c8 F d p s a) := by
  apply c5 deg (ha.mono (by decide)) _ ((cn _).mono (by decide))
  exact ((cn _).mono (by decide)).add (hs.mul (ha.sub ((cn _).mono (by decide))))

def da (p w : cz) (s : ℝ) : Prop := w.2=p.2+s*(w.1-p.1)

lemma db {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p w : cz)
    (x y : ℝ) (s a : Bi) (hx : ch x y a=w.1) (line : da p w (ch x y s)) :
    ch x y (c8 F d p s a)=c1 F w := by
  have h := c6 deg x y 1 w a (ci p.2+s*(a-ci p.1)) (ci 1)
    (by simpa only [one_mul] using hx) (by simpa only [map_add,map_sub,map_mul,eval_scalar,hx,one_mul] using line.symm) (by simp)
  simpa only [one_pow,one_mul,c8] using h

def dc (F : c0) (d : ℕ) (p q : cz) : Bi :=
  c2 F d (ci q.2-ci p.2+cj*ci p.1-ck*ci q.1)
    (cj*ci q.2-ck*ci p.2+(cj*ck)*ci (p.1-q.1)) (cj-ck)

lemma dd {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : cz) : cl (2*d) (dc F d p q) := by
  apply c5 deg
  · exact (((((cn _).sub (cn _)).mono (by decide : 0 ≤ 1)).add (c7 co _)).sub (c7 cq _)).mono (by decide)
  · exact (((c7 co _).sub (c7 cq _)).mono (by decide : 1 ≤ 2)).add (c7 (co.mul cq) _)
  · exact (co.sub cq).mono (by decide)

lemma dh {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p q w : cz) (s t : ℝ)
    (ps : da p w s) (qt : da q w t) : ch s t (dc F d p q)=(s-t)^d*c1 F w := by
  change w.2 = p.2+s*(w.1-p.1) at ps
  change w.2 = q.2+t*(w.1-q.1) at qt
  apply c6 deg s t (s-t) w
  · simp only [map_add,map_mul,map_sub,eval_scalar,eval_input,eval_output]
    linear_combination ps-qt
  · simp only [map_add,map_mul,map_sub,eval_scalar,eval_input,eval_output]
    linear_combination t*ps-s*qt
  · simp

/-- A nonvertical line di p and w in these coordinates. -/
def gradient (p w : cz) := (w.2-p.2)/(w.1-p.1)

lemma di (p w : cz) (ne : w.1 ≠ p.1) : da p w (gradient p w) := by
  unfold da gradient; field_simp [sub_ne_zero.mpr ne]; ring

/-- A projected endpoint x at which the original polynomial does not
contain the entire vertical line. -/
def dj (F : c0) (x : ℝ) : Prop := ∃ v : ℝ, c1 F (x,v) ≠ 0

lemma dk {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p : cz) (x : ℝ)
    (ne : x ≠ p.1) (regular : dj F x) : cg (c8 F d p ck cj) x ≠ 0 := by
  obtain ⟨v,hv⟩ := regular
  let s := gradient p (x,v)
  have h := db deg p (x,v) x s ck cj (by simp) (by simpa only [eval_output] using di p (x,v) ne)
  intro hz; apply hv; rw [← h]; change (cg _ x).eval s=0; rw [hz]; simp

lemma dl {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : cz) (s : ℝ)
    (outside : c1 F p ≠ 0) (diffX : p.1 ≠ q.1) (valid : s ≠ gradient q p) :
    cg (dc F d p q) s ≠ 0 := by
  let t := gradient q p
  have h := dh deg p q p s t (by simp [da]) (di q p diffX)
  intro hz
  apply (mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr valid)) outside)
  rw [← h]; change (cg _ s).eval t=0; rw [hz]; simp

lemma dm {F : c0} {d : ℕ} (deg : F.totalDegree ≤ d) (q : cz) (t : ℝ)
    (outside : c1 F q ≠ 0) : cg (c8 F d q cj ck) t ≠ 0 := by
  have h := db deg q q t q.1 cj ck (by simp) (by simp [da])
  intro hz; apply outside; rw [← h]; change (cg _ t).eval q.1=0; rw [hz]; simp

end Erdos101SecantCoordinates
end

/- Endpoint eg arising from two external centers and a shared point
on a fixed real plane curve occupy only linearly many aq boxes. -/

noncomputable section
namespace Erdos101PairedSecants

open Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantPolynomials Erdos101SecantCoordinates
open Erdos101SecantBlocks Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

private abbrev dn (b : ℕ) := Fin (b+1) → SignType
private abbrev dp (b : ℕ) := dn b × dn b × dn b

/-- The bound depends only on the degree of the cj curve. -/
def dq (d : ℕ) :=
  let b := 2*d
  let k := (b+1)*b
  (3^(b+1))^3*(2*(k*(k*k)+2))

/-- Projected endpoints on two pencils with a common curve point. -/
def dr (F : c0) (p q : cz) (a b : ℝ) : Prop :=
  ∃ u v w : cz, ∃ s t : ℝ, u.1=a ∧ v.1=b ∧ c1 F u=0 ∧ c1 F v=0 ∧ c1 F w=0 ∧
    da p u s ∧ da p w s ∧ da q w t ∧ da q v t ∧
    a ≠ p.1 ∧ dj F a ∧ s ≠ gradient q p

theorem ds {F : c0} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : cz)
    (outside : c1 F p ≠ 0) (outside' : c1 F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (d4 : ∀ e ∈ P, dr F p q e.1 e.2) (k : ℕ) :
    (ah (P.image (ar X)) k).card ≤ dq d*(X.card/k+1) := by
  classical
  let b := 2*d
  let K := (b+1)*b
  let A := c8 F d p ck cj
  let B := dc F d p q
  let C := c8 F d q cj ck
  let link (P : Bi) (c : dn b) := b7 (cg P) b c
  let chain (c : dp b) (a z : ℝ) := ∃ t, (∃ s, link A c.1 a s ∧ link B c.2.1 s t) ∧ link C c.2.2 t z
  have pulls (c : dp b) : b6 (chain c) (K*(K*K)) := b9
    (b9 (cy A (c9 degree p cq co) c.1)
      (cy B (dd degree p q) c.2.1))
    (cy C (c9 degree q co cq) c.2.2)
  have hits (e : ℝ × ℝ) (he : e ∈ P) : ∃ c, chain c e.1 e.2 := by
    obtain ⟨u,v,w,s,t,ua,vb,uf,vf,wf,pu,pw,qw,qv,px,regular,pq⟩ := d4 e he
    have ra : (cg A e.1).eval s=0 := by
      change ch e.1 s A=0
      exact (db degree p u e.1 s ck cj (by simpa using ua.symm) (by simpa using pu)).trans uf
    have rb : (cg B s).eval t=0 := by
      change ch s t B=0
      rw [show ch s t B=(s-t)^d*c1 F w from dh degree p q w s t pw qw,wf,mul_zero]
    have rc : (cg C t).eval e.2=0 := by
      change ch t e.2 C=0
      exact (db degree q v t e.2 cj ck (by simpa using vb.symm) (by simpa using qv)).trans vf
    refine ⟨(bk b (cg A e.1) s,bk b (cg B s) t,bk b (cg C t) e.2),t,?_,?_⟩
    · exact ⟨s,⟨dk degree p e.1 px regular,ra,rfl⟩,⟨dl degree p q s outside diffX pq,rb,rfl⟩⟩
    · exact ⟨dm degree q t outside',rc,rfl⟩
  have result := cf chain pulls X P inside hits k
  have tags : Fintype.card (dp b)=(3^(b+1))^3 := by
    have signs : Fintype.card SignType=3 := by decide
    simp only [dp,dn,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,signs]
    ring
  simpa only [tags,dq,b,K] using result

/-- Three curve points, with the middle point on both secants. -/
def dt (F : c0) (p q : cz) (a b : ℝ) : Prop :=
  ∃ u v w : cz, u.1=a ∧ v.1=b ∧ c1 F u=0 ∧ c1 F v=0 ∧ c1 F w=0 ∧
    w ∈ line[ℝ,p,u] ∧ w ∈ line[ℝ,q,v]

private lemma du (p u w : cz) (xu : u.1 ≠ p.1) (onLine : w ∈ line[ℝ,p,u]) :
    da p w (gradient p u) := by
  have det : (w.2-p.2)*(u.1-p.1)=(u.2-p.2)*(w.1-p.1) := by
    obtain ⟨z,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
    rw [← eq]; simp only [AffineMap.lineMap_apply_module,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; ring
  unfold da Erdos101SecantCoordinates.gradient
  field_simp [sub_ne_zero.mpr xu]; nlinarith only [det]

private lemma dv {F : c0} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : cz)
    (outside : c1 F p ≠ 0) : ∃ Z : Finset ℝ, Z.card ≤ 4*d+1 ∧
    ∀ {a b : ℝ}, dt F p q a b → a ∈ Z ∨ b=q.1 ∨ dr F p q a b := by
  classical
  let f := fun s => cg (c8 F d p cj ck) s
  let t := gradient q p
  have degreeF (s : ℝ) : (f s).natDegree ≤ 2*d := Polynomial.natDegree_map_le.trans (c9 degree p co cq).1
  have lim (s : ℝ) : (f s).roots.toFinset.card ≤ 2*d :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (degreeF s))
  let Z := insert p.1 ((f 0).roots.toFinset ∪ (f t).roots.toFinset)
  have bound : Z.card ≤ 4*d+1 := calc
    _ ≤ ((f 0).roots.toFinset ∪ (f t).roots.toFinset).card+1 := Finset.card_insert_le ..
    _ ≤ ((f 0).roots.toFinset.card+(f t).roots.toFinset.card)+1 := Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ _ := by have a := lim 0; have b := lim t; omega
  refine ⟨Z,bound,?_⟩
  intro a b paired
  by_cases bad : a ∈ Z
  · exact Or.inl bad
  by_cases right : b=q.1
  · exact Or.inr (Or.inl right)
  right; right
  obtain ⟨u,v,w,ua,vb,uf,vf,wf,pu,qv⟩ := paired
  have px : a ≠ p.1 := fun e => bad (e ▸ Finset.mem_insert_self ..)
  have xu : u.1 ≠ p.1 := ua ▸ px
  have xv : v.1 ≠ q.1 := vb ▸ right
  have avoids₀ : (f 0).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (dm degree p 0 outside)).mpr h))))
  have avoids : (f t).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (dm degree p t outside)).mpr h))))
  have regular : dj F a := by
    refine ⟨p.2,?_⟩
    have he := db degree p (a,p.2) 0 a cj ck (by simp) (by simp [da])
    exact he ▸ avoids₀
  let s := gradient p u
  have actual := di p u xu
  have distinct : s ≠ t := by
    intro eq; apply avoids
    have he := db degree p u t a cj ck (by simpa using ua.symm) (by
      simpa only [eval_input,← eq] using actual)
    exact he.trans uf
  exact ⟨u,v,w,s,gradient q v,ua,vb,uf,vf,wf,actual,du p u w xu pu,
    du q v w xv qv,di q v xv,px,regular,distinct⟩

/-- Uniform occupancy for actual shared-pivot secants on any plane curve.
Vertical components and the line joining the centers are counted as strips. -/
theorem dw {F : c0} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : cz)
    (outside : c1 F p ≠ 0) (outside' : c1 F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (d4 : ∀ e ∈ P, dt F p q e.1 e.2) (k : ℕ) :
    (ah (P.image (ar X)) k).card ≤ (dq d+4*d+2)*(X.card/k+1) := by
  classical
  obtain ⟨Z,zsmall,classify⟩ := dv degree p q outside
  let ai := P.filter (fun e => dr F p q e.1 e.2)
  let G := ah (ai.image (ar X)) k
  have goodCount : G.card ≤ dq d*(X.card/k+1) := ds degree p q outside outside' diffX X ai
    ((Finset.filter_subset ..).trans inside) (fun _ h => (Finset.mem_filter.mp h).2) k
  let side := Finset.range (X.card/k+1)
  let bucket (x : ℝ) := aq X x/k
  have onSide (x : ℝ) (hx : x∈X) : bucket x ∈ side :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (aw X hx).le))
  let cols := Z.image bucket
  let leftStrip := cols ×ˢ side
  let rightStrip := side ×ˢ {bucket q.1}
  have cover : ah (P.image (ar X)) k ⊆ (G ∪ leftStrip) ∪ rightStrip := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    have ends := Finset.mem_product.mp (inside he)
    rcases classify (d4 e he) with hz | eq | regular
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,onSide _ ends.2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨onSide _ ends.1,Finset.mem_singleton.mpr (congrArg bucket eq)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,regular⟩ : e∈ai))))
  have leftCount : leftStrip.card ≤ (4*d+1)*(X.card/k+1) := by
    dsimp only [leftStrip,side]; rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans zsmall)
  have rightCount : rightStrip.card=X.card/k+1 := by simp [rightStrip,side]
  have union := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le G leftStrip) rightStrip.card))
  rw [rightCount] at union
  nlinarith only [union,leftCount,goodCount]

end Erdos101PairedSecants
end

/- One affine coordinate order suffices for every pair of external
centers in a finite plane configuration. The dx preserves degree and
all the actual secants that are counted. -/

noncomputable section
namespace Erdos101SecantShear

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101PairedSecants Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

def dx (r : ℝ) (p : ℝ²) : cz := (p 0+r*p 1,p 1)

theorem dy (S : Finset ℝ²) : ∃ r : ℝ, (S : Set ℝ²).InjOn (fun p => (dx r p).1) := by
  classical
  let slope (e : ℝ² × ℝ²) := (e.2 0-e.1 0)/(e.1 1-e.2 1)
  obtain ⟨r,avoid⟩ := Infinite.exists_notMem_finset (S.offDiag.image slope)
  refine ⟨r,?_⟩
  intro a ha b hb eq
  change a 0+r*a 1=b 0+r*b 1 at eq
  by_cases second : a 1=b 1
  · have first : a 0=b 0 := by rw [second] at eq; linarith
    ext i; fin_cases i
    · exact first
    · exact second
  · exfalso; apply avoid
    have ne : a ≠ b := fun e => second (e ▸ rfl)
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr second)).mpr
    nlinarith only [eq]

def dz (F : c0) (r : ℝ) : c0 :=
  ∑ m ∈ F.support, C (F.coeff m)*(X 0 + C (-r)*X 1)^(m 0)*(X 1)^(m 1)

theorem d0 (F : c0) (r : ℝ) : (dz F r).totalDegree ≤ F.totalDegree := by
  have left : (X 0 + C (-r)*X 1 : c0).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simp)
  apply totalDegree_finsetSum_le
  intro m hm
  have ex : (m.sum fun _ e => e) = m 0 + m 1 := by rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  have a := (totalDegree_pow (X 0 + C (-r)*X 1 : c0) (m 0)).trans (Nat.mul_le_mul_left _ left)
  have b := totalDegree_pow (X 1 : c0) (m 1)
  have e := (totalDegree_mul (C (F.coeff m)*(X 0+C (-r)*X 1)^(m 0)) ((X 1)^(m 1))).trans
    (Nat.add_le_add (totalDegree_mul ..) b)
  simp only [totalDegree_C,zero_add,totalDegree_X,Nat.mul_one] at a e
  exact e.trans ((Nat.add_le_add_right a _).trans (ex ▸ le_totalDegree hm))

theorem d1 (F : c0) (r : ℝ) (p : ℝ²) : c1 (dz F r) (dx r p) = eval (fun i => p i) F := by
  have expanded := congrArg (eval (fun i => p i)) F.as_sum
  rw [expanded,c1,dz,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp only [map_mul,map_add,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    dx,neg_mul]
  ring

lemma d2 {x y z : ℝ²} (r : ℝ) (onLine : z ∈ line[ℝ,x,y]) : dx r z ∈ line[ℝ,dx r x,dx r y] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  ext <;> simp [dx,AffineMap.lineMap_apply_module]
  ring

/-- The curve points x and z have a common curve pivot on the indicated
pair of secants. All witnesses live in the original plane. -/
def d3 (F : c0) (p q x z : ℝ²) : Prop :=
  eval (fun i => x i) F = 0 ∧ eval (fun i => z i) F = 0 ∧
  ∃ w : ℝ², eval (fun i => w i) F = 0 ∧ w ∈ line[ℝ,p,x] ∧ w ∈ line[ℝ,q,z]

def d4 (r : ℝ) (E : Finset (ℝ² × ℝ²)) := E.image (fun e => ((dx r e.1).1,(dx r e.2).1))

/-- The common real projection is chosen using S alone. It works for all
curves, all distinct external centers in S, all endpoint d4 and all
choices of ae size. -/
theorem d5 (S : Finset ℝ²) : ∃ r : ℝ,
    (S : Set ℝ²).InjOn (fun p => (dx r p).1) ∧ ∀ (F : c0) (d : ℕ), F.totalDegree ≤ d →
    ∀ p∈S, ∀ q∈S, p ≠ q → eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ S ×ˢ S → (∀ e∈E, d3 F p q e.1 e.2) → ∀ k : ℕ,
      (ah ((d4 r E).image (ar (S.image (fun p => (dx r p).1)))) k).card ≤
        (dq d+4*d+2)*(S.card/k+1) := by
  classical
  obtain ⟨r,sep⟩ := dy S
  refine ⟨r,sep,?_⟩
  intro F d deg p hp q hq ne op oq E inside data k
  let X := S.image (fun p => (dx r p).1)
  have card : X.card=S.card := Finset.card_image_of_injOn sep
  have subset : d4 r E ⊆ X ×ˢ X := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    have ends := Finset.mem_product.mp (inside he)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ends.1,Finset.mem_image_of_mem _ ends.2⟩
  rw [← card]
  apply dw ((d0 F r).trans deg) (dx r p) (dx r q)
    ((d1 F r p).trans_ne op) ((d1 F r q).trans_ne oq) (fun h => ne (sep hp hq h)) X _ subset
  intro a ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨left,right,w,curve,first,second⟩ := data e he
  exact ⟨dx r e.1,dx r e.2,dx r w,rfl,rfl,(d1 ..).trans left,
    (d1 ..).trans right,(d1 ..).trans curve,d2 r first,d2 r second⟩

end Erdos101SecantShear
end

/- The common coordinate order converts a family of actual paired secants
into a fixed sample of any prescribed size at least 25. The a7 and witnesses below
are stated in the original Euclidean coordinates. -/

noncomputable section
namespace Erdos101SecantFrame

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear Erdos101PairedSecants
open Erdos101Parabola Erdos101OrderedGrid Erdos101SecantSamples
open scoped Classical

abbrev d6 := ℝ² × ℝ²

def d7 (F : c0) (e v : d6) : Prop :=
  eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧ ∃ w : ℝ²,
    eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2]

private lemma d8 {F : c0} {e v : d6} (h : d7 F e v) : d3 F e.1 e.2 v.1 v.2 := by
  obtain ⟨x,z,w,y,_,_,_,a,b⟩ := h
  exact ⟨x,z,w,y,a,b⟩

private lemma d9 {F : c0} {e v : d6} (h : d7 F e v) : bb F e.1 e.2 v.1 v.2 := by
  obtain ⟨_,_,w,hit,_,distinct,_,first,second⟩ := h
  have eq : line[ℝ,v.2,w] = line[ℝ,e.2,v.2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) second distinct.symm
  exact ⟨w,hit,first,eq ▸ left_mem_affineSpan_pair ..⟩

def ea (W : Finset d6) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W,
    a6 Prod.fst Prod.snd a b c ∧ a6 Prod.fst Prod.snd a b d ∧
    a6 Prod.fst Prod.snd a c d ∧ a6 Prod.fst Prod.snd b c d

/-- A rich family of paired external-center matchings shares a single
sample of any prescribed size at least 25, including a two-sided a7,
at many distinct first centers. -/
theorem eb (S : Finset ℝ²) (F : c0) {d : ℕ} (degree : F.totalDegree ≤ d)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (A : Finset d6) (active : A.Nonempty)
    (E : d6 → Finset d6) (centers : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
      eval (fun i => e.1 i) F ≠ 0 ∧ eval (fun i => e.2 i) F ≠ 0)
    (inside : ∀ e∈A, E e ⊆ S ×ˢ S) (data : ∀ e∈A, ∀ v∈E e, d7 F e v)
    (matching : ∀ e∈A, Set.InjOn Prod.fst (E e : Set d6) ∧ Set.InjOn Prod.snd (E e : Set d6))
    {t k m : ℕ} (sample : 25 ≤ m) (hk : 0 < k) (size : k ≤ S.card) (enough : 4*t*m*(dq d+4*d+2) ≤ k)
    (space : m ≤ (ad S.card).card) (rich : ∀ e∈A, S.card ≤ t*(E e).card) :
    ∃ W : Finset d6, ∃ J ⊆ A, W ⊆ S ×ˢ S ∧ W.card=m ∧ ea W ∧
      Set.InjOn Prod.fst (W : Set d6) ∧ Set.InjOn Prod.snd (W : Set d6) ∧
      (∀ e∈J, W ⊆ E e) ∧ A.card ≤ 8*t*k^(2+2*m)*d^3*(J.image Prod.fst).card*S.card := by
  classical
  obtain ⟨r,inj,box⟩ := d5 S
  let X := S.image (fun p => (dx r p).1)
  let view (v : d6) := ((dx r v.1).1,(dx r v.2).1)
  let ca (v : d6) := ar X (view v)
  let G (e : d6) := (E e).image ca
  have xc : X.card=S.card := Finset.card_image_of_injOn inj
  have viewIn {v : d6} (hi : v ∈ S ×ˢ S) : view v ∈ X ×ˢ X := by
    have mem := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ mem.1,Finset.mem_image_of_mem _ mem.2⟩
  have unique : Set.InjOn ca (↑(S ×ˢ S) : Set d6) := by
    intro u hu v hv eq
    have same := ax X (viewIn hu) (viewIn hv) eq
    have us := Finset.mem_product.mp hu
    have vs := Finset.mem_product.mp hv
    change ((dx r u.1).1,(dx r u.2).1)=((dx r v.1).1,(dx r v.2).1) at same
    obtain ⟨a,b⟩ := Prod.mk.inj same
    exact Prod.ext (inj us.1 vs.1 a) (inj us.2 vs.2 b)
  have gd (e : d6) (he : e∈A) : G e ⊆ ad S.card := by
    intro w hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have vv := Finset.mem_product.mp (viewIn (inside e he hv))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((aw X vv.1).trans_le xc.le),
      Finset.mem_range.mpr ((aw X vv.2).trans_le xc.le)⟩
  have small (e : d6) (he : e∈A) : (ah (G e) k).card ≤ (dq d+4*d+2)*(S.card/k+1) := by
    obtain ⟨ps,qs,ne,op,oq⟩ := centers e he
    have bound := box F d degree _ ps _ qs ne op oq (E e) (inside e he) (fun v hv => d8 (data e he v hv)) k
    simpa only [G,ca,view,X,d4,Finset.image_image,Function.comp_def] using bound
  have many (e : d6) (he : e∈A) : S.card ≤ t*(G e).card := by
    rw [show (G e).card=(E e).card from Finset.card_image_of_injOn (unique.mono (Finset.coe_subset.mpr (inside e he)))]
    exact rich e he
  obtain ⟨T,_,sz,count⟩ := a3 A G hk size enough space gd small many
  let J := A.filter (fun e => T ⊆ G e)
  have jp : J.Nonempty := by
    by_contra! empty
    have z : J.card=0 := Finset.card_eq_zero.mpr empty
    change A.card ≤ 8*t*k^(2+2*m)*J.card*S.card at count
    rw [z,mul_zero,zero_mul] at count
    exact (not_lt_of_ge count) (Finset.card_pos.mpr active)
  obtain ⟨e₀,h₀⟩ := jp
  have inA := (Finset.mem_filter.mp h₀).1
  let W := (E e₀).filter (fun v => ca v ∈ T)
  have sub : W ⊆ E e₀ := Finset.filter_subset ..
  have gridW : W.image ca=T := by
    ext w
    constructor
    · rintro hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hv).2
    · intro hw; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp h₀).2 hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,eq ▸ hw⟩,eq⟩
  have inS := sub.trans (inside e₀ inA)
  have ws : W.card=m := by
    rw [← Finset.card_image_of_injOn (s := W) (unique.mono (Finset.coe_subset.mpr inS)),gridW,sz]
  have common (e : d6) (he : e∈J) : W ⊆ E e := by
    intro v hv
    have hev := Finset.mem_filter.mp he
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (hev.2 (Finset.mem_filter.mp hv).2)
    exact (unique (inside e hev.1 hu) (inS hv) eq) ▸ hu
  have a7 : ea W := a9 W S Prod.fst Prod.snd (fun v hv => Finset.mem_product.mp (inS hv))
    cap ((matching e₀ inA).1.mono (Finset.coe_subset.mpr sub)) ((matching e₀ inA).2.mono (Finset.coe_subset.mpr sub)) (sample.trans ws.ge)
  have hasFrame := a7
  obtain ⟨a,ha,b,hb,c,hc,u,hu,abc,_,_,_⟩ := a7
  have ag := bi F J Prod.fst Prod.snd a b c abc.2
    (fun e he => (centers e (Finset.mem_filter.mp he).1).2.2.2.1) (fun e he =>
      ⟨d9 (data _ (Finset.mem_filter.mp he).1 _ (common e he ha)),
       d9 (data _ (Finset.mem_filter.mp he).1 _ (common e he hb)),
       d9 (data _ (Finset.mem_filter.mp he).1 _ (common e he hc))⟩)
  refine ⟨W,J,Finset.filter_subset ..,inS,ws,hasFrame,(matching e₀ inA).1.mono (Finset.coe_subset.mpr sub),
    (matching e₀ inA).2.mono (Finset.coe_subset.mpr sub),common,?_⟩
  have total := ag.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left degree 3))
  calc
    _ ≤ 8*t*k^(2+2*m)*J.card*S.card := count
    _ ≤ (8*t*k^(2+2*m))*(d^3*(J.image Prod.fst).card)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ total)
    _ = _ := by ring

end Erdos101SecantFrame
end

/- Selecting distinct curve points on actual four-point lines produces
matchings from each external center. The common ef on the line of
two centers are removed using the original no-five assumption. -/

noncomputable section
namespace Erdos101SecantPencils

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantFrame
open scoped Classical

def ed (S : Finset ℝ²) (F : c0) (p : ℝ²) (D : Finset ℝ²) (c : ℝ² → ℝ²) : Prop :=
  D ⊆ S ∧ Set.InjOn c D ∧ ∀ w∈D, c w ∈ S ∧ eval (fun i => w i) F=0 ∧
    eval (fun i => c w i) F=0 ∧ w ≠ c w ∧ w ∈ line[ℝ,p,c w] ∧
    line[ℝ,p,c w] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- The pivot and its companion both identify the original four-point line. -/
theorem ee (S : Finset ℝ²) (F : c0) (p : ℝ²) (outside : eval (fun i => p i) F ≠ 0)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (lines : ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
      2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) :
    ∃ D : Finset ℝ², ∃ c : ℝ² → ℝ², D.card=A.card ∧ ed S F p D c := by
  classical
  have endpoints (L : A) : ∃ w∈S, ∃ u∈S, eval (fun i => w i) F=0 ∧ eval (fun i => u i) F=0 ∧
      w ≠ u ∧ w ∈ L.val ∧ u ∈ L.val := by
    obtain ⟨w,hw,u,hu,ne⟩ := Finset.one_lt_card.mp (lines L L.property).2.2
    obtain ⟨sw,lw,fw⟩ := Finset.mem_filter.mp hw
    obtain ⟨su,lu,fu⟩ := Finset.mem_filter.mp hu
    exact ⟨w,sw,u,su,fw,fu,ne,lw,lu⟩
  choose w ws u us fw fu distinct wl ul using endpoints
  have identify (L : A) {x : ℝ²} (mem : x∈L.val) (zero : eval (fun i => x i) F=0) : line[ℝ,p,x]=L.val := by
    obtain ⟨pl,four,_⟩ := lines L L.property
    have ne : p ≠ x := by rintro rfl; exact outside zero
    obtain ⟨⟨a,_,b,_,_,eq⟩,_⟩ := four
    rw [← eq] at pl mem ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl mem ne
  have wi : Function.Injective w := fun L M eq => Subtype.ext <| (identify L (wl L) (fw L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (wl M) (fw M)))
  have ui : Function.Injective u := fun L M eq => Subtype.ext <| (identify L (ul L) (fu L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (ul M) (fu M)))
  let D := A.attach.image w
  let c := Function.extend w u (fun _ => p)
  have cv (L : A) : c (w L)=u L := wi.extend_apply ..
  refine ⟨D,c,(Finset.card_image_of_injective _ wi).trans Finset.card_attach,?_,?_,?_⟩
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv; exact ws L
  · intro a ha b hb eq
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨M,_,rfl⟩ := Finset.mem_image.mp hb
    rw [cv,cv] at eq; exact congrArg w (ui eq)
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv
    rw [cv,identify L (ul L) (fu L)]
    exact ⟨us L,fw L,fu L,distinct L,wl L,(lines L L.property).2.1⟩

def ef (e : d6) (D : ℝ² → Finset ℝ²) := (D e.1 ∩ D e.2).filter (fun w => w ∉ line[ℝ,e.1,e.2])
def eg (e : d6) (D : ℝ² → Finset ℝ²) (c : ℝ² → ℝ² → ℝ²) :=
  (ef e D).image (fun w => (c e.1 w,c e.2 w))

/-- Both secants are genuine four-point lines, with a common pivot in the
original configuration away from the line joining the centers. -/
def eh (S : Finset ℝ²) (F : c0) (e v : d6) : Prop :=
  eval (fun i => v.1 i) F=0 ∧ eval (fun i => v.2 i) F=0 ∧
  ∃ w∈S, eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2] ∧
    line[ℝ,e.1,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ,e.2,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

lemma ei {S F e v} (h : eh S F e v) : d7 F e v := by
  obtain ⟨af,bf,w,_,wf,wa,wb,off,onP,onQ,_,_⟩ := h
  exact ⟨af,bf,w,wf,wa,wb,off,onP,onQ⟩

lemma ej {e : d6} {S : Finset ℝ²} {F : c0} {D : ℝ² → Finset ℝ²} {c : ℝ² → ℝ² → ℝ²}
    (p : ed S F e.1 (D e.1) (c e.1)) (q : ed S F e.2 (D e.2) (c e.2)) :
    let E := eg e D c
    E.card=(ef e D).card ∧ E ⊆ S ×ˢ S ∧ (∀ v∈E, eh S F e v) ∧
      Set.InjOn Prod.fst (E : Set d6) ∧ Set.InjOn Prod.snd (E : Set d6) := by
  classical
  let z (w : ℝ²) := (c e.1 w,c e.2 w)
  have both {w} (h : w ∈ ef e D) := Finset.mem_inter.mp (Finset.mem_filter.mp h).1
  have inj : Set.InjOn z (ef e D) := fun _ ha _ hb eq => p.2.1 (both ha).1 (both hb).1 (congrArg Prod.fst eq)
  refine ⟨Finset.card_image_of_injOn inj,?_,?_,?_,?_⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨(p.2.2 w (both hw).1).1,(q.2.2 w (both hw).2).1⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,wf,af,wa,pa,fp⟩ := p.2.2 w (both hw).1
    obtain ⟨_,_,bf,wb,qb,fq⟩ := q.2.2 w (both hw).2
    exact ⟨af,bf,w,p.1 (both hw).1,wf,wa,wb,(Finset.mem_filter.mp hw).2,pa,qb,fp,fq⟩
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (p.2.1 (both hi).1 (both hj).1 eq)
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (q.2.1 (both hi).2 (both hj).2 eq)

private lemma ek (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

lemma el {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (e : d6) (D : ℝ² → Finset ℝ²)
    (sub : D e.1 ⊆ S) : (D e.1 ∩ D e.2).card ≤ (ef e D).card+4 := by
  classical
  let U := D e.1 ∩ D e.2
  let L := line[ℝ,e.1,e.2]
  have incl : U.filter (fun w => w∈L) ⊆ S.filter (fun w => w∈L) := by
    intro w hw; obtain ⟨mem,onLine⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨sub (Finset.mem_inter.mp mem).1,onLine⟩
  have atMost := (Finset.card_le_card incl).trans (ek S cap e.1 e.2)
  have sum := Finset.card_filter_add_card_filter_not (s := U) (fun w => w∈L)
  change U.card ≤ (U.filter (fun w => w∉L)).card+4
  omega

end Erdos101SecantPencils
end

/- A fixed matching of curve secants is shared by a positive fraction of
the external centers in the hypotheses of the curve-capture step. -/

noncomputable section
namespace Erdos101RichSecantSamples

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear
open Erdos101PairedSecants Erdos101SecantFrame Erdos101SecantPencils Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

/-- Every center in U has a distinct partner in T that realizes every pair
in the same matching W on actual four-point lines. -/
def em (S T U : Finset ℝ²) (F : c0) (W : Finset d6) (m : ℕ) : Prop :=
  U ⊆ T ∧ W ⊆ S ×ˢ S ∧ W.card=m ∧ ea W ∧ Set.InjOn Prod.fst (W : Set d6) ∧
  Set.InjOn Prod.snd (W : Set d6) ∧ ∀ p∈U, ∃ q∈T, p ≠ q ∧ ∀ v∈W, eh S F (p,q) v

private theorem en {d s m : ℕ} (hs : 0 < s) (largeSample : 25 ≤ m) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → ∀ F : c0, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → S.card ≤ s*T.card →
    ∀ (D : ℝ² → Finset ℝ²) (c : ℝ² → ℝ² → ℝ²),
      (∀ p∈T, ed S F p (D p) (c p) ∧ S.card ≤ s*(D p).card) →
      ∃ W U, em S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  let t := 2*s^4
  have ht : 0 < t := by dsimp [t]; positivity
  let b := dq d+4*d+2
  have hb : 0 < b := by dsimp [b]; omega
  let k := 4*(2*t)*m*b
  have hm : 0 < m := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  let L := 8*(2*t)*k^(2+2*m)*d^3
  refine ⟨t*(1+L),Nat.mul_pos ht (by omega),max (max k m) (8*t+1),?_⟩
  intro S T size sub cap F degree outside dense D c rows
  let n := S.card
  have hkN : k ≤ n := (le_max_left k m).trans ((le_max_left ..).trans size)
  have hmN : m ≤ n := (le_max_right k m).trans ((le_max_left ..).trans size)
  have cut : 8*t+1 ≤ n := (le_max_right ..).trans size
  have pos : 0 < n := by omega
  obtain ⟨r,sep⟩ := dy S
  let h (p : ℝ²) := (dx r p).1
  let X := S.image h
  let Y (p : ℝ²) := (D p).image h
  have inside (p : ℝ²) (hp : p∈T) : D p ⊆ S := (rows p hp).1.1
  have xc : X.card=n := Finset.card_image_of_injOn sep
  have yc (p : ℝ²) (hp : p∈T) : (Y p).card=(D p).card :=
    Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (inside p hp)))
  have common (p q : ℝ²) (hp : p∈T) (hq : q∈T) : (Y p ∩ Y q).card=(D p ∩ D q).card := by
    have both := Finset.union_subset (inside p hp) (inside q hq)
    have overlap := Finset.image_inter_of_injOn (D p) (D q) (sep.mono (by simpa using (Finset.coe_subset.mpr both)))
    change ((D p).image h ∩ (D q).image h).card=_
    rw [← overlap]
    exact Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans (inside p hp))))
  let A := ay T Y n t
  have density {K : ℕ} (few : A.card ≤ K*n) : n ≤ t*(1+K) :=
    az T X Y pos xc.le (Finset.card_le_card sub) (fun p hp => Finset.image_subset_image (inside p hp))
      dense (fun p hp => (yc p hp).symm ▸ (rows p hp).2) few
  have active : A.Nonempty := by
    by_contra! empty
    have zero : A.card=0 := Finset.card_eq_zero.mpr empty
    have hn := density (K := 0) (by simp [zero])
    simp at hn; omega
  have ends (e : d6) (he : e∈A) := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have ne (e : d6) (he : e∈A) : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.1
  let E (e : d6) := eg e D c
  have points (e : d6) (he : e∈A) := ej (rows _ (ends e he).1).1 (rows _ (ends e he).2).1
  have rich (e : d6) (he : e∈A) : n ≤ (2*t)*(E e).card := by
    obtain ⟨hp,hq⟩ := ends e he
    have first : n ≤ t*(Y e.1 ∩ Y e.2).card := (Finset.mem_filter.mp he).2.2
    rw [common _ _ hp hq] at first
    have loss := Nat.mul_le_mul_left t (el cap e D (inside _ hp))
    have count : (E e).card=(ef e D).card := (points e he).1
    rw [count]
    nlinarith only [first,loss,cut]
  have space : m ≤ (ad n).card := by
    simp only [ad,Finset.card_product,Finset.card_range]
    exact hmN.trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨W,J,JA,subW,count,a7,first,last,shared,bound⟩ := eb S F degree cap A active E
    (fun e he => ⟨sub (ends e he).1,sub (ends e he).2,ne e he,outside _ (ends e he).1,outside _ (ends e he).2⟩)
    (fun e he => (points e he).2.1) (fun e he v hv => ei ((points e he).2.2.1 v hv))
    (fun e he => (points e he).2.2.2) largeSample hk hkN le_rfl space rich
  let U := J.image Prod.fst
  have upper : n ≤ t*(1+L*U.card) := density bound
  have upos : 0 < U.card := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at upper
    simp at upper; omega
  refine ⟨W,U,⟨?_,subW,count,a7,first,last,?_⟩,?_⟩
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (ends e (JA he)).1
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e.2,(ends e (JA he)).2,ne e (JA he),fun v hv => (points e (JA he)).2.2.1 v (shared e he hv)⟩
  · exact upper.trans (by
      calc
        t*(1+L*U.card) ≤ t*(U.card+L*U.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right upos _)
        _ = t*(1+L)*U.card := by ring)

/-- For each fixed degree, positive density, and prescribed sample size
at least 25, linearly many distinct external centers admit the same
two-sided endpoint a7 and every other pair in the sample. -/
theorem sample_from_four_lines (d m : ℕ) (largeSample : 25 ≤ m) (τ : ℝ) (positive : 0 < τ) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → ∀ F : c0, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → τ*S.card ≤ T.card →
    (∀ p∈T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ*S.card ≤ A.card ∧
      ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) →
    ∃ W U, em S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  obtain ⟨s,hs⟩ := exists_nat_gt (1/τ)
  have sp : 0 < s := by exact_mod_cast (lt_trans (one_div_pos.mpr positive) hs)
  have c7 : 1 ≤ (s : ℝ)*τ := (div_le_iff₀ positive).mp hs.le
  have natbound {n a : ℕ} (h : τ*n ≤ a) : n ≤ s*a := by
    exact_mod_cast (show (n : ℝ) ≤ (s : ℝ)*a from calc
      (n : ℝ) = 1*n := by ring
      _ ≤ ((s : ℝ)*τ)*n := mul_le_mul_of_nonneg_right c7 (Nat.cast_nonneg n)
      _ = (s : ℝ)*(τ*n) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))
  obtain ⟨C,cp,N,result⟩ := en (d := d) sp largeSample
  refine ⟨C,cp,N,?_⟩
  intro S T sn sub cap F deg outside many rich
  have chooseRow (p : ℝ²) (hp : p∈T) : ∃ D : Finset ℝ², ∃ c : ℝ² → ℝ²,
      ed S F p D c ∧ S.card ≤ s*D.card := by
    obtain ⟨A,amount,valid⟩ := rich p hp
    obtain ⟨D,c,sz,row⟩ := ee S F p (outside p hp) A valid
    exact ⟨D,c,row,sz ▸ natbound amount⟩
  choose! D c rows using chooseRow
  exact result S T sn sub cap F deg outside (natbound many) D c rows

end Erdos101RichSecantSamples
end

namespace Erdos101ParentStep

theorem parent_H1 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H1 := by
  intro d m hm τ hτ
  obtain ⟨C, hC, N, extract⟩ :=
    Erdos101RichSecantSamples.sample_from_four_lines d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hn hT cap F deg outside dense rich
  obtain ⟨W, U, pattern, many⟩ := extract S T hn hT cap F deg outside dense rich
  obtain ⟨sub, endpoints, size, _, fst, snd, partners⟩ := pattern
  exact ⟨W, U, sub, many, endpoints, size, fst, snd, partners⟩

end Erdos101ParentStep

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d m hm τ hτ
  obtain ⟨C, hC, N, h⟩ := Erdos101ParentStep.parent_H1 d m hm τ hτ
  refine ⟨C, hC, N, ?_⟩
  intro S T hn hT cap Q _ _ deg outside dense rich
  exact h S T hn hT cap Q deg outside dense rich
