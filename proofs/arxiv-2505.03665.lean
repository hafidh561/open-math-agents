import OMAStatements.S_arxiv_2505_03665
/- Formalizes the known joint symmetry theorem of Florian Fürnsinn, Moritz Gangl and Martin Rubey (arXiv:2505.03665); registered Lean statement by @max-otc. No explicit statistic-swapping bijection or discovery priority claimed. -/





namespace JointSym
open scoped BigOperators
variable {A : Type*} [Group A] [Fintype A]
theorem q87 (χ : A →* ℤˣ) {a : A} (ha : χ a = -1) :
    (∑ b : A, (χ b : ℤ)) = 0 := by
  have h := Equiv.sum_comp (Equiv.mulLeft a) (fun b => (χ b : ℤ))
  change (∑ b : A, (χ (a*b) : ℤ)) = _ at h
  simp only [ map_mul, Units.val_mul, ha, Units.val_neg, Units.val_one,
    neg_one_mul, Finset.sum_neg_distrib] at h
  omega
open scoped Classical in
theorem q126 (χ : A →* ℤˣ) :
    (∑ b : A, (χ b : ℤ)) = if ∀ a, χ a = 1 then (Fintype.card A : ℤ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · obtain ⟨a,ha⟩ := not_forall.mp h
    exact q87 χ ((Int.units_eq_one_or _).resolve_left ha)
variable {M : Type*} [DecidableEq M] [Fintype M]
theorem swap_kills_mass (ρ : A →* Equiv.Perm M) {a : A} {v w : M}
    (hvw : v ≠ w) (ha : ρ a = Equiv.swap v w) :
    (∑ b : A, (Equiv.Perm.sign (ρ b) : ℤ)) = 0 :=
  q87 (Equiv.Perm.sign.comp ρ) (by change Equiv.Perm.sign (ρ a) = -1; rw [ha, Equiv.Perm.sign_swap hvw])
end JointSym
namespace JointSym
open MulAction
open scoped Classical
variable {A X : Type*} [Group A] [MulAction A X] [Fintype A] [Fintype X] [DecidableEq X]
noncomputable abbrev OQ (A X : Type*) [Group A] [MulAction A X] := orbitRel.Quotient A X
/-- Re-index a signed stabilizer mass by orbits. `good` means the stabilizer acts evenly. -/
theorem q35 (χ : ∀ x : X, stabilizer A x →* ℤˣ)
    (mass : OQ A X → ℤ) (good : OQ A X → Prop)
    (hg : ∀ x, (∀ a, χ x a = 1) ↔ good (Quotient.mk (orbitRel A X) x)) :
    (∑ x : X, mass (Quotient.mk (orbitRel A X) x) * ∑ a : stabilizer A x, (χ x a : ℤ)) =
      (Fintype.card A : ℤ) * ∑ o : OQ A X, if good o then mass o else 0 := by
  classical
  let E := selfEquivSigmaOrbits A X
  let μ (x : X) := mass (Quotient.mk (orbitRel A X) x) * ∑ a : stabilizer A x, (χ x a : ℤ)
  change ∑ x, μ x = _
  rw [← Equiv.sum_comp E.symm μ, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have hor (y : orbit A o.out) : Quotient.mk (orbitRel A X) y.val = o :=
    (Quotient.sound ((orbitRel_apply).mpr y.2)).trans o.out_eq
  have hst (y : orbit A o.out) : Fintype.card (stabilizer A y.val) = Fintype.card (stabilizer A o.out) :=
    Fintype.card_congr (stabilizerEquivStabilizerOfOrbitRel ((orbitRel_apply).mpr y.2)).toEquiv
  have hey (y : orbit A o.out) : E.symm ⟨o,y⟩ = y.val := rfl
  simp only [hey, μ, q126, hg, hor, hst]
  by_cases h : good o
  · simp only [if_pos h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard := card_orbit_mul_card_stabilizer_eq_card_group A o.out
    exact_mod_cast (show (Fintype.card (orbit A o.out) : ℤ) * (mass o * Fintype.card (stabilizer A o.out)) = Fintype.card A * mass o by
      rw [← hcard, Nat.cast_mul]; ring)
  · simp [h]
end JointSym
namespace JointSym
open MulAction
open scoped Classical
variable {A X : Type*} [Group A] [MulAction A X] [Fintype A] [Fintype X] [DecidableEq X]
/-- Weighted double counting: the same incidence appears once on each side, with no assumption on its weight. -/
theorem q25 (w : A → X → ℤ) :
    (∑ a : A, ∑ x : fixedBy X a, w a x.val) = ∑ x : X, ∑ a : stabilizer A x, w a.val x := by
  classical
  let E : (Σ a : A, fixedBy X a) ≃ Σ x : X, stabilizer A x :=
    (Equiv.subtypeProdEquivSigmaSubtype _).symm.trans <|
      ((Equiv.prodComm A X).subtypeEquiv (fun _ => Iff.rfl)).trans <|
      Equiv.subtypeProdEquivSigmaSubtype fun (x : X) a => a ∈ stabilizer A x
  exact (Fintype.sum_sigma (fun z : Σ a : A, fixedBy X a => w z.1 z.2.val)).symm.trans <|
    (Fintype.sum_equiv E _ (fun z => w z.2.val z.1) (fun _ => rfl)).trans (Fintype.sum_sigma _)
end JointSym


namespace JointSym
open Matrix
variable {B : Type*} [Fintype B] [DecidableEq B]
theorem q78 (P : Matrix B B ℤ) :
    (∑ S : Finset B, (-1:ℤ)^S.card * (P.submatrix (Subtype.val : S → B) Subtype.val).det) = (1-P).det := by
  let D := (Matrix.detRowAlternating : (B → ℤ) [⋀^B]→ₗ[ℤ] ℤ)
  have h := D.map_add_univ (-(P.row)) ((1 : Matrix B B ℤ).row)
  have hs (S : Finset B) : D (S.piecewise (-P.row) ((1 : Matrix B B ℤ).row)) =
      (-1 : ℤ)^S.card * (P.submatrix (Subtype.val : S → B) Subtype.val).det := by
    change (Matrix.of (S.piecewise (-P).row ((1 : Matrix B B ℤ).row))).det = _
    rw [Matrix.det_piecewise_one_eq_submatrix_det]
    change (-(P.submatrix (Subtype.val : S → B) Subtype.val)).det = _
    rw [Matrix.det_neg, Fintype.card_coe]
  simp_rw [hs] at h
  rw [← h]; change (-P + 1).det = (1-P).det; rw [sub_eq_add_neg,add_comm]
 theorem perm_minor_cancel [Nonempty B] (σ : Equiv.Perm B) :
    (∑ S : Finset B, (-1:ℤ)^S.card * ((σ.permMatrix ℤ).submatrix (Subtype.val : S → B) Subtype.val).det) = 0 := by
  rw [q78, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ => 1, one_ne_zero, ?_⟩
  ext i; simp [Matrix.sub_mulVec, Matrix.permMatrix_mulVec]
end JointSym
namespace JointSym
variable {B : Type*} [Fintype B] [DecidableEq B]
theorem q86 (σ : Equiv.Perm B) (i j : B) : σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, eq_comm]
def q22 (σ : Equiv.Perm B) (S : Finset B) (h : S.map σ.toEmbedding = S) : Equiv.Perm S :=
  σ.subtypeEquiv fun x => by
    change x ∈ S ↔ σ x ∈ S
    nth_rw 2 [← h]; simp
 theorem fixed_minor (σ : Equiv.Perm B) (S : Finset B) :
    ((σ.permMatrix ℤ).submatrix (Subtype.val : S → B) Subtype.val).det =
    if h : S.map σ.toEmbedding = S then (Equiv.Perm.sign (q22 σ S h) : ℤ) else 0 := by
  split_ifs with h
  · have he : (σ.permMatrix ℤ).submatrix (Subtype.val : S → B) Subtype.val = (q22 σ S h).permMatrix ℤ := by
      ext i j; simp only [Matrix.submatrix_apply,q86]; congr 1; apply propext; constructor
      · intro hh; exact Subtype.ext hh
      · intro hh; exact congrArg Subtype.val hh
    rw [he,Matrix.det_permutation]; rfl
  · have hn : ¬ S.map σ.toEmbedding ⊆ S := fun hs => h (Finset.map_eq_of_subset hs)
    obtain ⟨x,hx,hnx⟩ := Finset.not_subset.mp hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨a,ha⟩ : S)
    intro j; simp only [Matrix.submatrix_apply,q86, ite_eq_right_iff]; intro hh
    exact (hnx (hh ▸ j.2)).elim
end JointSym
namespace JointSym
 theorem fixed_subset_cancellation {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B] (σ : Equiv.Perm B) :
    (∑ S : Finset B, (-1:ℤ)^S.card * (if h : S.map σ.toEmbedding = S then (Equiv.Perm.sign (q22 σ S h) : ℤ) else 0)) = 0 := by
  simpa only [fixed_minor] using perm_minor_cancel σ
end JointSym

namespace JointSym
open MulAction
open scoped Pointwise Classical
variable {A B : Type*} [Group A] [Fintype A] [Fintype B] [DecidableEq B] [MulAction A B]
theorem q53 (a : A) (S : Finset B) : a • S = S.map (toPerm a).toEmbedding := by
  ext x
  simp only [Finset.mem_smul_finset, Finset.mem_map, Equiv.coe_toEmbedding, toPerm_apply]
noncomputable def q44 (S : Finset B) : stabilizer A S →* Equiv.Perm S where
  toFun a := q22 (toPerm (a:A)) S ((q53 a.val S).symm.trans a.property)
  map_one' := by ext x; exact one_smul A (x:B)
  map_mul' a b := by ext x; exact mul_smul (a:A) (b:A) (x:B)
noncomputable def q45 (S : Finset B) := Equiv.Perm.sign.comp (q44 (A:=A) S)
noncomputable def q13 (a : A) (S : Finset B) : ℤ :=
  (-1:ℤ)^S.card * (if h : S.map (toPerm a).toEmbedding = S then (Equiv.Perm.sign (q22 (toPerm a) S h) : ℤ) else 0)
 theorem rowWeight (a : A) : (∑ S : Finset B, q13 a S) = if IsEmpty B then 1 else 0 := by
  cases isEmpty_or_nonempty B with
  | inl he => haveI := he; simp [q13, he, Subsingleton.elim (default : Finset B) ∅, Subsingleton.elim (q22 _ _ _) 1]
  | inr hn => haveI := hn; simpa [q13,not_isEmpty_of_nonempty] using fixed_subset_cancellation (toPerm a : Equiv.Perm B)
 theorem fixed_row (a : A) : (∑ S : fixedBy (Finset B) a, q13 a S.val) = if IsEmpty B then 1 else 0 := by
  rw [← rowWeight a, ← Fintype.sum_subtype_add_sum_subtype (fun S => S ∈ fixedBy (Finset B) a) (q13 a)]
  have hz (z : {S : Finset B // S ∉ fixedBy (Finset B) a}) : q13 a z.val = 0 := by
    have h : z.val.map (toPerm a).toEmbedding ≠ z.val := fun h => z.property ((q53 a z.val).trans h)
    simp [q13,h]
  simp only [hz, Finset.sum_const_zero, add_zero]
 theorem colWeight (S : Finset B) (a : stabilizer A S) : q13 a.val S = (-1:ℤ)^S.card * (q45 (A:=A) S a : ℤ) := by
  simp only [q13,dif_pos ((q53 a.val S).symm.trans a.property)]; rfl
theorem q56 {S T : Finset B} (g : A) (hg : g • S = T)
    (h : ∀ a, q45 (A:=A) S a = 1) : ∀ b, q45 (A:=A) T b = 1 := by
  intro b
  let e : S ≃ T := (toPerm g).subtypeEquiv fun x => by
    change x ∈ S ↔ g • x ∈ T
    rw [← hg]; simp
  let a : stabilizer A S := ⟨g⁻¹ * b.val * g, by
    change (g⁻¹ * b.val * g) • S = S
    rw [mul_smul, hg, mul_smul, b.property, ← hg, inv_smul_smul]⟩
  have he : e.permCongr (q44 S a) = q44 T b := by
    ext y; obtain ⟨x,rfl⟩ := e.surjective y
    change (e ((q44 S a) (e.symm (e x))) : B) = b.val • (g • x.val)
    rw [e.symm_apply_apply]
    change g • ((g⁻¹ * b.val * g) • x.val) = _
    simp [mul_smul]
  change Equiv.Perm.sign (q44 T b) = 1
  rw [← he, Equiv.Perm.sign_permCongr]; exact h a
noncomputable def omass : OQ A (Finset B) → ℤ := Quotient.lift (fun S : Finset B => (-1:ℤ)^S.card) (by
  intro S T h; obtain ⟨a,ha⟩ := orbitRel_apply.mp h; rw [←ha, Finset.card_smul_finset])
noncomputable def oeven : OQ A (Finset B) → Prop := Quotient.lift (fun S => ∀ a, q45 (A:=A) S a = 1) (by
  intro S T h; obtain ⟨g,hg⟩ := orbitRel_apply.mp h; apply propext
  exact ⟨q56 g⁻¹ (by rw [← hg, inv_smul_smul]), q56 g hg⟩)
set_option maxHeartbeats 800000 in
theorem q58 :
    (∑ o : OQ A (Finset B), if oeven o then omass o else 0) = if IsEmpty B then 1 else 0 := by
  have h := q35 (q45 (A:=A) (B:=B)) omass oeven (fun _ => Iff.rfl)
  have hr := q25 (q13 (A:=A) (B:=B))
  have hc (S : Finset B) : (∑ a : stabilizer A S, q13 a.val S) = (-1:ℤ)^S.card * ∑ a : stabilizer A S, (q45 S a : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => colWeight S a
  have ht : (Fintype.card A : ℤ) * (if IsEmpty B then 1 else 0) = (Fintype.card A : ℤ) * ∑ o : OQ A (Finset B), if oeven o then omass o else 0 := calc
    _ = ∑ _ : A, (if IsEmpty B then 1 else 0 : ℤ) := by simp
    _ = _ := Finset.sum_congr rfl fun a _ => (fixed_row (B:=B) a).symm
    _ = _ := hr
    _ = _ := Finset.sum_congr rfl fun S _ => hc S
    _ = _ := h
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=A)) ht.symm
end JointSym



namespace OMA.S_arxiv_2505_03665
variable {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
theorem q138 (v : Fin n) : (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  rw [← e.image_neighborSet, Set.ncard_image_of_injective _ e.injective]
theorem q125 (v : Fin n) : leafCount H (e v) = leafCount G v := by
  unfold leafCount
  have h : {w | H.Adj (e v) w ∧ (H.neighborSet w).ncard = 1} = e '' {w | G.Adj v w ∧ (G.neighborSet w).ncard = 1} := by
    ext w
    obtain ⟨u,rfl⟩ := e.surjective w
    simp only [Set.mem_ofPred_eq, e.injective.mem_set_image, e.map_adj_iff, q138 e]
  rw [h, Set.ncard_image_of_injective _ e.injective]
theorem q130 (v : Fin n) : insert (e v) (H.neighborSet (e v)) = e '' insert v (G.neighborSet v) := by rw [Set.image_insert_eq, e.image_neighborSet]
theorem q135 (v : Fin n) : twinCount H (e v) = twinCount G v := by
  unfold twinCount
  have h : {w | insert w (H.neighborSet w) = insert (e v) (H.neighborSet (e v))} = e '' {w | insert w (G.neighborSet w) = insert v (G.neighborSet v)} := by
    ext w
    obtain ⟨u,rfl⟩ := e.surjective w
    simp [q130, e.injective.eq_iff, Set.image_injective.mpr e.injective |>.eq_iff]
  rw [h, Set.ncard_image_of_injective _ e.injective]
theorem q131 (f g : Fin n → ℕ) (h : ∀ v, g (e v) = f v) : Finset.univ.sup g = Finset.univ.sup f := by
  apply le_antisymm
  · apply Finset.sup_le; intro w _; obtain ⟨v,rfl⟩ := e.surjective w
    rw [h v]; exact Finset.le_sup (Finset.mem_univ v)
  · apply Finset.sup_le; intro v _; rw [← h v]; exact Finset.le_sup (Finset.mem_univ (e v))
include e in
theorem q99 : maxLeaves H = maxLeaves G := q131 e _ _ (q125 e)
include e in
theorem q117 : maxTwin H = maxTwin G := q131 e _ _ (fun v => congrArg (· - 1) (q135 e v))
def q107 (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) := {H | Nonempty (H ≃g G)}
theorem copies_eq {G H : SimpleGraph (Fin n)} : q107 G = q107 H ↔ Nonempty (G ≃g H) := by
  constructor
  · intro h; have hG : G ∈ q107 G := ⟨SimpleGraph.Iso.refl⟩; rwa [h] at hG
  · rintro ⟨e⟩; ext K; constructor
    · rintro ⟨k⟩; exact ⟨k.trans e⟩
    · rintro ⟨k⟩; exact ⟨k.trans e.symm⟩
def q30 (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
def q136 : Quotient (q30 n) → Set (SimpleGraph (Fin n)) := Quotient.lift q107 (fun _ _ h => copies_eq.mpr h)
theorem q115 : Function.Injective (q136 (n := n)) := by
  intro a b
  induction a using Quotient.inductionOn with | _ G =>
    induction b using Quotient.inductionOn with | _ H =>
      intro h; exact Quotient.sound (copies_eq.mp h)
def qcell (n i j : ℕ) : Set (Quotient (q30 n)) := {c | ∃ G : SimpleGraph (Fin n), G.Connected ∧ maxLeaves G = i ∧ maxTwin G = j ∧ c = Quotient.mk (q30 n) G}
theorem q119 (n i j : ℕ) : classCount n i j = (qcell n i j).ncard := by
  rw [← Set.ncard_image_of_injective (qcell n i j) q115]
  unfold classCount
  congr 1; ext C; constructor
  · rintro ⟨G,hG,hi,hj,rfl⟩; exact ⟨Quotient.mk _ G, ⟨G,hG,hi,hj,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨G,hG,hi,hj,rfl⟩,rfl⟩; exact ⟨G,hG,hi,hj,rfl⟩
end OMA.S_arxiv_2505_03665

namespace OMA.S_arxiv_2505_03665
open JointSym
open scoped Classical Pointwise
variable {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
abbrev Bad := {v : Fin n // t < leafCount G v}
noncomputable instance badAction : MulAction (G ≃g G) (Bad G t) where
  smul a v := ⟨a v.val, (q125 a v.val).symm ▸ v.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
noncomputable instance badFin : Fintype (Bad G t) := Fintype.ofFinite _
noncomputable instance autFin : Fintype (G ≃g G) := Fintype.ofInjective (fun e : G ≃g G => e.toEquiv) (fun _ _ h => RelIso.ext (Equiv.congr_fun h))
theorem q101 : IsEmpty (Bad G t) ↔ maxLeaves G ≤ t := by
  change _ ↔ Finset.univ.sup (leafCount G) ≤ t
  simp only [Finset.sup_le_iff,Finset.mem_univ,true_implies]
  exact ⟨fun h v => le_of_not_gt fun hv => h.false ⟨v,hv⟩, fun h => ⟨fun v => (not_lt_of_ge (h v.val)) v.property⟩⟩
noncomputable def q16 : ℤ := ∑ o : OQ (G ≃g G) (Finset (Bad G t)), if oeven o then omass o else 0
theorem q70 : q16 G t = if maxLeaves G ≤ t then 1 else 0 := by
  unfold q16
  rw [q58,q101]; split <;> simp_all
abbrev QG (n : ℕ) := Quotient (q30 n)
noncomputable instance qgFin : Fintype (QG n) := Fintype.ofFinite _
theorem q127 (q : QG n) (i j : ℕ) : q ∈ qcell n i j ↔
    q.out.Connected ∧ maxLeaves q.out = i ∧ maxTwin q.out = j := by
  constructor
  · rintro ⟨H,hH,hi,hj,hq⟩
    obtain ⟨e⟩ : Nonempty (q.out ≃g H) := Quotient.exact (q.out_eq.trans hq)
    exact ⟨e.connected_iff.mpr hH,(q99 e).symm.trans hi,(q117 e).symm.trans hj⟩
  · rintro ⟨hG,hi,hj⟩; exact ⟨_,hG,hi,hj,q.out_eq.symm⟩
theorem q100 (i j : ℕ) : (classCount n i j : ℤ) = ∑ q : QG n,
    if q.out.Connected ∧ maxLeaves q.out = i ∧ maxTwin q.out = j then 1 else 0 := by
  classical
  rw [q119, Set.ncard_eq_toFinset_card']
  have h : (qcell n i j).toFinset = Finset.univ.filter (fun q : QG n => q.out.Connected ∧ maxLeaves q.out = i ∧ maxTwin q.out = j) := by ext; simp [q127]
  rw [h, ← Finset.sum_boole]
theorem range_indicator (a t : ℕ) :
    (∑ i ∈ Finset.range (t+1), if a = i then (1:ℤ) else 0) = if a ≤ t then 1 else 0 := by
  simp [Nat.lt_succ_iff]
theorem q91 (q : QG n) (t s : ℕ) :
    (∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (s+1), if q.out.Connected ∧ maxLeaves q.out = i ∧ maxTwin q.out = j then (1:ℤ) else 0) =
      if q.out.Connected ∧ maxTwin q.out ≤ s then q16 q.out t else 0 := by
  classical
  rw [q70]
  by_cases hc : q.out.Connected
  · simp [hc,Finset.sum_ite_irrel, ite_and, Nat.lt_succ_iff]; split_ifs <;> simp_all
  · simp [hc]
theorem q93 (n t s : ℕ) :
    (∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (s+1), (classCount n i j : ℤ)) =
      ∑ q : QG n, if q.out.Connected ∧ maxTwin q.out ≤ s then q16 q.out t else 0 := by
  classical
  simp_rw [q100]
  simp_rw [Finset.sum_comm (s:=Finset.range (s+1)) (t:=Finset.univ)]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => q91 q t s
end OMA.S_arxiv_2505_03665
namespace JointSym
open scoped Classical
/-- Parity predicate stated purely in terms of realizable permutations of an embedded mark type. -/
def q9 {V L : Type*} [Fintype L] [DecidableEq L] (G : SimpleGraph V) (ι : L → V) : Prop :=
  ∀ μ : Equiv.Perm L, (∃ e : G ≃g G, ∀ x, e (ι x) = ι (μ x)) → Equiv.Perm.sign μ = 1
end JointSym
namespace OMA.S_arxiv_2505_03665
open JointSym MulAction
open scoped Classical Pointwise
variable {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
theorem q66 (S : Finset (Bad G t)) :
    oeven (Quotient.mk (orbitRel (G ≃g G) _) S) ↔ q9 G (fun x : S => x.val.val) := by
  change (∀ a, q45 (A:= G ≃g G) S a = 1) ↔ _
  constructor
  · intro h μ ⟨e,he⟩
    have hs : e • S = S := by
      ext v; rw [Finset.mem_smul_finset]; constructor
      · rintro ⟨x,hx,rfl⟩
        have hh : e • x = (μ ⟨x,hx⟩).val := Subtype.ext (he ⟨x,hx⟩)
        exact hh ▸ (μ ⟨x,hx⟩).property
      · intro hv
        obtain ⟨y,hy⟩ := μ.surjective ⟨v,hv⟩
        exact ⟨y.val,y.property,Subtype.ext ((he y).trans (congrArg (fun z : S => z.val.val) hy))⟩
    let a : stabilizer (G ≃g G) S := ⟨e,hs⟩
    have hh : q44 S a = μ := by apply Equiv.ext; intro x; exact Subtype.ext (Subtype.ext (he x))
    rw [← hh]; exact h a
  · intro h a
    exact h (q44 S a) ⟨a.val,fun _ => rfl⟩
end OMA.S_arxiv_2505_03665




namespace JointSym
variable {V : Type*} (G : SimpleGraph V) (M : Set V) (k : ℕ)
abbrev q20 := V ⊕ (M × Fin k)
/-- Every q10 residual vertex receives a packet of new pendant leaves. -/
def q4 : SimpleGraph (q20 M k) where
  Adj a b := match a,b with
    | .inl v,.inl w => G.Adj v w
    | .inr p,.inl v | .inl v,.inr p => v = p.1.1
    | .inr _,.inr _ => False
  symm := ⟨by rintro (x|p) (y|q) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (x|p); exact G.loopless.irrefl _; exact id⟩
def halo {A : Type*} (H : SimpleGraph A) (a : A) := insert a (H.neighborSet a)
 theorem sprout_halo {v w : V} :
    halo (q4 G M k) (.inl v) = halo (q4 G M k) (.inl w) ↔
      halo G v = halo G w ∧ (∀ p : M × Fin k, v = p.1.1 ↔ w = p.1.1) := by
  constructor
  · intro h
    constructor
    · ext z; simpa [halo, SimpleGraph.neighborSet, q4] using (Set.ext_iff.mp h (.inl z))
    · intro p; simpa [halo, SimpleGraph.neighborSet, q4] using (Set.ext_iff.mp h (.inr p))
  · rintro ⟨h,f⟩; ext (z|p)
    · simpa [halo, SimpleGraph.neighborSet, q4] using Set.ext_iff.mp h z
    · simpa [halo, SimpleGraph.neighborSet, q4] using f p
 theorem unmarked_twins {v w : V} (hv : v ∉ M) (hw : w ∉ M) :
    halo (q4 G M k) (.inl v) = halo (q4 G M k) (.inl w) ↔ halo G v = halo G w := by
  rw [sprout_halo]; simp [show ∀ p : M × Fin k, v ≠ p.1.1 from fun p h => hv (h ▸ p.1.2),
    show ∀ p : M × Fin k, w ≠ p.1.1 from fun p h => hw (h ▸ p.1.2)]
end JointSym

namespace JointSym
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Set V} {N : Set W}
/-- Extend a mark-preserving isomorphism by transporting each new leaf with its center. -/
def q60 (k : ℕ) (e : G ≃g H) (hm : ∀ v, v ∈ M ↔ e v ∈ N) :
    q4 G M k ≃g q4 H N k where
  toEquiv := e.toEquiv.sumCongr ((e.toEquiv.subtypeEquiv hm).prodCongr (Equiv.refl (Fin k)))
  map_rel_iff' := by
    rintro (v|⟨m,i⟩) (w|⟨n,j⟩)
    · exact e.map_adj_iff
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · rfl
 theorem sproutIso_mark (k : ℕ) (e : G ≃g H) (hm : ∀ v, v ∈ M ↔ e v ∈ N) (v : M) :
    q60 k e hm (.inl v.1) = .inl (e v.1) := rfl
end JointSym
namespace JointSym
/-- Match two prescribed packets within each color fiber, without assuming equal ambient labels. -/
theorem q118 {I X C : Type*} [Finite I] (col : X → C) (f g : I → X)
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i, col (f i) = col (g i)) :
    ∃ e : Equiv.Perm X, (∀ x, col (e x) = col x) ∧ ∀ i, e (f i) = g i := by
  classical
  let F (c : C) (i : {i // col (f i) = c}) : {x // col x = c} := ⟨f i, i.2⟩
  let L (c : C) (i : {i // col (f i) = c}) : {x // col x = c} := ⟨g i, (h i).symm.trans i.2⟩
  have ex (c : C) := Equiv.Perm.exists_extending_pair (F c) (L c)
    (fun _ _ eq => Subtype.ext (hf (congrArg Subtype.val eq)))
    (fun _ _ eq => Subtype.ext (hg (congrArg Subtype.val eq)))
  choose σ hσ using ex
  let E := Equiv.sigmaFiberEquiv col
  refine ⟨E.symm.trans ((Equiv.sigmaCongrRight σ).trans E), ?_, ?_⟩
  · intro x; exact (σ (col x) ⟨x,rfl⟩).2
  · intro i; exact congrArg Subtype.val (hσ (col (f i)) ⟨i,rfl⟩)
end JointSym
namespace JointSym
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Set V} {N : Set W}
def q80 (M : Set V) (k : ℕ) : M ⊕ (M × Fin k) ↪ q20 M k :=
  Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.refl _)
 theorem colorIso {X : Type*} (J : SimpleGraph X) (σ : Equiv.Perm X)
    (hc : ∀ x, J.neighborSet (σ x) = J.neighborSet x) :
    ∀ x y, J.Adj (σ x) (σ y) ↔ J.Adj x y := by
  intro x y
  have h1 := Set.ext_iff.mp (hc x) (σ y)
  have h2 := Set.ext_iff.mp (hc y) x
  exact h1.trans ((J.adj_comm _ _).trans (h2.trans (J.adj_comm _ _)))
 theorem repair_packets [Finite V] (k : ℕ) (e : q4 G M k ≃g q4 H N k)
    (μ : M ≃ N) (hm : ∀ m : M, e (.inl m.1) = .inl (μ m).1) :
    ∃ d : q4 G M k ≃g q4 H N k,
      (∀ m : M, d (.inl m.1) = .inl (μ m).1) ∧
      ∀ p : M × Fin k, d (.inr p) = .inr (μ p.1,p.2) := by
  let K := q4 H N k
  let F := (q80 M k).trans e.toEquiv.toEmbedding
  let B := (μ.sumCongr (μ.prodCongr (Equiv.refl (Fin k)))).toEmbedding.trans (q80 N k)
  have hc : ∀ i, K.neighborSet (F i) = K.neighborSet (B i) := by
    rintro (m|⟨m,j⟩)
    · exact congrArg K.neighborSet (hm m)
    · ext z
      obtain ⟨v,rfl⟩ := e.surjective z
      change (q4 H N k).Adj (e (.inr (m,j))) (e v) ↔ (q4 H N k).Adj (.inr (μ m,j)) (e v)
      rw [e.map_adj_iff]
      have eq1 : (q4 G M k).Adj (.inr (m,j)) v ↔ v = .inl m.1 := by cases v <;> simp [q4]
      have eq2 (w : q20 N k) : (q4 H N k).Adj (.inr (μ m,j)) w ↔ w = .inl (μ m).1 := by cases w <;> simp [q4]
      rw [eq1, eq2, ← hm, e.injective.eq_iff]
  obtain ⟨σ,hσ,hfg⟩ := q118 K.neighborSet F B F.injective B.injective hc
  let a : K ≃g K := { toEquiv := σ, map_rel_iff' := by intro x y; exact colorIso K σ hσ x y }
  exact ⟨e.trans a, fun m => hfg (.inl m), fun p => hfg (.inr p)⟩
end JointSym
namespace JointSym
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Set V} {N : Set W}
/-- Every realizable permutation of q10 centers survives deletion of all added packets. -/
theorem q49 [Finite V] (k : ℕ) (μ : M ≃ N) :
    (∃ e : q4 G M k ≃g q4 H N k, ∀ m : M, e (.inl m.1) = .inl (μ m).1) ↔
      ∃ e : G ≃g H, ∀ m : M, e m.1 = (μ m).1 := by
  classical
  constructor
  · rintro ⟨e,hm⟩
    obtain ⟨d,hd,hp⟩ := repair_packets k e μ hm
    have hrs (q : N × Fin k) : ∃ p : M × Fin k, d (.inr p) = .inr q := by
      exact ⟨(μ.symm q.1,q.2), by simp [hp]⟩
    have hl (v : V) : ∃ w : W, d (.inl v) = .inl w := by
      cases h : d (.inl v) with
      | inl w => exact ⟨_,rfl⟩
      | inr q => obtain ⟨p,hh⟩ := hrs q; cases d.injective (h.trans hh.symm)
    choose f hf using hl
    have hbij : Function.Bijective f := by
      constructor
      · intro x y h; exact Sum.inl.inj (d.injective ((hf x).trans ((congrArg Sum.inl h).trans (hf y).symm)))
      · intro y; obtain ⟨x,h⟩ := d.surjective (.inl y)
        cases x with
        | inl v => exact ⟨v,Sum.inl.inj ((hf v).symm.trans h)⟩
        | inr q => rw [hp] at h; cases h
    let g : G ≃g H := { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := by
                          intro x y; have h := d.map_adj_iff (v := .inl x) (w := .inl y); rw [hf,hf] at h; exact h }
    exact ⟨g, fun m => Sum.inl.inj ((hf m.1).symm.trans (hd m))⟩
  · rintro ⟨e,hm⟩
    have hb (v : V) : v ∈ M ↔ e v ∈ N := by
      constructor
      · intro h; rw [hm ⟨v,h⟩]; exact (μ ⟨v,h⟩).2
      · intro h; let m := μ.symm ⟨e v,h⟩
        have hh : e m.1 = e v := (hm m).trans (congrArg Subtype.val (μ.apply_symm_apply _))
        exact e.injective hh ▸ m.2
    exact ⟨q60 k e hb, fun m => congrArg Sum.inl (hm m)⟩
end JointSym

namespace JointSym
open scoped Classical
variable {V W L K : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype L] [Fintype K] [DecidableEq L] [DecidableEq K]
theorem q24 (ι : L → V) (κ : K → W) (f : G ≃g H) (p : L ≃ K) (hf : ∀ x, f (ι x) = κ (p x))
    (h : q9 G ι) : q9 H κ := by
  intro μ ⟨b,hb⟩
  let a := (f.trans b).trans f.symm
  have hh := h (p.symm.permCongr μ) ⟨a, fun x => by
    apply f.injective
    change f (f.symm (b (f (ι x)))) = f (ι (p.symm (μ (p x))))
    rw [f.apply_symm_apply, hf, hb, hf,p.apply_symm_apply]⟩
  exact (Equiv.Perm.sign_permCongr p.symm μ).symm.trans hh
 theorem even_sprout [Finite V] (M : Set V) [Fintype M] [DecidableEq M] (k : ℕ) :
    q9 (q4 G M k) (fun m : M => Sum.inl m.1) ↔ q9 G (fun m : M => m.1) := by
  unfold q9; simp_rw [q49]
end JointSym





namespace TwinCore
variable {V : Type*} (G : SimpleGraph V)
def q3 (v : V) : Set V := insert v (G.neighborSet v)
theorem q31 (v w : V) : w ∈ q3 G v ↔ w = v ∨ G.Adj v w := Iff.rfl
theorem q82 {v w : V} : w ∈ q3 G v ↔ v ∈ q3 G w := by
  simp only [q31, eq_comm (a := w) (b := v), G.adj_comm (u := v) (v := w)]
abbrev Block := Set.range (q3 G)
def block (v : V) : Block G := ⟨_,v,rfl⟩
theorem q69 : Function.Surjective (block G) := by rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩
theorem q57 {a b c d : V} (ha : q3 G a = q3 G c) (hb : q3 G b = q3 G d) :
    b ∈ q3 G a ↔ d ∈ q3 G c := by
  rw [ha, q82 (v := c) (w := b), hb, q82]
def core : SimpleGraph (Block G) where
  Adj A B := A ≠ B ∧ ∃ a b : V, block G a = A ∧ block G b = B ∧ G.Adj a b
  symm := ⟨by rintro A B ⟨hn,a,b,ha,hb,hab⟩; exact ⟨hn.symm,b,a,hb,ha,hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem q111 {v w : V} (hne : block G v ≠ block G w) : (core G).Adj (block G v) (block G w) ↔ G.Adj v w := by
  constructor
  · rintro ⟨_,a,b,ha,hb,h⟩
    have hv := (q57 G (congrArg Subtype.val ha) (congrArg Subtype.val hb)).mp (Or.inr h)
    exact hv.resolve_left (fun he => hne (congrArg _ he.symm))
  · intro h; exact ⟨hne,v,w,rfl,rfl,h⟩
theorem q48 (v w : V) : block G w ∈ q3 (core G) (block G v) ↔ w ∈ q3 G v := by
  by_cases h : block G v = block G w
  · have he : q3 G v = q3 G w := congrArg Subtype.val h
    simp [q31, h, show w ∈ q3 G v from he.symm ▸ (show w ∈ q3 G w from Or.inl rfl)]
  · rw [q31, q31, q111 G h]; have hw : w ≠ v := fun he => h (congrArg _ he.symm); simp [Ne.symm h,hw]
theorem q33 : Function.Injective (q3 (core G)) := by
  intro A B h
  obtain ⟨a,rfl⟩ := q69 G A
  obtain ⟨b,rfl⟩ := q69 G B
  apply Subtype.ext; ext w
  change w ∈ q3 G a ↔ w ∈ q3 G b
  rw [← q48 G, h, q48]
def q18 {A : Type*} (D : SimpleGraph A) (F : A → Type*) : SimpleGraph (Sigma F) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ D.Adj x.1 y.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun h => h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem q37 {A : Type*} (D : SimpleGraph A) (F : A → Type*) (x y : Sigma F) :
    y ∈ q3 (q18 D F) x ↔ y.1 ∈ q3 D x.1 := by
  change (y = x ∨ x ≠ y ∧ (x.1 = y.1 ∨ D.Adj x.1 y.1)) ↔ y.1 = x.1 ∨ D.Adj x.1 y.1
  by_cases he : x = y
  · subst y; simp
  · simp [he,Ne.symm he,eq_comm (a := x.1) (b := y.1)]
def q114 : G ≃g q18 (core G) (fun b => {x // block G x = b}) where
  toEquiv := (Equiv.sigmaFiberEquiv (block G)).symm
  map_rel_iff' := by
    intro a b
    change ((⟨block G a,⟨a,rfl⟩⟩ : Σ i, {x // block G x = i}) ≠ ⟨block G b,⟨b,rfl⟩⟩ ∧ (block G a = block G b ∨ (core G).Adj (block G a) (block G b))) ↔ G.Adj a b
    have hinj := (Equiv.sigmaFiberEquiv (block G)).symm.injective.eq_iff (a := a) (b := b)
    change ((⟨block G a,⟨a,rfl⟩⟩ : Σ i, {x // block G x = i}) = ⟨block G b,⟨b,rfl⟩⟩ ↔ a = b) at hinj
    simp only [ne_eq, hinj]
    by_cases h : block G a = block G b
    · simp only [h, true_or, and_true]; constructor
      · intro hn
        have hh : q3 G a = q3 G b := congrArg Subtype.val h
        have hm : b ∈ q3 G a := hh.symm ▸ (show b ∈ q3 G b from Or.inl rfl)
        exact hm.resolve_left (fun h => hn h.symm)
      · exact G.ne_of_adj
    · simp only [h, false_or, q111 G h]; exact and_iff_right_of_imp G.ne_of_adj

variable {A B : Type*} {D : SimpleGraph A} {E : SimpleGraph B} {F : A → Type*} {J : B → Type*}
def q39 (e : D ≃g E) (p : ∀ a, F a ≃ J (e a)) : q18 D F ≃g q18 E J where
  toEquiv := Equiv.sigmaCongr e.toEquiv p
  map_rel_iff' := by
    intro x y
    change ((Equiv.sigmaCongr e.toEquiv p) x ≠ (Equiv.sigmaCongr e.toEquiv p) y ∧ (e x.1 = e y.1 ∨ E.Adj (e x.1) (e y.1))) ↔ _
    simp only [ne_eq, Equiv.apply_eq_iff_eq, e.injective.eq_iff, e.map_adj_iff]; rfl

theorem q46 [∀ a, Nonempty (F a)] (hd : Function.Injective (q3 D)) (x y : Sigma F) :
    q3 (q18 D F) x = q3 (q18 D F) y ↔ x.1 = y.1 := by
  constructor
  · intro h; apply hd; ext a
    let z : Sigma F := ⟨a,Classical.arbitrary (F a)⟩
    change z.1 ∈ q3 D x.1 ↔ z.1 ∈ q3 D y.1
    rw [← q37, h, q37]
  · intro h; ext z; simp only [q37, h]

theorem q72 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    q3 H (e x) = q3 H (e y) ↔ q3 G x = q3 G y := by
  have aux (v : V) : q3 H (e v) = e '' q3 G v := by simp [q3,Set.image_insert_eq,e.image_neighborSet]
  rw [aux,aux,(Set.image_injective.mpr e.injective).eq_iff]

variable [∀ a, Nonempty (F a)] [∀ b, Nonempty (J b)]
theorem q73 (e : q18 D F ≃g q18 E J) (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E)) (x y : Sigma F) : (e x).1 = (e y).1 ↔ x.1 = y.1 := by
  rw [← q46 he, q72, q46 hd]

noncomputable def rep (F : A → Type*) [∀ a, Nonempty (F a)] (a : A) : Sigma F := ⟨a,Classical.arbitrary _⟩
theorem q133 (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E)) :
    Nonempty (q18 D F ≃g q18 E J) ↔ ∃ e : D ≃g E, ∀ a, Nonempty (F a ≃ J (e a)) := by
  classical
  constructor
  · rintro ⟨e⟩
    let f (a : A) := (e (rep F a)).1
    have comm (x : Sigma F) : (e x).1 = f x.1 := (q73 e hd he _ _).mpr rfl
    have inj : Function.Injective f := fun _ _ h => (q73 e hd he _ _).mp h
    have surj : Function.Surjective f := by
      intro b; obtain ⟨x,hx⟩ := e.surjective (rep J b); exact ⟨x.1,(comm x).symm.trans (congrArg Sigma.fst hx)⟩
    let g : D ≃g E := {
      toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
      map_rel_iff' := by
        intro a b; change E.Adj (f a) (f b) ↔ D.Adj a b
        by_cases h : a = b
        · subst b; simp
        have hf : f a ≠ f b := fun h' => h (inj h')
        have hx : rep F a ≠ rep F b := fun h' => h (congrArg Sigma.fst h')
        have hr := e.map_adj_iff (v := rep F a) (w := rep F b)
        change (_ ≠ _ ∧ (f a = f b ∨ _)) ↔ (_ ≠ _ ∧ (a = b ∨ _)) at hr
        simp only [hf,h,false_or] at hr
        exact ⟨fun hab => (hr.mp ⟨e.injective.ne hx,hab⟩).2, fun hab => (hr.mpr ⟨hx,hab⟩).2⟩ }
    refine ⟨g, fun a => ?_⟩
    let fiber (a : A) : F a ≃ {x : Sigma F // x.1 = a} := {
      toFun := fun i => ⟨⟨a,i⟩,rfl⟩
      invFun := fun x => x.2 ▸ x.1.2
      left_inv := fun i => rfl
      right_inv := by rintro ⟨⟨b,i⟩,rfl⟩; rfl }
    let v := e.toEquiv.subtypeEquiv (p := fun x : Sigma F => x.1 = a) (q := fun y : Sigma J => y.1 = f a) (fun x => by change x.1 = a ↔ (e x).1 = f a; rw [comm,inj.eq_iff])
    let out : {y : Sigma J // y.1 = f a} ≃ J (f a) := {
      toFun := fun y => y.2 ▸ y.1.2
      invFun := fun i => ⟨⟨f a,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨b,i⟩,h⟩; change b = f a at h; subst b; rfl
      right_inv := fun _ => rfl }
    exact ⟨((fiber a).trans v).trans out⟩
  · rintro ⟨e,h⟩; exact ⟨q39 e (fun a => (h a).some)⟩

end TwinCore

namespace TwinCore
variable {A B : Type*} {D : SimpleGraph A} {E : SimpleGraph B} {F : A → Type*} {J : B → Type*}
variable [∀ a, Nonempty (F a)] [∀ b, Nonempty (J b)]
def q27 {U : Type*} (K : U → Type*) (a : U) : K a ≃ {x : Sigma K // x.1 = a} where
  toFun := fun i => ⟨⟨a,i⟩,rfl⟩
  invFun := fun x => x.2 ▸ x.1.2
  left_inv := fun _ => rfl
  right_inv := by rintro ⟨⟨_,_⟩,rfl⟩; rfl
theorem q123 (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E))
    (e : q18 D F ≃g q18 E J) : ∃ g : D ≃g E, ∃ p : ∀ a, F a ≃ J (g a), q39 g p = e := by
  classical
  let f (a : A) := (e (rep F a)).1
  have comm (x : Sigma F) : (e x).1 = f x.1 := (q73 e hd he _ _).mpr rfl
  have inj : Function.Injective f := fun _ _ h => (q73 e hd he _ _).mp h
  have surj : Function.Surjective f := by
    intro b; obtain ⟨x,hx⟩ := e.surjective (rep J b); exact ⟨x.1,(comm x).symm.trans (congrArg Sigma.fst hx)⟩
  let g : D ≃g E := {
    toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
    map_rel_iff' := by
      intro a b; change E.Adj (f a) (f b) ↔ D.Adj a b
      by_cases h : a = b
      · subst b; simp
      have hf : f a ≠ f b := fun h' => h (inj h')
      have hx : rep F a ≠ rep F b := fun h' => h (congrArg Sigma.fst h')
      have hr := e.map_adj_iff (v := rep F a) (w := rep F b)
      change (_ ≠ _ ∧ (f a = f b ∨ _)) ↔ (_ ≠ _ ∧ (a = b ∨ _)) at hr
      simp only [hf,h,false_or] at hr
      exact ⟨fun hab => (hr.mp ⟨e.injective.ne hx,hab⟩).2, fun hab => (hr.mpr ⟨hx,hab⟩).2⟩ }
  let v (a : A) := e.toEquiv.subtypeEquiv (p := fun x : Sigma F => x.1 = a) (q := fun y : Sigma J => y.1 = f a) (fun x => by change x.1 = a ↔ (e x).1 = f a; rw [comm,inj.eq_iff])
  let p (a : A) := ((q27 F a).trans (v a)).trans (q27 J (f a)).symm
  refine ⟨g,p,?_⟩
  apply RelIso.ext; rintro ⟨a,i⟩
  have hh := (q27 J (f a)).apply_symm_apply ((v a) ((q27 F a) i))
  exact congrArg Subtype.val hh
end TwinCore
namespace TwinCore
open scoped Classical
variable {A B : Type*} {D : SimpleGraph A} {E : SimpleGraph B}
def q23 (w : A → ℕ) (M : Set A) (m : M) : Σ a, Fin (w a + 1) := ⟨m.1,0⟩
theorem q63 {w : A → ℕ} {u : B → ℕ} {M : Set A} {N : Set B}
    (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E)) (μ : M ≃ N) :
    (∃ e : q18 D (fun a => Fin (w a+1)) ≃g q18 E (fun b => Fin (u b+1)),
      ∀ m, e (q23 w M m) = q23 u N (μ m)) ↔
    ∃ g : D ≃g E, (∀ a, w a = u (g a)) ∧ (∀ m : M, g m.1 = (μ m).1) := by
  constructor
  · rintro ⟨e,hm⟩
    obtain ⟨g,p,rfl⟩ := q123 hd he e
    exact ⟨g,fun a => by simpa using Fintype.card_congr (p a),fun m => congrArg Sigma.fst (hm m)⟩
  · rintro ⟨g,hw,hm⟩
    let p (a : A) := finCongr (congrArg (·+1) (hw a))
    refine ⟨q39 g p,fun m => ?_⟩
    apply Sigma.ext (hm m); exact (Fin.heq_ext_iff (congrArg (fun b => u b + 1) (hm m))).mpr rfl
end TwinCore

namespace TwinCore
open scoped Classical
variable {A L : Type*} {D : SimpleGraph A} (w : A → ℕ)
noncomputable def q104 {ι : L → Σ a, Fin (w a+1)} (h : Function.Injective (Sigma.fst ∘ ι)) : L ≃ Set.range (Sigma.fst ∘ ι) :=
  Equiv.ofInjective _ h
 theorem normalize_marks (ι : L → Σ a, Fin (w a+1)) (h : Function.Injective (Sigma.fst ∘ ι)) :
    ∃ e : q18 D (fun a => Fin (w a+1)) ≃g q18 D (fun a => Fin (w a+1)),
      ∀ m, e (ι m) = q23 w _ (q104 w h m) := by
  classical
  let choosePoint (a : A) : Fin (w a+1) := if hp : ∃ i : Fin (w a+1), ∃ m, ι m = ⟨a,i⟩ then hp.choose else 0
  have chosen (m : L) : choosePoint (ι m).1 = (ι m).2 := by
    have hp : ∃ i : Fin (w (ι m).1+1), ∃ m', ι m' = ⟨(ι m).1,i⟩ := ⟨(ι m).2,m,rfl⟩
    dsimp only [choosePoint]; rw [dif_pos hp]
    obtain ⟨m',hm⟩ := hp.choose_spec
    have hb := congrArg (fun z : Σ a, Fin (w a+1) => z.fst) hm
    have heq : m' = m := h hb
    subst m'
    have : (⟨(ι m).1, (ι m).2⟩ : Σ a, Fin (w a+1)) = ⟨(ι m).1,hp.choose⟩ := hm
    exact (eq_of_heq (Sigma.mk.inj this).2).symm
  let p a := Equiv.swap (choosePoint a) 0
  refine ⟨q39 (SimpleGraph.Iso.refl (G:=D)) p, fun m => ?_⟩
  change (⟨(ι m).1,Equiv.swap (choosePoint (ι m).1) 0 (ι m).2⟩ : Σ a, Fin (w a+1)) = ⟨(ι m).1,0⟩
  rw [chosen, Equiv.swap_apply_left]
end TwinCore

namespace TwinCore
open JointSym
open scoped Classical
variable {V L : Type*} [Fintype L] [DecidableEq L] {G : SimpleGraph V}
theorem q95 {a b : V} (ht : q3 G a = q3 G b) :
    ∃ e : G ≃g G, ∀ x, e x = Equiv.swap a b x := by
  let σ := Equiv.swap a b
  have hb (x : V) : q3 G (σ x) = q3 G x := by
    by_cases ha : x = a; · subst x; simpa [σ] using ht.symm
    by_cases hh : x = b; · subst x; simpa [σ] using ht
    simp [σ, Equiv.swap_apply_of_ne_of_ne ha hh]
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro x y
  change G.Adj (σ x) (σ y) ↔ G.Adj x y
  by_cases h : x = y; · subst y; simp
  have hh := q57 G (hb x) (hb y)
  simpa [q31,Ne.symm h,σ.injective.ne (Ne.symm h)] using hh
 theorem even_block_inj (ι : L ↪ V) (h : q9 G ι) : Function.Injective (block G ∘ ι) := by
  intro a b hab
  by_contra hn
  obtain ⟨e,he⟩ := q95 (G:=G) (congrArg Subtype.val hab)
  have hh := h (Equiv.swap a b) ⟨e, fun x => by
    rw [he]; by_cases ha : x = a; · subst x; simp
    by_cases hb : x = b; · subst x; simp
    simp [Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne (ι.injective.ne ha) (ι.injective.ne hb)]⟩
  rw [Equiv.Perm.sign_swap hn] at hh; exact (by decide : (-1 : ℤˣ) ≠ 1) hh
end TwinCore
namespace TwinCore
variable {A B : Type*} {D : SimpleGraph A} {E : SimpleGraph B}
def q5 (D : SimpleGraph A) (w : A → ℕ) := q18 D (fun a => Fin (w a + 1))
theorem weight_classify {w : A → ℕ} {v : B → ℕ} (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E)) :
    Nonempty (q5 D w ≃g q5 E v) ↔ ∃ e : D ≃g E, ∀ a, w a = v (e a) := by
  rw [q5,q5,q133 hd he]
  constructor
  · rintro ⟨e,h⟩; refine ⟨e,fun a => ?_⟩; obtain ⟨f⟩ := h a
    simpa using Fintype.card_congr f
  · rintro ⟨e,h⟩; exact ⟨e, fun a => ⟨finCongr (congrArg (·+1) (h a))⟩⟩
noncomputable def weight {V : Type*} [Finite V] (G : SimpleGraph V) (b : Block G) := Nat.card {x // block G x = b} - 1
noncomputable def q74 {V : Type*} [Finite V] (G : SimpleGraph V) : G ≃g q5 (core G) (weight G) := by
  classical
  letI := Fintype.ofFinite V
  apply (q114 G).trans
  apply q39 (SimpleGraph.Iso.refl (G := core G))
  intro b
  haveI : Nonempty {x // block G x = b} := by
    obtain ⟨v,hv⟩ := q69 G b; exact ⟨⟨v,hv⟩⟩
  letI := Fintype.ofFinite {x // block G x = b}
  apply (Fintype.equivFin _).trans; apply finCongr
  change Fintype.card {x // block G x = b} = Nat.card {x // block G x = b} - 1 + 1
  rw [Nat.card_eq_fintype_card]; have h := Fintype.card_pos (α := {x // block G x = b}); omega

end TwinCore

namespace TwinCore
open JointSym
open scoped Classical
variable {V L : Type*} [Finite V] [Fintype L] [DecidableEq L] {G : SimpleGraph V}
theorem q59 (ι : L ↪ V) (he : q9 G ι) :
    ∃ M : Set (Block G), ∃ μ : L ≃ M, ∃ e : G ≃g q5 (core G) (weight G),
      ∀ l, e (ι l) = q23 (weight G) M (μ l) := by
  let e := q74 G
  let f := fun m => e (ι m)
  have hf : Function.Injective (Sigma.fst ∘ f) := by
    intro a b hab
    apply even_block_inj ι he
    apply Subtype.ext
    exact (q72 e _ _).mp ((q46 (F:=fun c => Fin (weight G c+1)) (q33 G) _ _).mpr hab)
  obtain ⟨b,hb⟩ := normalize_marks (D:=core G) (weight G) f hf
  exact ⟨_,q104 _ hf,e.trans b,hb⟩
end TwinCore

namespace JointSym
variable {V : Type*} [Finite V] {G : SimpleGraph V}
theorem q55 (hc : G.Connected) {u v : V}
    (hu : ∀ z, G.Adj u z ↔ z = v) (hv : ∀ z, G.Adj v z ↔ z = u) : Nat.card V ≤ 2 := by
  classical
  let S : Set V := {u,v}
  have q3 {x y : V} (hx : x ∈ S) (h : G.Adj x y) : y ∈ S := by
    rcases (show x = u ∨ x = v by simpa [S] using hx) with rfl|rfl
    · simp [S,(hu y).mp h]
    · simp [S,(hv y).mp h]
  have walk {x y : V} (w : G.Walk x y) : x ∈ S → y ∈ S := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (q3 hx h)
  have all : Set.univ ⊆ S := by
    intro y _; obtain ⟨w⟩ := hc.preconnected u y; exact walk w (by simp [S])
  have le := Set.ncard_le_ncard all
  rw [Set.ncard_univ] at le
  by_cases h : u = v
  · simpa [S,h] using le.trans (show S.ncard ≤ 2 by simp [S,h])
  · simpa [S, Set.ncard_pair h] using le
end JointSym

namespace JointSym
variable {V : Type*} [Finite V] {G : SimpleGraph V}
theorem q64 (hc : G.Connected) (hn : 2 < Nat.card V) {u v : V} (hu : ∀ z, G.Adj u z ↔ z = v) {w : V} (he : halo G w = halo G u) : w = u := by
  by_contra hw
  have hmem : w ∈ halo G u := he ▸ (show w ∈ halo G w from Or.inl rfl)
  have heq := (hu w).mp (hmem.resolve_left hw)
  subst w
  apply hn.not_ge; apply q55 hc hu
  intro z; constructor
  · intro hz
    have hh : z ∈ halo G u := he ▸ (show z ∈ halo G v from Or.inr hz)
    exact hh.elim id (fun h => (G.ne_of_adj hz ((hu z).mp h).symm).elim)
  · rintro rfl; exact ((hu v).mpr rfl).symm
variable (M : Set V) {k : ℕ}
 theorem fresh_singleton (hc : (q4 G M k).Connected) (hn : 2 < Nat.card (q20 M k)) (p : M × Fin k) {w : q20 M k}
    (he : halo (q4 G M k) w = halo (q4 G M k) (.inr p)) : w = .inr p := by
  apply q64 hc hn (v:=.inl p.1.1) _ he
  rintro (x|q) <;> simp [q4]
 theorem old_mark_singleton {v w : V} (hv : v ∈ M) (hk : k > 0)
    (he : halo (q4 G M k) (.inl v) = halo (q4 G M k) (.inl w)) : v = w := by
  have h := ((sprout_halo G M k).mp he).2 (⟨v,hv⟩,⟨0,hk⟩)
  exact (h.mp rfl).symm
end JointSym
namespace JointSym
variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : Set V} {k : ℕ}
variable (hc : (q4 G M k).Connected) (hn : 2 < Nat.card (q20 M k)) (hk : 0 < k)
include hc hn hk in
theorem q54 (v : V) (hv : v ∉ M) :
    {x : q20 M k | halo (q4 G M k) x = halo (q4 G M k) (.inl v)} =
    Sum.inl '' {w : V | w ∉ M ∧ halo G w = halo G v} := by
  ext x; constructor
  · intro he; cases x with
    | inl w =>
      have hw : w ∉ M := fun h => hv ((old_mark_singleton M h hk he) ▸ h)
      exact ⟨w,⟨hw,(unmarked_twins G M k hw hv).mp he⟩,rfl⟩
    | inr p => cases fresh_singleton M hc hn p he.symm
  · rintro ⟨w,⟨hw,hh⟩,rfl⟩; exact (unmarked_twins G M k hw hv).mpr hh
include hc hn hk in
theorem q34 (s : ℕ) :
    (∀ x : q20 M k, {y | halo (q4 G M k) y = halo (q4 G M k) x}.ncard ≤ s+1) ↔
    ∀ v : V, v ∉ M → {w | w ∉ M ∧ halo G w = halo G v}.ncard ≤ s+1 := by
  constructor
  · intro H v hv; have h := H (.inl v)
    rwa [q54 hc hn hk v hv,Set.ncard_image_of_injective _ Sum.inl_injective] at h
  · intro H x; cases x with
    | inl v =>
      by_cases hv : v ∈ M
      · have he : {y | halo (q4 G M k) y = halo (q4 G M k) (.inl v)} ⊆ {Sum.inl v} := by
          rintro (w|p) h
          · exact congrArg Sum.inl (old_mark_singleton M hv hk h.symm).symm
          · cases fresh_singleton M hc hn p h.symm
        exact (Set.ncard_le_ncard he).trans (by simp)
      · rw [q54 hc hn hk v hv,Set.ncard_image_of_injective _ Sum.inl_injective]; exact H v hv
    | inr p =>
      have he : {y | halo (q4 G M k) y = halo (q4 G M k) (.inr p)} ⊆ {Sum.inr p} := fun _ h => fresh_singleton M hc hn p h
      exact (Set.ncard_le_ncard he).trans (by simp)
end JointSym



namespace JointSym
open Finset
/-- Signed local contribution of an unmarked twin class with ≤ s+1 members
and at most one alternating mark carrying t+1 extra leaves. -/
def q17 {R : Type*} [CommRing R] (x : R) (s t : ℕ) : R :=
  (∑ i ∈ range (s+2), x^i) * (1-x^(t+2))-1
theorem q102 {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (∑ i ∈ range k, x^i)*(1-x) = 1-x^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
 theorem patchPoly_swap {R : Type*} [CommRing R] (x : R) (s t : ℕ) :
    q17 x s t = q17 x t s := by
  unfold q17
  rw [← q102 x (t+2), ← q102 x (s+2)]
  ring
/-- No freeness assumption: each automorphism has its own cycles. -/
 theorem cycleAverage_swap {A C : Type*} [Fintype A] [Fintype C] (x : Polynomial ℚ)
    (cycles : A → Finset C) (len : A → C → ℕ) (mass : A → Polynomial ℚ) (s t : ℕ) :
    (∑ a, mass a * ∏ c ∈ cycles a, q17 (x^(len a c)) s t) =
     ∑ a, mass a * ∏ c ∈ cycles a, q17 (x^(len a c)) t s := by
  simp only [patchPoly_swap (s := s) (t := t)]
end JointSym

namespace JointSym
open Finset
variable {R : Type*} [CommRing R]
/-- Positive occupations are 1,...,s+1, negative occupations 0,...,s+1 plus the mark packet. -/
theorem q79 (x : R) (s t : ℕ) : q17 x s t =
    ∑ j : Fin (s+1), x^(j.val+1) - ∑ j : Fin (s+2), x^(j.val+(t+2)) := by
  rw [q17,← Fin.sum_univ_eq_sum_range]
  simp_rw [pow_add _ _ (t+2)]
  rw [← Finset.sum_mul, mul_sub, mul_one]; ring_nf
  rw [Fin.sum_univ_succ]; simp; ring
end JointSym
namespace JointSym
open scoped Classical
variable {A C : Type*} [Finite A] (σ : Equiv.Perm A)
abbrev Cycs := Quotient (Equiv.Perm.SameCycle.setoid σ)
noncomputable instance cycFT : Fintype (Cycs σ) := Fintype.ofFinite _
abbrev q19 (C : Type*) := {f : A → C // ∀ a, f (σ a) = f a}
noncomputable instance fixFT [Finite C] : Fintype (q19 σ C) := Fintype.ofFinite _
def q14 (a : A) : Cycs σ := Quotient.mk _ a
noncomputable def q81 : q19 σ C ≃ (Cycs σ → C) where
  toFun f := Quotient.lift f.val (by
    intro a b h; obtain ⟨k,rfl⟩ := (show σ.SameCycle a b from h).exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ',Equiv.Perm.mul_apply,f.property] using ih)
  invFun f := ⟨fun x => f (q14 σ x), fun x => congrArg f (Quotient.sound ((Equiv.Perm.SameCycle.refl σ x).apply_left))⟩
  left_inv _ := rfl
  right_inv f := funext fun x => Quotient.inductionOn x (fun _ => rfl)
abbrev q6 (s : ℕ) := Fin (s+1) ⊕ Fin (s+2)
def q15 {R : Type*} [CommRing R] (x : R) (s t : ℕ) : q6 s → R
  | .inl j => x^(j.val+1)
  | .inr j => -x^(j.val+(t+2))
noncomputable def q43 (c : Cycs σ) := Nat.card {a : A // q14 σ a = c}
 theorem fixed_colours_product {R : Type*} [CommRing R] (x : R) (s t : ℕ) :
    (∑ f : q19 σ (q6 s), ∏ c : Cycs σ, q15 (x^q43 σ c) s t (q81 σ f c)) =
    ∏ c : Cycs σ, q17 (x^q43 σ c) s t := by
  classical
  have h (y : R) : q17 y s t = ∑ z : q6 s, q15 y s t z := by
    rw [q79,Fintype.sum_sum_type]; simp [q15,sub_eq_add_neg]
  simp_rw [h]; rw [Fintype.prod_sum]
  exact Equiv.sum_comp (q81 (C:=q6 s) σ) (fun f => ∏ c : Cycs σ, q15 (x^q43 σ c) s t (f c))
end JointSym


namespace JointSym
open Equiv.Perm
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A)
noncomputable def q11 (a : A) : Function.fixedPoints σ ⊕ σ.cycleFactorsFinset :=
  if h : σ a = a then .inl ⟨a,h⟩ else .inr ⟨σ.cycleOf a, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩
 theorem label_eq (a b : A) : q11 σ a = q11 σ b ↔ σ.SameCycle a b := by
  by_cases ha : σ a = a <;> by_cases hb : σ b = b
  · simp [q11,ha,hb]; exact ⟨fun h => by have hab : a = b := congrArg Subtype.val h; rw [hab],fun h => Subtype.ext (h.eq_of_left ha)⟩
  · simp [q11,ha,hb]; exact fun h => hb (h.apply_eq_self_iff.mp ha)
  · simp [q11,ha,hb]; exact fun h => ha (h.apply_eq_self_iff.mpr hb)
  · simpa [q11,ha,hb] using (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ha) (mem_support.mpr hb)).symm
 theorem card_cycs : Fintype.card (Cycs σ) = Fintype.card (Function.fixedPoints σ) + σ.cycleType.card := by
  let f : Cycs σ → Function.fixedPoints σ ⊕ σ.cycleFactorsFinset := Quotient.lift (q11 σ) (fun a b h => (label_eq σ a b).mpr h)
  have hi : Function.Injective f := by
    intro x y; induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b => exact fun h => Quotient.sound ((label_eq σ a b).mp h)
  have hs : Function.Surjective f := by
    rintro (⟨a,ha⟩|⟨c,hc⟩)
    · exact ⟨q14 σ a, by change q11 σ a = _; simp [q11,show σ a = a from ha]⟩
    · obtain ⟨a,ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hh := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc a).mpr ha
      have hn := mem_support.mp (mem_cycleFactorsFinset_support_le hc ha)
      exact ⟨q14 σ a, by change q11 σ a = _; simp [q11,hn,← hh]⟩
  simpa [cycleType_def] using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
 theorem sign_all_cycles : (-1 : ℤˣ)^(Fintype.card A) * sign σ = (-1)^Fintype.card (Cycs σ) := by
  rw [card_cycs, sign_of_cycleType, ← pow_add]
  have hc := σ.card_fixedPoints
  have hl := σ.sum_cycleType_le
  have he : Fintype.card A + (σ.cycleType.sum + σ.cycleType.card) = 2 * σ.cycleType.sum + (Fintype.card (Function.fixedPoints σ) + σ.cycleType.card) := by omega
  rw [he,pow_add,pow_mul]; norm_num
end JointSym


namespace JointSym
open Equiv.Perm
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A)
 theorem cycMap_apply (x : A) : q14 σ (σ x) = q14 σ x := Quotient.sound (SameCycle.refl σ x).apply_left
variable (P : Cycs σ → Prop)
noncomputable def q52 := σ.subtypePerm (p:= fun x => P (q14 σ x)) (fun x => by rw [cycMap_apply])
noncomputable def q120 : Cycs (q52 σ P) ≃ {c : Cycs σ // P c} := by
  let f : Cycs (q52 σ P) → {c : Cycs σ // P c} := Quotient.lift
    (fun a => ⟨q14 σ a.val,a.property⟩) (fun a b h => Subtype.ext (Quotient.sound (sameCycle_subtypePerm.mp h)))
  apply Equiv.ofBijective f; constructor
  · intro x y; induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        intro h; apply Quotient.sound; apply sameCycle_subtypePerm.mpr
        exact Quotient.exact (congrArg Subtype.val h : q14 σ a.val = q14 σ b.val)
  · rintro ⟨c,hc⟩; induction c using Quotient.inductionOn with | _ a =>
      exact ⟨q14 (q52 σ P) ⟨a,hc⟩,rfl⟩
 theorem chosen_parity : (-1 : ℤˣ)^Fintype.card {a : A // P (q14 σ a)} * sign (q52 σ P) =
    (-1)^Fintype.card {c : Cycs σ // P c} := by
  rw [sign_all_cycles,Fintype.card_congr (q120 σ P)]
end JointSym


namespace JointSym
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A)
def q10 {s : ℕ} : q6 s → Prop | .inl _ => False | .inr _ => True
def q26 {s : ℕ} (t : ℕ) : q6 s → ℕ | .inl j => j.val+1 | .inr j => j.val+(t+2)
 theorem size_cycles (f : Cycs σ → ℕ) : ∑ a : A, f (q14 σ a) = ∑ c : Cycs σ, q43 σ c * f c := by
  let e := Equiv.sigmaFiberEquiv (q14 σ)
  rw [← Equiv.sum_comp e (fun a => f (q14 σ a)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro c _
  have h (y : {a // q14 σ a = c}) : f (q14 σ (e ⟨c,y⟩)) = f c := congrArg f y.2
  simp [h,q43,Nat.card_eq_fintype_card]
 theorem sign_product {I R : Type*} [Fintype I] [CommRing R] (p : I → Prop) :
    (∏ i, (if p i then -1 else 1 : R)) = (-1)^Fintype.card {i // p i} := by
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => if p i then (-1:R) else 1)]
  simp_rw [if_pos (Subtype.property (_ : {i // p i})),if_neg (Subtype.property (_ : {i // ¬ p i}))]; simp
 theorem fixed_monomial (s t : ℕ) (f : Cycs σ → q6 s) :
    (∏ c, q15 ((Polynomial.X : Polynomial ℤ)^q43 σ c) s t (f c)) =
    Polynomial.C (((-1 : ℤˣ)^Fintype.card {a : A // q10 (f (q14 σ a))} * Equiv.Perm.sign (q52 σ (fun c => q10 (f c))) : ℤˣ) : ℤ) * Polynomial.X^(∑ a : A, q26 t (f (q14 σ a))) := by
  rw [chosen_parity σ (fun c => q10 (f c)), size_cycles σ (fun c => q26 t (f c))]
  have h (c : Cycs σ) : q15 ((Polynomial.X : Polynomial ℤ)^q43 σ c) s t (f c) =
      (if q10 (f c) then -1 else 1) * Polynomial.X^(q43 σ c * q26 t (f c)) := by
    cases hf : f c <;> simp [q15,q10,q26,pow_mul]
  simp_rw [h]; rw [Finset.prod_mul_distrib,sign_product,Finset.prod_pow_eq_pow_sum]; simp
end JointSym


namespace JointSym
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A)
noncomputable def q129 {s : ℕ} (f : q19 σ (q6 s)) :=
  σ.subtypePerm (p:=fun a => q10 (f.1 a)) (fun a => by rw [f.property])
noncomputable def q21 (s t n : ℕ) (f : q19 σ (q6 s)) : ℤ :=
  if n = ∑ a : A, q26 t (f.val a) then
    ((-1 : ℤˣ)^Fintype.card {a : A // q10 (f.val a)} * Equiv.Perm.sign (q129 σ f) : ℤˣ) else 0
 theorem fixed_coefficient (s t n : ℕ) : (∑ f : q19 σ (q6 s), q21 σ s t n f) =
    (∏ c : Cycs σ, q17 ((Polynomial.X : Polynomial ℤ)^q43 σ c) s t).coeff n := by
  rw [← fixed_colours_product,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro f _; rw [fixed_monomial,Polynomial.coeff_C_mul_X_pow]
  rfl
 theorem fixed_coefficient_swap (s t n : ℕ) : (∑ f : q19 σ (q6 s), q21 σ s t n f) =
    ∑ f : q19 σ (q6 t), q21 σ t s n f := by
  rw [fixed_coefficient,fixed_coefficient]; simp only [patchPoly_swap (s:=s) (t:=t)]
end JointSym


namespace JointSym
open MulAction
open scoped Classical
variable {A B : Type*} [Group A] [MulAction A B]
noncomputable section
structure Colouring (B C : Type*) where
  col : B → C
  deriving Fintype
theorem q84 {X Y : Type*} {f g : Colouring X Y} (h : ∀ x, f.col x = g.col x) : f = g := by cases f; cases g; congr 1; exact funext h
variable {C : Type*}
instance : MulAction A (Colouring B C) where
  smul a f := ⟨fun x => f.col (a⁻¹ • x)⟩
  one_smul f := by apply q84; intro x; change f.col ((1:A)⁻¹ • x) = _; simp
  mul_smul a b f := by apply q84; intro x; change f.col ((a*b)⁻¹ • x) = f.col (b⁻¹ • (a⁻¹ • x)); simp [mul_smul]
 theorem stabilizes_iff (a : A) (f : Colouring B C) : a • f = f ↔ ∀ b, f.col (a • b) = f.col b := by
  constructor
  · intro h b; exact (show f.col (a⁻¹ • (a • b)) = f.col (a • b) from congrArg (fun z : Colouring B C => z.col (a • b)) h) |>.symm.trans (by simp)
  · intro h; cases f with | mk f =>
      apply q84; intro x; change f (a⁻¹ • x) = f x; simpa using (h (a⁻¹ • x)).symm
variable [Fintype B] [DecidableEq B]
noncomputable def q128 (a : A) : fixedBy (Colouring B C) a ≃ q19 (toPerm a : Equiv.Perm B) C where
  toFun x := ⟨x.val.col,(stabilizes_iff a x.val).mp x.property⟩
  invFun f := ⟨⟨f.val⟩,(stabilizes_iff a ⟨f.val⟩).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {s : ℕ}
abbrev MC (f : Colouring B (q6 s)) := {b : B // q10 (f.col b)}
noncomputable def drep (f : Colouring B (q6 s)) : stabilizer A f →* Equiv.Perm (MC f) where
  toFun a := (toPerm a.val : Equiv.Perm B).subtypePerm (fun b => by change q10 (f.col (a.val • b)) ↔ _; rw [(stabilizes_iff a.val f).mp a.property])
  map_one' := by ext; exact one_smul A _
  map_mul' a b := by ext; exact mul_smul a.val b.val _
noncomputable def dchi (f : Colouring B (q6 s)) := Equiv.Perm.sign.comp (drep (A:=A) f)
def deven (f : Colouring B (q6 s)) := ∀ a, dchi (A:=A) f a = 1
noncomputable def dmass (f : Colouring B (q6 s)) (t n : ℕ) : ℤ := if n = ∑ b, q26 t (f.col b) then (-1)^Fintype.card (MC f) else 0
noncomputable def q124 (g : A) (f : Colouring B (q6 s)) : MC f ≃ MC (g • f) := (toPerm g : Equiv.Perm B).subtypeEquiv (fun x => by change q10 (f.col x) ↔ q10 (f.col (g⁻¹ • (g • x))); simp)
 theorem dmass_move (g : A) (f : Colouring B (q6 s)) (t n : ℕ) : dmass (g • f) t n = dmass f t n := by
  have h := Equiv.sum_comp (toPerm g⁻¹ : Equiv.Perm B) (fun b => q26 t (f.col b))
  unfold dmass; rw [← Fintype.card_congr (q124 g f)]; congr 1; exact congrArg (n = ·) h
 theorem deven_move (g : A) (f : Colouring B (q6 s)) (h : deven (A:=A) f) : deven (A:=A) (g • f) := by
  intro b
  let a : stabilizer A f := ⟨g⁻¹ * b.val * g, by change (g⁻¹ * b.val * g) • f = f; rw [mul_smul,mul_smul,b.property,inv_smul_smul]⟩
  let e := q124 g f
  have hh : e.permCongr (drep f a) = drep (g • f) b := by
    ext y; obtain ⟨x,rfl⟩ := e.surjective y
    change (e ((drep f a) (e.symm (e x))) : B) = b.val • (g • x.val)
    rw [e.symm_apply_apply]; change g • ((g⁻¹ * b.val * g) • x.val) = _; simp [mul_smul]
  change Equiv.Perm.sign _ = 1; rw [← hh, Equiv.Perm.sign_permCongr]; exact h a
end
end JointSym

namespace JointSym
open MulAction
open scoped Classical
variable {A B : Type*} [Group A] [Fintype A] [MulAction A B] [Fintype B] [DecidableEq B]
noncomputable def q62 (s t n : ℕ) : OQ A (Colouring B (q6 s)) → ℤ := Quotient.lift (fun f => dmass f t n) (by
  intro f g h; obtain ⟨a,ha⟩ := orbitRel_apply.mp h; rw [← ha, dmass_move])
noncomputable def q40 (s : ℕ) : OQ A (Colouring B (q6 s)) → Prop := Quotient.lift (deven (A:=A)) (by
  intro f g h; obtain ⟨a,ha⟩ := orbitRel_apply.mp h; rw [← ha]; apply propext; constructor
  · intro he; simpa using deven_move a⁻¹ (a • g) he
  · exact deven_move a g)
noncomputable def q41 (s t n : ℕ) : ℤ := ∑ o : OQ A (Colouring B (q6 s)), if q40 s o then q62 s t n o else 0
 theorem orbit_fixed_decor (s t n : ℕ) :
    (∑ a : A, ∑ f : q19 (toPerm a : Equiv.Perm B) (q6 s), q21 (toPerm a) s t n f) = (Fintype.card A : ℤ) * q41 (A:=A) (B:=B) s t n := by
  let w (a : A) (f : Colouring B (q6 s)) : ℤ := if h : a • f = f then dmass f t n * (dchi (A:=A) f ⟨a,h⟩ : ℤ) else 0
  calc
    _ = ∑ a : A, ∑ f : fixedBy (Colouring B (q6 s)) a, w a f.val := by
      apply Finset.sum_congr rfl; intro a _; rw [← Equiv.sum_comp (q128 (C:=q6 s) a) (q21 (toPerm a) s t n)]
      apply Finset.sum_congr rfl; intro f _; rw [show w a f.val = _ from dif_pos f.property]
      unfold q21 dmass; change (if n = ∑ b : B, q26 t (f.val.col b) then _ else _) = (if n = ∑ b : B, q26 t (f.val.col b) then _ else _) * _
      split_ifs <;> first | rfl | exact zero_mul _ | simp
    _ = _ := q25 w
    _ = ∑ f : Colouring B (q6 s), dmass f t n * ∑ a : stabilizer A f, (dchi f a : ℤ) := by
      apply Finset.sum_congr rfl; intro f _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; exact dif_pos a.property
    _ = _ := q35 (dchi (A:=A)) (q62 s t n) (q40 s) (fun _ => Iff.rfl)
 theorem coreCount_swap (s t n : ℕ) : q41 (A:=A) (B:=B) s t n = q41 (A:=A) (B:=B) t s n := by
  apply mul_left_cancel₀ (show (Fintype.card A : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [← orbit_fixed_decor,← orbit_fixed_decor]; exact Finset.sum_congr rfl fun a _ => fixed_coefficient_swap _ s t n
end JointSym



namespace JointSym
open TwinCore
open scoped Classical
variable {A B : Type*} {s : ℕ}
def occ : q6 s → ℕ | .inl j => j.val | .inr j => j.val
 theorem colour_ext (x y : q6 s) (hw : occ x = occ y) (hm : q10 x ↔ q10 y) : x = y := by
  cases x <;> cases y <;> simp_all [occ,q10,Fin.ext_iff]
variable (f : Colouring A (q6 s))
abbrev W := fun a => occ (f.col a)
abbrev q108 := Σ a, Fin (W f a + 1)
abbrev ZSet : Set A := fun a => q10 (f.col a)
def q106 (m : MC f) : q108 f := ⟨m.val,0⟩
 theorem zpoint_inj : Function.Injective (q106 f) := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)
abbrev q85 := Set.range (q106 f)
noncomputable def ze : MC f ≃ q85 f := Equiv.ofInjective _ (zpoint_inj f)
abbrev q51 (t : ℕ) := q20 (q85 f) (t+1)
def model (D : SimpleGraph A) (t : ℕ) := q4 (q5 D (W f)) (q85 f) (t+1)
def q7 (t : ℕ) (m : MC f) : q51 f t := .inl (q106 f m)
variable {f} {g : Colouring B (q6 s)} {D : SimpleGraph A} {E : SimpleGraph B}
 theorem model_classify [Finite A] (hd : Function.Injective (q3 D)) (he : Function.Injective (q3 E)) (t : ℕ) (μ : MC f ≃ MC g) :
    (∃ e : model f D t ≃g model g E t, ∀ m, e (q7 f t m) = q7 g t (μ m)) ↔
    ∃ d : D ≃g E, (∀ a, f.col a = g.col (d a)) ∧ (∀ m : MC f, d m.1 = (μ m).1) := by
  let ν := ((ze f).symm.trans μ).trans (ze g)
  have Z (m : MC f) : (ν (ze f m)).val = q106 g (μ m) := by simp [ν,ze,Equiv.ofInjective]
  have H := q49 (G:=q5 D (W f)) (H:=q5 E (W g)) (t+1) ν
  have K := q63 (w:=W f) (u:=W g) (M:=ZSet f) (N:=ZSet g) hd he μ
  constructor
  · rintro ⟨e,hm⟩
    obtain ⟨v,hv⟩ := H.mp ⟨e,fun m => by obtain ⟨m,rfl⟩ := (ze f).surjective m; rw [Z]; exact hm m⟩
    obtain ⟨d,hw,hdm⟩ := K.mp ⟨v,fun m => (hv (ze f m)).trans (Z m)⟩
    refine ⟨d,fun a => colour_ext _ _ (hw a) ⟨fun ha => ?_,fun ha => ?_⟩,hdm⟩
    · rw [hdm ⟨a,ha⟩]; exact (μ ⟨a,ha⟩).property
    · obtain ⟨m,hm⟩ := μ.surjective ⟨d a,ha⟩
      have eq := d.injective ((hdm m).trans (congrArg Subtype.val hm)); exact eq ▸ m.property
  · rintro ⟨d,hh,hdm⟩
    obtain ⟨v,hv⟩ := K.mpr ⟨d,fun a => congrArg occ (hh a),hdm⟩
    obtain ⟨e,hm⟩ := H.mpr ⟨v,fun m => by obtain ⟨m,rfl⟩ := (ze f).surjective m; rw [Z]; exact hv m⟩
    exact ⟨e,fun m => (hm (ze f m)).trans (congrArg Sum.inl (Z m))⟩
end JointSym



namespace JointSym
open TwinCore
open scoped Classical
variable {A : Type*} {s : ℕ} [Fintype A] [DecidableEq A] (D : SimpleGraph A) (f : Colouring A (q6 s))
instance coreAutAct : MulAction (D ≃g D) A where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
 theorem model_even (hd : Function.Injective (q3 D)) (t : ℕ) : q9 (model f D t) (q7 f t) ↔ deven (A:=D ≃g D) f := by
  constructor
  · intro he a; apply he (drep f a); apply (model_classify hd hd t _).mpr
    exact ⟨a.val,fun x => ((stabilizes_iff a.val f).mp a.property x).symm, fun _ => rfl⟩
  · intro he μ hm; obtain ⟨d,hh,hdm⟩ := (model_classify hd hd t μ).mp hm
    let a : MulAction.stabilizer (D ≃g D) f := ⟨d,(stabilizes_iff d f).mpr (fun b => (hh b).symm)⟩
    have hh : drep f a = μ := Equiv.ext fun x => Subtype.ext (hdm x)
    rw [← hh]; exact he a
 theorem model_pendants (t : ℕ) (m : MC f) : t+1 ≤ Nat.card {x : q51 f t // ∀ y, (model f D t).Adj x y ↔ y = q7 f t m} := by
  let E : Fin (t+1) ↪ {x : q51 f t // ∀ y, (model f D t).Adj x y ↔ y = q7 f t m} := {
    toFun := fun i => ⟨.inr (ze f m,i),by rintro (y|p) <;> simp [model,q7,q4,ze,Equiv.ofInjective]⟩
    inj' := fun i j h => congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h)) }
  simpa using Nat.card_le_card_of_injective _ E.injective
 theorem model_size (t : ℕ) : Nat.card (q51 f t) = ∑ a, q26 t (f.col a) := by
  change Nat.card ((q108 f) ⊕ ((q85 f) × Fin (t+1))) = _
  rw [Nat.card_sum,Nat.card_prod,← Nat.card_congr (ze f),Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hm : Nat.card (MC f) = ∑ a : A, if q10 (f.col a) then 1 else 0 := by simp [MC,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hm, Finset.sum_mul, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro a _; cases hh : f.col a <;> simp [W,hh,occ,q10,q26] <;> omega
end JointSym


namespace JointSym
open TwinCore
open scoped Classical
variable {A : Type*} [Finite A] {D : SimpleGraph A} (hd : Function.Injective (q3 D))
variable (w : A → ℕ) (M : Set A)
abbrev OldV := Σ a, Fin (w a+1)
abbrev q29 := Set.range (q23 w M)
abbrev q61 (a : A) := {z : OldV w | z.1 = a ∧ z ∉ q29 w M}
 theorem old_marks_iff (z : OldV w) : z ∈ q29 w M ↔ z.1 ∈ M ∧ z.2.val = 0 := by
  cases z with | mk a i =>
    constructor
    · rintro ⟨m,h⟩; cases h; exact ⟨m.2,rfl⟩
    · rintro ⟨ha,hi⟩; exact ⟨⟨a,ha⟩,by change (⟨a,0⟩ : OldV w) = ⟨a,i⟩; rw [show i = 0 from Fin.ext hi]⟩
 theorem free_card (a : A) : (q61 w M a).ncard = if a ∈ M then w a else w a + 1 := by
  classical
  let S := {i : Fin (w a+1) | ¬(a ∈ M ∧ i.val = 0)}
  have he : q61 w M a = (Sigma.mk a) '' S := by
    ext ⟨b,i⟩; constructor
    · rintro ⟨h,hn⟩; change b = a at h; subst b; exact ⟨i,fun hh => hn ((old_marks_iff w M _).mpr hh),rfl⟩
    · rintro ⟨j,hj,h⟩; cases h; exact ⟨rfl, fun hm => hj ((old_marks_iff w M _).mp hm)⟩
  have hi : Function.Injective (Sigma.mk (β:=fun b : A => Fin (w b+1)) a) := by
    intro i j h; exact Fin.ext (congrArg (fun z : OldV w => z.2.val) h)
  rw [he,Set.ncard_image_of_injective S hi]
  by_cases h : a ∈ M
  · have eq : S = (Set.univ : Set (Fin (w a+1))) \ {0} := by
      ext i; change ¬(a ∈ M ∧ i.val = 0) ↔ _; simp only [h,true_and,Set.mem_sdiff,Set.mem_univ,true_and,Set.mem_singleton_iff]; exact not_congr (show i.val = 0 ↔ i = 0 from ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩)
    rw [eq,Set.ncard_diff_singleton_of_mem (Set.mem_univ _ : (0 : Fin (w a+1)) ∈ Set.univ)]; simp [h]
  · simp [S,h]
include hd in
theorem q50 (s : ℕ) :
    (∀ v : OldV w, v ∉ q29 w M → {z | z ∉ q29 w M ∧ halo (q5 D w) z = halo (q5 D w) v}.ncard ≤ s+1) ↔
    ∀ a : A, (if a ∈ M then w a else w a+1) ≤ s+1 := by
  have eq (v : OldV w) : {z | z ∉ q29 w M ∧ halo (q5 D w) z = halo (q5 D w) v} = q61 w M v.1 := by
    ext z; change (_ ∧ q3 _ z = q3 _ v) ↔ _; unfold q5; rw [q46 (F:=fun a => Fin (w a+1)) hd]; exact and_comm
  simp_rw [eq,free_card]; constructor
  · intro h a
    by_contra! hn
    have he : (q61 w M a).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [free_card]; omega)
    obtain ⟨z,hz,hz'⟩ := he
    exact hn.not_ge (hz ▸ h z hz')
  · exact fun h v _ => h v.1
end JointSym

namespace JointSym
open TwinCore
open scoped Classical
variable {A : Type*} {s : ℕ}
theorem q92 (w : A → ℕ) (M : Set A) (h : ∀ a, (if a ∈ M then w a else w a+1) ≤ s+1) :
    ∃ f : Colouring A (q6 s), W f = w ∧ ZSet f = M := by
  let col (a : A) : q6 s := if ha : a ∈ M then .inr ⟨w a,by have := h a; simp [ha] at this; omega⟩ else .inl ⟨w a,by have := h a; simp [ha] at this; omega⟩
  refine ⟨⟨col⟩,funext (fun a => ?_),Set.ext (fun a => ?_)⟩
  · change occ (col a) = w a; by_cases ha : a ∈ M <;> simp [col,ha,occ]
  · change q10 (col a) ↔ a ∈ M; by_cases ha : a ∈ M <;> simp [col,ha,q10]
 theorem decode_bounds (f : Colouring A (q6 s)) (a : A) : (if a ∈ ZSet f then W f a else W f a+1) ≤ s+1 := by
  change (if q10 (f.col a) then occ (f.col a) else occ (f.col a)+1) ≤ s+1
  cases h : f.col a with
  | inl i => simp [q10,occ]; omega
  | inr j => simp [q10,occ]; omega
end JointSym


namespace OMA.S_arxiv_2505_03665
open JointSym MulAction
open scoped Classical Pointwise
abbrev q105 {n : ℕ} (q : QG n) (t : ℕ) := OQ (q.out ≃g q.out) (Finset (Bad q.out t))
abbrev GI (n t : ℕ) := (q : QG n) × q105 q t
abbrev LGood {n t : ℕ} (s : ℕ) (v : GI n t) := v.1.out.Connected ∧ maxTwin v.1.out ≤ s ∧ oeven v.2
abbrev q12 (n t s : ℕ) := {v : GI n t // LGood s v}

theorem q134 (n t s : ℕ) :
    (∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (s+1), (classCount n i j : ℤ)) =
    ∑ v : q12 n t s, omass v.val.2 := by
  rw [q93]; change _ = ∑ v : {v : GI n t // LGood s v}, _
  have hh := Fintype.sum_subtype_add_sum_subtype (fun v : GI n t => LGood s v) (fun v => if LGood s v then omass v.2 else 0)
  simp only [if_pos (Subtype.property (_ : q12 n t s)), if_neg (Subtype.property (_ : {v : GI n t // ¬ LGood s v})),Finset.sum_const_zero,add_zero] at hh
  rw [hh]
  rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl; intro q _
  by_cases h : q.out.Connected ∧ maxTwin q.out ≤ s
  · simp [LGood,h.1,h.2,q16]
  · simp [LGood,← and_assoc,h]
theorem q83 {n t s : ℕ} (x y : q12 n t s)
    (e : x.val.1.out ≃g y.val.1.out) (μ : x.val.2.out ≃ y.val.2.out)
    (he : ∀ m, e m.val.val = (μ m).val.val) : x = y := by
  apply Subtype.ext
  obtain ⟨⟨q,u⟩,hx⟩ := x; obtain ⟨⟨r,v⟩,hy⟩ := y
  have eq : q = r := q.out_eq.symm.trans ((Quotient.sound (s:=q30 n) ⟨e⟩).trans r.out_eq)
  subst r
  suffices h : u = v by cases h; rfl
  apply u.out_eq.symm.trans; apply Eq.trans _ v.out_eq; apply Quotient.sound; apply orbitRel_apply.mpr
  refine ⟨e.symm,?_⟩
  ext b; rw [Finset.mem_smul_finset]; constructor
  · rintro ⟨c,hc,rfl⟩; obtain ⟨m,hm⟩ := μ.surjective ⟨c,hc⟩
    have eq : e.symm • c = m.val := Subtype.ext (e.toEquiv.symm_apply_eq.mpr ((congrArg (fun z : v.out => z.val.val) hm).symm.trans (he m).symm))
    rw [eq]; exact m.2
  · intro hb; let m : u.out := ⟨b,hb⟩
    exact ⟨(μ m).val,(μ m).2,Subtype.ext (e.toEquiv.symm_apply_eq.mpr (he m).symm)⟩
end OMA.S_arxiv_2505_03665




namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical
abbrev cores (m : ℕ) := {q : QG m // q.out.Connected ∧ Function.Injective (q3 q.out)}
noncomputable def q38 (n t s : ℕ) : ℤ := ∑ m : Fin (n+1), ∑ q : cores m.val,
    q41 (A:=q.val.out ≃g q.val.out) (B:=Fin m.val) s t n
theorem q97 (n t s : ℕ) : q38 n t s = q38 n s t := by
  unfold q38; exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => coreCount_swap _ _ _
abbrev RI (n s : ℕ) := (m : Fin (n+1)) × (q : cores m.val) × OQ (q.val.out ≃g q.val.out) (Colouring (Fin m.val) (q6 s))
abbrev RGood {n s : ℕ} (t : ℕ) (v : RI n s) := q40 s v.2.2 ∧ n = ∑ a, q26 t (v.2.2.out.col a)
abbrev q8 (n t s : ℕ) := {v : RI n s // RGood t v}
theorem q113 (n t s : ℕ) : q38 n t s = ∑ v : q8 n t s, (-1 : ℤ)^Fintype.card (MC v.val.2.2.out) := by
  let mass (v : RI n s) : ℤ := (-1)^Fintype.card (MC v.2.2.out)
  have hh := Fintype.sum_subtype_add_sum_subtype (fun v : RI n s => RGood t v) (fun v => if RGood t v then mass v else 0)
  simp only [if_pos (Subtype.property (_ : q8 n t s)),if_neg (Subtype.property (_ : {v : RI n s // ¬ RGood t v})),Finset.sum_const_zero,add_zero] at hh
  change _ = ∑ v : q8 n t s, mass v.val; rw [hh,Fintype.sum_sigma]; unfold q38
  apply Finset.sum_congr rfl; intro m _; rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl; intro q _
  unfold q41; apply Finset.sum_congr rfl; intro o _
  have hm : q62 s t n o = dmass o.out t n := (congrArg (q62 s t n) o.out_eq.symm).trans rfl
  simp only [hm,dmass,RGood,mass,ite_and]
end OMA.S_arxiv_2505_03665



namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical
def q68 {n t s : ℕ} (l : q12 n t s) (r : q8 n t s) : Prop :=
  ∃ e : model r.val.2.2.out r.val.2.1.val.out t ≃g l.val.1.out, ∃ μ : MC r.val.2.2.out ≃ l.val.2.out, ∀ m, e (q7 _ t m) = (μ m).val.val
set_option maxHeartbeats 1000000 in
theorem q75 {n t s : ℕ} {l l' : q12 n t s} {r : q8 n t s}
    (h : q68 l r) (h' : q68 l' r) : l = l' := by
  obtain ⟨e,μ,he⟩ := h; obtain ⟨e',μ',he'⟩ := h'
  apply q83 l l' (e.symm.trans e') (μ.symm.trans μ'); intro x
  obtain ⟨m,rfl⟩ := μ.surjective x
  change e' (e.symm (μ m).val.val) = (μ' (μ.symm (μ m))).val.val
  rw [← he m,e.symm_apply_apply,μ.symm_apply_apply,he']
theorem q77 {n t s : ℕ} {l : q12 n t s} {r : q8 n t s} (h : q68 l r) :
    omass l.val.2 = (-1:ℤ)^Fintype.card (MC r.val.2.2.out) := by
  obtain ⟨e,μ,hm⟩ := h
  have hh := congrArg (omass (A:=l.val.1.out ≃g l.val.1.out)) l.val.2.out_eq
  rw [← hh,Fintype.card_congr μ]; change (-1:ℤ)^l.val.2.out.card = _; simp
end OMA.S_arxiv_2505_03665

namespace TwinCore
variable {A : Type*} (D : SimpleGraph A) (w : A → ℕ)
theorem q42 : (q5 D w).Connected ↔ D.Connected := by
  let G := q5 D w
  let v (a : A) : Σ a, Fin (w a+1) := ⟨a,0⟩
  let inc : D →g G := ⟨v,fun {a b} h => ⟨fun eq => h.ne (congrArg Sigma.fst eq),Or.inr h⟩⟩
  have localR (x : Σ a, Fin (w a+1)) : G.Reachable x (v x.1) := by
    by_cases h : x = v x.1; · exact h ▸ SimpleGraph.Reachable.rfl
    exact SimpleGraph.Adj.reachable (G:=G) (show G.Adj x (v x.1) from ⟨h,Or.inl rfl⟩)
  constructor
  · intro hc; haveI : Nonempty A := hc.nonempty.map Sigma.fst
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hc.preconnected (v a) (v b)
    have proj {x y} (q : G.Walk x y) : D.Reachable x.1 y.1 := by
      induction q with
      | nil => exact .rfl
      | cons h _ ih => rcases h.2 with e|adj; exact e.symm ▸ ih; exact adj.reachable.trans ih
    exact proj p
  · intro hc; haveI : Nonempty (Σ a, Fin (w a+1)) := hc.nonempty.map v
    exact ⟨fun x y => (localR x).trans (((hc.preconnected x.1 y.1).map inc).trans (localR y).symm)⟩
end TwinCore


namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
theorem q121 {n t s : ℕ} (r u : q8 n t s)
    (d : r.val.2.1.val.out ≃g u.val.2.1.val.out)
    (h : ∀ a, r.val.2.2.out.col a = u.val.2.2.out.col (d a)) : r = u := by
  obtain ⟨⟨m,⟨q,o⟩⟩,hr⟩ := r; obtain ⟨⟨j,⟨p,v⟩⟩,hu⟩ := u
  have eq : m = j := Fin.ext (by simpa using Fintype.card_congr d.toEquiv)
  subst j
  have eq : q = p := Subtype.ext <| q.val.out_eq.symm.trans ((Quotient.sound (s:=q30 m.val) ⟨d⟩).trans p.val.out_eq)
  subst p
  have eq : o = v := o.out_eq.symm.trans ((Quotient.sound (s:=orbitRel _ _) (orbitRel_apply.mpr ⟨d.symm,by apply q84; intro a; exact (h a).symm⟩)).trans v.out_eq)
  subst v; rfl
set_option maxHeartbeats 1000000 in
theorem q71 {n t s : ℕ} {l : q12 n t s} {r u : q8 n t s}
    (hr : q68 l r) (hu : q68 l u) : r = u := by
  obtain ⟨e,μ,he⟩ := hr; obtain ⟨d,ν,hd⟩ := hu
  obtain ⟨a,ha,_⟩ := (model_classify r.val.2.1.2.2 u.val.2.1.2.2 t (μ.trans ν.symm)).mp (show ∃ _, _ from ⟨e.trans d.symm,fun m => by
    change d.symm (e (q7 _ t m)) = q7 _ t (ν.symm (μ m)); apply d.injective
    rw [d.apply_symm_apply,he,hd,ν.apply_symm_apply]⟩)
  exact q121 r u a ha
end OMA.S_arxiv_2505_03665


namespace JointSym
variable {V : Type*} (G : SimpleGraph V) (M : Set V) (k : ℕ)
/-- Pick disjoint packets, one at each center. No packet vertex may itself be a center. -/
theorem q89 (P : M × Fin k ↪ V) (hu : ∀ p, P p ∉ M)
    (hl : ∀ p v, G.Adj (P p) v ↔ v = p.1.1) :
    ∃ (N : Set ↥((Set.range P)ᶜ : Set V)) (μ : N ≃ M) (e : q4 (G.induce (Set.range P)ᶜ) N k ≃g G),
      ∀ m : N, e (.inl m.1) = (μ m).1 := by
  classical
  let R : Set V := (Set.range P)ᶜ
  let N : Set R := {r | r.1 ∈ M}
  have hR (m : M) : m.1 ∈ R := by
    rintro ⟨p,hp⟩; exact hu p (hp ▸ m.2)
  let μ : N ≃ M := {toFun := fun m => ⟨m.1.1,m.2⟩, invFun := fun m => ⟨⟨m.1,hR m⟩,m.2⟩,
                     left_inv := fun _ => rfl, right_inv := fun _ => rfl}
  let B := (μ.prodCongr (Equiv.refl (Fin k))).trans (Equiv.ofInjective P P.injective)
  let E := ((Equiv.refl R).sumCongr B).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range P)))
  have hL (r : R) : E (.inl r) = r.1 := rfl
  have hP (p : N × Fin k) : E (.inr p) = P (μ p.1,p.2) := rfl
  have he : ∀ a b, G.Adj (E a) (E b) ↔ (q4 (G.induce R) N k).Adj a b := by
    rintro (v|p) (w|q)
    · rfl
    · rw [hL,hP,G.adj_comm,hl]; exact Subtype.val_inj
    · rw [hL,hP,hl]; exact Subtype.val_inj
    · rw [hP,hP,hl]; change P _ = _ ↔ False
      exact iff_false_intro (fun h => hu _ (h ▸ (μ p.1).2))
  exact ⟨N,μ,⟨E,he _ _⟩, fun _ => rfl⟩
end JointSym
namespace JointSym
variable {V : Type*} [Finite V] (G : SimpleGraph V) (M : Set V) (k : ℕ)
abbrev q47 (m : M) := {v : V // v ∉ M ∧ ∀ w, G.Adj v w ↔ w = m.1}
theorem q116 (hk : ∀ m : M, k ≤ Nat.card (q47 G M m)) :
    ∃ P : M × Fin k ↪ V, (∀ p, P p ∉ M) ∧ (∀ p v, G.Adj (P p) v ↔ v = p.1.1) := by
  classical
  letI (m : M) : Fintype (q47 G M m) := Fintype.ofFinite _
  have hex (m : M) : Nonempty (Fin k ↪ q47 G M m) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa [Nat.card_eq_fintype_card] using hk m)
  let F (m : M) := (hex m).some
  let f (p : M × Fin k) : V := (F p.1 p.2).val
  have adj (p : M × Fin k) (v : V) : G.Adj (f p) v ↔ v = p.1.1 := (F p.1 p.2).2.2 v
  have hinj : Function.Injective f := by
    rintro ⟨m,i⟩ ⟨n,j⟩ h
    have hn : G.Adj (f (n,j)) m.1 := h ▸ (adj (m,i) _).mpr rfl
    have he : m = n := Subtype.ext ((adj (n,j) _).mp hn)
    subst n
    have : i = j := (F m).injective (Subtype.ext h)
    simp [this]
  exact ⟨⟨f,hinj⟩,fun p => (F p.1 p.2).2.1,adj⟩
end JointSym
namespace JointSym
variable {V : Type*} [Finite V] (G : SimpleGraph V)
abbrev pend (v : V) := {w : V // ∀ z, G.Adj w z ↔ z = v}
/-- Centers with at least one pendant neighbor are never themselves pendant when n ≥ 3. -/
theorem q98 {M : Set V} (hc : G.Connected) (hn : 2 < Nat.card V)
    (hm : ∀ m : M, Nonempty (pend G m.1)) {v : V} (w : pend G v) : w.1 ∉ M := by
  intro hw; obtain ⟨z⟩ := hm ⟨w.1,hw⟩
  have hz : G.Adj z.1 w.1 := (z.2 _).mpr rfl
  have h : z.1 = v := (w.2 _).mp hz.symm
  have lv (y : V) : G.Adj v y ↔ y = w.1 := (congrArg (fun a => G.Adj a y) h).symm.to_iff.trans (z.2 y)
  exact hn.not_ge (q55 hc w.2 lv)
 theorem admissible_packet {M : Set V} (hc : G.Connected) (hn : 2 < Nat.card V)
    {k : ℕ} (hk : 0 < k) (hm : ∀ m : M, k ≤ Nat.card (pend G m.1)) :
    ∃ P : M × Fin k ↪ V, (∀ p, P p ∉ M) ∧ (∀ p v, G.Adj (P p) v ↔ v = p.1.1) := by
  have hp (m : M) : Nonempty (pend G m.1) := Nat.card_pos_iff.mp (lt_of_lt_of_le hk (hm m)) |>.1
  apply q116 G M k
  intro m
  let e : pend G m.1 ≃ q47 G M m :=
    { toFun := fun w => ⟨w.1,q98 G hc hn hp w,w.2⟩, invFun := fun w => ⟨w.1,w.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]; exact hm m
end JointSym
namespace JointSym
variable {V : Type*} (G : SimpleGraph V) (M : Set V) (k : ℕ)
 theorem connected_sprout : (q4 G M k).Connected ↔ G.Connected := by
  let π : q20 M k → V := Sum.elim id (fun p => p.1.1)
  have edge {x y : q20 M k} (h : (q4 G M k).Adj x y) : G.Reachable (π x) (π y) := by
    cases x with
    | inl v => cases y with
               | inl w => exact SimpleGraph.Adj.reachable (G := G) h
               | inr p => exact (show v = p.1.1 from h) ▸ SimpleGraph.Reachable.rfl
    | inr p => cases y with
               | inl v => exact (show v = p.1.1 from h) ▸ SimpleGraph.Reachable.rfl
               | inr q => exact False.elim h
  constructor
  · intro hc
    haveI : Nonempty V := hc.nonempty.map π
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hc.preconnected (.inl a) (.inl b)
    have proj {x y} (t : (q4 G M k).Walk x y) : G.Reachable (π x) (π y) := by
      induction t with
      | nil => exact .rfl
      | cons h _ ih => exact (edge h).trans ih
    exact proj w
  · intro hc
    haveI : Nonempty (q20 M k) := hc.nonempty.map Sum.inl
    let inc : G →g q4 G M k := ⟨Sum.inl, fun h => h⟩
    have localR (x : q20 M k) : (q4 G M k).Reachable x (.inl (π x)) := by
      cases x with
      | inl v => exact .rfl
      | inr p => exact SimpleGraph.Adj.reachable (G := q4 G M k) (show (q4 G M k).Adj (.inr p) (.inl p.1.1) from rfl)
    exact ⟨fun x y => (localR x).trans (((hc.preconnected (π x) (π y)).map inc).trans (localR y).symm)⟩
end JointSym
namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore
open scoped Classical
variable {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
theorem q132 (e : G ≃g H) (v : V) : Nat.card (pend G v) = Nat.card (pend H (e v)) := by
  apply Nat.card_congr; apply e.toEquiv.subtypeEquiv; intro x; constructor
  · intro h y; obtain ⟨z,rfl⟩ := e.surjective y; exact e.map_adj_iff.trans ((h z).trans e.injective.eq_iff.symm)
  · intro h z; exact e.map_adj_iff.symm.trans ((h (e z)).trans e.injective.eq_iff)
theorem q32 (e : G ≃g H) (s : ℕ) :
    (∀ x, {y | halo G y = halo G x}.ncard ≤ s+1) ↔ ∀ x, {y | halo H y = halo H x}.ncard ≤ s+1 := by
  have eq (v : V) : {y | halo H y = halo H (e v)} = e '' {y | halo G y = halo G v} := by
    ext x; obtain ⟨x,rfl⟩ := e.surjective x; simp only [e.injective.mem_set_image,Set.mem_setOf_eq]; exact q72 e x v
  constructor
  · intro h x; obtain ⟨v,rfl⟩ := e.surjective x; rw [eq,Set.ncard_image_of_injective _ e.injective]; exact h v
  · intro h v; simpa only [eq,Set.ncard_image_of_injective _ e.injective] using h (e v)
theorem q103 {n : ℕ} (J : SimpleGraph (Fin n)) (v : Fin n) : Nat.card (pend J v) = leafCount J v := by
  unfold leafCount; change Nat.card _ = Nat.card ↥({w | J.Adj v w ∧ (J.neighborSet w).ncard = 1} : Set _)
  apply Nat.card_congr; apply (Equiv.refl _).subtypeEquiv; intro x; constructor
  · intro h; refine ⟨((h v).mpr rfl).symm,?_⟩; change (J.neighborSet x).ncard = 1; rw [show J.neighborSet x = {v} from Set.ext h]; simp
  · rintro ⟨h,hc⟩; obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp hc
    have he : v = z := (show v ∈ ({z} : Set _) from hz ▸ h.symm); subst z
    exact fun y => Set.ext_iff.mp hz y
theorem q65 {n : ℕ} (J : SimpleGraph (Fin n)) (s : ℕ) : maxTwin J ≤ s ↔ ∀ x, {y | halo J y = halo J x}.ncard ≤ s+1 := by
  simp only [maxTwin,Finset.sup_le_iff,Finset.mem_univ,true_implies,twinCount,halo]; exact forall_congr' fun _ => by omega
end OMA.S_arxiv_2505_03665


namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
theorem q67 {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (h : Nat.card V = n) : ∃ q : QG n, Nonempty (G ≃g q.out) := by
  letI := Fintype.ofFinite V
  let e := (Fintype.equivFin V).trans (finCongr (by simpa [Nat.card_eq_fintype_card] using h : Fintype.card V = n))
  let H := G.map e.toEmbedding
  let q := Quotient.mk (q30 n) H
  obtain ⟨d⟩ : Nonempty (q.out ≃g H) := Quotient.exact q.out_eq
  exact ⟨q,⟨(SimpleGraph.Iso.map e G).trans d.symm⟩⟩
theorem q109 {V L : Type*} [Finite V] [Fintype L] [DecidableEq L] (G : SimpleGraph V) (ι : L ↪ V) {n t s : ℕ} (hsz : Nat.card V = n) (hc : G.Connected)
    (ht : ∀ x, {y | halo G y = halo G x}.ncard ≤ s+1) (hb : ∀ m, t < Nat.card (pend G (ι m))) (he : q9 G ι) :
    ∃ l : q12 n t s, ∃ e : G ≃g l.val.1.out, ∃ μ : L ≃ l.val.2.out, ∀ m, e (ι m) = (μ m).val.val := by
  obtain ⟨q,⟨e⟩⟩ := q67 G hsz
  let b : L ↪ Bad q.out t := {toFun := fun x => ⟨e (ι x), by rw [← q103,← q132 e]; exact hb x⟩, inj' := fun _ _ h => ι.injective (e.injective (congrArg Subtype.val h))}
  let S := Finset.univ.map b
  let μ : L ≃ S := Equiv.ofBijective (fun x => ⟨b x,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩) ⟨fun _ _ h => b.injective (congrArg Subtype.val h),fun y => by obtain ⟨x,_,hx⟩ := Finset.mem_map.mp y.2; exact ⟨x,Subtype.ext hx⟩⟩
  let o : q105 q t := Quotient.mk _ S
  have ho : oeven o := (q66 q.out t S).mpr (q24 ι _ e μ (fun _ => rfl) he)
  let l : q12 n t s := ⟨⟨q,o⟩,e.connected_iff.mp hc,(q65 q.out s).mpr ((q32 e s).mp ht),ho⟩
  obtain ⟨a,ha⟩ := orbitRel_apply.mp (Quotient.exact o.out_eq : (orbitRel (q.out ≃g q.out) _).r o.out S)
  have hm (x : Bad q.out t) : x ∈ S ↔ a • x ∈ o.out := by rw [← ha]; simp
  let ν := (toPerm a : Equiv.Perm (Bad q.out t)).subtypeEquiv hm
  exact ⟨l,e.trans a,μ.trans ν,fun _ => rfl⟩
theorem q36 {n t s : ℕ} (hn : 2 < n) (r : q8 n t s) : ∃ l : q12 n t s, q68 l r := by
  let f := r.val.2.2.out; let D := r.val.2.1.val.out
  have hs : Nat.card (q51 f t) = n := (model_size f t).trans r.2.2.symm
  have hc : (model f D t).Connected := (connected_sprout _ _ _).mpr ((q42 _ _).mpr r.val.2.1.2.1)
  have ht := (q34 hc (show 2 < Nat.card (q51 f t) by omega) (Nat.succ_pos t) s).mpr ((q50 r.val.2.1.2.2 (W f) (ZSet f) s).mpr (decode_bounds f))
  have h0 : deven (A:=D ≃g D) f := by change q40 s (Quotient.mk _ f); rw [show Quotient.mk _ f = r.val.2.2 from r.val.2.2.out_eq]; exact r.2.1
  exact q109 (model f D t) ⟨q7 f t,fun _ _ h => zpoint_inj f (Sum.inl.inj h)⟩ hs hc ht (model_pendants D f t) ((model_even D f r.val.2.1.2.2 t).mpr h0)
end OMA.S_arxiv_2505_03665


namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
theorem q90 {A B : Type*} {D : SimpleGraph A} {E : SimpleGraph B} (e : D ≃g E) (hd : Function.Injective (q3 D)) : Function.Injective (q3 E) := by
  intro x y hh; obtain ⟨x,rfl⟩ := e.surjective x; obtain ⟨y,rfl⟩ := e.surjective y; exact congrArg e (hd ((q72 e x y).mp hh))
set_option maxHeartbeats 1000000 in
theorem q110 {A : Type*} [Fintype A] {n t s : ℕ} (D : SimpleGraph A) (f : Colouring A (q6 s)) (hc : D.Connected) (hd : Function.Injective (q3 D)) (hn : Nat.card (q51 f t) = n) (he : q9 (model f D t) (q7 f t)) : ∃ r : q8 n t s, ∃ e : model f D t ≃g model r.val.2.2.out r.val.2.1.val.out t, ∃ μ : MC f ≃ MC r.val.2.2.out, ∀ m, e (q7 f t m) = q7 _ t (μ m) := by
  classical
  let m : Fin (n+1) := ⟨Nat.card A,by have h := Nat.card_le_card_of_injective (fun a : A => (Sum.inl (⟨a,0⟩ : q108 f) : q51 f t)) (fun _ _ h => congrArg Sigma.fst (Sum.inl.inj h)); exact Nat.lt_succ_of_le (h.trans_eq hn)⟩
  obtain ⟨q,⟨e⟩⟩ := q67 D (rfl : Nat.card A = m.val)
  let c : cores m.val := ⟨q,e.connected_iff.mp hc,q90 e hd⟩
  let g : Colouring (Fin m.val) (q6 s) := ⟨fun x => f.col (e.symm x)⟩
  let o : OQ (q.out ≃g q.out) (Colouring (Fin m.val) (q6 s)) := Quotient.mk _ g
  obtain ⟨d,hg⟩ := orbitRel_apply.mp (Quotient.exact o.out_eq : (orbitRel (q.out ≃g q.out) _).r o.out g)
  let a := e.trans d
  have hcol (x : A) : f.col x = o.out.col (a x) := by
    rw [← hg]; change f.col x = f.col (e.symm (d.symm (d (e x)))); simp
  let μ : MC f ≃ MC o.out := a.toEquiv.subtypeEquiv fun x => (congrArg q10 (hcol x)).to_iff
  obtain ⟨v,hv⟩ := (model_classify hd c.2.2 t μ).mpr ⟨a,hcol,fun _ => rfl⟩
  have hsize := (Nat.card_congr v.toEquiv).symm.trans hn
  have hgood := (model_even q.out o.out c.2.2 t).mp (q24 _ _ v μ hv he)
  have hor : q40 s o := by rw [← o.out_eq]; exact hgood
  exact ⟨⟨⟨m,c,o⟩,hor,hsize.symm.trans (model_size o.out t)⟩,v,μ,hv⟩
end OMA.S_arxiv_2505_03665


namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
set_option maxHeartbeats 1000000 in
theorem q96 {V : Type} [Finite V] (J : SimpleGraph V) (N : Set V) {n t s : ℕ} (hn : 2 < n) (hsz : Nat.card (q20 N (t+1)) = n)
    (hc : (q4 J N (t+1)).Connected) (ht : ∀ x, {y | halo (q4 J N (t+1)) y = halo (q4 J N (t+1)) x}.ncard ≤ s+1) [Fintype N] [DecidableEq N]
    (he : q9 (q4 J N (t+1)) (fun m : N => Sum.inl m.val)) :
    ∃ r : q8 n t s, ∃ e : q4 J N (t+1) ≃g model r.val.2.2.out r.val.2.1.val.out t, ∃ μ : N ≃ MC r.val.2.2.out, ∀ m, e (.inl m.val) = q7 _ t (μ m) := by
  classical
  letI := Fintype.ofFinite (Block J)
  letI : DecidableEq (Block J) := Classical.decEq _
  obtain ⟨M,μ,e,hm⟩ := q59 (G:=J) (L:=↥N) (Function.Embedding.subtype N) ((even_sprout (G:=J) N (t+1)).mp he)
  let w := weight J; let D := core J
  have hM (v : V) : v ∈ N ↔ e v ∈ q29 w M := by
    constructor
    · intro hv; exact ⟨μ ⟨v,hv⟩,(hm ⟨v,hv⟩).symm⟩
    · rintro ⟨b,hb⟩; obtain ⟨a,rfl⟩ := μ.surjective b; exact e.injective ((hm a).trans hb) ▸ a.2
  let b := q60 (t+1) e hM
  have hc' := b.connected_iff.mp hc
  have hn' : 2 < Nat.card (q20 (q29 w M) (t+1)) := by rw [← Nat.card_congr b.toEquiv,hsz]; exact hn
  have hbound := (q50 (q33 J) w M s).mp ((q34 hc' hn' (Nat.succ_pos t) s).mp ((q32 b s).mp ht))
  obtain ⟨f,hf,hz⟩ := q92 w M hbound
  have pack (w' : Block J → ℕ) (M' : Set (Block J)) (hw : W f = w') (hZ : ZSet f = M') (μ' : N ≃ M') (e' : J ≃g q5 D w') (hh : ∀ m : N, e' m.val = q23 w' M' (μ' m)) :
      ∃ v : q4 J N (t+1) ≃g model f D t, ∃ p : N ≃ MC f, ∀ m, v (.inl m.val) = q7 _ t (p m) := by
    subst w' M'; have hset (x : V) : x ∈ N ↔ e' x ∈ q85 f := by
      constructor
      · intro hx; exact ⟨μ' ⟨x,hx⟩,(hh ⟨x,hx⟩).symm⟩
      · rintro ⟨b,hb⟩; obtain ⟨a,rfl⟩ := μ'.surjective b; exact e'.injective ((hh a).trans hb) ▸ a.2
    exact ⟨q60 (t+1) e' hset,μ', fun m => congrArg Sum.inl (hh m)⟩
  obtain ⟨v,p,hv⟩ := pack w M hf hz μ e hm
  have hcD := (q42 D (W f)).mp ((connected_sprout _ _ _).mp (v.connected_iff.mp hc))
  obtain ⟨r,u,j,hu⟩ := q110 D f hcD (q33 J) ((Nat.card_congr v.toEquiv).symm.trans hsz) (q24 _ _ v p hv he)
  exact ⟨r,v.trans u,p.trans j,fun m => (congrArg u (hv m)).trans (hu (p m))⟩
end OMA.S_arxiv_2505_03665


namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
set_option maxHeartbeats 1000000 in
theorem q28 {n t s : ℕ} (hn : 2 < n) (l : q12 n t s) : ∃ r : q8 n t s, q68 l r := by
  classical
  let J := l.val.1.out; let S := l.val.2.out
  let ι : S ↪ Fin n := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let M := Set.range ι; let j := Equiv.ofInjective ι ι.injective
  have hj (m : S) : (j m).val = m.val.val := rfl
  have hb (m : M) : t+1 ≤ Nat.card (pend J m.val) := by
    obtain ⟨x,rfl⟩ := j.surjective m; rw [hj,q103]; exact x.val.property
  have hsz : Nat.card (Fin n) = n := Nat.card_fin n
  obtain ⟨P,hP,hL⟩ := admissible_packet J l.2.1 (hsz.symm ▸ hn) (Nat.succ_pos t) hb
  obtain ⟨N,μ,e,hm⟩ := q89 J M (t+1) P hP hL
  let q := μ.trans j.symm
  have hq (x : N) : e (.inl x.val) = (q x).val.val := by rw [hm]; exact (congrArg Subtype.val (j.apply_symm_apply (μ x))).symm
  let J' := J.induce (Set.range P)ᶜ
  have hh : q9 J (fun x : S => x.val.val) := (q66 J t S).mp (by rw [show Quotient.mk _ S = l.val.2 from l.val.2.out_eq]; exact l.2.2.2)
  have he : q9 (q4 J' N (t+1)) (fun m : N => Sum.inl m.val) := q24 _ _ e.symm q.symm (fun x => by obtain ⟨m,rfl⟩ := q.surjective x; rw [← hq,e.symm_apply_apply,q.symm_apply_apply]) hh
  obtain ⟨r,u,j',hu⟩ := q96 J' N hn ((Nat.card_congr e.toEquiv).trans hsz) (e.connected_iff.mpr l.2.1) ((q32 e s).mpr ((q65 J s).mp l.2.2.1)) he
  refine ⟨r,u.symm.trans e,j'.symm.trans q,?_⟩; intro x; obtain ⟨m,rfl⟩ := j'.surjective x
  change e (u.symm (q7 _ t (j' m))) = (q (j'.symm (j' m))).val.val; rw [← hu m,u.symm_apply_apply,j'.symm_apply_apply,hq]
end OMA.S_arxiv_2505_03665


open Finset
namespace JointSym
/-- Upper-bound counts including both endpoints, in arbitrary fixed degree. -/
def box (f : ℕ → ℕ → ℕ) (i j : ℕ) := ∑ a ∈ range i, ∑ b ∈ range j, f a b
private theorem q137 (f g : ℕ → ℕ → ℕ) (h : ∀ i j, box f i j = box g i j) : f = g := by
  have row (a j : ℕ) : ∑ b ∈ range j, f a b = ∑ b ∈ range j, g a b := by
    have h₁ := h (a+1) j
    have h₀ := h a j
    simp only [box, sum_range_succ] at h₁
    unfold box at h₀
    omega
  funext a b
  have h₁ := row a (b+1)
  have h₀ := row a b
  simp only [sum_range_succ] at h₁
  omega
 theorem symm_of_box (f : ℕ → ℕ → ℕ) (h : ∀ i j, box f i j = box f j i) (i j : ℕ) : f i j = f j i := by
  have h' : f = fun a b => f b a := by
    apply q137
    intro a b
    rw [h]
    unfold box
    rw [sum_comm]
  exact congrFun (congrFun h' i) j
end JointSym
namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
noncomputable def q122 {n t s : ℕ} (hn : 2 < n) : q12 n t s ≃ q8 n t s where
  toFun l := (q28 hn l).choose
  invFun r := (q36 hn r).choose
  left_inv l := q75 (q36 hn _).choose_spec (q28 hn l).choose_spec
  right_inv r := q71 (q28 hn _).choose_spec (q36 hn r).choose_spec
theorem q88 {n : ℕ} (hn : 2 < n) (i j : ℕ) : classCount n i j = classCount n j i := by
  have H (t s : ℕ) : (∑ a ∈ Finset.range (t+1), ∑ b ∈ Finset.range (s+1), (classCount n a b : ℤ)) = q38 n t s := by
    rw [q134,q113]; exact Fintype.sum_equiv (q122 hn) _ _ fun l => q77 (q28 hn l).choose_spec
  apply symm_of_box; intro a b; cases a with
  | zero => simp [JointSym.box]
  | succ a => cases b with
    | zero => simp [JointSym.box]
    | succ b => unfold JointSym.box; exact_mod_cast (H a b).trans ((q97 n a b).trans (H b a).symm)
end OMA.S_arxiv_2505_03665



namespace OMA.S_arxiv_2505_03665
open JointSym TwinCore MulAction
open scoped Classical Pointwise
theorem q76 (n : ℕ) : maxLeaves (⊥ : SimpleGraph (Fin n)) = maxTwin (⊥ : SimpleGraph (Fin n)) := by
  have hl (x : Fin n) : leafCount ⊥ x = 0 := by simp [leafCount]
  have ht (x : Fin n) : twinCount ⊥ x = 1 := by simp [twinCount]
  unfold maxLeaves maxTwin; congr 1; funext x; simp [hl,ht]
theorem q94 : maxLeaves (⊤ : SimpleGraph (Fin 2)) = maxTwin (⊤ : SimpleGraph (Fin 2)) := by
  have hn (x : Fin 2) : ((⊤ : SimpleGraph (Fin 2)).neighborSet x).ncard = 1 := by
    change ({y : Fin 2 | x ≠ y} : Set _).ncard = 1; have hs : {y : Fin 2 | x ≠ y} = Set.univ \ {x} := by ext; simp [ne_comm]
    rw [hs,Set.ncard_diff_singleton_of_mem (Set.mem_univ _)]; simp
  have hc (x : Fin 2) : insert x ((⊤ : SimpleGraph (Fin 2)).neighborSet x) = Set.univ := by ext y; simp [SimpleGraph.neighborSet,eq_comm,Classical.em]
  have hl (x : Fin 2) : leafCount ⊤ x = 1 := by unfold leafCount; simp only [hn,and_true]; exact hn x
  have ht (x : Fin 2) : twinCount ⊤ x = 2 := by unfold twinCount; simp only [hc]; simp
  unfold maxLeaves maxTwin; congr 1; funext x; simp [ht,hl]
theorem q112 {n : ℕ} (hn : n ≤ 2) (G : SimpleGraph (Fin n)) : maxLeaves G = maxTwin G := by
  interval_cases n
  · have h : G = ⊥ := Subsingleton.elim _ _; rw [h]; exact q76 _
  · have h : G = ⊥ := Subsingleton.elim _ _; rw [h]; exact q76 _
  · by_cases h : G.Adj 0 1
    · have he : G = ⊤ := by ext x y; fin_cases x <;> fin_cases y <;> simp [h,h.symm]
      rw [he]; exact q94
    · have he : G = ⊥ := by ext x y; fin_cases x <;> fin_cases y <;> simp [h,show ¬G.Adj 1 0 from fun z => h z.symm]
      rw [he]; exact q76 _
theorem whole : ∀ n i j : ℕ, classCount n i j = classCount n j i := by
  intro n i j; by_cases h : 2 < n; exact q88 h i j
  unfold classCount; congr 1; ext c; constructor <;> rintro ⟨G,hc,hi,hj,rfl⟩ <;> have hs := q112 (by omega : n ≤ 2) G <;> exact ⟨G,hc,hs.trans hj,hs.symm.trans hi,rfl⟩
end OMA.S_arxiv_2505_03665


theorem OMA.solution : type_of% @OMA.S_arxiv_2505_03665.main := OMA.S_arxiv_2505_03665.whole
