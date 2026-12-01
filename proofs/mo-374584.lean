import OMAStatements.S_mo_374584

/-!
# Extremal permutation-board upper tails

David Harris, MathOverflow 374584. The diagonal limit follows by the rook
factorial moments and binomial inversion. For the upper limit, a cell moves
out of a largest occupied line. Pairing permutations gives an exact local
q26. On the residual board, switching a single hit to a nonhit row
bounds the loss except on cells whose two lines have large degree. The
published antecedents are Mendelsohn's rook identity and the two Mapika
manuscripts linked from statement PR 35684. The argument here implements
a direct switch count in place of their matching-root or compactness proofs.
-/

namespace Harris
open Finset OMA.S_mo_374584

def q82 {n : ℕ} (A : Board n) (u v c : Fin n) : Board n :=
  insert (v,c) (A.erase (u,c))

def q94 {n : ℕ} (A : Board n) : Board n :=
  A.map (Equiv.prodComm _ _).toEmbedding

theorem q45 {n : ℕ} (A : Board n) (r : ℕ) :
    goodCount n r (q94 A) = goodCount n r A := by
  let H (A : Board n) (p : Equiv.Perm (Fin n)) := (A.filter (fun x => p x.1=x.2)).card
  have eq (p : Equiv.Perm (Fin n)) : H (q94 A) p.symm = H A p := by
    simp only [H,q94,filter_map,card_map]
    congr 1
    apply filter_congr
    intro x _
    exact p.symm_apply_eq.trans eq_comm
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter fun p => r ≤ H A p
  have im : T.image (fun p => p.symm) = (univ.filter fun p => r ≤ H (q94 A) p) := by
    ext p
    simp only [mem_image,T,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨q,h,rfl⟩; simpa [eq] using h
    · intro h; exact ⟨p.symm,by simpa [←eq p.symm] using h,by simp⟩
  change (univ.filter _).card = T.card
  rw [←im, card_image_of_injective]
  exact fun _ _ h => by simpa using congrArg Equiv.symm h

def q70 {n : ℕ} (A : Board n) (σ τ : Equiv.Perm (Fin n)) : Board n :=
  A.map (σ.prodCongr τ).toEmbedding

theorem q44 {n : ℕ} (A : Board n) (σ τ : Equiv.Perm (Fin n)) (r : ℕ) :
    goodCount n r (q70 A σ τ) = goodCount n r A := by
  let H (A : Board n) (p : Equiv.Perm (Fin n)) := (A.filter (fun x => p x.1=x.2)).card
  let e := σ.equivCongr τ
  have eq (p : Equiv.Perm (Fin n)) : H (q70 A σ τ) (e p) = H A p := by
    simp only [H,q70,filter_map, card_map]
    congr 1
    apply filter_congr
    rintro ⟨i,j⟩ _
    change τ (p (σ.symm (σ i))) = τ j ↔ _
    simp
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter fun p => r ≤ H A p
  have im : T.map e.toEmbedding = (univ.filter fun p => r ≤ H (q70 A σ τ) p) := by
    ext p
    simp only [mem_map,T,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨q,h,rfl⟩; rwa [eq]
    · intro h
      exact ⟨e.symm p,by simpa only [←eq (e.symm p),Equiv.apply_symm_apply] using h,by simp⟩
  change (univ.filter _).card = T.card
  rw [←im,card_map]

theorem q25 {n : ℕ} (A : Board n) (ha : A.card ≤ n)
    (hr : Function.Injective (fun z : ↥A => z.val.1))
    (hc : Function.Injective (fun z : ↥A => z.val.2)) :
    ∃ σ τ : Equiv.Perm (Fin n), q70 A σ τ = partialDiagonal n A.card := by
  classical
  let e : ↥A ≃ Fin A.card := (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  let f (z : ↥A) : Fin n := Fin.castLE ha (e z)
  have hf : Function.Injective f := (Fin.castLE_injective ha).comp e.injective
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥A => z.val.1) f hr hf
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥A => z.val.2) f hc hf
  refine ⟨σ,τ,?_⟩
  ext ⟨i,j⟩
  simp only [q70,mem_map,Equiv.toEmbedding_apply,partialDiagonal,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,hpair⟩
    have hi : σ x.1 = i := congrArg Prod.fst hpair
    have hj : τ x.2 = j := congrArg Prod.snd hpair
    rw [←hi,←hj]
    exact ⟨(hσ ⟨x,hx⟩).trans (hτ ⟨x,hx⟩).symm, by
      rw [show σ x.1 = f ⟨x,hx⟩ from hσ ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).isLt⟩
  · rintro ⟨rfl,hi⟩
    let z := e.symm ⟨i.val,hi⟩
    have hz : f z = i := by apply Fin.ext; simp [f,z]
    refine ⟨z.val,z.property,?_⟩
    exact Prod.ext ((hσ z).trans hz) ((hτ z).trans hz)

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def hits {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (A.filter (fun x => π x.1 = x.2)).card

def q73 {n : ℕ} (A : Board n) (i : Fin n) := (univ.filter fun j => (i,j) ∈ A).card
def q7 {n : ℕ} (A : Board n) (j : Fin n) := (univ.filter fun i => (i,j) ∈ A).card
def q47 {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) := univ.filter fun i => (i,π i) ∈ A

@[simp] theorem mem_hitRows {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ q47 A π ↔ (i,π i) ∈ A := by simp [q47]

theorem q48 {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) :
    (q47 A π).card = hits A π := by
  classical
  have he : (q47 A π).image (fun i => (i,π i)) = A.filter (fun x => π x.1 = x.2) := by
    ext ⟨i,j⟩
    simp [q47]
    aesop
  rw [hits, ← he, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

def q77 {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  univ.filter fun j => (j,π j) ∉ A ∧ (i,π j) ∉ A ∧ (j,π i) ∉ A

theorem q78 {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    n - (q73 A i + q7 A (π i)) - hits A π ≤ (q77 A π i).card := by
  classical
  let R := univ.filter (fun j => (i,π j) ∈ A)
  let C := univ.filter (fun j => (j,π i) ∈ A)
  have im : R.image π = univ.filter (fun j => (i,j) ∈ A) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      simpa [R] using hk
    · intro hj
      exact mem_image.mpr ⟨π.symm j,by simpa [R] using hj, by simp⟩
  have r : R.card = q73 A i := by rw [q73, ←im, card_image_of_injective _ π.injective]
  have incl : (univ : Finset (Fin n)) ⊆ (q77 A π i ∪ q47 A π) ∪ (R ∪ C) := by
    intro j _
    simp [q77,q47,R,C]
    tauto
  have b := (card_le_card incl).trans (card_union_le ..)
  have c := card_union_le (q77 A π i) (q47 A π)
  have d := card_union_le R C
  rw [card_univ,Fintype.card_fin] at b
  change _ ≤ R.card + q7 A (π i) at d
  rw [q48] at c
  omega

def switch {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) := (Equiv.swap i j).trans π

theorem q89 {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ q47 A π) (hj : j ∈ q77 A π i) :
    q47 A (switch π i j) = (q47 A π).erase i := by
  have hi' : (i,π i) ∈ A := (mem_filter.mp hi).2
  obtain ⟨hj0,hj1,hj2⟩ := (mem_filter.mp hj).2
  apply Finset.ext
  intro k
  rw [mem_erase, mem_hitRows, mem_hitRows]
  change (k,π ((Equiv.swap i j) k)) ∈ A ↔ k ≠ i ∧ (k,π k) ∈ A
  by_cases hki : k = i
  · subst k
    simp [hj1]
  by_cases hkj : k = j
  · subst k
    simp [hj2,hj0]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj,hki]

def q63 {n : ℕ} (A : Board n) (s : ℕ) := univ.filter (fun π => hits A π = s)

def q69 {n : ℕ} (A : Board n) (s L : ℕ) := (q63 A s).filter
  (fun π => ∀ i ∈ q47 A π, q73 A i + q7 A (π i) ≤ L)


abbrev q1 (n : ℕ) := (_ : Equiv.Perm (Fin n)) × (_ : Fin n) × Fin n

def q27 {n : ℕ} (x : q1 n) : Equiv.Perm (Fin n) × (Fin n × Fin n) :=
  (switch x.1 x.2.1 x.2.2, x.2.1, x.1 x.2.1)

theorem q28 (n : ℕ) : Function.Injective (@q27 n) := by
  let recover : Equiv.Perm (Fin n) × (Fin n × Fin n) → q1 n := fun x =>
    let j := x.1.symm x.2.2
    ⟨switch x.1 x.2.1 j, x.2.1, j⟩
  apply Function.LeftInverse.injective (g:=recover)
  rintro ⟨π,i,j⟩
  have inv : (switch π i j).symm (π i) = j := by
    apply (switch π i j).injective
    simp [switch]
  have back : switch (switch π i j) i j = π := by ext k; simp [switch]
  simp only [q27,recover,inv,back]

theorem q29 {n : ℕ} (A : Board n) (s L : ℕ) :
    (q69 A (s+1) L).card * ((s+1)*(n-L-(s+1))) ≤
      (q63 A s).card * A.card := by
  classical
  let F := (q69 A (s+1) L).sigma fun π =>
    (q47 A π).sigma (q77 A π)
  have fs : F.card ≤ ((q63 A s) ×ˢ A).card := by
    apply card_le_card_of_injOn q27 _ (q28 n).injOn
    rintro ⟨π,i,j⟩ hf
    obtain ⟨hπ,hij⟩ := mem_sigma.mp hf
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨hp,_⟩ := mem_filter.mp hπ
    have hπs : hits A π=s+1 := (mem_filter.mp hp).2
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hi).2⟩
    change hits A (switch π i j)=s
    rw [←q48, q89 A π i j hi hj]
    have one := card_erase_add_one hi
    change ((q47 A π).erase i).card+1 = (q47 A π).card at one
    rw [q48,hπs] at one
    change ((q47 A π).erase i).card=s
    omega
  rw [card_product] at fs
  apply le_trans _ fs
  simp only [F,card_sigma]
  calc
    _ = ∑ _π ∈ q69 A (s+1) L, (s+1)*(n-L-(s+1)) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro π hπ
      have hπs : hits A π = s+1 := (mem_filter.mp (mem_filter.mp hπ).1).2
      have hp : (q47 A π).card=s+1 := (q48 A π).trans hπs
      calc
        _ = ∑ _i ∈ q47 A π, (n-L-(s+1)) := by simp [hp]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have line := (mem_filter.mp hπ).2 i hi
          have lo := q78 A π i
          omega

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def q13 {n : ℕ} (A : Board n) : ℕ := ∑ i : Fin n, (q73 A i)^2
def q66 {n : ℕ} (A : Board n) : ℕ := q13 A + q13 (q94 A)

@[simp] theorem transpose_mem {n : ℕ} (A : Board n) (u v : Fin n) :
    (u,v) ∈ q94 A ↔ (v,u) ∈ A := by
  simp only [q94,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨x,y⟩,hm,he⟩
    have hy : y=u := congrArg Prod.fst he
    have hx : x=v := congrArg Prod.snd he
    simpa [hx,hy] using hm
  · intro h; exact ⟨(v,u),h,rfl⟩

@[simp] theorem transpose_twice {n : ℕ} (A : Board n) :
    q94 (q94 A)= A := by ext ⟨u,v⟩; simp

@[simp] theorem row_transpose {n : ℕ} (A : Board n) (i : Fin n) :
    q73 (q94 A) i = q7 A i := by simp [q73,q7]

@[simp] theorem transpose_card {n : ℕ} (A : Board n) : (q94 A).card=A.card := by simp [q94]
@[simp] theorem potential_transpose {n : ℕ} (A : Board n) : q66 (q94 A)=q66 A := by simp [q66,add_comm]

theorem q74 {n : ℕ} (A : Board n) (u : Fin n) :
    q73 A u = (A.filter (fun x => x.1=u)).card := by
  let e : Fin n ↪ Fin n × Fin n := ⟨fun j => (u,j), fun _ _ he => congrArg Prod.snd he⟩
  have he : (univ.filter (fun j => (u,j) ∈ A)).map e = A.filter (fun x => x.1=u) := by
    ext ⟨i,j⟩
    simp only [mem_map,mem_filter,mem_univ,true_and]
    change (∃ k, (u,k) ∈ A ∧ (u,k)=(i,j)) ↔ _
    constructor
    · rintro ⟨k,h,hpair⟩
      exact ⟨hpair ▸ h,(congrArg Prod.fst hpair).symm⟩
    · rintro ⟨h,rfl⟩; exact ⟨j,h,rfl⟩
  rw [←he,card_map,q73]

theorem q88 {n : ℕ} (A : Board n) : ∑ i, q73 A i = A.card := by
  simp_rw [q74]
  exact (card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=A) (t:=univ) (by simp)).symm

theorem q15 {n : ℕ} (A : Board n) : q13 A ≤ n*A.card := by
  rw [←q88,Finset.mul_sum,q13]
  apply sum_le_sum
  intro i _
  have hr : q73 A i ≤ n := by simpa [q73] using (card_filter_le univ (fun y : Fin n => (i,y) ∈ A))
  simpa [sq] using Nat.mul_le_mul_right (q73 A i) hr

theorem q67 {n : ℕ} (A : Board n) (ha : A.card ≤ n) : q66 A ≤ 2*n^2 := by
  have h := q15 A
  have ht := q15 (q94 A)
  rw [transpose_card] at ht
  unfold q66
  nlinarith [Nat.mul_le_mul_left n ha]

theorem q80 {n : ℕ} (A : Board n) (h : ∀ u, q73 A u ≤ 1) :
    Function.Injective (fun x : ↥A => x.val.1) := by
  rintro ⟨⟨i,j⟩,h₁⟩ ⟨⟨k,l⟩,h₂⟩ eq
  change i=k at eq
  subst k
  have e := card_le_one.mp (h i) j (by simpa [q73] using h₁) l (by simpa [q73] using h₂)
  subst l; rfl

theorem q79 {n : ℕ} (A : Board n) (h : ∀ u, q7 A u ≤ 1) :
    Function.Injective (fun x : ↥A => x.val.2) := by
  rintro ⟨⟨i,j⟩,h₁⟩ ⟨⟨k,l⟩,h₂⟩ eq
  change j=l at eq
  subst l
  have e := card_le_one.mp (h j) i (by simpa [q7] using h₁) k (by simpa [q7] using h₂)
  subst k; rfl


theorem q76 {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) (x : Fin n) :
    q73 (insert (u,c) A) x = q73 A x + if x=u then 1 else 0 := by
  rw [q74,q74,filter_insert]
  by_cases eq : x=u
  · subst x; simp [h]
  · simp [eq,Ne.symm eq]

theorem q14 {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) :
    q13 (insert (u,c) A) = q13 A + (2*q73 A u+1) := by
  unfold q13
  simp_rw [q76 A h]
  have f (x : Fin n) : (q73 A x + if x=u then 1 else 0)^2 =
      (q73 A x)^2 + if x=u then 2*q73 A u+1 else 0 := by
    by_cases he : x=u
    · subst x; simp; ring
    · simp [he]
  simp_rw [f]
  simp [sum_add_distrib]

@[simp] theorem transpose_insert {n : ℕ} (A : Board n) (u c : Fin n) :
    q94 (insert (u,c) A) = insert (c,u) (q94 A) := by
  ext ⟨i,j⟩
  simp [Prod.ext_iff,and_comm]

theorem q68 {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) :
    q66 (insert (u,c) A) =
      q66 A + (2*q73 A u+1) + (2*q7 A c+1) := by
  simp only [q66,transpose_insert,q14 A h,
    q14 (q94 A) (by simpa using h : (c,u) ∉ q94 A),row_transpose]
  omega

theorem q84 {n : ℕ} (A : Board n) {u v c : Fin n}
    (hm : (u,c) ∈ A) (hv : ∀ j, (v,j) ∉ A) :
    (q82 A u v c).card = A.card ∧
      q66 (q82 A u v c) + 2*(q73 A u-1) = q66 A := by
  let U := A.erase (u,c)
  have hu : (u,c) ∉ U := notMem_erase _ _
  have hsub : U ⊆ A := erase_subset _ _
  have hv' : (v,c) ∉ U := fun h => hv c (hsub h)
  have hz : q73 U v = 0 := by
    simp [q73,Finset.filter_eq_empty_iff]
    exact fun {j} h => hv j (hsub h)
  have hold : insert (u,c) U = A := insert_erase hm
  change (insert (v,c) U).card = A.card ∧ q66 (insert (v,c) U)+_ = _
  constructor
  · rw [←hold,card_insert_of_notMem hu,card_insert_of_notMem hv']
  · rw [←hold,q68 U hv',q68 U hu,q76 U hu,hz]
    simp
    omega


theorem q12 {n : ℕ} (A : Board n) (ha : A.card ≤ n) (u : Fin n)
    (hu : 2 ≤ q73 A u) :
    ∃ v c : Fin n, (u,c) ∈ A ∧ ∀ j, (v,j) ∉ A := by
  have empty : ∃ v : Fin n, q73 A v = 0 := by
    by_contra! h
    have bigger := Finset.sum_lt_sum (s:=(univ : Finset (Fin n)))
      (f:=fun _ => 1) (g:=q73 A) (fun i _ => Nat.one_le_iff_ne_zero.mpr (h i))
      ⟨u,mem_univ _,hu⟩
    simp [q88] at bigger
    omega
  obtain ⟨v,hv⟩ := empty
  have sel : (univ.filter (fun c => (u,c) ∈ A)).Nonempty := card_pos.mp (by change 0 < q73 A u; omega)
  obtain ⟨c,hc⟩ := sel
  refine ⟨v,c,(mem_filter.mp hc).2,?_⟩
  simpa [q73,filter_eq_empty_iff] using hv

/-- Present a board with a collision in coordinates where a largest line is a row. -/
theorem q43 {n : ℕ} (hn : 0 < n) (A : Board n) (ha : A.card ≤ n) (r : ℕ) :
    goodCount n r A = goodCount n r (partialDiagonal n A.card) ∨
    ∃ T : Board n, (T=A ∨ T=q94 A) ∧ ∃ u v c : Fin n,
      (u,c) ∈ T ∧ (∀ j, (v,j) ∉ T) ∧ 2 ≤ q73 T u ∧
      (∀ i, q73 T i ≤ q73 T u) ∧ (∀ j, q7 T j ≤ q73 T u) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,_,eu⟩ := (univ : Finset (Fin n)).exists_mem_eq_sup univ_nonempty (q73 A)
  obtain ⟨w,_,ew⟩ := (univ : Finset (Fin n)).exists_mem_eq_sup univ_nonempty (q7 A)
  have row (i : Fin n) : q73 A i ≤ q73 A u := eu ▸ le_sup (f:=q73 A) (mem_univ i)
  have col (i : Fin n) : q7 A i ≤ q7 A w := ew ▸ le_sup (f:=q7 A) (mem_univ i)
  by_cases hd : q73 A u ≤ 1 ∧ q7 A w ≤ 1
  · left
    obtain ⟨σ,τ,he⟩ := q25 A ha (q80 A (fun i => (row i).trans hd.1))
      (q79 A (fun i => (col i).trans hd.2))
    rw [←he,q44]
  · right
    by_cases h : q7 A w ≤ q73 A u
    · have big : 2 ≤ q73 A u := by omega
      obtain ⟨v,c,hc,hv⟩ := q12 A ha u big
      exact ⟨A,Or.inl rfl,u,v,c,hc,hv,big,row,fun j => (col j).trans h⟩
    · have big : 2 ≤ q73 (q94 A) w := by rw [row_transpose]; omega
      obtain ⟨v,c,hc,hv⟩ := q12 _ (by simpa using ha) w big
      refine ⟨q94 A,Or.inr rfl,w,v,c,hc,hv,big,fun i => by simpa using col i,?_⟩
      intro j
      rw [←row_transpose (q94 A),transpose_twice,row_transpose]
      exact (row j).trans (by omega)

end Harris

namespace Harris
open OMA.S_mo_374584 Finset Filter
open scoped Topology

noncomputable def q4 (n r : ℕ) (A : Board n) : ℝ :=
  (goodCount n r A : ℝ) / n.factorial

theorem q93 (n a r budget : ℕ) (Q : Board n → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (cap : ∀ A, A.card = a → Q A ≤ budget)
    (step : ∀ A, A.card = a →
      q4 n r A ≤ q4 n r (partialDiagonal n a) ∨
      ∃ B, B.card = a ∧ Q B < Q A ∧ q4 n r A ≤
        q4 n r B + c*((Q A:ℝ)-(Q B:ℝ))) :
    maximumTail n a r ≤ q4 n r (partialDiagonal n a) + c*(budget:ℝ) := by
  classical
  have bound (v : ℕ) : ∀ A : Board n, Q A = v → A.card = a →
      q4 n r A ≤ q4 n r (partialDiagonal n a) + c*v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro A hv ha
      rcases step A ha with hend | ⟨B,hB,ltB,hstep⟩
      · exact hend.trans (le_add_of_nonneg_right (by positivity))
      · have hupper := ih (Q B) (ltB.trans_le hv.le) B rfl hB
        rw [hv] at hstep
        linarith
  let F : Board n → ℕ := fun A => if A.card=a then goodCount n r A else 0
  obtain ⟨A,_,hA⟩ := (univ : Finset (Board n)).exists_mem_eq_sup univ_nonempty F
  change ((univ.sup F : ℕ):ℝ) / n.factorial ≤ _
  rw [hA]
  by_cases ha : A.card=a
  · rw [show F A=goodCount n r A by simp [F,ha]]
    apply (bound _ A rfl ha).trans
    have hcap : (Q A:ℝ) ≤ (budget:ℝ) := by exact_mod_cast cap A ha
    gcongr
  · simp only [F,if_neg ha,Nat.cast_zero,zero_div]
    unfold q4
    positivity

theorem q54 {M D : ℕ → ℝ} {L : ℝ}
    (hD : Tendsto D atTop (𝓝 L)) (lower : ∀ n, D n ≤ M n)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M n ≤ D n + ε) :
    Tendsto M atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hD ⊢
  intro ε he
  filter_upwards [hD (ε/2) (half_pos he),upper (ε/2) (half_pos he)] with n hn hu
  rw [Real.dist_eq, abs_lt] at hn ⊢
  constructor <;> linarith [lower n, hn.1, hn.2]

end Harris

open Finset
namespace Harris
open OMA.S_mo_374584

def hit {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :=
  S.filter (fun i => π i = i)

theorem q40 {n : ℕ} (T : Finset (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i ∈ T, π i = i)).card =
      (n-T.card).factorial := by
  classical
  let e := (Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin n => i ∉ T)).trans
    (Equiv.subtypeEquivRight (q := fun π : Equiv.Perm (Fin n) => ∀ i ∈ T, π i = i)
      (by intro π; simp))
  have eq := Fintype.card_congr e
  have comp : (univ.filter (fun x : Fin n => x ∉ T)) = univ \ T := by ext x; simp
  simpa [Fintype.card_perm,Fintype.card_subtype,comp,Finset.card_sdiff_of_subset (Finset.subset_univ T)] using eq.symm

theorem q32 {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (hit S π).card.choose k =
      S.card.choose k * (n-k).factorial := by
  classical
  let R := fun (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) => ∀ i ∈ T, π i = i
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    (s:=univ) (t:=S.powersetCard k)
  have part (π : Equiv.Perm (Fin n)) : (S.powersetCard k).filter (R π) = (hit S π).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,card⟩,hfix⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨sub hi,hfix i hi⟩,card⟩
    · rintro ⟨sub,card⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (sub hi)).1,card⟩,fun i hi => (mem_filter.mp (sub hi)).2⟩
  change (∑ π : Equiv.Perm (Fin n), ((S.powersetCard k).filter (R π)).card) =
    ∑ T ∈ S.powersetCard k, (univ.filter (fun π => R π T)).card at h
  simp_rw [part,card_powersetCard] at h
  rw [h]
  calc
    _ = ∑ _T ∈ S.powersetCard k, (n-k).factorial := by
      apply sum_congr rfl
      intro T hT
      simpa [R, (mem_powersetCard.mp hT).2] using q40 T
    _ = _ := by simp

def q51 (n a : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val<a)

theorem q52 {n a : ℕ} (ha : a ≤ n) : (q51 n a).card = a := by
  classical
  let f : Fin a ↪ Fin n := Fin.castLEEmb ha
  have e : q51 n a = univ.map f := by
    ext x
    simp only [q51,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.isLt
  simp [e]

theorem q22 (n a : ℕ) (π : Equiv.Perm (Fin n)) :
    ((partialDiagonal n a).filter fun x => π x.1 = x.2).card = (hit (q51 n a) π).card := by
  let f : Fin n ↪ Fin n × Fin n := ⟨fun i => (i,i),fun _ _ h => (Prod.mk.inj h).1⟩
  have e : (partialDiagonal n a).filter (fun x => π x.1 = x.2) = (hit (q51 n a) π).map f := by
    ext ⟨i,j⟩
    simp only [partialDiagonal,q51,hit,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨⟨rfl,hi⟩,hp⟩
      exact ⟨i,⟨hi,hp⟩,rfl⟩
    · rintro ⟨k,⟨hk,hp⟩,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨rfl,hk⟩,hp⟩
  simp [e]

end Harris

open Finset
namespace Harris

theorem q50 (x j n : ℕ) (hx : x ≤ n) :
    (if x=j then (1:ℝ) else 0) =
      ∑ k ∈ range (n+1), (-1:ℝ)^k * ((j+k).choose j : ℝ) * (x.choose (j+k) : ℝ) := by
  have chooseprod (k : ℕ) :
      ((j+k).choose j : ℝ) * (x.choose (j+k) : ℝ) = (x.choose j : ℝ) * ((x-j).choose k : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.choose_mul (n:=x) (k:=j+k) (s:=j) (by omega) :
      (j+k).choose j * x.choose (j+k) = x.choose j * (x-j).choose k)
  trans (x.choose j : ℝ) * ∑ k ∈ range (x-j+1), (-1:ℝ)^k * ((x-j).choose k : ℝ)
  · have ident : (∑ k ∈ range (x-j+1), (-1:ℝ)^k * ((x-j).choose k : ℝ)) = if x-j=0 then 1 else 0 := by
      exact_mod_cast (Int.alternating_sum_range_choose (n:=x-j))
    rw [ident]
    rcases lt_trichotomy x j with h|rfl|h
    · simp [Nat.choose_eq_zero_of_lt h,ne_of_lt h]
    · simp
    · simp [ne_of_gt h,show x-j≠0 by omega]
  · rw [mul_sum]
    have extend : range (x-j+1) ⊆ range (n+1) := range_mono (by omega)
    calc
      _ = ∑ k ∈ range (n+1), (x.choose j : ℝ) * ((-1:ℝ)^k * ((x-j).choose k : ℝ)) := by
        apply sum_subset extend
        intro k _ hi
        have hk : x-j < k := by simpa using hi
        simp [Nat.choose_eq_zero_of_lt hk]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        rw [mul_assoc,chooseprod]
        ring

def q62 {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :=
  (univ.filter (fun π : Equiv.Perm (Fin n) => (hit S π).card=j)).card

theorem q65 {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (q62 S j : ℝ) =
      ∑ k ∈ range (n+1), (-1:ℝ)^k * ((j+k).choose j : ℝ) * (S.card.choose (j+k) : ℝ) *
        ((n-(j+k)).factorial : ℝ) := by
  classical
  calc
    _ = ∑ π : Equiv.Perm (Fin n), if (hit S π).card=j then (1:ℝ) else 0 := by
      simp [q62,Finset.sum_boole]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ k ∈ range (n+1),
        (-1:ℝ)^k * ((j+k).choose j : ℝ) * ((hit S π).card.choose (j+k) : ℝ) := by
      apply sum_congr rfl
      intro π _
      apply q50
      simpa using (hit S π).card_le_univ
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      have h : (∑ π : Equiv.Perm (Fin n), ((hit S π).card.choose (j+k) : ℝ)) =
          (S.card.choose (j+k) : ℝ) * ((n-(j+k)).factorial : ℝ) := by
        exact_mod_cast q32 S (j+k)
      rw [h]
      ring

end Harris

open Finset
namespace Harris
open OMA.S_mo_374584

theorem q91 {n : ℕ} (S : Finset (Fin n)) (r : ℕ) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => r ≤ (hit S π).card)).card +
      ∑ j ∈ range r, q62 S j = n.factorial := by
  classical
  induction r with
  | zero => simp [Fintype.card_perm]
  | succ r ih =>
    rw [sum_range_succ]
    have eq := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Equiv.Perm (Fin n))).filter (fun π => r ≤ (hit S π).card))
      (fun π => r+1 ≤ (hit S π).card)
    have fst : ∀ π : Equiv.Perm (Fin n),
        (r ≤ (hit S π).card ∧ r+1 ≤ (hit S π).card) ↔ r+1 ≤ (hit S π).card := by
      intro π; omega
    have snd : ∀ π : Equiv.Perm (Fin n),
        (r ≤ (hit S π).card ∧ ¬r+1 ≤ (hit S π).card) ↔ (hit S π).card = r := by
      intro π; omega
    simp only [filter_filter, fst, snd] at eq
    simp only [q62] at *
    omega

theorem q21 (n a r : ℕ) :
    goodCount n r (partialDiagonal n a) + ∑ j ∈ range r, q62 (q51 n a) j =
      n.factorial := by
  simpa [goodCount,q22] using q91 (q51 n a) r

theorem q23 (n a r : ℕ) (ha : a ≤ n) :
    (goodCount n r (partialDiagonal n a) : ℝ)/n.factorial ≤ maximumTail n a r := by
  have card : (partialDiagonal n a).card = a := by
    have eq := q22 n a (Equiv.refl _)
    have f : ((partialDiagonal n a).filter (fun x => x.1=x.2)) = partialDiagonal n a := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact (Finset.mem_filter.mp hx).2.1
    change ((partialDiagonal n a).filter (fun x => x.1=x.2)).card = _ at eq
    rw [f] at eq
    simpa [hit,q52 ha] using eq
  unfold maximumTail
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by simpa [card] using (Finset.le_sup (s := (univ : Finset (Board n)))
    (f:=fun A => if A.card=a then goodCount n r A else 0) (mem_univ (partialDiagonal n a))) :
    goodCount n r (partialDiagonal n a) ≤ _)
end Harris

open Filter
open scoped Topology BigOperators

namespace Harris

noncomputable def q17 (n a j k : ℕ) : ℝ :=
  (-1:ℝ)^k * ((j+k).choose j : ℝ) * (a.choose (j+k) : ℝ) *
    ((n-(j+k)).factorial : ℝ) / (n.factorial:ℝ)

theorem q20 (n a j k : ℕ) (ha : a ≤ n) :
    q17 n a j k = (-1:ℝ)^k / ((j.factorial:ℝ)*k.factorial) *
      ((a.descFactorial (j+k) : ℝ) / (n.descFactorial (j+k) : ℝ)) := by
  by_cases h : j+k ≤ n
  · have h₁ := Nat.choose_mul_factorial_mul_factorial h
    have h₂ := Nat.add_choose_mul_factorial_mul_factorial j k
    have e₁ : (n.choose (j+k):ℝ) * (j+k).factorial * (n-(j+k)).factorial = n.factorial := by exact_mod_cast h₁
    have e₂ : ((j+k).choose j:ℝ) * j.factorial * k.factorial = (j+k).factorial := by rw [Nat.choose_symm_add]; exact_mod_cast h₂
    have pos : 0 < (n.choose (j+k):ℝ) := by exact_mod_cast Nat.choose_pos h
    simp only [q17,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp
    rw [← e₁, ← e₂]
    ring
  · have ha' : a < j+k := by omega
    simp [q17, Nat.choose_eq_zero_of_lt ha', Nat.descFactorial_eq_zero_iff_lt.mpr ha']

theorem q18 (n a j k : ℕ) (ha : a ≤ n) :
    ‖q17 n a j k‖ ≤ 1 / (k.factorial:ℝ) := by
  rw [q20 _ _ _ _ ha, Real.norm_eq_abs, abs_mul,abs_div,abs_pow]
  have h : (a.descFactorial (j+k) : ℝ) / n.descFactorial (j+k) ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Nat.descFactorial_le (j+k) ha
  rw [abs_of_nonneg (a := (a.descFactorial (j+k):ℝ)/n.descFactorial (j+k)) (by positivity)]
  simp only [abs_neg,abs_one,one_pow,abs_of_nonneg (a:= (j.factorial:ℝ)*k.factorial) (by positivity)]
  calc
    _ ≤ 1 / ((j.factorial:ℝ)*k.factorial) * 1 := by gcongr
    _ ≤ _ := by
      rw [mul_one]
      apply one_div_le_one_div_of_le (by positivity)
      have hfac : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      nlinarith [show (0:ℝ) ≤ k.factorial by positivity]

theorem q42 (α : ℝ) (hα : 0 ≤ α) (t : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊ - t : ℕ):ℝ) / n) atTop (𝓝 α) := by
  have lo : Tendsto (fun n:ℕ => α - (((t:ℝ)+1) / n)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x:=α)).sub (tendsto_const_div_atTop_nhds_zero_nat ((t:ℝ)+1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hf := Nat.lt_floor_add_one (α*(n:ℝ))
    have hsub : (⌊α*(n:ℝ)⌋₊ : ℝ) ≤ ((⌊α*n⌋₊-t : ℕ):ℝ) + t := by
      exact_mod_cast (show ⌊α*(n:ℝ)⌋₊ ≤ (⌊α*n⌋₊-t)+t by omega)
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    exact (show ((⌊α*(n:ℝ)⌋₊-t:ℕ):ℝ) ≤ ⌊α*(n:ℝ)⌋₊ by exact_mod_cast Nat.sub_le _ _).trans
      (Nat.floor_le (mul_nonneg hα hn'.le))

theorem q41 (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊.descFactorial m : ℕ):ℝ) / (n:ℝ)^m) atTop (𝓝 (α^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Nat.descFactorial_succ,Nat.cast_mul, pow_succ,div_mul_div_comm,mul_comm]
      using (q42 α hα m).mul ih

theorem q33 (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊.descFactorial m : ℕ):ℝ) / (n.descFactorial m:ℝ)) atTop (𝓝 (α^m)) := by
  have std : Tendsto (fun n : ℕ => (n.descFactorial m:ℝ)/(n:ℝ)^m) atTop (𝓝 1) := by
    simpa using q41 1 (by norm_num) m
  have q := (q41 α hα m).div std one_ne_zero
  rw [div_one] at q
  apply q.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ)^m ≠ 0) _ _

theorem q19 (α : ℝ) (hα : α ∈ Set.Icc 0 1) (j : ℕ) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, q17 n ⌊α*n⌋₊ j k) atTop
      (𝓝 (Real.exp (-α) * (α^j / (j.factorial:ℝ)))) := by
  have size (n : ℕ) : ⌊α*(n:ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith [hα.2,show (0:ℝ) ≤ n by positivity, mul_le_mul_of_nonneg_right hα.2 (show (0:ℝ) ≤ n by positivity)])
  have pt (k : ℕ) : Tendsto (fun n : ℕ => q17 n ⌊α*n⌋₊ j k) atTop
      (𝓝 (((-α)^k / (k.factorial:ℝ)) * (α^j / (j.factorial:ℝ)))) := by
    simp_rw [fun n => q20 n _ j k (size n)]
    convert (q33 α hα.1 (j+k)).const_mul ((-1:ℝ)^k / ((j.factorial:ℝ)*k.factorial)) using 2
    rw [pow_add, show -α = (-1)*α by ring,mul_pow]
    ring
  have sm : Summable (fun k:ℕ => 1/(k.factorial:ℝ)) := by simpa using Real.summable_pow_div_factorial (1:ℝ)
  have T := tendsto_tsum_of_dominated_convergence sm pt (Eventually.of_forall fun n k => q18 _ _ _ _ (size n))
  have expS : HasSum (fun k:ℕ => (-α)^k / (k.factorial:ℝ)) (Real.exp (-α)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-α)
  rwa [(expS.mul_right (α^j/(j.factorial:ℝ))).tsum_eq] at T

end Harris

open Finset Filter
open scoped Topology
namespace Harris
open OMA.S_mo_374584

theorem q64 (n a j : ℕ) (ha : a ≤ n) :
    (q62 (q51 n a) j : ℝ) / n.factorial = ∑' k : ℕ, q17 n a j k := by
  rw [tsum_eq_sum (s := range (n+1))]
  · rw [q65,q52 ha,Finset.sum_div]
    rfl
  · intro k hk
    have h : a<j+k := by simp at hk; omega
    simp [q17,Nat.choose_eq_zero_of_lt h]

theorem q24 (α : ℝ) (ha : α ∈ Set.Icc 0 1) (r : ℕ) :
    Tendsto (fun n : ℕ => (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (poissonTail α r)) := by
  have bound (n : ℕ) : ⌊α * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right ha.2 (n.cast_nonneg (α:=ℝ))
  have h (j : ℕ) : Tendsto
      (fun n : ℕ => (q62 (q51 n ⌊α*n⌋₊) j : ℝ)/n.factorial) atTop
      (𝓝 (Real.exp (-α) * (α^j/(j.factorial:ℝ)))) := by
    simpa only [q64 _ _ _ (bound _)] using q19 α ha j
  have total := tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ)) |>.sub
    (tendsto_finsetSum (range r) (fun j _ => h j))
  have e (n : ℕ) :
      (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) / n.factorial =
        1 - ∑ j ∈ range r, (q62 (q51 n ⌊α*n⌋₊) j : ℝ)/n.factorial := by
    rw [← Finset.sum_div]
    have eq : (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) +
        ∑ j ∈ range r, (q62 (q51 n ⌊α*n⌋₊) j : ℝ) = n.factorial := by
      exact_mod_cast q21 n ⌊α*n⌋₊ r
    field_simp
    linarith
  simpa only [e,poissonTail,Finset.mul_sum] using total

end Harris

namespace Harris
open Filter Finset OMA.S_mo_374584
open scoped Topology

theorem q38 {N a s : ℕ} (ha : a ≤ N+2) (e : ℝ) (he : 0 ≤ e)
    (move : ∀ (T : Board (N+2)) (u v c : Fin (N+2)),
      T.card ≤ N+2 → (u,c) ∈ T → (∀ j, (v,j) ∉ T) →
      (∀ i, q73 T i ≤ q73 T u) → (∀ j, q7 T j ≤ q73 T u) →
      q4 (N+2) (s+2) T ≤ q4 (N+2) (s+2) (q82 T u v c) +
        e / (((N+2:ℕ):ℝ)*(N+1)) * ((q73 T u-1 : ℕ):ℝ)) :
    maximumTail (N+2) a (s+2) ≤ q4 (N+2) (s+2) (partialDiagonal (N+2) a) + 4*e := by
  let k := N+2
  let cost : ℝ := e/((k:ℝ)*(N+1))
  have costpos : 0 ≤ cost := by dsimp [cost]; positivity
  apply le_trans (q93 k a (s+2) (2*k^2) q66 cost costpos
    (fun A hA => q67 A (hA ▸ ha)) ?_)
  · apply add_le_add_right
    dsimp [cost,k]
    push_cast
    field_simp
    nlinarith [mul_nonneg he (show (0:ℝ) ≤ N by positivity),mul_nonneg he (sq_nonneg (N:ℝ))]
  · intro A hA
    have cardA : A.card ≤ k := hA ▸ ha
    rcases q43 (show 0<k by dsimp [k]; omega) A cardA (s+2) with eq | ⟨T,hT,u,v,c,hm,hv,big,hr,hc⟩
    · left; unfold q4; rw [eq,hA]
    · right
      have cardT : T.card=A.card := by rcases hT with rfl|rfl <;> simp
      have pT : q66 T=q66 A := by rcases hT with rfl|rfl <;> simp
      have tT : q4 k (s+2) T=q4 k (s+2) A := by
        rcases hT with rfl|rfl <;> simp [q4,q45]
      have g := q84 T hm hv
      have hstep := move T u v c (cardT ▸ cardA) hm hv hr hc
      have pdrop : q66 (q82 T u v c) + 2*(q73 T u-1) = q66 A := g.2.trans pT
      refine ⟨q82 T u v c,g.1.trans (cardT.trans hA),by omega,?_⟩
      rw [←tT]
      apply hstep.trans
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ costpos
      rw [le_sub_iff_add_le]
      exact_mod_cast (show q73 T u-1+q66 (q82 T u v c) ≤ q66 A by omega)

theorem q8
    (moves : ∀ (s : ℕ) (e : ℝ), 0 < e → ∀ᶠ N : ℕ in atTop,
      ∀ (T : Board (N+2)) (u v c : Fin (N+2)),
      T.card ≤ N+2 → (u,c) ∈ T → (∀ j, (v,j) ∉ T) →
      (∀ i, q73 T i ≤ q73 T u) → (∀ j, q7 T j ≤ q73 T u) →
      q4 (N+2) (s+2) T ≤ q4 (N+2) (s+2) (q82 T u v c) +
        e / (((N+2:ℕ):ℝ)*(N+1)) * ((q73 T u-1:ℕ):ℝ)) :
    ∀ α : ℝ, α ∈ Set.Icc 0 1 → ∀ r : ℕ, 2 ≤ r →
      Tendsto (fun n : ℕ => maximumTail n ⌊α*n⌋₊ r) atTop (𝓝 (poissonTail α r)) ∧
      Tendsto (fun n : ℕ => q4 n r (partialDiagonal n ⌊α*n⌋₊)) atTop (𝓝 (poissonTail α r)) := by
  intro α hα r hr
  have hsize (n : ℕ) : ⌊α*(n:ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hα.2 (show (0:ℝ) ≤ n by positivity))
  obtain ⟨s,rfl⟩ : ∃ s, r=s+2 := ⟨r-2,by omega⟩
  have hd := q24 α hα (s+2)
  refine ⟨q54 hd (fun n => q23 n _ _ (hsize n)) ?_,hd⟩
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (moves s (ε/4) (by positivity))
  refine eventually_atTop.mpr ⟨N₀+2,?_⟩
  intro n hn
  obtain ⟨N,rfl⟩ : ∃ N, n=N+2 := ⟨n-2,by omega⟩
  have h := q38 (s:=s) (hsize (N+2)) (ε/4) (by positivity) (hN₀ N (by omega))
  simpa [show 4*(ε/4)=ε by ring,q4] using h

end Harris

namespace Harris
open Finset OMA.S_mo_374584

theorem q5 {n : ℕ} (i j : Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i=j)).card = (n-1).factorial := by
  classical
  have q := q40 ({i} : Finset (Fin n))
  simp only [card_singleton, mem_singleton, forall_eq] at q
  rw [←q]
  let f := fun π : Equiv.Perm (Fin n) => π.trans (Equiv.swap i j)
  apply card_nbij' f f
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _, by simp [f,(mem_filter.mp hπ).2]⟩
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _, by simp [f,(mem_filter.mp hπ).2]⟩
  · intro π _
    ext x
    simp [f]
  · intro π _
    ext x
    simp [f]

theorem q16 {n : ℕ} (A : Board n) :
    (∑ i, q73 A i) = A.card ∧ (∑ j, q7 A j) = A.card := by
  classical
  constructor
  · rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (s:=A) (by simp)]
    apply sum_congr rfl
    intro i _
    apply card_nbij' (fun j => (i,j)) Prod.snd
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
    · rintro ⟨x,y⟩ h
      have hin : (x,y) ∈ A := (mem_filter.mp h).1
      have eq : x=i := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [← eq] using hin⟩
    · intro j _; rfl
    · rintro ⟨x,y⟩ h
      exact Prod.ext (mem_filter.mp h).2.symm rfl
  · rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (s:=A) (by simp)]
    apply sum_congr rfl
    intro j _
    apply card_nbij' (fun i => (i,j)) Prod.fst
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩
    · rintro ⟨x,y⟩ h
      have hin : (x,y) ∈ A := (mem_filter.mp h).1
      have eq : y=j := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [← eq] using hin⟩
    · intro i _; rfl
    · rintro ⟨x,y⟩ h
      exact Prod.ext rfl (mem_filter.mp h).2.symm

theorem q46 {n : ℕ} (f : Fin n → ℕ) (h : ℕ) :
    (univ.filter (fun i => h < f i)).card ≤ (∑ i, f i)/(h+1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ = ∑ _i ∈ univ.filter (fun i => h < f i), (h+1) := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => h < f i), f i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem q30 {n : ℕ} (A : Board n) (s D h : ℕ)
    (hr : ∀ i, q73 A i ≤ D) (hc : ∀ j, q7 A j ≤ D) :
    (q63 A s).card ≤ (q69 A s (D+h)).card +
      (A.card/(h+1))^2 * (n-1).factorial := by
  classical
  let R := univ.filter (fun i => h < q73 A i)
  let C := univ.filter (fun j => h < q7 A j)
  let E := (R ×ˢ C).biUnion (fun x => univ.filter (fun π : Equiv.Perm (Fin n) => π x.1=x.2))
  have cover : q63 A s ⊆ q69 A s (D+h) ∪ E := by
    intro π hp
    by_cases ok : ∀ i ∈ q47 A π, q73 A i + q7 A (π i) ≤ D+h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,ok⟩)
    · push Not at ok
      obtain ⟨i,_,hbig⟩ := ok
      have r := hr i
      have c := hc (π i)
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨(i,π i),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,show h < q73 A i by omega⟩,
        mem_filter.mpr ⟨mem_univ _,show h < q7 A (π i) by omega⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have er : R.card ≤ A.card/(h+1) := by simpa [(q16 A).1,R] using q46 (q73 A) h
  have ec : C.card ≤ A.card/(h+1) := by simpa [(q16 A).2,C] using q46 (q7 A) h
  have e : E.card ≤ (A.card/(h+1))^2 * (n-1).factorial := by
    calc
      _ ≤ _ := card_biUnion_le ..
      _ = (R.card*C.card)*(n-1).factorial := by simp [q5,card_product]
      _ ≤ _ := by rw [sq]; gcongr
  have join := (card_le_card cover).trans (card_union_le ..)
  omega

theorem q53 {n : ℕ} (A : Board n) (s : ℕ) :
    s * (q63 A s).card ≤ A.card * (n-1).factorial := by
  classical
  let R := fun (π : Equiv.Perm (Fin n)) (x : Fin n × Fin n) => π x.1 = x.2
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s:=univ) (t:=A)
  change (∑ π : Equiv.Perm (Fin n), hits A π) =
    ∑ x ∈ A, (univ.filter fun π : Equiv.Perm (Fin n) => π x.1=x.2).card at h
  simp_rw [q5] at h
  simp only [sum_const,nsmul_eq_mul] at h
  calc
    _ = ∑ _π ∈ q63 A s, s := by simp [Nat.mul_comm]
    _ = ∑ π ∈ q63 A s, hits A π := sum_congr rfl (fun _ hp => (mem_filter.mp hp).2.symm)
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans h.le


theorem q2 {n : ℕ} (A : Board n) (s D h : ℕ)
    (hb : A.card + D ≤ n+2)
    (hr : ∀ i, q73 A i ≤ D) (hc : ∀ j, q7 A j ≤ D) :
    (q63 A (s+1)).card ≤ (q63 A s).card +
      ((A.card/(h+1))^2 + (h+s+3)) * (n-1).factorial := by
  let t := n-(D+h)-(s+1)
  let G := (q69 A (s+1) (D+h)).card
  let P := (q63 A (s+1)).card
  let Q := (q63 A s).card
  let E := (A.card/(h+1))^2
  let f := (n-1).factorial
  let c := h+s+3
  have exc : P ≤ G+E*f := q30 A (s+1) D h hr hc
  have sw : G*((s+1)*t) ≤ Q*A.card := q29 A s (D+h)
  have gm : G ≤ P := card_le_card (filter_subset ..)
  have mom : (s+1)*P ≤ A.card*f := q53 A (s+1)
  change P ≤ Q+(E+c)*f
  rcases Nat.eq_zero_or_pos A.card with empty | pos
  · rw [empty,zero_mul] at mom
    have : P=0 := by simpa [Nat.mul_eq_zero] using mom
    simp [this]
  have total : A.card ≤ (s+1)*t + (s+1)*c := by
    have one : A.card ≤ t+c := by dsimp [t,c]; omega
    calc
      _ ≤ t+c := one
      _ ≤ (s+1)*(t+c) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := Nat.mul_add ..
  have gmom : (s+1)*G ≤ A.card*f := (Nat.mul_le_mul_left _ gm).trans mom
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ A.card * (G+E*f) := Nat.mul_le_mul_left _ exc
    _ = G*A.card + A.card*(E*f) := by ring
    _ ≤ G*((s+1)*t + (s+1)*c) + A.card*(E*f) := by gcongr
    _ = G*((s+1)*t) + c*((s+1)*G) + A.card*(E*f) := by ring
    _ ≤ Q*A.card + c*(A.card*f) + A.card*(E*f) := by gcongr
    _ = _ := by ring

end Harris

namespace Harris
open Finset Filter OMA.S_mo_374584
open scoped Topology

theorem q3 (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Board n) (D : ℕ),
      A.card+D ≤ n+2 → (∀ u, q73 A u ≤ D) → (∀ v, q7 A v ≤ D) →
      ((q63 A (s+1)).card : ℝ) ≤ ((q63 A s).card : ℝ) + ε * (n.factorial:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hmR : (0:ℝ) < m := lt_trans (by positivity) hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have mh := (div_lt_iff₀ hε).mp hm
  have inv : 1/(m:ℝ) ≤ ε/2 := (div_le_iff₀ hmR).mpr (by nlinarith)
  let K := (2*m)^2+s+3
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)).eventually_lt_const (half_pos hε)
  filter_upwards [lim, eventually_ge_atTop 2] with n hlim hn A D hc hr hv
  let h := n/m
  have hu : n < (h+1)*m := (Nat.div_lt_iff_lt_mul hmN).mp (Nat.lt_succ_self _)
  have cnt : A.card/(h+1) ≤ 2*m := by
    have ha : A.card < (2*m+1)*(h+1) := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ha)
  have c := q2 A s D h hc hr hv
  have budget : (A.card/(h+1))^2+(h+s+3) ≤ K+h := by
    dsimp [K]
    have := Nat.pow_le_pow_left cnt 2
    omega
  have cc : ((q63 A (s+1)).card:ℝ) ≤ (q63 A s).card +
        ((K:ℝ)+(h:ℝ))*((n-1).factorial:ℝ) := by
    exact_mod_cast c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ budget) _)
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (h:ℝ) ≤ (n:ℝ)/m := Nat.cast_div_le
  have kb : (K:ℝ) ≤ (ε/2)*n := ((div_lt_iff₀ npos).mp hlim).le
  have hb : (h:ℝ) ≤ (ε/2)*n := by
    calc
      _ ≤ (n:ℝ)*(1/(m:ℝ)) := by simpa [div_eq_mul_inv] using h1
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left inv npos.le
  have fac : (n.factorial:ℝ) = n * ((n-1).factorial:ℝ) := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  rw [fac]
  apply cc.trans
  apply add_le_add_right
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Harris

namespace Harris
open Finset OMA.S_mo_374584
abbrev q0 {n : ℕ} (u v : Fin n) := {i : Fin n // i ≠ u ∧ i ≠ v}

noncomputable def chart {N : ℕ} (u v : Fin (N+2)) (h : u ≠ v) : Fin N ≃ q0 u v := by
  classical
  apply Fintype.equivOfCardEq
  change Fintype.card (Fin N) = Fintype.card {i : Fin (N+2) // i ≠ u ∧ i ≠ v}
  have eq : (univ.filter (fun i : Fin (N+2) => i ≠ u ∧ i ≠ v)) = (univ.erase u).erase v := by
    ext i; simp [and_comm]
  simp [Fintype.card_subtype,eq,card_erase_of_mem, h.symm]

def patch {n : ℕ} (u v c d : Fin n) (f : q0 u v → q0 c d) (i : Fin n) :=
  if h : i = u then c else if k : i = v then d else (f ⟨i,h,k⟩).val

@[simp] theorem patch_left {n : ℕ} (u v c d : Fin n) (f : q0 u v → q0 c d) :
    patch u v c d f u = c := by simp [patch]

@[simp] theorem patch_right {n : ℕ} (u v c d : Fin n) (f : q0 u v → q0 c d) (uv : u≠v) :
    patch u v c d f v = d := by simp [patch,uv.symm]

@[simp] theorem patch_out {n : ℕ} (u v c d : Fin n) (f : q0 u v → q0 c d) (x : q0 u v) :
    patch u v c d f x.val = (f x).val := by obtain ⟨x,h,k⟩ := x; simp [patch,h,k]

theorem q61 {n : ℕ} (u v c d : Fin n) (uv : u ≠ v) (cd : c ≠ d)
    (e : q0 u v ≃ q0 c d) (i : Fin n) :
    patch c d u v e.symm (patch u v c d e i) = i := by
  by_cases h : i = u
  · subst i; simp
  by_cases h' : i = v
  · subst i; simp [uv,cd]
  let x : q0 u v := ⟨i,h,h'⟩
  change patch c d u v e.symm (patch u v c d e x.val) = x.val
  simp

abbrev q39 {n : ℕ} (u v c d : Fin n) := {π : Equiv.Perm (Fin n) // π u=c ∧ π v=d}

def q60 {n : ℕ} (u v c d : Fin n) (uv : u≠v) (cd : c≠d) :
    (q0 u v ≃ q0 c d) ≃ q39 u v c d where
  toFun e := ⟨⟨patch u v c d e,patch c d u v e.symm,q61 u v c d uv cd e,
    q61 c d u v cd uv e.symm⟩, patch_left u v c d e,patch_right u v c d e uv⟩
  invFun π := π.val.subtypeEquiv (p:=fun i => i≠u ∧ i≠v) (q:=fun j => j≠c ∧ j≠d)
    (by intro i; obtain ⟨π,hu,hv⟩ := π; dsimp at *; subst c; subst d; simp)
  left_inv e := by
    apply Equiv.ext; intro x
    exact Subtype.ext (patch_out u v c d e x)
  right_inv π := by
    apply Subtype.ext; apply Equiv.ext; intro i
    by_cases h : i=u
    · subst i; exact (patch_left ..).trans π.property.1.symm
    by_cases h' : i=v
    · subst i; exact (patch_right _ _ _ _ _ uv).trans π.property.2.symm
    let x : q0 u v := ⟨i,h,h'⟩
    exact patch_out u v c d _ x

noncomputable def q34 {N : ℕ} (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) :
    Equiv.Perm (Fin N) ≃ q39 u v c d :=
  ((chart u v uv).equivCongr (chart c d cd)).trans (q60 u v c d uv cd)

noncomputable def crop {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) : Board N :=
  univ.filter (fun ij => ((chart u v uv ij.1).val,(chart c d cd ij.2).val) ∈ A)

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def q75 {n : ℕ} (A : Board n) (u v : Fin n) (π : Equiv.Perm (Fin n)) :=
  ∑ i ∈ (univ.erase u).erase v, if (i,π i) ∈ A then 1 else 0

theorem q49 {n : ℕ} (A : Board n) (u v : Fin n) (uv : u≠v) (π : Equiv.Perm (Fin n)) :
    hits A π = q75 A u v π + (if (u,π u)∈A then 1 else 0) + (if (v,π v)∈A then 1 else 0) := by
  have h := Finset.sum_erase_add (univ : Finset (Fin n)) (fun i => if (i,π i) ∈ A then 1 else 0)
    (mem_univ u)
  have hh := Finset.sum_erase_add (univ.erase u) (fun i => if (i,π i) ∈ A then 1 else 0)
    (show v∈univ.erase u by simp [uv.symm])
  change q75 A u v π + _ = _ at hh
  rw [← q48]
  change (univ.filter (fun i => (i,π i) ∈ A)).card = _
  rw [Finset.card_filter]
  omega

def q31 {n : ℕ} (u v : Fin n) (π : Equiv.Perm (Fin n)) := (Equiv.swap u v).trans π

theorem q71 {n : ℕ} (A : Board n) (u v : Fin n) (π : Equiv.Perm (Fin n)) :
    q75 A u v (q31 u v π) = q75 A u v π := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨iv,iu,_⟩ := by simpa only [mem_erase] using hi
  simp [q31,Equiv.swap_apply_of_ne_of_ne iu iv]

theorem q72 {n : ℕ} (A : Board n) (u v c : Fin n) (π : Equiv.Perm (Fin n)) :
    q75 (insert (v,c) (A.erase (u,c))) u v π = q75 A u v π := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨iv,iu,_⟩ := by simpa only [mem_erase] using hi
  simp [iv,iu]

def q81 {n : ℕ} (A : Board n) (u v c : Fin n) (s : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if π u=c ∧ (u,π v)∈A then
    (if q75 A u v π=s then 1 else 0) - (if q75 A u v π=s+1 then 1 else 0)
  else 0

def q90 {n : ℕ} (A : Board n) (r : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if r ≤ hits A π then 1 else 0

theorem q56 {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) (π : Equiv.Perm (Fin n)) :
    let B := insert (v,c) (A.erase (u,c))
    let τ := q31 u v π
    (q90 B (s+2) π - q90 A (s+2) π) +
      (q90 B (s+2) τ - q90 A (s+2) τ) =
      q81 A u v c s π + q81 A u v c s τ := by
  dsimp only
  simp only [q90, q49 _ u v uv,q72,q81,
    q31,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    mem_insert,mem_erase,Prod.mk.injEq,uv,hv,false_and,true_and,
    false_or,and_false,or_false]
  have hx : q75 A u v ((Equiv.swap u v).trans π) = q75 A u v π := q71 A u v π
  simp only [hx]
  have hne : π u ≠ π v := fun h => uv (π.injective h)
  by_cases hu : π u=c <;> by_cases hvv : π v=c
  · exact False.elim (hne (hu.trans hvv.symm))
  · simp [hu,hvv,hc]
    split_ifs <;> omega
  · simp [hu,hvv,hc]
    split_ifs <;> omega
  · simp [hu,hvv]

theorem q86 {n : ℕ} (u v : Fin n) (f : Equiv.Perm (Fin n) → ℤ) :
    ∑ π, f (q31 u v π) = ∑ π, f π := by
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := ⟨q31 u v,q31 u v,
    fun π => by ext i; simp [q31], fun π => by ext i; simp [q31]⟩
  exact Equiv.sum_comp e f

theorem q92 {n : ℕ} (A : Board n) (r : ℕ) :
    ∑ π, q90 A r π = (goodCount n r A : ℤ) := by
  exact Finset.sum_boole (R:=ℤ) (fun π => r ≤ hits A π) univ

theorem q83 {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) :
    (goodCount n (s+2) (insert (v,c) (A.erase (u,c))) : ℤ) - goodCount n (s+2) A =
      ∑ π, q81 A u v c s π := by
  have eq := Finset.sum_congr (s₁ := (univ : Finset (Equiv.Perm (Fin n)))) rfl
    (fun π _ => q56 A u v c uv hc hv s π)
  simp only [sum_add_distrib,sum_sub_distrib,q86,q92] at eq
  omega

end Harris

namespace Harris
open Finset OMA.S_mo_374584

theorem q35 {N : ℕ} (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (q34 u v c d uv cd π).val (chart u v uv i).val = (chart c d cd (π i)).val := by
  change patch u v c d _ (chart u v uv i).val = _
  rw [patch_out]
  simp [Equiv.equivCongr]

theorem q36 {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d)
    (π : Equiv.Perm (Fin N)) :
    q75 A u v (q34 u v c d uv cd π).val = hits (crop A u v c d uv cd) π := by
  rw [← q48]
  let τ := (q34 u v c d uv cd π).val
  let f : Fin (N+2) → ℕ := fun i => if (i,τ i)∈A then 1 else 0
  calc
    _ = ∑ x : q0 u v, f x.val := by
      apply Finset.sum_subtype (p:=fun i => i≠u ∧ i≠v)
      intro x; simp [and_comm]
    _ = ∑ i : Fin N, f (chart u v uv i).val :=
      (Equiv.sum_comp (chart u v uv) (fun x => f x.val)).symm
    _ = _ := by simp only [q47,Finset.card_filter,f,τ,q35,crop,mem_filter,mem_univ,true_and]

def q26 (s t : ℕ) : ℤ := (if t=s then 1 else 0) - (if t=s+1 then 1 else 0)

def q57 {n : ℕ} (A : Board n) (u v c d : Fin n) (s : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if π u=c ∧ π v=d then q26 s (q75 A u v π) else 0

def q59 {n : ℕ} (A : Board n) (u c : Fin n) := univ.filter (fun d => d≠c ∧ (u,d)∈A)

theorem q87 {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (s : ℕ) (π : Equiv.Perm (Fin n)) :
    (∑ d ∈ q59 A u c, q57 A u v c d s π) = q81 A u v c s π := by
  by_cases h : π u=c
  · have ne : π v≠c := fun eq => uv (π.injective (h.trans eq.symm))
    simp [q57,q81,q59,h,ne,q26]
  · simp [q57,q81,h]

theorem q37 {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) (s : ℕ) :
    ∑ π, q57 A u v c d s π =
      ((q63 (crop A u v c d uv cd) s).card : ℤ) - (q63 (crop A u v c d uv cd) (s+1)).card := by
  let f := fun π => q26 s (q75 A u v π)
  calc
    _ = ∑ π : q39 u v c d, f π.val := by
      change (∑ π, if π u=c ∧ π v=d then f π else 0) = _
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      intro π; simp
    _ = ∑ π : Equiv.Perm (Fin N), f (q34 u v c d uv cd π).val :=
      (Equiv.sum_comp (q34 u v c d uv cd) (fun π => f π.val)).symm
    _ = _ := by
      simp only [f,q36,q26,Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (Finset.sum_boole (R:=ℤ) _ univ) (Finset.sum_boole (R:=ℤ) _ univ)

theorem q85 {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) :
    (goodCount n (s+2) (insert (v,c) (A.erase (u,c))) : ℤ) - goodCount n (s+2) A =
      ∑ d ∈ q59 A u c, ∑ π, q57 A u v c d s π := by
  rw [q83 A u v c uv hc hv,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun π _ => (q87 A u v c uv s π).symm)

end Harris

namespace Harris
open OMA.S_mo_374584 Finset

@[simp] theorem crop_mem {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (i j : Fin N) :
    (i,j) ∈ crop A u v c d uv cd ↔ ((chart u v uv i).val,(chart c d cd j).val) ∈ A := by
  simp [crop]

theorem q6 {N : ℕ} (u v : Fin (N+2)) (uv : u ≠ v) :
    Function.Injective (fun i : Fin N => (chart u v uv i).val) :=
  Subtype.val_injective.comp (chart u v uv).injective

theorem q11 {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (i : Fin N) :
    q73 (crop A u v c d uv cd) i ≤ q73 A (chart u v uv i).val := by
  apply card_le_card_of_injOn (fun j => (chart c d cd j).val) _ (q6 c d cd).injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(crop_mem ..).mp (mem_filter.mp hj).2⟩

theorem q10 {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (j : Fin N) :
    q7 (crop A u v c d uv cd) j ≤ q7 A (chart c d cd j).val := by
  apply card_le_card_of_injOn (fun i => (chart u v uv i).val) _ (q6 u v uv).injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(crop_mem ..).mp (mem_filter.mp hi).2⟩

theorem q9 {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) :
    (crop A u v c d uv cd).card + q73 A u ≤ A.card := by
  let f := fun x : Fin N × Fin N => ((chart u v uv x.1).val, (chart c d cd x.2).val)
  have fi : Function.Injective f := by
    intro x y e
    exact Prod.ext (q6 u v uv (congrArg Prod.fst e))
      (q6 c d cd (congrArg Prod.snd e))
  have torest : (crop A u v c d uv cd).card ≤ (A.filter (fun x => x.1 ≠ u)).card := by
    apply card_le_card_of_injOn f _ fi.injOn
    rintro ⟨i,j⟩ h
    exact mem_filter.mpr ⟨(crop_mem ..).mp h,(chart u v uv i).property.1⟩
  have partition := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun x => x.1=u)
  rw [q74]
  simpa only [Nat.add_comm] using (Nat.add_le_add_left torest (A.filter (fun x => x.1 = u)).card).trans_eq partition

end Harris

namespace Harris
open Finset OMA.S_mo_374584
theorem q58 {n : ℕ} (A : Board n) (u c : Fin n) (hc : (u,c)∈A) :
    (q59 A u c).card + 1 = q73 A u := by
  let S := univ.filter (fun j => (u,j) ∈ A)
  have he : q59 A u c = S.erase c := by
    ext j
    simp [S,q59]
  have hmem : c∈S := mem_filter.mpr ⟨mem_univ _,hc⟩
  rw [he,Finset.card_erase_add_one hmem]
  rfl

theorem q55 {N : ℕ} (s : ℕ) (ε : ℝ)
    (hadj : ∀ (T : Board N) (D : ℕ), T.card+D ≤ N+2 →
      (∀ i, q73 T i ≤ D) → (∀ j, q7 T j ≤ D) →
      ((q63 T (s+1)).card : ℝ) ≤ (q63 T s).card + ε*(N.factorial:ℝ))
    (A : Board (N+2)) (ha : A.card ≤ N+2) (u v c : Fin (N+2)) (uv : u≠v) (mark : (u,c)∈A)
    (empty : ∀ y, (v,y)∉A) (maxr : ∀ i, q73 A i ≤ q73 A u)
    (maxc : ∀ j, q7 A j ≤ q73 A u) :
    q4 (N+2) (s+2) A ≤ q4 (N+2) (s+2) (q82 A u v c) +
      (ε/(((N:ℝ)+2)*((N:ℝ)+1)))*((q73 A u-1:ℕ):ℝ) := by
  have term (d : Fin (N+2)) (hd : d ∈ q59 A u c) :
      -(ε*(N.factorial:ℝ)) ≤ ((∑ π, q57 A u v c d s π : ℤ) : ℝ) := by
    have cd : c≠d := (mem_filter.mp hd).2.1.symm
    rw [q37 A u v c d uv cd s]
    simp only [Int.cast_sub, Int.cast_natCast]
    have h := hadj (crop A u v c d uv cd) (q73 A u)
      ((q9 A u v c d uv cd).trans ha)
      (fun i => (q11 A u v c d uv cd i).trans (maxr _))
      (fun j => (q10 A u v c d uv cd j).trans (maxc _))
    linarith
  have p := q58 A u c mark
  have p' : (q59 A u c).card = q73 A u-1 := by omega
  have b : - (ε*(N.factorial:ℝ))*((q73 A u-1:ℕ):ℝ) ≤
      (goodCount (N+2) (s+2) (q82 A u v c) : ℝ) - goodCount (N+2) (s+2) A := by
    have e := congrArg (fun x : ℤ => (x:ℝ)) (q85 A u v c uv mark empty s)
    change (((goodCount _ _ (q82 A u v c) : ℤ) - (goodCount _ _ A:ℤ) : ℤ):ℝ) = _ at e
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_sum] at e
    rw [e]
    calc
      _ = ∑ _d ∈ q59 A u c, -(ε*(N.factorial:ℝ)) := by simp [p', mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        simpa only [Int.cast_sum] using term d hd
  unfold q4
  have pos : (0:ℝ) < (N+2).factorial := by positivity
  have fac : ((N+2).factorial : ℝ) = ((N:ℝ)+2)*((N:ℝ)+1)*N.factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  apply (div_le_iff₀ pos).mpr
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt pos), fac]
  have scale : ε / (((N:ℝ)+2)*((N:ℝ)+1)) * ((q73 A u-1:ℕ):ℝ) *
      (((N:ℝ)+2)*((N:ℝ)+1)*(N.factorial:ℝ)) =
      ε*(N.factorial:ℝ)*((q73 A u-1:ℕ):ℝ) := by
    field_simp
  rw [scale]
  linarith

end Harris

open Filter
theorem OMA.solution : type_of% @OMA.S_mo_374584.main := by
  apply Harris.q8
  intro s e he
  filter_upwards [Harris.q3 s e he] with N hadj A u v c hA hm hv hr hc
  have uv : u ≠ v := by rintro rfl; exact hv c hm
  simpa only [Nat.cast_add,Nat.cast_ofNat] using Harris.q55 s e hadj A hA u v c uv hm hv hr hc
