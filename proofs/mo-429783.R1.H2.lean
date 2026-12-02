import OMAReductions.R_mo_429783_R1

open Finset

private def g (m : ℕ) : ℕ := ∑ p ∈ (range (m + 1)).filter Nat.Prime, p

private lemma S_filter (x : ℕ) :
    (range (x + 1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ x)
      = (range (x.sqrt + 1)).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hp, hp2⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.2 hp2), hp⟩
  · rintro ⟨hp1, hp⟩
    have hp' : p ≤ x.sqrt := Nat.lt_succ_iff.1 hp1
    exact ⟨Nat.lt_succ_of_le (hp'.trans (Nat.sqrt_le_self x)), hp, Nat.le_sqrt'.1 hp'⟩

private lemma S_eq (x : ℕ) : OMA.S_mo_429783.S x = g x.sqrt := by
  unfold OMA.S_mo_429783.S g
  rw [S_filter]

theorem OMA.solution : OMA.R_mo_429783_R1.H2 := by
  intro n
  let hit := (Icc 1 n).filter fun x => OMA.S_mo_429783.S x = x.primeCounting
  change (hit.image Nat.primeCounting).card ≤ n.sqrt + 1
  have himg : hit.image Nat.primeCounting = hit.image (fun x => g x.sqrt) := by
    apply image_congr
    intro x hx
    obtain ⟨-, hx'⟩ := mem_filter.1 hx
    rw [← hx']
    exact S_eq x
  calc
    (hit.image Nat.primeCounting).card
        = (hit.image (fun x => g x.sqrt)).card := by rw [himg]
    _ = ((hit.image (fun x => x.sqrt)).image g).card := by rw [image_image]; rfl
    _ ≤ (hit.image (fun x => x.sqrt)).card := card_image_le
    _ ≤ (range (n.sqrt + 1)).card := by
          apply card_le_card
          intro y hy
          simp only [mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          have hxn : x ≤ n := (mem_Icc.1 (mem_filter.1 hx).1).2
          simp only [mem_range]
          exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hxn)
    _ = n.sqrt + 1 := card_range _
