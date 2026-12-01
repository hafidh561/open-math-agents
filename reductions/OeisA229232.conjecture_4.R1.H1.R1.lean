
import OMAReductions.R_OeisA229232_conjecture_4_R1

namespace OMA.R_OeisA229232_conjecture_4_R1_H1_R1

open OMA.R_OeisA229232_conjecture_4_R1

private theorem nine (F : Type*) [Field F] [Fintype F] (hq : Fintype.card F = 9) :
    let q := Fintype.card F
    let m := q-1
    let e := fun i : ℕ => if i % 2 = 0 then i / 2 else m-1-i/2
    ∃ (g : Fˣ) (k : ℕ), orderOf g = m ∧ IsSquare (1+(g:F)) ∧ k+1 < m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^(m/2+e k)-1) m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^e (k+1)-1) m := by
  intro q m e
  have hq9 : q = 9 := by dsimp [q]; exact hq
  have hm8 : m = 8 := by dsimp [m, q]; omega
  have hcard9 : Fintype.card F = 3 ^ 2 := by rw [hq]; norm_num
  have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : CharP F 3 := charP_of_card_eq_prime_pow (p := 3) (f := 2) hcard9
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2ne : (2 : F) ≠ 0 := by
    intro h
    have hd : (3:ℕ) ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp h
    norm_num at hd
  have hneg1 : (-1 : F) ≠ 1 := by
    intro h
    apply h2ne
    linear_combination -h
  obtain ⟨v, hv⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hq] at hv
  have hv8 : orderOf v = 8 := by omega
  have hvF8 : orderOf ((v : F)) = 8 := by rw [orderOf_units, hv8]
  have hv4 : ((v : F)) ^ 4 = -1 := by
    have hsq : ((v : F) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * 2 = 8 by norm_num, ← hvF8]
      exact pow_orderOf_eq_one _
    rcases sq_eq_one_iff.mp hsq with h | h
    · exfalso
      have hd : orderOf ((v : F)) ∣ 4 := by rw [orderOf_dvd_iff_pow_eq_one]; exact h
      have hle : orderOf ((v : F)) ≤ 4 := Nat.le_of_dvd (by norm_num) hd
      omega
    · exact h
  let w : F := (v : F) ^ 2
  have hw2 : w ^ 2 = -1 := by
    dsimp [w]
    rw [show ((v : F) ^ 2) ^ 2 = (v : F) ^ 4 by ring]
    exact hv4
  have hw_ne : w ≠ 1 := by
    intro h
    apply hneg1
    have h2 : w ^ 2 = 1 := by rw [h]; norm_num
    rw [hw2] at h2
    exact h2
  let g : F := 2 + w
  have hg2 : g ^ 2 = w := by
    dsimp [g]
    linear_combination hw2 + (1 + w) * h3
  have hg4 : g ^ 4 = -1 := by
    rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, hg2, hw2]
  have hg8 : g ^ 8 = 1 := by
    rw [show g ^ 8 = (g ^ 4) ^ 2 by ring, hg4]
    norm_num
  have hg4ne : g ^ 4 ≠ 1 := by
    rw [hg4]
    exact hneg1
  have hordg : orderOf g = 8 := by
    have := orderOf_eq_prime_pow (x := g) (p := 2) (n := 2) hg4ne hg8
    simpa using this
  have hg0 : g ≠ 0 := by
    intro h
    have hw0 : w = 0 := by
      have h2 : g ^ 2 = 0 := by rw [h]; ring
      rwa [hg2] at h2
    apply h2ne
    have hneg : (-1 : F) = 0 := by
      have h2 : w ^ 2 = 0 := by rw [hw0]; ring
      rwa [hw2] at h2
    linear_combination h3 + hneg
  have hprim : IsPrimitiveRoot g 8 := IsPrimitiveRoot.iff_orderOf.mpr hordg
  let u : Fˣ := Units.mk0 g hg0
  have huval : (u : F) = g := rfl
  have hord_u : orderOf u = 8 := by
    rw [← orderOf_units]
    exact hordg
  have he0 : m / 2 + e 0 = 4 := by norm_num [e, hm8]
  have he1 : e 1 = 7 := by norm_num [e, hm8]
  refine ⟨u, 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hord_u, hm8]
  · refine ⟨(v : F), ?_⟩
    rw [huval]
    dsimp [g, w]
    linear_combination h3
  · rw [hm8]; norm_num
  · rw [huval, he0, hm8]
    have hA : (1 + g) * g ^ 4 - 1 = g ^ 3 := by
      rw [hg4]
      have hg3 : g ^ 3 = -g - 2 := by
        have hgrel : g ^ 2 = g - 2 := by rw [hg2]; dsimp [g]; ring
        calc g ^ 3 = g * g ^ 2 := by ring
          _ = g * (g - 2) := by rw [hgrel]
          _ = g ^ 2 - 2 * g := by ring
          _ = (g - 2) - 2 * g := by rw [hgrel]
          _ = -g - 2 := by ring
      rw [hg3]
      ring
    rw [hA]
    exact hprim.pow_of_coprime 3 (by decide)
  · rw [huval, he1, hm8]
    have hB : (1 + g) * g ^ 7 - 1 = g ^ 7 := by
      calc (1 + g) * g ^ 7 - 1 = g ^ 7 + g ^ 8 - 1 := by ring
        _ = g ^ 7 := by rw [hg8]; ring
    rw [hB]
    exact hprim.pow_of_coprime 7 (by decide)

/-- H1 restricted to prime-order fields. -/
def H1 : Prop := ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    let m := q-1
    let e := fun i : ℕ => if i % 2 = 0 then i / 2 else m-1-i/2
    7 < q → q % 2 = 1 → q ≠ 25 → Nat.Prime q →
    ∃ (g : Fˣ) (k : ℕ), orderOf g = m ∧ IsSquare (1+(g:F)) ∧ k+1 < m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^(m/2+e k)-1) m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^e (k+1)-1) m

/-- H1 restricted to proper prime-power orders other than 9. -/
def H2 : Prop := ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    let m := q-1
    let e := fun i : ℕ => if i % 2 = 0 then i / 2 else m-1-i/2
    7 < q → q % 2 = 1 → q ≠ 25 → ¬ Nat.Prime q → q ≠ 9 →
    ∃ (g : Fˣ) (k : ℕ), orderOf g = m ∧ IsSquare (1+(g:F)) ∧ k+1 < m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^(m/2+e k)-1) m ∧
      IsPrimitiveRoot ((1+(g:F))*(g:F)^e (k+1)-1) m

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_4_R1.H1 := by
  intro h1 h2 F _ _ q m e hq hodd h25
  by_cases hp : Nat.Prime (Fintype.card F)
  · exact h1 F hq hodd h25 hp
  · by_cases h9 : Fintype.card F = 9
    · exact nine F h9
    · exact h2 F hq hodd h25 hp h9

end OMA.R_OeisA229232_conjecture_4_R1_H1_R1
