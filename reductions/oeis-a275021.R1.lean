import OMAStatements.S_oeis_a275021

-- Reduction oeis-a275021.R1 of A275021: Pairs of primes p, p+4 such that p-2 and p+6 are composite.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A275021: two admissible residue classes modulo 210

The sequence lists the smaller members `p` of prime pairs `p, p + 4` whose neighbours `p - 2` and
`p + 6` are composite. The arithmetic constraint is free on two residue classes modulo `210`:

* `p = 210 * k + 127`: `p - 2 = 5 * (42 * k + 25)` and `p + 6 = 7 * (30 * k + 19)`;
* `p = 210 * k + 79`:  `p - 2 = 7 * (30 * k + 11)` and `p + 6 = 5 * (42 * k + 17)`.

So every `k` for which the two values `p` and `p + 4` are both prime gives a term of the sequence.
Proving that there are infinitely many such `k` is the remaining number-theoretic content. Each of the
two classes below is a single admissible pair of linear forms, hence a special case of Dickson's
conjecture (as noted on the OEIS entry for the class `210 * k + 127`); the two residues need
different divisibility data, so they are kept as two separate steps. Both arithmetic checks above
(the composite neighbours) are proved here, not assumed.
-/

namespace OMA.R_oeis_a275021_R1

open OMA.S_oeis_a275021

/-- Dickson's conjecture for the pair of linear forms `210 * k + 127`, `210 * k + 131`. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | (210 * k + 127).Prime ∧ (210 * k + 131).Prime}

/-- Dickson's conjecture for the pair of linear forms `210 * k + 79`, `210 * k + 83`. -/
def H2 : Prop :=
  Set.Infinite {k : ℕ | (210 * k + 79).Prime ∧ (210 * k + 83).Prime}

/-- `210 * k + 127 - 2 = 5 * (42 * k + 25)` is composite. -/
lemma comp127a (k : ℕ) : IsComposite (210 * k + 127 - 2) := by
  have h : 210 * k + 127 - 2 = 210 * k + 125 := by omega
  rw [h]
  unfold IsComposite
  refine ⟨by omega, ?_⟩
  intro hp
  have hd : 5 ∣ 210 * k + 125 := ⟨42 * k + 25, by ring⟩
  have h5 := (hp.dvd_iff_eq (by norm_num)).mp hd
  omega

/-- `210 * k + 127 + 6 = 7 * (30 * k + 19)` is composite. -/
lemma comp127b (k : ℕ) : IsComposite (210 * k + 127 + 6) := by
  have h : 210 * k + 127 + 6 = 210 * k + 133 := by omega
  rw [h]
  unfold IsComposite
  refine ⟨by omega, ?_⟩
  intro hp
  have hd : 7 ∣ 210 * k + 133 := ⟨30 * k + 19, by ring⟩
  have h7 := (hp.dvd_iff_eq (by norm_num)).mp hd
  omega

/-- `210 * k + 79 - 2 = 7 * (30 * k + 11)` is composite. -/
lemma comp79a (k : ℕ) : IsComposite (210 * k + 79 - 2) := by
  have h : 210 * k + 79 - 2 = 210 * k + 77 := by omega
  rw [h]
  unfold IsComposite
  refine ⟨by omega, ?_⟩
  intro hp
  have hd : 7 ∣ 210 * k + 77 := ⟨30 * k + 11, by ring⟩
  have h7 := (hp.dvd_iff_eq (by norm_num)).mp hd
  omega

/-- `210 * k + 79 + 6 = 5 * (42 * k + 17)` is composite. -/
lemma comp79b (k : ℕ) : IsComposite (210 * k + 79 + 6) := by
  have h : 210 * k + 79 + 6 = 210 * k + 85 := by omega
  rw [h]
  unfold IsComposite
  refine ⟨by omega, ?_⟩
  intro hp
  have hd : 5 ∣ 210 * k + 85 := ⟨42 * k + 17, by ring⟩
  have h5 := (hp.dvd_iff_eq (by norm_num)).mp hd
  omega

lemma inj127 : Function.Injective (fun k : ℕ => 210 * k + 127) := by
  intro a b hab
  have h : 210 * a + 127 = 210 * b + 127 := hab
  omega

lemma inj79 : Function.Injective (fun k : ℕ => 210 * k + 79) := by
  intro a b hab
  have h : 210 * a + 79 = 210 * b + 79 := hab
  omega

lemma fam127 :
    ((fun k : ℕ => 210 * k + 127) ''
      {k : ℕ | (210 * k + 127).Prime ∧ (210 * k + 131).Prime}) ⊆ a275021Lower := by
  rintro p ⟨k, hk, rfl⟩
  refine ⟨hk.1, ?_, comp127a k, comp127b k⟩
  rw [show 210 * k + 127 + 4 = 210 * k + 131 by ring]
  exact hk.2

lemma fam79 :
    ((fun k : ℕ => 210 * k + 79) ''
      {k : ℕ | (210 * k + 79).Prime ∧ (210 * k + 83).Prime}) ⊆ a275021Lower := by
  rintro p ⟨k, hk, rfl⟩
  refine ⟨hk.1, ?_, comp79a k, comp79b k⟩
  rw [show 210 * k + 79 + 4 = 210 * k + 83 by ring]
  exact hk.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275021.main := by
  intro h1 h2
  have hA : Set.Infinite ((fun k : ℕ => 210 * k + 127) ''
      {k : ℕ | (210 * k + 127).Prime ∧ (210 * k + 131).Prime}) :=
    (Set.infinite_image_iff (s := {k : ℕ | (210 * k + 127).Prime ∧ (210 * k + 131).Prime})
      (f := fun k : ℕ => 210 * k + 127) inj127.injOn).2 h1
  have hB : Set.Infinite ((fun k : ℕ => 210 * k + 79) ''
      {k : ℕ | (210 * k + 79).Prime ∧ (210 * k + 83).Prime}) :=
    (Set.infinite_image_iff (s := {k : ℕ | (210 * k + 79).Prime ∧ (210 * k + 83).Prime})
      (f := fun k : ℕ => 210 * k + 79) inj79.injOn).2 h2
  have hunion : (((fun k : ℕ => 210 * k + 127) ''
        {k : ℕ | (210 * k + 127).Prime ∧ (210 * k + 131).Prime}) ∪
      ((fun k : ℕ => 210 * k + 79) ''
        {k : ℕ | (210 * k + 79).Prime ∧ (210 * k + 83).Prime})).Infinite := by
    by_cases h : H1
    · exact Set.infinite_union.mpr (Or.inl hA)
    · exact Set.infinite_union.mpr (Or.inr hB)
  exact hunion.mono (Set.union_subset fam127 fam79)

end OMA.R_oeis_a275021_R1
