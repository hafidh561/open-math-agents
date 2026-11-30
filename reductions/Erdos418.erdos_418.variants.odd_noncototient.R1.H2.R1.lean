import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1

-- Reduction Erdos418.erdos_418.variants.odd_noncototient.R1.H2.R1 of step Erdos418.erdos_418.variants.odd_noncototient.R1.H2
-- Credit: @hafidh561

/-!
# The Goldbach-hole case of the odd noncototient problem is a consequence of Goldbach

The step `H2` of the parent reduction considers an odd `k >= 100` such that `k + 1` is not a sum
of two primes. Since an odd `k` makes `k + 1` even, that hypothesis says exactly that `k + 1` is a
counterexample to Goldbach's conjecture. So `H2` needs no cototient construction at all: it is
vacuous as soon as Goldbach's conjecture is known.

This file spells that out as a reduction. It splits Goldbach's conjecture for even numbers into
a finite part that is checked here in the kernel and two tail statements, one for each residue
class of `m` modulo `4`:

* the finite range `102 <= m <= 142` is proved below (`goldbach_small`), case by case with
  explicit prime pairs;
* `H1`: every even `m > 142` with `m % 4 = 0` is a sum of two primes;
* `H2`: every even `m > 142` with `m % 4 = 2` is a sum of two primes.

Each tail hypothesis is used in `main`: `H1` when `k = 4 * s + 3`, `H2` when `k = 4 * s + 1`.
Both tails are instances of Goldbach's conjecture (`GoldbachConjecture.goldbach`), not of the
cototient problem; `H2` of the parent reduction adds no difficulty of its own beyond Goldbach.
-/

namespace OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H2_R1

/-- Goldbach for even numbers above `142` that are `0` modulo `4`. -/
def H1 : Prop :=
  ∀ m : ℕ, 142 < m → Even m → m % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- Goldbach for even numbers above `142` that are `2` modulo `4`. -/
def H2 : Prop :=
  ∀ m : ℕ, 142 < m → Even m → m % 4 = 2 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- `102` is a sum of two primes. -/
lemma gb102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 102 = p + q := ⟨5, 97, by norm_num, by norm_num, by norm_num⟩

/-- `104` is a sum of two primes. -/
lemma gb104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 104 = p + q := ⟨3, 101, by norm_num, by norm_num, by norm_num⟩

/-- `106` is a sum of two primes. -/
lemma gb106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 106 = p + q := ⟨3, 103, by norm_num, by norm_num, by norm_num⟩

/-- `108` is a sum of two primes. -/
lemma gb108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 108 = p + q := ⟨5, 103, by norm_num, by norm_num, by norm_num⟩

/-- `110` is a sum of two primes. -/
lemma gb110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 110 = p + q := ⟨3, 107, by norm_num, by norm_num, by norm_num⟩

/-- `112` is a sum of two primes. -/
lemma gb112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 112 = p + q := ⟨3, 109, by norm_num, by norm_num, by norm_num⟩

/-- `114` is a sum of two primes. -/
lemma gb114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 114 = p + q := ⟨5, 109, by norm_num, by norm_num, by norm_num⟩

/-- `116` is a sum of two primes. -/
lemma gb116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 116 = p + q := ⟨3, 113, by norm_num, by norm_num, by norm_num⟩

/-- `118` is a sum of two primes. -/
lemma gb118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 118 = p + q := ⟨5, 113, by norm_num, by norm_num, by norm_num⟩

/-- `120` is a sum of two primes. -/
lemma gb120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120 = p + q := ⟨7, 113, by norm_num, by norm_num, by norm_num⟩

/-- `122` is a sum of two primes. -/
lemma gb122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 122 = p + q := ⟨13, 109, by norm_num, by norm_num, by norm_num⟩

/-- `124` is a sum of two primes. -/
lemma gb124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 124 = p + q := ⟨11, 113, by norm_num, by norm_num, by norm_num⟩

/-- `126` is a sum of two primes. -/
lemma gb126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 126 = p + q := ⟨13, 113, by norm_num, by norm_num, by norm_num⟩

/-- `128` is a sum of two primes. -/
lemma gb128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 128 = p + q := ⟨19, 109, by norm_num, by norm_num, by norm_num⟩

/-- `130` is a sum of two primes. -/
lemma gb130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 130 = p + q := ⟨3, 127, by norm_num, by norm_num, by norm_num⟩

/-- `132` is a sum of two primes. -/
lemma gb132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 132 = p + q := ⟨5, 127, by norm_num, by norm_num, by norm_num⟩

/-- `134` is a sum of two primes. -/
lemma gb134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 134 = p + q := ⟨3, 131, by norm_num, by norm_num, by norm_num⟩

/-- `136` is a sum of two primes. -/
lemma gb136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 136 = p + q := ⟨5, 131, by norm_num, by norm_num, by norm_num⟩

/-- `138` is a sum of two primes. -/
lemma gb138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 138 = p + q := ⟨7, 131, by norm_num, by norm_num, by norm_num⟩

/-- `140` is a sum of two primes. -/
lemma gb140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 140 = p + q := ⟨3, 137, by norm_num, by norm_num, by norm_num⟩

/-- `142` is a sum of two primes. -/
lemma gb142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 142 = p + q := ⟨3, 139, by norm_num, by norm_num, by norm_num⟩

/-- Goldbach for the even numbers `102 <= m <= 142`, with an explicit prime pair for each one. -/
lemma goldbach_small (m : ℕ) (he : Even m) (h1 : 102 ≤ m) (h2 : m ≤ 142) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q := by
  obtain ⟨t, rfl⟩ := he
  have ht1 : 51 ≤ t := by omega
  have ht2 : t ≤ 71 := by omega
  interval_cases t
  all_goals first
    | exact gb102
    | exact gb104
    | exact gb106
    | exact gb108
    | exact gb110
    | exact gb112
    | exact gb114
    | exact gb116
    | exact gb118
    | exact gb120
    | exact gb122
    | exact gb124
    | exact gb126
    | exact gb128
    | exact gb130
    | exact gb132
    | exact gb134
    | exact gb136
    | exact gb138
    | exact gb140
    | exact gb142

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.H2 := by
  intro h1 h2 k hkodd hk100 hno _hpp _htwo _hthree
  obtain ⟨j, hk⟩ := hkodd
  subst hk
  have hmeven : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
  have hm102 : 102 ≤ 2 * j + 1 + 1 := by omega
  by_cases hsmall : 2 * j + 1 + 1 ≤ 142
  · obtain ⟨p, q, hp, hq, hpq⟩ := goldbach_small (2 * j + 1 + 1) hmeven hm102 hsmall
    exact absurd hpq (hno p q hp hq)
  · have hgt : 142 < 2 * j + 1 + 1 := by omega
    rcases Nat.even_or_odd (j + 1) with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hmod : (2 * j + 1 + 1) % 4 = 0 := by omega
      obtain ⟨p, q, hp, hq, hpq⟩ := h1 (2 * j + 1 + 1) hgt hmeven hmod
      exact absurd hpq (hno p q hp hq)
    · have hmod : (2 * j + 1 + 1) % 4 = 2 := by omega
      obtain ⟨p, q, hp, hq, hpq⟩ := h2 (2 * j + 1 + 1) hgt hmeven hmod
      exact absurd hpq (hno p q hp hq)

end OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H2_R1
